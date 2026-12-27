package refundhost

import (
	"context"
	"encoding/json"
	"errors"
	"net/http"
	"net/http/httptest"
	"slices"
	"testing"
	"time"

	"leanto.gen/refund/workflow"
	"leanto.gen/rt"
)

// world is a database, a clock and a mailbox in memory.
type world struct {
	payment  workflow.Payment
	recorded map[string]bool
	down     error // what the database answers a write with
	slept    []time.Duration
	mail     []string
}

func newWorld() *world {
	return &world{recorded: map[string]bool{},
		payment: workflow.Payment{Id: "pay_1", Customer: "cus_1", AmountCents: rt.NatOf(5000), RefundedCents: rt.NatOf(1000)}}
}

func (w *world) LoadPayment(_ context.Context, id string) (*workflow.Payment, error) {
	if id != w.payment.Id {
		return nil, nil
	}
	p := w.payment
	return &p, nil
}

func (w *world) RecordRefund(_ context.Context, r workflow.RequestRecordRefund) error {
	if w.down != nil || w.recorded[r.RefundId] {
		return w.down
	}
	w.recorded[r.RefundId] = true
	w.payment.RefundedCents = w.payment.RefundedCents.Add(r.AmountCents)
	return nil
}

func (w *world) Sleep(_ context.Context, d time.Duration) error {
	w.slept = append(w.slept, d)
	return nil
}

func (w *world) Email(_ context.Context, customer, message string) error {
	w.mail = append(w.mail, customer+": "+message)
	return nil
}

// provider fails the first calls with 503, then refunds once per key; the
// answers to the next ones are lost.
type provider struct {
	fail, lose int
	keys       []string
	refunds    map[string]string
}

func (p *provider) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	if r.Method == http.MethodGet {
		found := []map[string]string{}
		if id, ok := p.refunds[r.URL.Query().Get("key")]; ok {
			found = append(found, map[string]string{"id": id})
		}
		_ = json.NewEncoder(w).Encode(found)
		return
	}
	key := r.Header.Get("Idempotency-Key")
	p.keys = append(p.keys, key)
	if len(p.keys) <= p.fail {
		http.Error(w, `{"error":"try later"}`, http.StatusServiceUnavailable)
		return
	}
	if p.refunds[key] == "" {
		p.refunds[key] = "pr_" + key
	}
	if len(p.keys) <= p.fail+p.lose {
		panic(http.ErrAbortHandler) // the connection ends without an answer
	}
	_ = json.NewEncoder(w).Encode(map[string]string{"id": p.refunds[key]})
}

func serve(t *testing.T, h http.Handler) HTTPProvider {
	t.Helper()
	s := httptest.NewServer(h)
	t.Cleanup(s.Close)
	return HTTPProvider{Base: s.URL, Client: s.Client()}
}

func request(cents uint64) workflow.RefundRequest {
	return workflow.RefundRequest{RefundId: "re_1", PaymentId: "pay_1", AmountCents: rt.NatOf(cents), Reason: "damaged"}
}

func wantOutcome(t *testing.T, want workflow.Outcome) func(workflow.Outcome, error) {
	t.Helper()
	return func(got workflow.Outcome, err error) {
		t.Helper()
		if err != nil || got != want {
			t.Fatalf("got %#v, %v; want %#v", got, err, want)
		}
	}
}

func (w *world) wantRefunded(t *testing.T, cents uint64) {
	t.Helper()
	if got := w.payment.RefundedCents; got != rt.NatOf(cents) {
		t.Fatalf("%v cents refunded, want %d", got, cents)
	}
}

func TestRetriedThenRefunded(t *testing.T) {
	w, p := newWorld(), &provider{fail: 2, refunds: map[string]string{}}
	wantOutcome(t, workflow.OutcomeRefunded{ProviderRef: "pr_re_1"})(Refund(t.Context(), w, serve(t, p), request(2500)))
	w.wantRefunded(t, 3500)
	if !slices.Equal(p.keys, []string{"re_1", "re_1", "re_1"}) || !slices.Equal(w.slept, []time.Duration{time.Second, 2 * time.Second}) {
		t.Fatal(p.keys, w.slept)
	}
	if !slices.Equal(w.mail, []string{"cus_1: We refunded 2500 cents of payment pay_1."}) {
		t.Fatal(w.mail)
	}
}

func TestEveryAnswerLost(t *testing.T) {
	w, p := newWorld(), &provider{lose: 3, refunds: map[string]string{}}
	h := serve(t, p)
	wantOutcome(t, workflow.OutcomeUnsettled{Reason: "the provider was unavailable 3 times"})(Refund(t.Context(), w, h, request(2500)))
	w.wantRefunded(t, 1000)
	for range 2 {
		wantOutcome(t, workflow.OutcomeRefunded{ProviderRef: "pr_re_1"})(Settle(t.Context(), w, h, request(2500)))
		w.wantRefunded(t, 3500)
	}
	if len(p.keys) != 3 {
		t.Fatal(p.keys)
	}
}

func TestNeverRefunded(t *testing.T) {
	w := newWorld()
	h := serve(t, &provider{fail: 3, refunds: map[string]string{}})
	wantOutcome(t, workflow.OutcomeUnsettled{Reason: "the provider was unavailable 3 times"})(Refund(t.Context(), w, h, request(2500)))
	wantOutcome(t, workflow.OutcomeFailed{Reason: "the provider has no such refund"})(Settle(t.Context(), w, h, request(2500)))
	w.wantRefunded(t, 1000)
}

func TestDatabaseDownAfterTheRefund(t *testing.T) {
	w := newWorld()
	h := serve(t, &provider{refunds: map[string]string{}})
	w.down = errors.New("database down")
	if o, err := Refund(t.Context(), w, h, request(2500)); !errors.Is(err, w.down) {
		t.Fatal(o, err)
	}
	w.down = nil
	wantOutcome(t, workflow.OutcomeRefunded{ProviderRef: "pr_re_1"})(Settle(t.Context(), w, h, request(2500)))
	w.wantRefunded(t, 3500)
}

func TestStatuses(t *testing.T) {
	for status, declined := range map[int]bool{402: true, 404: true, 408: false, 409: false, 429: false, 500: false} {
		h := serve(t, http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) { w.WriteHeader(status) }))
		if _, ok := h.Refund(t.Context(), "pay_1", rt.NatOf(1), "re_1").(workflow.ProviderResultDeclined); ok != declined {
			t.Errorf("%d: declined %v", status, ok)
		}
		if got := h.Find(t.Context(), "re_1"); got != (workflow.LookupUnavailable{}) {
			t.Errorf("%d: a lookup gives %#v", status, got)
		}
	}
}
