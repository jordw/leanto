// Package refundhost is the Go side of the refund workflow: it performs the
// requests that the generated code (gen/go) makes. Every rule is generated;
// this file only talks to the database, the payment provider, the clock and
// email.
//
// An error of an effect other than the provider's stops the run: its outcome
// isn't known then, so run Settle for it later, as for an unsettled one.
package refundhost

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/url"
	"slices"
	"time"

	"leanto.gen/refund/workflow"
	"leanto.gen/rt"
)

// Effects are what the workflow asks of a host.
type Effects interface {
	// LoadPayment returns nil if there is no such payment.
	LoadPayment(ctx context.Context, id string) (*workflow.Payment, error)
	// RecordRefund writes the refund and the payment's refunded cents in one
	// transaction, once per refund: again, it changes nothing.
	RecordRefund(ctx context.Context, r workflow.RequestRecordRefund) error
	Sleep(ctx context.Context, d time.Duration) error
	Email(ctx context.Context, customer, message string) error
}

// Provider is the payment provider. It has no errors: what isn't an answer
// is ProviderResultUnavailable or LookupUnavailable.
type Provider interface {
	Refund(ctx context.Context, paymentID string, amountCents rt.Nat, key string) workflow.ProviderResult
	Find(ctx context.Context, key string) workflow.Lookup
}

type step = workflow.Step[workflow.State, workflow.Request, workflow.Outcome]
type await = workflow.StepAwait[workflow.State, workflow.Request, workflow.Outcome]
type done = workflow.StepDone[workflow.State, workflow.Request, workflow.Outcome]

// Refund runs a refund to its end. If that is OutcomeUnsettled, keep the
// request, hold other refunds of the payment, and Settle it later.
func Refund(ctx context.Context, fx Effects, p Provider, r workflow.RefundRequest) (workflow.Outcome, error) {
	return run(ctx, fx, p, workflow.Start(r))
}

// Settle settles an unsettled refund, once no call for it can still be under
// way (an hour later, say). It may be unsettled again: try later.
func Settle(ctx context.Context, fx Effects, p Provider, r workflow.RefundRequest) (workflow.Outcome, error) {
	return run(ctx, fx, p, workflow.Reconcile(r))
}

func run(ctx context.Context, fx Effects, p Provider, s step) (workflow.Outcome, error) {
	for {
		switch at := s.(type) {
		case done:
			return at.Result, nil
		case await:
			answer, err := perform(ctx, fx, p, at.Request)
			if err != nil {
				return nil, fmt.Errorf("refund %s: %w", at.State.Request.RefundId, err)
			}
			s = workflow.Resume(at.State, answer)
		}
	}
}

func perform(ctx context.Context, fx Effects, p Provider, q workflow.Request) (workflow.Response, error) {
	switch q := q.(type) {
	case workflow.RequestLoadPayment:
		payment, err := fx.LoadPayment(ctx, q.PaymentId)
		return workflow.ResponsePayment{Payment: payment}, err
	case workflow.RequestProviderRefund:
		return workflow.ResponseProvider{Result: p.Refund(ctx, q.PaymentId, q.AmountCents, q.IdempotencyKey)}, nil
	case workflow.RequestFindRefund:
		return workflow.ResponseLookup{Result: p.Find(ctx, q.IdempotencyKey)}, nil
	case workflow.RequestSleep:
		return workflow.ResponseTimerFired{}, fx.Sleep(ctx, time.Duration(q.Ms.Int())*time.Millisecond)
	case workflow.RequestRecordRefund:
		return workflow.ResponseRecorded{}, fx.RecordRefund(ctx, q)
	case workflow.RequestNotify:
		return workflow.ResponseNotified{}, fx.Email(ctx, q.Customer, q.Message)
	}
	return nil, fmt.Errorf("request %T", q)
}

// HTTPProvider is the payment provider over HTTP. Give Client a Timeout.
type HTTPProvider struct {
	Base   string
	Client *http.Client
}

// 4xx that aren't a refusal: a timeout, a call with the same key under way,
// too early, too many.
var tryAgain = []int{http.StatusRequestTimeout, http.StatusConflict, http.StatusTooEarly, http.StatusTooManyRequests}

// Refund is POST <base>/refunds: 2xx is accepted, 4xx declined but for
// tryAgain, anything else (5xx, no connection, a timeout) unavailable.
func (h HTTPProvider) Refund(ctx context.Context, paymentID string, amountCents rt.Nat, key string) workflow.ProviderResult {
	unavailable := workflow.ProviderResultUnavailable{}
	body, err := json.Marshal(map[string]string{"payment": paymentID, "amount": amountCents.String()})
	if err != nil {
		return unavailable
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, h.Base+"/refunds", bytes.NewReader(body))
	if err != nil {
		return unavailable
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Idempotency-Key", key)
	var answer struct{ ID, Error string }
	status, err := h.do(req, &answer)
	switch {
	case status >= 400 && status < 500 && !slices.Contains(tryAgain, status):
		if answer.Error == "" {
			answer.Error = fmt.Sprint(status)
		}
		return workflow.ProviderResultDeclined{Reason: answer.Error}
	case err == nil && status/100 == 2 && answer.ID != "":
		return workflow.ProviderResultAccepted{Ref: answer.ID}
	}
	return unavailable
}

// Find is GET <base>/refunds?key=..., which answers with a list. Only that
// says that there is no refund: an error, 404 too, doesn't.
func (h HTTPProvider) Find(ctx context.Context, key string) workflow.Lookup {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, h.Base+"/refunds?key="+url.QueryEscape(key), nil)
	if err != nil {
		return workflow.LookupUnavailable{}
	}
	var found []struct{ ID string }
	status, err := h.do(req, &found)
	switch {
	case err != nil || status/100 != 2 || found == nil:
		return workflow.LookupUnavailable{}
	case len(found) == 0:
		return workflow.LookupAbsent{}
	case found[0].ID == "":
		return workflow.LookupUnavailable{}
	}
	return workflow.LookupFound{Ref: found[0].ID}
}

// do returns the status, 0 if there was no answer, and reads its body.
func (h HTTPProvider) do(req *http.Request, body any) (int, error) {
	res, err := h.Client.Do(req)
	if err != nil {
		return 0, err
	}
	defer res.Body.Close()
	return res.StatusCode, json.NewDecoder(res.Body).Decode(body)
}
