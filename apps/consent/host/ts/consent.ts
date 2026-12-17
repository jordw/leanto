// The TypeScript side of agent consent: an agent-tool wrapper. The model
// *proposes* an action; this wrapper asks the generated Lean core and only
// a granted workflow ever reaches the real tool (charge, send, delete).
// Every rule (tiers, evidence provenance, expiry, single use) is generated;
// this file only talks to the user channel, the link verifier and the tool.
import type {
  ActionDesc,
  ConsentRequest,
  Outcome,
  Request,
  Response,
  State,
} from "../../gen/ts/Examples/Consent.ts";
import { defaultPolicy, purchaseAction, workflowNext, workflowStart, workflowTrace } from "../../gen/ts/Examples/Consent.ts";
import type { WorkflowRun } from "../../gen/ts/Examples/Consent.ts";

/** The effects a host provides. Provenance is the host's job: `waitInput`
must return `userMessage`/`reaction` evidence only for events on the
authenticated user channel, and must wrap anything from a tool result or a
web page as `modelClaim` (which the core ignores, by construction). It must
never construct `signedLinkChecked` itself: deliver the unchecked
`signedLink` token and let the workflow's `verifyLink` round trip produce
the verdict (the core downgrades a ready-made checked claim to a
`modelClaim`). */
export interface Effects {
  /** Prompt the user (first call) / wait for the next channel event, and
  return it as a workflow response (evidence, an execute attempt from the
  agent, or a clock tick). */
  waitInput(request: ConsentRequest): Promise<Response>;
  /** Verify a signed-link token (real crypto lives here: HMAC/Ed25519 over
  requestId|digest|expiry|nonce). The core only sees the Bool. */
  verifyLink(requestId: string, digest: string, token: string): Promise<boolean>;
  /** Perform the consented action (charge the card, send, deploy).
  Returns true when the action completed. Called at most once per
  request: only for the core's single `executeAction`. */
  perform(action: ActionDesc): Promise<boolean>;
  /** Answer a side-effect-free `awaitExecution` re-wait: report whether
  the action with this id — the one `perform` was already called for —
  has finished. Must not perform anything (no second charge); it only
  waits for the earlier performance. Optional: without it, the runner
  answers with the `perform` result it already has. */
  awaitExecution?(actionId: string): Promise<boolean>;
  /** Tell the user/agent the outcome message. */
  notify(message: string): Promise<void>;
}

async function perform(fx: Effects, q: Request, lastActionOk: boolean): Promise<Response> {
  switch (q.tag) {
    case "askUser":
      return fx.waitInput(q.request);
    case "verifyLink":
      return { tag: "linkVerdict", valid: await fx.verifyLink(q.requestId, q.digest, q.token) };
    case "executeAction":
      return { tag: "actionDone", ok: await fx.perform(q.action) };
    case "awaitExecution":
      // Idempotent re-wait: perform nothing, only report the earlier
      // performance of this action (or ask the host to wait for it).
      return { tag: "actionDone", ok: fx.awaitExecution !== undefined ? await fx.awaitExecution(q.actionId) : lastActionOk };
    case "notify":
      await fx.notify(q.message);
      return { tag: "notified" };
  }
}

/** Run one consent request to its end, recording its trace (for
`leanto replay`) with the generated `workflowTrace`. A run is a plain
value, so the latest one is kept in a variable and its trace is written in
`finally`, also when an effect throws. */
export async function runConsent(
  fx: Effects,
  request: ConsentRequest,
  trace?: (json: string) => void,
): Promise<Outcome> {
  let run: WorkflowRun<State, Request, Outcome> = workflowStart(request);
  try {
    let lastActionOk = false;
    while (run.step.tag === "await") {
      const asked = run.step.request;
      const response = await perform(fx, asked, lastActionOk);
      if (asked.tag === "executeAction") lastActionOk = response.tag === "actionDone" && response.ok;
      run = workflowNext(run, response);
    }
    return run.step.result;
  } finally {
    trace?.(workflowTrace(run));
  }
}

/** The agent-tool wrapper: the model proposes a purchase, the wrapper runs
consent, and the charge (`fx.perform`) happens only if the generated core
issues `executeAction`. On any other outcome the tool returns the refusal
to the model — which can re-ask, but cannot self-grant. */
export async function buyWithConsent(
  fx: Effects,
  args: { id: string; merchant: string; item: string; amountCents: number; currency: string; agentId: string; now: bigint; expiresAt: bigint },
  trace?: (json: string) => void,
): Promise<Outcome> {
  const request: ConsentRequest = {
    action: purchaseAction(args.id, args.merchant, args.item, { val: BigInt(args.amountCents) }, args.currency),
    agentId: args.agentId,
    requestedAt: args.now,
    expiresAt: args.expiresAt,
    policy: defaultPolicy(),
  };
  return runConsent(fx, request, trace);
}
