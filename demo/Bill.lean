import Examples.SplitBill

/-! The homepage's bill (demo/index.html): why "the shares add up" is not
enough, and a bug that needs three steps, found by the checker. demo/record
writes the output; demo/build fails if the page has nothing to show. -/

namespace Demo.Bill
open Examples.SplitBill

/-- One person pays for everyone. -/
def onePays (cents others : Nat) : List Nat :=
  cents :: List.replicate others 0

/-- These shares add up to the bill too. -/
theorem onePays_sum (cents others : Nat) :
    (onePays cents others).sum = cents := by
  simp [onePays]

/-- If the bill is between `q` and `q + 1` cents a head, so is every share. -/
theorem split_near (q people cents : Nat) (lo : q * people ≤ cents)
    (hi : cents ≤ (q + 1) * people) : ∀ s ∈ split cents people, q ≤ s ∧ s ≤ q + 1 := by
  induction people generalizing cents with
  | zero => simp [split]
  | succ n ih =>
    have h1 : q ≤ cents / (n + 1) := (Nat.le_div_iff_mul_le n.succ_pos).2 lo
    have h2 : cents / (n + 1) ≤ q + 1 := by
      have := Nat.div_le_div_right (c := n + 1) hi
      rwa [Nat.mul_div_cancel _ n.succ_pos] at this
    have h3 : cents / (n + 1) * (n + 1) ≤ cents := Nat.div_mul_le_self ..
    have h4 : cents < (cents / (n + 1) + 1) * (n + 1) := by
      rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ cents n.succ_pos
    intro s hs
    rw [split, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨h1, h2⟩
    · rcases (by omega : cents / (n + 1) = q ∨ cents / (n + 1) = q + 1) with h | h <;>
        rw [h] at h3 h4 hs <;>
        refine ih _ ?_ ?_ s hs <;> simp only [Nat.add_mul, Nat.mul_add] at * <;> omega

/-- No two shares differ by more than a cent. -/
theorem split_even (cents people : Nat) :
    ∀ a ∈ split cents people, ∀ b ∈ split cents people, a ≤ b + 1
    := by
  intro a ha b hb
  have near := split_near (cents / people) people cents (Nat.div_mul_le_self ..)
  cases people with
  | zero => simp [split] at ha
  | succ n =>
    have hi := Nat.le_of_lt (Nat.lt_mul_div_succ cents n.succ_pos)
    rw [Nat.mul_comm] at hi
    have := near hi a ha
    have := near hi b hb
    omega

/-- $100, in cents. -/
def bill : Nat := 10000

structure Table where
  people : Nat   -- sharing the bill
  waiting : Nat  -- of those, still to pay
  paid : Nat     -- cents collected
  deriving Repr, DecidableEq, Hashable, Leanto.EncodeJson, Leanto.DecodeJson

inductive Event where
  | pay
  | leave
  deriving Repr, DecidableEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- Someone leaves without paying. The last person to pay has to stay. -/
def leave (t : Table) : Option Table :=
  if t.waiting ≤ 1 then none
  else some { t with people := t.people - 1, waiting := t.waiting - 1 }

/-- Pay `share`. -/
def pay (t : Table) (share : Nat) : Option Table :=
  if t.waiting = 0 then none
  else some { t with waiting := t.waiting - 1, paid := t.paid + share }

/-- The bug: split the whole bill again between whoever is here now. -/
def splitAgain (t : Table) : Event → Option Table
  | .leave => leave t
  | .pay => pay t ((split bill t.people).getD (t.people - t.waiting) 0)

/-- The fix: split what is left between whoever still has to pay. -/
def splitWhatIsLeft (t : Table) : Event → Option Table
  | .leave => leave t
  | .pay => pay t ((split (bill - t.paid) t.waiting).headD 0)

def machine (step : Table → Event → Option Table) : Leanto.Machine Table Event where
  init := ⟨3, 3, 0⟩
  step := step
  inputs := [.pay, .leave]
  invariants := [⟨"billCovered", fun t => t.waiting != 0 || t.paid == bill⟩]
  settled t := t.waiting == 0

-- The checker's shortest failure, and the same events after the fix.
#eval show IO Unit from do
  let broken := machine splitAgain
  let fixed := machine splitWhatIsLeft
  let bad := broken.check "splitAgain"
  let good := fixed.check "splitWhatIsLeft"
  unless bad.failureProp == "billCovered" && good.ok do
    throw <| IO.userError (bad.text ++ good.text)
  let some (_, final) := broken.bfs.failure | throw <| IO.userError "missing counterexample"
  let (events, _) := broken.pathTo broken.bfs final
  let replay (m : Leanto.Machine Table Event) : IO (List (String × Nat × Nat)) := do
    let mut t := m.init
    let mut rows := []
    for e in events do
      let some next := m.step t e | throw <| IO.userError "event refused"
      rows := rows ++ [((if e == .pay then "pay" else "leave"), next.paid - t.paid, next.paid)]
      t := next
    return rows
  for m in [broken, fixed] do
    let rows ← replay m
    IO.println (Lean.toJson (rows.map fun (e, share, paid) =>
      Lean.Json.mkObj [("event", e), ("share", share), ("paid", paid)])).compress

end Demo.Bill
