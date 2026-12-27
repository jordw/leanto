import Leanto.Backend.Known
/-!
# Lists of values that are the same, element by element

`SameL` of each backend says it of a list of the proved tree and one of the language, with their types (`Rows`). What follows for the parts of
such lists is proved here once.
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS

/-- `L` is `S`, element by element. -/
class Rows {V : Type} (S : outParam (Ty → J → V → Prop)) (L : List Ty → List J → List V → Prop) : Prop where
  nil : L [] [] []
  cons {t ts j js v vs} : S t j v → L ts js vs → L (t :: ts) (j :: js) (v :: vs)
  inv {ts js vs} : L ts js vs → match ts, js, vs with
    | [], [], [] => True | t :: ts, j :: js, v :: vs => S t j v ∧ L ts js vs | _, _, _ => False

variable {V : Type} {S : Ty → J → V → Prop} {L : List Ty → List J → List V → Prop} [R : Rows S L]
include R
theorem rows_length : ∀ {ts js vs}, L ts js vs → ts.length = js.length ∧ js.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by have := rows_length (R.inv h).2; simp [this]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => (R.inv h).elim
theorem sameL_get : ∀ {ts js vs}, L ts js vs → ∀ {i : Nat} {t}, ts[i]? = some t → ∃ j v, js[i]? = some j ∧ vs[i]? = some v ∧ S t j v
  | [], _, _, _, _, _, e => by simp at e
  | _ :: _, _ :: _, _ :: _, h, 0, _, e => by simp at e; subst e; exact ⟨_, _, rfl, rfl, (R.inv h).1⟩
  | _ :: _, _ :: _, _ :: _, h, i + 1, _, e => by simpa using sameL_get (R.inv h).2 (by simpa using e)
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => (R.inv h).elim
/-- A field of a type is one of the value. (`g`: what the language calls it.) -/
theorem field_get {g : String → String} : ∀ {fs : List (String × Ty)} {js vs}, L (fs.map (·.2)) js vs → (fs.map (·.1)).Nodup → (fs.map (g ·.1)).Nodup →
    ∀ {f u}, fs.lookup f = some u → ∃ j v, ((fs.map (·.1)).zip js).lookup f = some j ∧ ((fs.map (g ·.1)).zip vs).lookup (g f) = some v ∧ S u j v
  | [], _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, h, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _ => (R.inv h).elim
  | (f', u') :: fs, _ :: _, _ :: _, h, hn, hg, f, u, hf => by
    obtain ⟨h, hs⟩ := R.inv h
    simp only [List.map_cons, List.nodup_cons] at hn hg
    simp only [List.lookup] at hf
    split at hf
    · rename_i e; cases hf; have e := eq_of_beq e; subst e
      exact ⟨_, _, by simp, by simp, h⟩
    · rename_i e
      have hm := lookup_mem hf
      have e' : (g f == g f') = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hg.1 (e ▸ List.mem_map_of_mem (f := (g ·.1)) hm)
      obtain ⟨j, v, h1, h2, h3⟩ := field_get hs hn.2 hg.2 hf
      exact ⟨j, v, by simp only [List.map_cons, List.zip_cons_cons, List.lookup, e]; exact h1,
        by simp only [List.map_cons, List.zip_cons_cons, List.lookup, e']; exact h2, h3⟩

theorem one_args {t ts ws vs} (h : L (t :: ts) ws vs) : ∃ j js v vs', ws = j :: js ∧ vs = v :: vs' ∧ S t j v ∧ L ts js vs' := by
  cases ws <;> cases vs <;> first | exact ⟨_, _, _, _, rfl, rfl, R.inv h⟩ | exact (R.inv h).elim
theorem no_args {ws vs} (h : L [] ws vs) : ws = [] ∧ vs = [] := by
  cases ws <;> cases vs <;> first | exact ⟨rfl, rfl⟩ | exact (R.inv h).elim

/-- Values of one type. -/
def Alls (L : List Ty → List J → List V → Prop) (u : Ty) (js : List J) (vs : List V) : Prop := L (List.replicate js.length u) js vs
theorem Alls.nil {u} : Alls L u [] [] := R.nil
theorem Alls.cons {u j js v vs} (h : S u j v) (hs : Alls L u js vs) : Alls L u (j :: js) (v :: vs) := R.cons h hs
theorem Alls.ind {u} {P : List J → List V → Prop} (h0 : P [] []) (h1 : ∀ {j js v vs}, S u j v → Alls L u js vs → P js vs → P (j :: js) (v :: vs)) :
    ∀ {js vs}, Alls L u js vs → P js vs
  | [], [], _ => h0
  | _ :: _, _ :: _, h => h1 (R.inv h).1 (R.inv h).2 (Alls.ind h0 h1 (R.inv h).2)
  | [], _ :: _, h | _ :: _, [], h => (R.inv h).elim
theorem Alls.length {u js vs} (h : Alls L u js vs) : js.length = vs.length := (rows_length h).2
theorem Alls.append {u js vs js' vs'} (h : Alls L u js vs) (h' : Alls L u js' vs') : Alls L u (js ++ js') (vs ++ vs') :=
  Alls.ind (P := fun js vs => Alls L u (js ++ js') (vs ++ vs')) (by exact h') (fun a _ b => .cons a b) h
theorem Alls.reverse {u js vs} (h : Alls L u js vs) : Alls L u js.reverse vs.reverse :=
  Alls.ind (P := fun js vs => Alls L u js.reverse vs.reverse) .nil (fun a _ b => by
    rw [List.reverse_cons, List.reverse_cons]; exact b.append (.cons a .nil)) h
theorem Alls.drop {u js vs} (n : Nat) (h : Alls L u js vs) : Alls L u (js.drop n) (vs.drop n) :=
  Alls.ind (P := fun js vs => ∀ n, Alls L u (js.drop n) (vs.drop n)) (fun n => by simpa using .nil)
    (fun a b ih n => match n with | 0 => .cons a b | n + 1 => ih n) h n
theorem Alls.take {u js vs} (n : Nat) (h : Alls L u js vs) : Alls L u (js.take n) (vs.take n) :=
  Alls.ind (P := fun js vs => ∀ n, Alls L u (js.take n) (vs.take n)) (fun n => by simpa using .nil)
    (fun a _ ih n => match n with | 0 => .nil | n + 1 => .cons a (ih n)) h n
theorem Alls.set {u j v js vs} (hj : S u j v) (n : Nat) (h : Alls L u js vs) : Alls L u (js.set n j) (vs.set n v) :=
  Alls.ind (P := fun js vs => ∀ n, Alls L u (js.set n j) (vs.set n v)) (fun _ => .nil)
    (fun a b ih n => match n with | 0 => .cons hj b | n + 1 => .cons a (ih n)) h n
theorem Alls.get {u js vs} (h : Alls L u js vs) {i : Nat} {j} (hi : js[i]? = some j) : ∃ v, vs[i]? = some v ∧ S u j v := by
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨j', v, h1, h2, h3⟩ := sameL_get h (i := i) (t := u) (by simp [hl])
  rw [hi] at h1; cases h1; exact ⟨v, h2, h3⟩

/-! ## Fields -/

omit R
theorem zip_none {α} {fs : List String} {xs : List α} {f} (h : f ∉ fs) : (fs.zip xs).lookup f = none := by
  rw [List.lookup_eq_none_iff]; intro p hp
  exact bne_iff_ne.2 fun e => h (by rw [e]; exact (List.of_mem_zip (a := p.1) (b := p.2) hp).1)
theorem zip_snd {α} : ∀ {fs : List String} {xs ys : List α}, fs.length = xs.length → fs.length = ys.length → fs.zip xs = fs.zip ys → xs = ys
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h', e => by
    simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq, true_and] at e
    rw [e.1, zip_snd (Nat.succ.inj h) (Nat.succ.inj h') e.2]

end Leanto.Backend.Tree
