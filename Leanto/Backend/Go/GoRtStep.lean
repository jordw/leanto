import Leanto.Backend.Go.GoRt
/-!
# Running the code of rt/*.go a step at a time

What `eval`, `stmt` and `call` give of each form of code (GoRt.lean), as lemmas to run code with, and where the names of the runtime are.
-/
namespace Leanto.Backend.Go.Rt
open Check.Read (X)

theorem get0 {H T : Heap} {v} : (H ++ v :: T)[H.length]? = some v := by simp
theorem get1 {H T : Heap} {u v} : (H ++ u :: v :: T)[H.length + 1]? = some v := by simp [List.getElem?_append_right]
theorem get2 {H T : Heap} {t u v} : (H ++ t :: u :: v :: T)[H.length + 2]? = some v := by simp [List.getElem?_append_right]
theorem set0 {H T : Heap} {v w} : (H ++ v :: T).set H.length w = H ++ w :: T := by simp
theorem set1 {H T : Heap} {u v w} : (H ++ u :: v :: T).set (H.length + 1) w = H ++ u :: w :: T := by simp [List.set_append_right]
theorem set2 {H T : Heap} {t u v w} : (H ++ t :: u :: v :: T).set (H.length + 2) w = H ++ t :: u :: w :: T := by simp [List.set_append_right]


/-! ## A step at a time -/
section
variable {n : Nat} {M : Mod} {H : Heap} {ρ : Env}
/-- What comes after a statement. -/
def seq (c : Option Ctl) (k : Env → Heap → Option Ctl) : Option Ctl := match c with | some (.next ρ H) => k ρ H | c => c
theorem seq_next {k ρ H} : seq (some (.next ρ H)) k = k ρ H := rfl
theorem seq_ret {k vs H} : seq (some (.ret vs H)) k = some (.ret vs H) := rfl
theorem seq_brk {k ρ H} : seq (some (.brk ρ H)) k = some (.brk ρ H) := rfl
def branch (v : V) (a b : Option α) : Option α := match v with | .b true => a | .b false => b | _ => none
theorem branch_true {a b : Option α} : branch (.b true) a b = a := rfl
theorem branch_false {a b : Option α} : branch (.b false) a b = b := rfl
theorem branch_of {q : Prop} [Decidable q] {a b : Option α} : branch (.b (decide q)) a b = if q then a else b := by by_cases h : q <;> simp [h, branch]
theorem branch_not {q : Prop} [Decidable q] {a b : Option α} : branch (.b !(decide q)) a b = if q then b else a := by by_cases h : q <;> simp [h, branch]
/-- What a call gives, when its body has run. -/
def fin (ts : List String) (c : Option Ctl) : Option (List V × Heap) := match c with
    | some (.ret vs H) => (typeds ts vs).map (·, H)
    | some (.next _ H) => if ts.isEmpty then some ([], H) else none
    | _ => none
theorem fin_ret {ts vs H} : fin ts (some (.ret vs H)) = (typeds ts vs).map (·, H) := rfl
def fst? (e : X) (r : Option (List V × Heap)) : Option (V × Heap) := match r with | some ([v], H) => some (v, H) | some ([v, .b _], H) => if isIdx e then some (v, H) else none | _ => none
theorem fst_one {e v H} : fst? e (some ([v], H)) = some (v, H) := rfl
theorem fst_two {a i v b H} : fst? (.idx a i) (some ([v, .b b], H)) = some (v, H) := rfl
/-! Where a test isn't known, both ways are run. -/
section
variable {q : Prop} [Decidable q]
theorem seq_ite {a b : Option Ctl} {k} : seq (if q then a else b) k = if q then seq a k else seq b k := by split <;> rfl
theorem fin_ite {ts} {a b : Option Ctl} : fin ts (if q then a else b) = if q then fin ts a else fin ts b := by split <;> rfl
theorem fst_ite {e} {a b : Option (List V × Heap)} : fst? e (if q then a else b) = if q then fst? e a else fst? e b := by split <;> rfl
theorem bind_ite {a b : Option α} {f : α → Option β} : (if q then a else b).bind f = if q then a.bind f else b.bind f := by split <;> rfl
theorem map_ite {a b : Option α} {f : α → β} : (if q then a else b).map f = if q then a.map f else b.map f := by split <;> rfl
end
/-! What comes after isn't looked at before it is known what it comes after. -/
theorem c_seq {c c' : Option Ctl} {k} (h : c = c') : seq c k = seq c' k := h ▸ rfl
theorem c_branch {v v' : V} {a b : Option α} (h : v = v') : branch v a b = branch v' a b := h ▸ rfl
theorem c_fin {ts} {c c' : Option Ctl} (h : c = c') : fin ts c = fin ts c' := h ▸ rfl
theorem c_fst {e} {r r' : Option (List V × Heap)} (h : r = r') : fst? e r = fst? e r' := h ▸ rfl
theorem c_bind {x y : Option α} {f : α → Option β} (h : x = y) : x.bind f = y.bind f := h ▸ rfl
theorem c_map {x y : Option α} {f : α → β} (h : x = y) : x.map f = y.map f := h ▸ rfl
/-- One value, as `eval1` has it. -/
def out (v : Option V) (H : Heap) : Option (List V × Heap) := v.map (([·], H))
theorem out_some {v H} : out (some v) H = some ([v], H) := rfl
theorem ev_int {k s} : eval (n + 1) M H ρ (.int k s) = some ([.lit k], H) := by rw [eval]
theorem ev_chr {c} : eval (n + 1) M H ρ (.chr c) = some ([.lit c], H) := by rw [eval]
theorem ev_str {s} : eval (n + 1) M H ρ (.str s) = some ([.s s.toList], H) := by rw [eval]
theorem ev_id {x} : eval (n + 1) M H ρ (.id x) = match ρ.lookup x with
      | some (.at_ a) => (match H[a]? with | some (.big ..) => some ([.at_ a], H) | v => out v H)
      | some v => some ([v], H)
      | none => match M.consts.lookup x with | some e => eval n M H [] e | none => out (globals x) H := by rw [eval]; rfl
theorem ev_cast {t e} : eval (n + 1) M H ρ (.cast t e) = (eval1 n M H ρ e).bind fun (v, H) => match v with
      | .s cs => if t = "[]rune" then some ([.sl H.length cs.length cs.length], H ++ cs.map rune) else none
      | v => out (convert t v) H := by rw [eval]; rfl
theorem ev_not {e} : eval (n + 1) M H ρ (.un "!" e) = (eval1 n M H ρ e).bind fun (v, H) => match v with | .b b => some ([.b !b], H) | _ => none := by
  rw [eval.eq_def]; simp only [show ("!" = "&") = False by simp, ite_false]; congr 1; funext ⟨v, H⟩; cases v <;> simp
theorem ev_neg {e} : eval (n + 1) M H ρ (.un "-" e) = (eval1 n M H ρ e).bind fun (v, H) => match v with | .i t k => some ([.i t (wrap t (-k))], H) | .lit k => some ([.lit (-k)], H) | _ => none := by
  rw [eval.eq_def]; simp only [show ("-" = "&") = False by simp, ite_false]; congr 1; funext ⟨v, H⟩; cases v <;> simp
theorem ev_star {e} : eval (n + 1) M H ρ (.un "*" e) = (eval1 n M H ρ e).bind fun (v, H) => out (load H v) H := by
  rw [eval.eq_def]; simp only [show ("*" = "&") = False by simp, ite_false]; congr 1; funext ⟨v, H⟩; cases v <;> simp [out, load]
theorem ev_addr {x a} (h : ρ.lookup x = some (.at_ a)) : eval (n + 1) M H ρ (.un "&" (.id x)) = some ([.p a], H) := by rw [eval]; simp [h]
theorem ev_addrIdx {c i} : eval (n + 1) M H ρ (.un "&" (.idx c i)) = (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with | .sl a len _, some i => if i < len then some ([.p (a + i)], H) else none | _, _ => none := by
  rw [eval]; simp only [ite_true]; rfl
theorem ev_addrMem {e f} : eval (n + 1) M H ρ (.un "&" (.mem e f)) = (eval1 n M H ρ e).bind fun (v, H) => match v with | .p a => some ([if f = "ext" then .p a else .pf a f], H) | _ => none := by
  rw [eval]; simp only [ite_true]; rfl
theorem ev_addrObj {t fs} : eval (n + 1) M H ρ (.un "&" (.obj t fs)) = (eval1 n M H ρ (.obj t fs)).map fun (v, H) => ([.p H.length], H ++ [v]) := by
  rw [eval]; simp only [ite_true]
theorem ev_and {a b} : eval (n + 1) M H ρ (.bin "&&" a b) = (eval1 n M H ρ a).bind fun (v, H) => branch v (eval n M H ρ b) (some ([v], H)) := by
  rw [eval]; simp only [ite_true]; first | rfl | (congr 1; funext ⟨v, H⟩; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl)
theorem ev_or {a b} : eval (n + 1) M H ρ (.bin "||" a b) = (eval1 n M H ρ a).bind fun (v, H) => branch v (some ([v], H)) (eval n M H ρ b) := by
  rw [eval]; simp only [ite_true, show ("||" = "&&") = False by simp, ite_false]; congr 1; funext ⟨v, H⟩; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl
theorem ev_bin {o a b} (h1 : o ≠ "&&") (h2 : o ≠ "||") : eval (n + 1) M H ρ (.bin o a b) = (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ b).bind fun (u, H) => out (binop o v u) H := by
  rw [eval]; simp only [h1, h2, ite_false]; rfl
theorem ev_mem {e f} : eval (n + 1) M H ρ (.mem e f) = (eval1 n M H ρ e).bind fun (v, H) => out (field H v f) H := by rw [eval]; rfl
theorem ev_idx {a i} : eval (n + 1) M H ρ (.idx a i) = (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => match v with
      | .p b => match H[b]?, nat? i with | some (.map kvs), some k => some (match kvs.lookup (k : Int) with | some v => [v, .b true] | none => [.nil, .b false], H) | _, _ => none
      | _ => out (index H v i) H := by rw [eval]; rfl
theorem ev_slice {a i j} (h : j ≠ .id "end") : eval (n + 1) M H ρ (.slice a i j) = (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => (nat? i).bind fun i =>
      (eval1 n M H ρ j).bind fun (j, H) => (nat? j).bind fun j => out (slice v i j) H := by
  rw [eval.eq_def]; dsimp only; congr 1; funext ⟨v, H⟩; congr 1; funext ⟨i, H⟩; congr 1; funext i; split
  · exact absurd rfl h
  · rfl
theorem ev_from {a i} : eval (n + 1) M H ρ (.slice a i (.id "end")) = (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ i).bind fun (i, H) => (nat? i).bind fun i =>
      (length v).bind fun j => out (slice v i j) H := by rw [eval]; rfl
theorem ev_obj {t fs} : eval (n + 1) M H ρ (.obj t fs) = (evals n M H ρ (fs.map (·.2))).bind fun (vs, H) => (make t ((fs.map (·.1)).zip vs) H).map fun (v, H) => ([v], H) := by rw [eval]
theorem ev_meth {e m es} (h : ∀ e', e ≠ .mem e' "used") : eval (n + 1) M H ρ (.call (.mem e m) es) = (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).bind fun (vs, H) => match v with
      | .o t _ => call n M H (t ++ "." ++ m) (v :: vs)
      | .p a | .at_ a => match H[a]? with | some (.big ..) => bigM H a m vs | some (.o t fs) => call n M H (t ++ "." ++ m) (.o t fs :: vs) | _ => none
      | _ => none := by
  rw [eval]
  · rfl
  · exact h
theorem ev_call {f es} (h : ∀ a b, es ≠ [a, .dots b]) : eval (n + 1) M H ρ (.call (.id f) es) = (evals n M H ρ es).bind fun (vs, H) => match ρ.lookup f with
      | some (.fn k) => out (M.host k vs) H
      | some _ => none
      | none =>
        if ["wordsString", "stringWords", "text"].contains f then builtin M H f vs
        else if f = "slice3" then out (slice3 vs) H
        else if (M.fns.find? (·.name == f)).isSome then call n M H f vs else (memory M H f vs).orElse fun _ => builtin M H f vs := by
  rw [eval]
  · rfl
  · intros; first | exact h _ _ ‹_› | (rename_i he; exact h _ _ he)
theorem ev_append {a b} : eval (n + 1) M H ρ (.call (.id "append") [a, .dots b]) = (eval1 n M H ρ a).bind fun (v, H) => (eval1 n M H ρ b).bind fun (u, H) => memory M H "append..." [v, u] := by rw [eval]
/-- `e.used.Store(u)`, `e.used.CompareAndSwap(u, w)` -/
theorem ev_used {e m es} : eval (n + 1) M H ρ (.call (.mem (.mem e "used") m) es) = (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ es).bind fun (vs, H) => match v with
      | .p a => match H[a]? with
        | some (.o t fs) => match vs with
          | [u] => if m = "Store" then (setField "used" u fs).map fun fs => ([], H.set a (.o t fs)) else none
          | [u, w] => if m = "CompareAndSwap" then (match fs.lookup "used", u with
              | some (.i _ x), .i _ y => if x = y ∧ M.alone then (setField "used" w fs).map fun fs => ([.b true], H.set a (.o t fs)) else some ([.b false], H) | _, _ => none) else none
          | _ => none
        | _ => none
      | _ => none := by rw [eval]; rfl
theorem ev1 {e v H'} (h : eval n M H ρ e = some ([v], H')) : eval1 (n + 1) M H ρ e = some (v, H') := by rw [eval1, h]
theorem evs0 : evals (n + 1) M H ρ [] = some ([], H) := by rw [evals]
theorem evs1 {e} : evals (n + 1) M H ρ [e] = eval n M H ρ e := by rw [evals]
theorem evs2 {e e' es} : evals (n + 1) M H ρ (e :: e' :: es) = (eval1 n M H ρ e).bind fun (v, H) => (evals n M H ρ (e' :: es)).map fun (vs, H) => (v :: vs, H) := by rw [evals]; nofun
theorem e1 {e} : eval1 (n + 1) M H ρ e = fst? e (eval n M H ρ e) := by
  rw [eval1]; rfl
theorem sts0 : stmts (n + 1) M H ρ [] = some (.next ρ H) := by rw [stmts]
theorem sts1 {g gs} : stmts (n + 1) M H ρ (g :: gs) = seq (stmt n M H ρ g) fun ρ H => stmts n M H ρ gs := by
  rw [stmts]; rfl
theorem st_ret {es} : stmt (n + 1) M H ρ (.ret es) = (evals n M H ρ es).map fun (vs, H) => .ret vs H := by rw [stmt]
theorem st_run {e} : stmt (n + 1) M H ρ (.run e) = (eval n M H ρ e).map fun (_, H) => .next ρ H := by rw [stmt]
theorem st_if {i q a b} : stmt (n + 1) M H ρ (.ifS i q a b) = (seq (stmts n M H ρ i) fun ρ' H => (eval1 n M H ρ' q).bind fun (v, H) => branch v (stmts n M H ρ' a) (stmts n M H ρ' b)).map (Ctl.leave ρ) := by
  rw [stmt]
  cases stmts n M H ρ i with | none => rfl | some c => cases c <;> rfl
theorem st_decl {xs es} : stmt (n + 1) M H ρ (.decl xs es) = (evals n M H ρ es).bind fun (vs, H) => if xs.length = vs.length then some (.next (((xs.zip vs).filter (·.1 ≠ "_")).map (fun (x, v) => (x, held v)) ++ ρ) H) else none := by rw [stmt]
theorem st_set {ls es} : stmt (n + 1) M H ρ (.set ls es) = (evals n M H ρ es).bind fun (vs, H) => (assigns n M H ρ ls vs).map fun (ρ, H) => .next ρ H := by rw [stmt]
theorem st_brk : stmt (n + 1) M H ρ .brk = some (.brk ρ H) := by rw [stmt]
theorem st_for {i q p b} : stmt (n + 1) M H ρ (.forS i q p b) = (seq (stmts n M H ρ i) fun ρ' H => loop n M H ρ' q p b).map (Ctl.leave ρ) := by
  rw [stmt]
  cases stmts n M H ρ i with | none => rfl | some c => cases c <;> rfl
theorem st_range {i x e b} : stmt (n + 1) M H ρ (.range i x e b) = (eval1 n M H ρ e).bind fun (v, H) => match v with | .sl a len _ => each n M H ρ i x a len 0 b | _ => none := by rw [stmt]; rfl
theorem as0 : assigns (n + 1) M H ρ [] [] = some (ρ, H) := by rw [assigns]
theorem as1 {l ls v vs} : assigns (n + 1) M H ρ (l :: ls) (v :: vs) = (assign n M H ρ l v).bind fun (ρ, H) => assigns n M H ρ ls vs := by rw [assigns]
theorem as_id {x v} : assign (n + 1) M H ρ (.id x) v = if x = "_" then some (ρ, H) else (setVar x v ρ).map (·, H) := by rw [assign]
theorem as_mem {x f v} : assign (n + 1) M H ρ (.mem (.id x) f) v = match ρ.lookup x with
      | some (.o t fs) => (setField f v fs).bind fun fs => (setVar x (.o t fs) ρ).map (·, H)
      | some (.p a) => match H[a]? with | some (.o t fs) => (setField f v fs).map fun fs => (ρ, H.set a (.o t fs)) | _ => none
      | _ => none := by rw [assign]; rfl
theorem as_cell {c i f v} : assign (n + 1) M H ρ (.mem (.idx c i) f) v = (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with
      | .sl a len _, some i => if i < len then (match H[a + i]? with | some (.o t fs) => (setField f v fs).map fun fs => (ρ, H.set (a + i) (.o t fs)) | _ => none) else none
      | _, _ => none := by rw [assign]; rfl
theorem as_idx {c i v} : assign (n + 1) M H ρ (.idx c i) v = (eval1 n M H ρ c).bind fun (c, H) => (eval1 n M H ρ i).bind fun (i, H) => match c, nat? i with
      | .sl a len _, some i => if i < len ∧ a + i < H.length then some (ρ, H.set (a + i) v) else none
      | .p a, some k => match H[a]? with | some (.map kvs) => some (ρ, H.set a (.map ((k, v) :: kvs))) | _ => none
      | _, _ => none := by rw [assign]; rfl
theorem as_star {e v} : assign (n + 1) M H ρ (.un "*" e) v = (eval1 n M H ρ e).bind fun (p, H) => match p with | .p a => if a < H.length then some (ρ, H.set a v) else none | _ => none := by rw [assign]; rfl
theorem call_is {f vs g us} (hg : M.fns.find? (·.name == f) = some g) (ht : typeds (g.params.map (·.2)) vs = some us) : call (n + 1) M H f vs = fin g.rets (stmts n M H ((g.params.map (·.1)).zip us) g.body) := by
  rw [call, hg]; simp only [Option.bind_some, ht]; rfl
end


/-! What isn't a constant has its type. -/
section
variable {t : String}
theorem ty_lit {n : Int} : typed t (.lit n) = if numbers.contains t ∧ wrap t n = n then some (.i t n) else none := rfl
theorem ty_nil : typed t .nil = if slices.contains t then some (.sl 0 0 0) else some .nil := rfl
theorem ty_i {u n} : typed t (.i u n) = some (.i u n) := rfl
theorem ty_b {b} : typed t (.b b) = some (.b b) := rfl
theorem ty_s {s} : typed t (.s s) = some (.s s) := rfl
theorem ty_w {n} : typed t (.w n) = some (.w n) := rfl
theorem ty_ws {n} : typed t (.ws n) = some (.ws n) := rfl
theorem ty_p {a} : typed t (.p a) = some (.p a) := rfl
theorem ty_pf {a f} : typed t (.pf a f) = some (.pf a f) := rfl
theorem ty_o {u fs} : typed t (.o u fs) = some (.o u fs) := rfl
theorem ty_sl {a n c} : typed t (.sl a n c) = some (.sl a n c) := rfl
theorem ty_bs {a k n c} : typed t (.bs a k n c) = some (.bs a k n c) := rfl
theorem ty_any {v} : typed t (.any v) = some (.any v) := rfl
end
/-! Numbers that their types hold. -/
theorem wrap_u {n : Int} (h : 0 ≤ n) (h' : n < 18446744073709551616) : wrap "uint64" n = n := by unfold wrap; simp only [ite_true]; omega
theorem wrap_i {n : Int} (h : -9223372036854775808 ≤ n) (h' : n < 9223372036854775808) : wrap "int64" n = n ∧ wrap "int" n = n := by
  constructor <;> simp [wrap] <;> omega
theorem wrap_64 {n : Int} (h : -9223372036854775808 ≤ n) (h' : n < 9223372036854775808) : wrap "int64" n = n := (wrap_i h h').1
theorem wrap_int {n : Int} (h : -9223372036854775808 ≤ n) (h' : n < 9223372036854775808) : wrap "int" n = n := (wrap_i h h').2
theorem wrap_b {n : Int} (h : 0 ≤ n) (h' : n < 256) : wrap "byte" n = n := by simp [wrap]; omega
theorem wrap_r {n : Int} (h : -2147483648 ≤ n) (h' : n < 2147483648) : wrap "rune" n = n := by simp [wrap]; omega
/-! Values of the runtime's types. -/
section
variable {H : Heap} {n : Int} {m : Nat}
theorem mk_nat0 : make "Nat" [] H = some (.o "Nat" [("small", .i "uint64" 0), ("big", .s [])], H) := rfl
theorem mk_nat : make "Nat" [("small", .i "uint64" n)] H = some (.o "Nat" [("small", .i "uint64" n), ("big", .s [])], H) := rfl
theorem mk_natBig : make "Nat" [("big", .w m)] H = some (.o "Nat" [("small", .i "uint64" 0), ("big", .w m)], H) := rfl
theorem mk_int0 : make "Int" [] H = some (.o "Int" [("small", .i "int64" 0), ("big", .s [])], H) := rfl
theorem mk_int : make "Int" [("small", .i "int64" n)] H = some (.o "Int" [("small", .i "int64" n), ("big", .s [])], H) := rfl
theorem mk_intBig : make "Int" [("small", .i "int64" n), ("big", .w m)] H = some (.o "Int" [("small", .i "int64" n), ("big", .w m)], H) := rfl
theorem mk_int1 : make "Int" [("small", .lit 1), ("big", .w m)] H = some (.o "Int" [("small", .i "int64" 1), ("big", .w m)], H) := by rfl
theorem var_big {M : Mod} : builtin M H "var big.Int" [] = some ([.at_ H.length], H ++ [.big 0 false]) := by rfl
end

macro "steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) [ev_int, ev_chr, ev_str, ev_id, ev_cast, ev_not, ev_neg, ev_star, ev_addr, ev_addrIdx, ev_addrMem, ev_addrObj, ev_and, ev_or, ev_bin, ev_mem, ev_idx, ev_slice, ev_from, ev_obj, ev_meth, ev_call, ev_append,
  evs0, evs1, evs2, e1, sts0, sts1, st_ret, st_run, st_if, st_decl, st_set, st_brk, as0, as1, as_id, as_mem, as_cell, as_idx, as_star, setVar, setField, seq_next, seq_ret, seq_brk, branch_true, branch_false, branch_of, branch_not, fin_ret, fst_one, fst_two, wrap_u, wrap_64, wrap_int, wrap_r, wrap_b, seq_ite, fin_ite, fst_ite, bind_ite, map_ite,
  rtMod, List.lookup, globals, typeds, ty_lit, ty_nil, ty_i, ty_b, ty_s, ty_w, ty_ws, ty_p, ty_pf, ty_o, ty_sl, ty_bs, ty_any, numbers, slices, Ctl.leave, pop, held, out, mk_nat0, mk_nat, mk_natBig, mk_int0, mk_int, mk_intBig, mk_int1, binop, like, same, $ts,*])
macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| steps [field, load, $ts,*])
attribute [congr] c_seq c_branch c_fin c_fst
end Leanto.Backend.Go.Rt
