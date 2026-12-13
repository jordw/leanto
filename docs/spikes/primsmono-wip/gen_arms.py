import re, sys
root = '/work/leanto/'
prim_lines = open(root + 'Leanto/IR/Prim.lean').read().split('\n')
def block(start_pat, end_pat_prefix_stop):
    i = next(k for k, l in enumerate(prim_lines) if l.startswith(start_pat))
    out = []
    for l in prim_lines[i+1:]:
        if l.startswith('  deriving') or (l and not l.startswith(' ') and not l.startswith('|') and not l.startswith('--')):
            break
        out.append(l)
    return [re.match(r'^  \| (\S+)', l).group(1) for l in out if re.match(r'^  \| (\S+)', l)]
prim_ctors = block('inductive Prim where', None)
float_ctors = block('inductive FloatPrim where', None)
tmap_ctors = block('inductive TmapPrim where', None)
# Prim constructors in the inductive: drop the nested families, handled apart.
top = [c for c in prim_ctors if c not in ('float', 'tmap', 'uint', 'sint')]
assert 'float' in prim_ctors and 'tmap' in prim_ctors and 'uint' in prim_ctors and 'sint' in prim_ctors
print(len(prim_ctors), len(top), len(float_ctors), len(tmap_ctors), file=sys.stderr)

TAC = '''  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;> unfold evalPrimArms <;> dsimp only
  all_goals repeat' first
    | (apply goodAt_const; solve_equiv)
    | exact hG _ _
    | exact goodAt_decideAll hG _ _
    | refine goodAt_foldlM (fun _ _ => ?_) _ _
    | refine goodAt_foldrM (fun _ _ => ?_) _ _
    | refine goodAt_mapM (fun _ => ?_) _
    | refine goodAt_ite' ?_ ?_
    | exact goodAt_mergeM' hG _ _ _
    | exact goodAt_mergeSortM' hG _ _
    | refine goodAt_searchFwd' _ _ (fun _ => ?_)
    | refine goodAt_searchRev _ _ (fun _ => ?_)
    | refine goodAt_bind ?_ (fun _ => ?_)
    | split'''

HDR = '''import Correctness.Eval.Prims

/-!
# Per-primitive fuel monotonicity (generated)

One declaration per constructor of `Prim` (`Leanto/IR/Prim.lean`), plus one for
each `FloatPrim` and `TmapPrim` constructor, stating that the arms of that
primitive are `GoodAt` whenever the closure calls are. The dispatch
`evalPrimArms_good` picks the declaration for the constructor. Each declaration
is kept under the elaboration budget: one declaration over the whole
`evalPrimArms` match does not fit it (its `split` alone exceeds the budget).

The arms are reached by `rcases` on the argument list (each length up to 6, and
a longer tail) and `unfold` plus `dsimp only`, which reduce the match at a
concrete constructor and length; a leaf is a `refuse` (fuel-free) or an arm body.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

'''

def arm_decl(name, stmt_prim):
    return f'''theorem {name} {{n : Nat}} (G : Nat → Val → List Val → EvalM Val)
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (args : List Val) :
    GoodAt (fun j => evalPrimArms (G j) {stmt_prim} args) n := by
{TAC}

'''

out = [HDR]
dispatch_cases = []
idx = {}
for i, c in enumerate(top):
    name = f'arms_{i}'
    idx[c] = name
    out.append(arm_decl(name, f'Prim.{c}'))
    dispatch_cases.append(f'  | {c} => exact {name} G hG args')

# uint / sint (generic in width and operation)
out.append(f'''theorem arms_uint {{n : Nat}} (G : Nat → Val → List Val → EvalM Val)
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (bits : Nat) (op : String) (args : List Val) :
    GoodAt (fun j => evalPrimArms (G j) (Prim.uint bits op) args) n := by
{TAC}

''')
out.append(f'''theorem arms_sint {{n : Nat}} (G : Nat → Val → List Val → EvalM Val)
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (bits : Nat) (op : String) (args : List Val) :
    GoodAt (fun j => evalPrimArms (G j) (Prim.sint bits op) args) n := by
{TAC}

''')
float_idx = {}
for c in float_ctors:
    name = f'arms_float_{c}'
    float_idx[c] = name
    out.append(arm_decl(name, f'(Prim.float FloatPrim.{c})'))
tmap_idx = {}
for c in tmap_ctors:
    name = f'arms_tmap_{c}'
    tmap_idx[c] = name
    out.append(arm_decl(name, f'(Prim.tmap TmapPrim.{c})'))

# Dispatch on every constructor (including the nested families).
disp = []
disp.append('theorem evalPrimArms_good {n : Nat} (G : Nat → Val → List Val → EvalM Val)')
disp.append('    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (p : Prim) (args : List Val) :')
disp.append('    GoodAt (fun j => evalPrimArms (G j) p args) n := by')
disp.append('  cases p with')
for c in top:
    disp.append(f'  | {c} => exact {idx[c]} G hG args')
disp.append('  | float q => cases q with')
for c in float_ctors:
    disp.append(f'    | {c} => exact {float_idx[c]} G hG args')
disp.append('  | tmap q => cases q with')
for c in tmap_ctors:
    disp.append(f'    | {c} => exact {tmap_idx[c]} G hG args')
disp.append('  | uint bits op => exact arms_uint G hG bits op args')
disp.append('  | sint bits op => exact arms_sint G hG bits op args')
out.append('\n'.join(disp) + '\n\nend Correctness.Eval\n')
open(root + 'Correctness/Eval/PrimArms.lean', 'w').write(''.join(out))
print('written', file=sys.stderr)
