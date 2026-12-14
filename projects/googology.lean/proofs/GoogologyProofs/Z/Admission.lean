import GoogologyProofs.Z.Arithmetic
import Mathlib.Computability.Halting

/-! The semantic calibration cannot serve as a numerical seed enumerator. -/
namespace Googology.Z.Arithmetic
open Uniform Nat.Partrec.Code
open Nat.Partrec (Code)

/-- Run the comparison normally on increasing pairs. Otherwise wait for
    the supplied computation. If it halts, even 0 precedes itself. -/
private def probe (t : Nat) : Part Nat :=
  let z := Nat.unpair t
  let a := Nat.unpair z.2
  if a.1 < a.2 then Part.some (Encodable.encode true)
  else Part.map (fun _ => Encodable.encode true)
    (eval (Denumerable.ofNat Code z.1) 0)

private theorem probe_rec : Partrec probe := by
  have cmp : Computable (fun t : Nat =>
      decide ((Nat.unpair (Nat.unpair t).2).1 < (Nat.unpair (Nat.unpair t).2).2)) :=
    (PrimrecPred.computablePred Primrec.nat_lt).decide.comp
      (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  have waitFor := (eval_part.comp ((Computable.ofNat Code).comp
    (Computable.fst.comp Computable.unpair)) (Computable.const 0)).map
      (Computable.const (Encodable.encode true)).to₂
  apply (Partrec.cond cmp (Computable.const (Encodable.encode true)).partrec waitFor).of_eq
  intro t
  simp [probe]

theorem admission_not_re (i : Nat) : ¬REPred (theory.family.allow i) := by
  intro h
  obtain ⟨q,e⟩ := exists_code.mp (Partrec.nat_iff.mp probe_rec)
  let f := fun c : Code => Encodable.encode (q.curry (Encodable.encode c))
  have cf : Computable f := Computable.encode.comp
    (primrec₂_curry.comp (Primrec.const q) Primrec.encode).to_comp
  have reduction (c : Code) (x y : Nat) :
      before (f c) x y ↔ x < y ∨ (eval c 0).Dom := by
    simp only [before,test,f,Denumerable.ofNat_encode,beq_iff_eq,← Option.mem_def,
      ← evaln_complete,eval_curry,e,probe,Nat.unpair_pair]
    by_cases a : x < y <;> simp [a,Part.mem_map_iff,Part.dom_iff_mem]
  apply ComputablePred.halting_problem_not_re 0
  have re : REPred (fun c => theory.family.allow i (f c)) := Partrec.comp h cf
  apply re.of_eq
  intro c
  constructor
  · intro ok stop
    exact (theory.family.sound i (f c) ok).wf.irrefl.irrefl 0 ((reduction c 0 0).mpr (.inr stop))
  · intro no
    refine ⟨⟨OrderCode.base,Nat.zero_le i⟩,?_⟩
    funext x y
    apply propext
    exact (reduction c x y).trans (or_iff_left no)

end Googology.Z.Arithmetic
