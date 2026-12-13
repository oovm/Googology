import GoogologyProofs.Y.One.SpineTranslateRow
import GoogologyProofs.Y.One.SpineWindowDigit

namespace Googology.Y.One.Spine

variable {w p z : Word} {q j i a b : ℕ}

/-- At a unit root the first terminal row translates the entire first
copy by the difference between its new and old starting values. -/
theorem Node.translated_digit (g : Node w) (plan : Profile w q 0 1)
    (unit : (initial w).next.value q = 1) (inside : i < w.length-1-q) :
    digit w i + (initial w).value q = (initial w).value (q+i) + (tip w-1) := by
  let m := initial w
  let n := w.length-1
  have len : w.length = n+1 := by unfold n;omega
  have anc := anchored (legal g.std) len
  obtain ⟨ht,par,one⟩ := plan.direct
  have wall : Wall m q n := by
    refine ⟨unit,fun k lo hi => ?_⟩
    obtain ⟨live,edge,_⟩ := g.root_bottom len (plan.hit (legal g.std)) lo hi
    exact ⟨live,edge⟩
  have e : resolve m n 1 = some (One.terminal m n 1) := by
    rw [resolve,dite_eq_left (by rw [ht];decide),ite_eq_left one]
  have root : (One.terminal m n 1).root = q := by simp [One.terminal,m,n,ht,par]
  rw [g.digit_of_copy len e (by rw [root];exact inside)]
  have row := wall.first_rows anc ht par one (i := q+i) (Nat.le_add_right _ _)
    (by unfold n;omega) (Nat.zero_le _)
  rw [show n+i = q+i+(n-q) by unfold n;omega]
  simpa only [One.terminal,m,n,ht,par,tip,Layer.atRow,Function.iterate_zero,
    id_eq,ite_true] using row

end Googology.Y.One.Spine
