import GoogologyProofs.Z.TableRecursive
import GoogologyProofs.Z.GraphFormula
import GoogologyProofs.Z.Absorption

noncomputable section
namespace Googology.Z.Table
open Z2 Arithmetic Uniform Ordinal
open scoped Ordinal

/-- A single primitive recursive well-order bounds every position for p,
    even when p itself is neither recursive nor linear. -/
theorem external {p : Formula} (a : Formula.arithmetic 2 p) (w : WellFounded (rel p)) :
    ∃ q, Formula.arithmetic 2 q ∧ rel q = Before p ∧ PrimrecRel (rel q) ∧
      ∃ h : IsWellOrder Nat (rel q), ∀ x,
        @WellFounded.rank _ (rel p) w x < @Ordinal.type Nat (rel q) h := by
  obtain ⟨q,b,d⟩ := Definable.binary (primitive p)
  refine ⟨q,b,d,?_⟩
  rw [d]
  exact ⟨primitive p,well_order a w,rank_below a w⟩

theorem vm_ceiling {c : Trial.Ticket} {k} (r : c.rows = some k) :
    ∃ h : IsWellOrder Nat (Before c.code), ∀ t : Trial.Point,
      Trial.rank (.inr (c,t)) < (ω : O) * ω + @Ordinal.type Nat (Before c.code) h := by
  obtain ⟨a,e,_⟩ := c.correct r
  refine ⟨well_order a (e.wf a),fun t => ?_⟩
  rw [Trial.point_rank r]
  exact (Trial.point_upper (e.wf a) t).trans_lt
    (add_lt_add_of_le_of_lt le_rfl (rank_below a _ t.pos))

/-- Only the proof of induction must be provided internally. All tests
    for the arithmetic presentation and its rank are discharged here. -/
def Internal (n : Nat) (p : Formula) : Prop :=
  ∃ q, Formula.arithmetic 2 q ∧ rel q = Before p ∧
    Provable n (Form.include₂ (Arithmetic.inductionOn q))

theorem internal_bound {p : Formula} (a : Formula.arithmetic 2 p) (w : WellFounded (rel p))
    {n} (i : Internal n p) (x : Nat) :
    @WellFounded.rank _ (rel p) w x < finitePTO n := by
  obtain ⟨q,b,d,proof,l⟩ := i
  have recQ : PrimrecRel (rel q) := d.symm ▸ primitive p
  have lin : ∀ x y, rel q x y ∨ x = y ∨ rel q y x := by rw [d]; exact linear p
  have tr : ∀ {x y z}, rel q x y → rel q y z → rel q x z := by
    rw [d]; exact fun u v => trans u v
  let Q : theory.Entry n := ⟨⟨q,b,recQ.computablePred,lin,tr,.proof proof⟩,l⟩
  have eq := Uniform.Theory.same_type (theory.wellOrder Q) (well_order a w) d
  exact (rank_below a w x).trans_le
    (eq.ge.trans (Ordinal.le_iSup (fun R : theory.Entry n => theory.height R) Q))

theorem internal_second (p : Formula) :
    Internal 2 p ↔ ∃ q, Formula.arithmetic 2 q ∧ rel q = Before p ∧ Proves (least q) := by
  constructor
  · rintro ⟨q,a,d,h⟩
    exact ⟨q,a,d,(open_iff a).mp h⟩
  · rintro ⟨q,a,d,h⟩
    exact ⟨q,a,d,(open_iff a).mpr h⟩

theorem bounded_of_internal {n}
    (lift : ∀ p, Formula.arithmetic 2 p →
      Provable n (Form.include₂ (Arithmetic.inductionOn p)) → Internal n p) :
    Trial.BoundedAt n (finitePTO n) := by
  intro p a e l x
  cases e with
  | nat =>
    have lt : @WellFounded.rank _ (rel natural) (Evidence.nat.wf a) x < omega0 := by
      change @WellFounded.rank Nat (· < ·) Nat.lt_wfRel.wf x < omega0
      rw [WellFounded.rank_eq_typein]
      exact (typein_lt_type _ _).trans_eq type_nat_lt
    exact lt.trans_le (zero_pto.ge.trans (Trial.finite_mono (Nat.zero_le _)))
  | proof d =>
    exact internal_bound a _ (lift p a ⟨d,l⟩) x

theorem higher_of_internal {n} (l : 2 ≤ n)
    (lift : ∀ p, Formula.arithmetic 2 p →
      Provable n (Form.include₂ (Arithmetic.inductionOn p)) → Internal n p) :
    Trial.height (.finite (n+1)) = finitePTO n :=
  (Trial.higher_iff n l).mpr (bounded_of_internal lift)

theorem limit_of_internal
    (lift : ∀ n p, Formula.arithmetic 2 p →
      Provable n (Form.include₂ (Arithmetic.inductionOn p)) → ∃ m, Internal m p) :
    Trial.height .omega = omegaPTO := by
  apply Trial.limit_iff.mpr
  intro n p a e l x
  rw [exhausted]
  cases e with
  | nat =>
    have b : Trial.BoundedAt 0 (finitePTO 0) :=
      Trial.necessary (Trial.one_exact.trans zero_pto.symm).le
    exact (b _ a .nat le_rfl x).trans_le (Ordinal.le_iSup finitePTO 0)
  | proof d =>
    obtain ⟨m,h⟩ := lift n p a ⟨d,l⟩
    exact (internal_bound a _ h x).trans_le (Ordinal.le_iSup finitePTO m)

end Googology.Z.Table
