import Googology.VM.Coverage
import Googology.VM.Descent
import Mathlib.SetTheory.Ordinal.Rank

/-! The least ordinal ranking counts all possible immediate successors.
The converse below needs a well-order, not merely a reduction order. -/
noncomputable section
namespace Googology.VM
open Ordinal
variable {S I : Type} (M : VM S I) (wf : M.Terminates)

def ordinalRank (s : S) : Ordinal.{0} :=
  letI : WellFounded M.Step := wf
  WellFounded.rank M.Step s

theorem rank_eq (s : S) : M.ordinalRank wf s =
    ⨆ t : {t // M.Step t s}, Order.succ (M.ordinalRank wf t.val) := by
  let _ : WellFounded M.Step := wf
  exact WellFounded.rank_eq M.Step s

theorem rank_lt {a b : S} (h : M.Step a b) :
    M.ordinalRank wf a < M.ordinalRank wf b := by
  let _ : WellFounded M.Step := wf
  exact WellFounded.rank_lt_of_rel h

theorem rank_le (f : S → Ordinal.{0}) (drop : ∀ ⦃a b⦄, M.Step a b → f a < f b)
    (s : S) : M.ordinalRank wf s ≤ f s := by
  induction s using wf.induction with
  | h s ih =>
    rw [M.rank_eq wf]
    apply Ordinal.iSup_le
    exact fun t => Order.succ_le_iff.mpr ((ih _ t.property).trans_lt (drop t.property))

/-- A relational witness bounds the least rank even if other states or
labels are not accessible. Each instruction uses the current witness. -/
theorem Descent.rank_le {M : VM S I} {L : Type} {lt : L → L → Prop}
    (D : M.Descent lt) {a : L} (ha : Acc lt a) {s : S} (hs : D.holds s a) :
    (D.accessible ha hs).rank ≤ ha.rank := by
  induction ha generalizing s with
  | intro a prev ih =>
    have ha : Acc lt a := .intro a prev
    rw [Acc.rank_eq (D.accessible ha hs)]
    apply Ordinal.iSup_le
    rintro ⟨t,e⟩
    obtain ⟨b,lt,h⟩ := D.lower hs e
    exact Order.succ_le_iff.mpr ((ih b lt h).trans_lt (ha.rank_lt_of_rel lt))

variable (r : S → S → Prop) [IsWellOrder S r]

theorem covers_iff_rank (sound : M.Sound r) :
    M.Covers r ↔ ∀ a, M.ordinalRank wf a = typein r a := by
  constructor
  · intro cover a
    refine le_antisymm (M.rank_le wf (typein r)
      (fun _ _ h => (typein_lt_typein r).mpr (sound h)) a) ?_
    induction a using wf.induction with
    | h a ih =>
      apply le_of_not_gt
      intro lt
      obtain ⟨b, hb⟩ := typein_surj r (lt.trans (typein_lt_type r a))
      obtain ⟨c, edge, rel⟩ := cover ((typein_lt_typein r).mp (hb.trans_lt lt))
      have le : typein r b ≤ typein r c := rel.elim
        (fun h => (congrArg (typein r) h).le) (fun h => ((typein_lt_typein r).mpr h).le)
      exact (M.rank_lt wf edge).not_ge (hb.symm.le.trans (le.trans (ih _ edge)))
  · intro eq a b h
    have lt := (typein_lt_typein r).mpr h
    rw [← eq b, M.rank_eq wf b, Ordinal.lt_iSup_iff] at lt
    obtain ⟨⟨c, edge⟩, hc⟩ := lt
    have le : typein r a ≤ typein r c := (Order.lt_succ_iff.mp hc).trans (eq c).le
    exact ⟨c, edge, le.eq_or_lt.imp (fun e => typein_injective r e) (typein_lt_typein r).mp⟩

end Googology.VM
