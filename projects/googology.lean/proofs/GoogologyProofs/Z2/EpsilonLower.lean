import GoogologyProofs.Z2.EpsilonPresentation

noncomputable section
namespace Googology.Z2.EpsilonOrder
open Ordinal Digits
open Seeded (Base base_digit)

variable (Q : Presentation) (u : Unbounded Q)

abbrev label (a : ℕ) := typein (presentation Q u).earlier (mark a)

theorem label_lt {a b} : label Q u a < label Q u b ↔ Q.earlier a b := by
  rw [label,label,typein_lt_typein,order_eq,on_marks]

theorem rank_cut {a x} :
    typein (presentation Q u).earlier x < label Q u a ↔ Cut Q a x := by
  rw [label,typein_lt_typein,order_eq,to_mark]

theorem support_cut {a x} (h : ¬Base x) :
    Cut Q a x ↔ Below (presentation Q u) (label Q u a) (digit x) := by
  rw [cut_digit Q a h]
  exact ⟨fun f i e => Nat.eq_zero_of_not_pos (fun k =>
    ((rank_cut Q u).mpr (f i k)).not_ge e),
    fun f i k => (rank_cut Q u).mp (lt_of_not_ge fun e => k.ne' (f i e))⟩

theorem ordinary_address {b : O} (v : Slice (presentation Q u) b) :
    ∃ x, ¬Base x ∧ digit x = v.val := by
  obtain ⟨n,e⟩ := v.property.1
  let l := (List.range (n+1)).map v.val
  have len : l.length = n+1 := by simp [l]
  refine ⟨Nat.pair (n+1) (Nat.unbeta l),by simp [Base],funext fun i => ?_⟩
  simp only [digit,Nat.unpair_pair]
  split
  next h =>
    have w := Nat.beta_unbeta_coe l ⟨i,by omega⟩
    simpa [l] using w
  next h => exact (e i (by omega)).symm

theorem fixed (a : ℕ) : ω ^ label Q u a = label Q u a := by
  let P := presentation Q u
  let b := label Q u a
  obtain ⟨w,e⟩ := measure P b (typein_lt_type _ _).le
  let _ := w
  let A := {y // P.earlier y (mark a)}
  let R := Subrel P.earlier fun y => P.earlier y (mark a)
  choose f h d using fun v : Slice P b => ordinary_address Q u v
  have low (v : Slice P b) : P.earlier (f v) (mark a) := by
    apply (typein_lt_typein _).mp
    rw [rank_cut Q u, support_cut Q u (h v),d]
    exact v.property.2
  have mono : ∀ v z : Slice P b, Digits.Earlier P b v z →
      R (⟨f v,low v⟩ : A) (⟨f z,low z⟩ : A) := by
    intro v z l
    change P.earlier (f v) (f z)
    rw [show P.earlier = Earlier Q from order_eq Q u,ordinary Q (h v) (h z)]
    left
    rw [d,d,← order_eq Q u]
    exact l
  let emb : Digits.Earlier P b ↪r R :=
    RelEmbedding.ofMonotone (fun v => (⟨_,low v⟩ : A)) mono
  have lower := emb.ordinal_type_le
  unfold R at lower
  rw [e,type_subrel] at lower
  exact le_antisymm lower ((isNormal_opow one_lt_omega0).strictMono.le_apply)

theorem label_lower (a : ℕ) : epsilon (typein Q.earlier a) ≤ label Q u a := by
  induction a using Q.wf.induction with
  | h a ih =>
    obtain ⟨b,e⟩ := mem_range_epsilon.mpr (fixed Q u a)
    rw [← e]
    apply Y.One.Prime.normal_epsilon.strictMono.monotone
    by_contra! l
    obtain ⟨i,t⟩ := typein_surj Q.earlier (l.trans (typein_lt_type _ _))
    have k := (typein_lt_typein _).mp (t.trans_lt l)
    have r := (ih i k).trans_lt ((label_lt Q u).mpr k)
    rw [t,e] at r
    exact lt_irrefl _ r

end Googology.Z2.EpsilonOrder
