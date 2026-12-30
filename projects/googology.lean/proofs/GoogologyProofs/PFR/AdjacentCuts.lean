module
public import GoogologyProofs.PFR.PrivateSplit
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace Googology.PFR

/-! ## Exact differences from stopping at two adjacent vertices of a prime path -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Replace one vertex by one and keep the other factors on the path fixed. -/
inductive PathCut : ℕ → ℕ → Prop where
  | here {r : ℕ} : r.Prime → PathCut r 1
  | above {r p a b : ℕ} : r.Prime → 0 < a → r = a*p+1 → PathCut p b → PathCut r (a*b+1)

theorem cutRange {r b : ℕ} (h : PathCut r b) : r.Prime ∧ 0 < b ∧ b < r := by
  induction h with
  | here hp => exact ⟨hp,by decide,hp.one_lt⟩
  | above hr ha he _ ih =>
    exact ⟨hr,Nat.succ_pos _,he.symm ▸ Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left ih.2.2 ha)⟩

def cutOrder (q r b : ℕ) := (r-b).factorization q

theorem cutStep {q r p a b : ℕ} (h : PathCut p b) (ha : 0 < a) (he : r = a*p+1) :
    cutOrder q r (a*b+1) = a.factorization q + cutOrder q p b := by
  have hd : r-(a*b+1) = a*(p-b) := by rw [he,Nat.mul_sub];omega
  unfold cutOrder
  rw [hd,Nat.factorization_mul ha.ne' (Nat.sub_pos_of_lt (cutRange h).2.2).ne'];rfl

def CutPair (q r e : ℕ) : Prop :=
  ∃ b d : ℕ, PathCut r b ∧ cutOrder q r b = d+e ∧
    (0 < d → ∃ c : ℕ, PathCut r c ∧ cutOrder q r c = d)

theorem liftPair {q r p a e : ℕ} (hr : r.Prime) (hp : p.Prime) (hn : q < p) (hq : q.Prime)
    (ha : 0 < a) (he : r = a*p+1) (h : CutPair q p e) : CutPair q r e := by
  obtain ⟨b,d,hb,hbe,hc⟩ := h
  refine ⟨a*b+1,a.factorization q+d,.above hr ha he hb,?_,?_⟩
  · rw [cutStep hb ha he,hbe,Nat.add_assoc]
  · intro hd
    by_cases h0 : d = 0
    · have hv : ¬ q ∣ p := fun hdiv => hn.ne ((hp.dvd_iff_eq hq.ne_one).mp hdiv).symm
      refine ⟨1,.here hr,?_⟩
      unfold cutOrder
      rw [he,Nat.add_sub_cancel,Nat.factorization_mul ha.ne' hp.ne_zero,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hv,h0]
    obtain ⟨c,hcut,hval⟩ := hc (by omega)
    exact ⟨a*c+1,.above hr ha he hcut,by rw [cutStep hcut ha he,hval]⟩

theorem conePair {q r p : ℕ} (hr : r.Prime) (hq : q.Prime) (hqp : q < p) (h : p ∈ cone r) :
    p ≤ r ∧ CutPair q r (orderAt q p) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Finset.mem_insert.mp h with h | h
    · subst r
      exact ⟨le_rfl,1,0,.here hr,by rw [Nat.zero_add];rfl,by omega⟩
    have hpos := Nat.sub_pos_of_lt hr.one_lt
    obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp (coneCover hpos h)
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hz
    have hz' := Nat.le_of_dvd hpos hd
    obtain ⟨hl,hh⟩ := ih z (by omega) hpr hp
    obtain ⟨a,ha⟩ := hd
    have ha0 : 0 < a := by by_contra! h0;rw [show a = 0 by omega,Nat.mul_zero] at ha;omega
    rw [Nat.mul_comm] at ha
    exact ⟨by omega,liftPair hr hpr (by omega) hq ha0 (by omega) hh⟩

end Googology.PFR
