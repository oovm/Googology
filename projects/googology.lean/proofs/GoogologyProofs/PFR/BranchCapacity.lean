module
public import GoogologyProofs.PFR.ClosureSeparation

@[expose] public section

namespace Googology.PFR

/-! ## Bound a shared closure by depth and local branching -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Fork (b K : ℕ) : ℕ → ℕ → Prop
  | 0, n => K < (LargeSet b n).card
  | d+1, n => K < (LargeSet b n).card ∨ ∃ p ∈ LargeSet b n, Fork b K d (p-1)

theorem hitChildren {b n : ℕ} (hn : 0 < n) :
    hitAbove b n 1 ⊆ (LargeSet b n).biUnion (fun p => insert p (hitAbove b (p-1) 1)) := by
  apply hitsMinimal hn
  constructor
  · intro p hp hd hb
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,hb⟩,Finset.mem_insert_self _ _⟩
  · intro r hr q hq hd hb
    obtain ⟨p,hp,hpr⟩ := Finset.mem_biUnion.mp hr
    have hh := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hc := hitsCover b (p-1) 1 (Nat.sub_pos_of_lt hh.one_lt)
    refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_of_mem ?_⟩
    rcases Finset.mem_insert.mp hpr with rfl | hv
    · exact hc.1 _ hq hd hb
    · exact hc.2 _ hv _ hq hd hb

theorem depthCapacity {b K d n : ℕ} (hn : 0 < n) (ht : ¬ Tall d n) (hf : ¬ Fork b K d n) :
    (hitAbove b n 1).card + 1 ≤ (K+1)^d := by
  induction d generalizing n with
  | zero =>
    change ¬ 1 < n at ht
    have he : n = 1 := by omega
    subst n;simp [hitAbove,hitPrimes.eq_1]
  | succ d ih =>
    rw [Fork] at hf
    let g := fun p : ℕ => insert p (hitAbove b (p-1) 1)
    have hg (p : ℕ) (hp : p ∈ LargeSet b n) : (g p).card ≤ (K+1)^d := by
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      exact (Finset.card_insert_le _ _).trans (ih (Nat.sub_pos_of_lt hpr.one_lt)
        (fun h => ht ⟨p,hpr,hd,h⟩) (fun h => hf (Or.inr ⟨p,hp,h⟩)))
    have h1 := Finset.sum_le_card_nsmul (LargeSet b n) (fun p => (g p).card) _ hg
    rw [smul_eq_mul] at h1
    have h2 : (LargeSet b n).card ≤ K := le_of_not_gt (fun h => hf (Or.inl h))
    have h3 := (Finset.card_le_card (hitChildren (b:=b) hn)).trans
      (Finset.card_biUnion_le.trans (h1.trans (Nat.mul_le_mul_right _ h2)))
    rw [Nat.pow_succ',Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h3 (Nat.pow_pos (Nat.succ_pos _))

theorem squareExpBound (k : ℕ) (hk : 2 ≤ k) : k*k ≤ E k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show E (k+1) = E k*3 by unfold E;rw [pow_succ]]
    nlinarith

theorem forestCapacity : (edgeFloor+1)^(graham 1+1) ≤ forestFloor := by
  have hb := edgeFloorSpec.1
  have ha : edgeFloor+1 ≤ E edgeFloor := by have := doubleExp edgeFloor;omega
  have hh := (Nat.pow_le_pow_left ha (graham 1+1)).trans
    (Nat.pow_le_pow_right (by omega) (show graham 1+1 ≤ edgeFloor from edgeFloorSpec.2.1))
  rw [show forestFloor = E (E edgeFloor) by
    unfold forestFloor
    rw [Tstep,Tstep,show edgeFloor = T longHorizon from Pstep (U+48)]]
  apply hh.trans
  change (3^edgeFloor)^edgeFloor ≤ 3^(E edgeFloor)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (squareExpBound _ (by omega))

theorem secondWinOrFork (gap : ClosureSeparation) :
    graham 2 < after 52969 1 ∨ Fork forestFloor edgeFloor (graham 1+1) (after 52969 0) := by
  by_cases ht : Tall (graham 1+1) (after 52969 0)
  · exact Or.inl (oneChainEnough ht)
  right
  by_contra hf
  have h := (depthCapacity (afterPos 0) ht hf).trans forestCapacity
  have := initialHitCount gap 1
  omega

end Googology.PFR
