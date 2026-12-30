module
public import GoogologyProofs.PFR.RootReadout
public import GoogologyProofs.PFR.SubproductDistance

@[expose] public section

namespace Googology.PFR

/-! ## The actual second round and the exact offset inherited from the first round -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem seedOffset : ∃ u : ℕ, T (2*longHorizon+85) ≤ u ∧ after 52969 0 + 6 = 3^u*(2*u+6) := by
  obtain ⟨z,hz,he⟩ := lastEleven
  change ∃ u : ℕ, T (2*longHorizon+85) ≤ u ∧ finish 52969 0 + 6 = 3^u*(2*u+6)
  rw [he]
  exact ⟨z+10,by omega,(eleven z).trans (Nat.mul_comm _ _)⟩

theorem binaryOffset : (after 52969 0 + 6).factorization 2 = 1 := by
  have he : after 52969 0 % 1440 = 444 := feedback1440
  have h1 : 2^1 ∣ after 52969 0 + 6 := by omega
  have h2 : ¬ 2^2 ∣ after 52969 0 + 6 := by omega
  have hp : after 52969 0 + 6 ≠ 0 := by omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hp] at h1 h2
  omega

theorem secondTransport (gap : ClosureSeparation) :
    2*graham 2 ≤ after 52969 1 ∨
    ∃ q : ℕ, q.Prime ∧ q ∈ Reach (after 52969 0) ∧
      ∃ v : Finset ℕ, ∃ a b : ℕ, ∃ r c : ℕ → ℕ,
        Readout (after 52969 0) q edgeFloor 6 v a b r c := by
  rcases secondGap with hl | hw
  · have ht : ¬ Tall (graham 1+1) (after 52969 0) := fun h => (not_lt.mpr hl.le) (oneChainEnough h)
    rcases secondRejoining gap (x:=∅) (by simp) with hw | ⟨i,_,q,hq,hqr,hr⟩
    · exact Or.inl hw
    right
    have hB := edgeFloorSpec.1
    have hD := forestFloorSpec.1
    obtain ⟨_,_,v,hv,f,_,hf,_,_⟩ := hr ∅ (by simp) 1 (by decide) (by omega)
    have hs : v.image f ⊆ Reach (after 52969 0) := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      exact (layerReach (Finset.mem_sdiff.mp (hf e he).2.2.1).1).1
    have hg (p : ℕ) (hp : p ∈ v.image f) : q < p := by
      have hpr := reachPrime (afterPos 0) (hs hp)
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      have hd := (dvd_pow_self q (Nat.succ_ne_zero _)).trans (hf e he).2.2.2.2
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hpr.one_lt) hd
      exact lt_of_le_of_lt this (Nat.sub_lt hpr.pos Nat.one_pos)
    have hi : Set.InjOn (orderAt q) ↑(v.image f) := by
      intro p hp r hr' he
      obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hr'
      rw [(hf e he').2.2.2.1,(hf g hg').2.2.2.1] at he
      rw [he]
    have hin : Set.InjOn f ↑v := by
      intro e he g hg hh
      rw [← (hf e he).2.2.2.1,← (hf g hg).2.2.2.1,hh]
    have hcap := roomForCuts hB (show graham 1+1 ≤ edgeFloor from edgeFloorSpec.2.1)
    have he : forestFloor = E (E edgeFloor) := by
      unfold forestFloor
      rw [Tstep,Tstep,show edgeFloor = T longHorizon from Pstep (U+48)]
    rw [← he] at hcap
    have hc : (cutBudget edgeFloor+1)^(graham 1+1) ≤ (v.image f).card := by
      rw [Finset.card_image_of_injOn hin]
      exact hcap.trans hv.le
    obtain ⟨u,a,b,r,c,hfam⟩ := familyFromTargets (afterPos 0) hq hg hi hs ht hc
    exact ⟨q,hq,hqr,u,a,b,r,c,familyReadout hq hfam 6⟩
  · exact Or.inl hw

end Googology.PFR
