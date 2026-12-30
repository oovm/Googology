module
public import GoogologyProofs.PFR.SecondLayer

@[expose] public section

namespace Googology.PFR

/-! ## The same prime works for all further exclusions and all small moduli -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem ordersLoss (s y : Finset ℕ) (q : ℕ) :
    (orders s q).card ≤ (orders (s \ y) q).card + y.card := by
  have hs : orders s q ⊆ orders (s \ y) q ∪ y.image (orderAt q) := by
    intro e he
    obtain ⟨hne,p,hp,heq⟩ := memOrders.mp he
    by_cases hy : p ∈ y
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hy,heq⟩)
    · exact Finset.mem_union_left _ (memOrders.mpr ⟨hne,p,Finset.mem_sdiff.mpr ⟨hp,hy⟩,heq⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem fixedOrderPrime {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s)
    (hv : Variation s (diversityBudget D)) :
    ∃ q : ℕ, q.Prime ∧ ∀ y : Finset ℕ, y.card ≤ D →
      ∀ m : ℕ, 0 < m → m ≤ D → Spread (s \ y) D q m := by
  obtain ⟨q,hq,hc,hf⟩ := variationToOrders hs h2 hv
  refine ⟨q,hq,?_⟩
  intro y hy m hm hd
  have hs' : ∀ p ∈ s \ y, Nat.Prime p := fun p hp => hs p (Finset.mem_sdiff.mp hp).1
  by_cases he : q = 2
  · obtain ⟨a,ha,ho,hh⟩ := hf he
    have h1 := ordersLoss (family s a) y q
    unfold diversityBudget at hh
    have hu : family s a \ y ⊆ s \ y := by
      intro p hp
      obtain ⟨hf',hne⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf').1,hne⟩
    exact spreadOfOrders hs' hu hq (by omega)
      (fun _ => ⟨a,ha,ho,fun _ hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2⟩) hm hd
  · have h1 := ordersLoss s y q
    unfold diversityBudget at hc
    exact spreadOfOrders hs' (Finset.Subset.refl _) hq (by omega) (fun h => (he h).elim) hm hd

def Rejoining (n B D q m : ℕ) (s : Finset ℕ) : Prop :=
  ∃ b : ℕ, b < m ∧ ∃ v : Finset ℕ, D < v.card ∧ ∃ f : ℕ → ℕ,
    SplitSite n B (v.image f) ∧
    (∀ e ∈ v, D < e ∧ e%m = b ∧ f e ∈ s ∧ orderAt q (f e) = e ∧ q^(D+1) ∣ f e-1) ∧
    (∀ e ∈ v, ∀ g ∈ v, e < g → e+m ≤ g ∧ (Nat.dist (f e) (f g)).factorization q = e) ∧
    (q = 2 → ∃ a : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ ∀ e ∈ v, f e-1 = a*2^e)

theorem spreadSplit {s : Finset ℕ} {q m : ℕ} (hs : s ⊆ Reach (after 52969 0))
    (hl : after 52969 1 ≤ graham 2) (h : Spread s forestFloor q m) :
    Rejoining (after 52969 0) edgeFloor forestFloor q m s := by
  obtain ⟨b,hb,v,hv,f,hf,hd,ha⟩ := h
  have hu : v.image f ⊆ s := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (hf e he).2.2.1
  have hc : forestFloor < (v.image f).card := by
    have hi : Set.InjOn f ↑v := by
      intro e he g hg heq
      rw [← (hf e he).2.2.2.1,← (hf g hg).2.2.2.1,heq]
    rw [Finset.card_image_of_injOn hi];exact hv
  refine ⟨b,hb,v,hv,f,?_,hf,hd,ha⟩
  · by_contra hn
    have ht : ¬ Tall (graham 1+1) (after 52969 0) := fun h => (not_lt.mpr hl) (oneChainEnough h)
    have := (splitOrSmall (afterPos 0) ht (hu.trans hs) hn).trans forestCapacity
    omega

theorem secondRejoining (gap : ClosureSeparation) {x : Finset ℕ} (hx : x.card ≤ forestFloor) :
    2*graham 2 ≤ after 52969 1 ∨
    ∃ i < graham 1+1, ∃ q : ℕ, q.Prime ∧ q ∈ Reach (after 52969 0) ∧
      ∀ y : Finset ℕ, y.card ≤ forestFloor → ∀ m : ℕ, 0 < m → m ≤ forestFloor →
        Rejoining (after 52969 0) edgeFloor forestFloor q m (highLayer x i \ y) := by
  rcases secondGap with hl | hw
  · right
    obtain ⟨i,hi,hv⟩ := secondLayer gap hl.le hx
    have hs : ∀ p ∈ highLayer x i, Nat.Prime p := fun _ hp => reachPrime (afterPos 0) (layerReach hp).1
    have h2 : 2 ∉ highLayer x i := by
      intro hp;have := (layerReach hp).2.1;have := edgeFloorSpec.1;have := forestFloorSpec.1;omega
    obtain ⟨q,hq,hh⟩ := fixedOrderPrime hs h2 hv
    refine ⟨i,hi,q,hq,?_,?_⟩
    · have hD := edgeFloorSpec.1.trans forestFloorSpec.1.le
      obtain ⟨_,_,v,hc,f,hf,_⟩ := hh ∅ (by simp) 1 (by decide) (by omega)
      obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < v.card)
      have hmem := (Finset.mem_sdiff.mp (hf e he).2.2.1).1
      exact (reachSpec (afterPos 0)).2 _ (layerReach hmem).1 q hq
        ((dvd_pow_self q (Nat.succ_ne_zero _)).trans (hf e he).2.2.2.2) hq.one_lt
    · intro y hy m hm hd
      exact spreadSplit (fun _ hp => (layerReach (Finset.mem_sdiff.mp hp).1).1) hl.le (hh y hy m hm hd)
  · exact Or.inl hw

end Googology.PFR
