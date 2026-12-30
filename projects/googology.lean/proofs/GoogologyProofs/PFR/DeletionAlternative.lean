module
public import GoogologyProofs.PFR.StratumCapacity

@[expose] public section

namespace Googology.PFR

/-! ## Deletion tolerance and free predecessor coordinates -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def survivors (n : ℕ) (x : Finset ℕ) := Reach n \ x

theorem survivorSupport {n : ℕ} (hn : 0 < n) (x : Finset ℕ) :
    ∀ p ∈ survivors n x, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ survivors n x ∪ x := by
  intro p hp q hq hd
  have hh := (reachSpec hn).2 p (Finset.mem_sdiff.mp hp).1 q hq hd hq.one_lt
  by_cases he : q ∈ x
  · exact Finset.mem_union_right _ he
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh,he⟩)

theorem deletionAlternative {n b h d K : ℕ} {x : Finset ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (hx : x.card ≤ T h) (hk : K ≤ T h) (hl : T (h+4*d) < (hitAbove b n 1).card) :
    (∃ p, HitPath (survivors n x) d p) ∨ ∃ i < d, Variation (stratum (survivors n x) i) K := by
  have hs : ∀ p ∈ survivors n x, Nat.Prime p := fun _ hp => reachPrime hn (Finset.mem_sdiff.mp hp).1
  have hh : (Reach n).card ≤ (survivors n x).card+x.card := by
    unfold survivors
    have := Finset.card_sdiff_add_card_inter (Reach n) x
    have := Finset.card_le_card (Finset.inter_subset_right (s₁:=Reach n) (s₂:=x));omega
  exact pathOrVariation hs (survivorSupport hn x) hx hk
    (hl.trans_le ((Finset.card_le_card (reachMono hb hn)).trans hh))

theorem variationToOrders {s : Finset ℕ} {K : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h2 : 2 ∉ s) (hv : Variation s K) :
    ∃ q : ℕ, q.Prime ∧ K < (orders s q).card ∧
      (q = 2 → ∃ a : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ K < (orders (family s a) q).card) := by
  rcases hv with ⟨q,hq,hgt,hc⟩ | ⟨a,ha,ho,hc⟩
  · exact ⟨q,hq,hc,by intro h;omega⟩
  have hm (p : ℕ) (hp : p ∈ family s a) : orderAt 2 p ∈ orders (family s a) 2 := by
    have hmem := (Finset.mem_filter.mp hp).1
    have hpr := hs p hmem
    have hne : p ≠ 2 := by intro he;subst p;exact h2 hmem
    have he := hpr.eq_two_or_odd
    exact memOrders.mpr ⟨(Nat.prime_two.factorization_pos_of_dvd
      (Nat.sub_pos_of_lt hpr.one_lt).ne' (by omega)).ne',p,hp,rfl⟩
  have hi : Set.InjOn (orderAt 2) ↑(family s a) := by
    intro p hp r hr he
    obtain ⟨hp',hap⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr',har⟩ := Finset.mem_filter.mp hr
    have h1 := (oddBaseSplit (hs p hp')).2.2
    have h3 := (oddBaseSplit (hs r hr')).2.2
    rw [hap,he] at h1;rw [har] at h3
    have := (hs p hp').one_lt;have := (hs r hr').one_lt;omega
  have hh := hc.trans_le (Finset.card_le_card_of_injOn (orderAt 2) (fun p hp => hm p hp) hi)
  refine ⟨2,Nat.prime_two,hh.trans_le (Finset.card_le_card ?_),fun _ => ⟨a,ha,ho,hh⟩⟩
  intro e he
  obtain ⟨hne,p,hp,he⟩ := memOrders.mp he
  exact memOrders.mpr ⟨hne,p,(Finset.mem_filter.mp hp).1,he⟩

end Googology.PFR
