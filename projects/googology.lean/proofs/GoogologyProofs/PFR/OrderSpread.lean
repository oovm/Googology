module
public import GoogologyProofs.PFR.OrderSpacing

@[expose] public section

namespace Googology.PFR

/-! ## A family with common order residue and exact pairwise distances -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Spread (s : Finset ℕ) (D q m : ℕ) : Prop :=
  ∃ b : ℕ, b < m ∧ ∃ v : Finset ℕ, D < v.card ∧ ∃ f : ℕ → ℕ,
    (∀ e ∈ v, D < e ∧ e%m = b ∧ f e ∈ s ∧ orderAt q (f e) = e ∧ q^(D+1) ∣ f e-1) ∧
    (∀ e ∈ v, ∀ g ∈ v, e < g → e+m ≤ g ∧ (Nat.dist (f e) (f g)).factorization q = e) ∧
    (q = 2 → ∃ a : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ ∀ e ∈ v, f e-1 = a*2^e)

theorem spreadOfOrders {s u : Finset ℕ} {D q m : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : u ⊆ s) (hq : q.Prime) (hc : D*D+(D+1) < (orders u q).card)
    (hf : q = 2 → ∃ a : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ ∀ p ∈ u, oddBase p = a)
    (hm : 0 < m) (hd : m ≤ D) : Spread s D q m := by
  obtain ⟨b,hb,v,hv,hmem⟩ := commonResidue hc hm hd
  have hex (e : ℕ) : ∃ p : ℕ, e ∈ v → p ∈ u ∧ orderAt q p = e := by
    by_cases he : e ∈ v
    · obtain ⟨p,hp,heq⟩ := (memOrders.mp (hmem e he).1).2
      exact ⟨p,fun _ => ⟨hp,heq⟩⟩
    · exact ⟨0,fun hh => (he hh).elim⟩
  choose f hw using hex
  refine ⟨b,hb,v,hv,f,?_,?_,?_⟩
  · intro e he
    obtain ⟨_,hle,hb'⟩ := hmem e he
    obtain ⟨hp,hord⟩ := hw e he
    have hpr := hs _ (hu hp)
    refine ⟨hle,hb',hu hp,hord,?_⟩
    exact (hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hpr.one_lt).ne').mpr
      (hle.trans_eq hord.symm)
  · intro e he g hg hlt
    have he' := (hw e he).2
    have hg' := (hw g hg).2
    have ho := orderDistance (hs _ (hu (hw e he).1)) (hs _ (hu (hw g hg).1)) hq
      (by rw [he',hg'];exact hlt)
    exact ⟨orderSpacing hlt ((hmem e he).2.2.trans (hmem g hg).2.2.symm),ho.trans he'⟩
  · intro h2
    obtain ⟨a,ha,ho,hh⟩ := hf h2
    refine ⟨a,ha,ho,?_⟩
    intro e he
    obtain ⟨hp,heq⟩ := hw e he
    rw [h2] at heq
    rw [(oddBaseSplit (hs _ (hu hp))).2.2,hh _ hp,heq]

theorem robustSpread {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s)
    (hv : Variation s (D*D+(D+1))) :
    ∃ q : ℕ, q.Prime ∧ ∀ m : ℕ, 0 < m → m ≤ D → Spread s D q m := by
  obtain ⟨q,hq,hc,hf⟩ := variationToOrders hs h2 hv
  refine ⟨q,hq,?_⟩
  by_cases he : q = 2
  · obtain ⟨a,ha,ho,hh⟩ := hf he
    exact fun _ hm hd => spreadOfOrders hs (Finset.filter_subset _ _) hq hh
      (fun _ => ⟨a,ha,ho,fun _ hp => (Finset.mem_filter.mp hp).2⟩) hm hd
  · exact fun _ hm hd => spreadOfOrders hs (Finset.Subset.refl _) hq hc (fun h => (he h).elim) hm hd

theorem commonBaseGrowth {a e g m : ℕ} (h : e+m ≤ g) : (a*2^e)*2^m ≤ a*2^g := by
  rw [Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

end Googology.PFR
