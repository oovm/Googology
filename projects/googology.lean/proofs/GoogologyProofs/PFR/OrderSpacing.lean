module
public import GoogologyProofs.PFR.DeletionAlternative
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace Googology.PFR

/-! ## Extract positive orders above a floor and in a common congruence class -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem ordersAbove {s : Finset ℕ} {D : ℕ} (hc : D*D+(D+1) < s.card) :
    D*D < (s.filter (fun e => D < e)).card := by
  have h : s ⊆ (s.filter (fun e => D < e)) ∪ Finset.range (D+1) := by
    intro e he
    by_cases h : D < e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hh := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hh;omega

theorem commonResidue {s : Finset ℕ} {D m : ℕ} (hc : D*D+(D+1) < s.card)
    (hm : 0 < m) (hd : m ≤ D) :
    ∃ b : ℕ, b < m ∧ ∃ v : Finset ℕ, D < v.card ∧ ∀ e ∈ v, e ∈ s ∧ D < e ∧ e%m = b := by
  let u := s.filter (fun e => D < e)
  have h : ∃ b ∈ Finset.range m, D < (u.filter (fun e => e%m = b)).card := by
    by_contra! h
    have ht := Finset.card_le_mul_card_image_of_maps_to (s:=u) (t:=Finset.range m)
      (f:=fun e => e%m) (fun e _ => Finset.mem_range.mpr (Nat.mod_lt e hm)) D h
    rw [Finset.card_range] at ht
    exact not_lt.mpr (ht.trans (Nat.mul_le_mul_left D hd)) (ordersAbove hc)
  obtain ⟨b,hb,hc'⟩ := h
  refine ⟨b,Finset.mem_range.mp hb,_,hc',?_⟩
  intro e he
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp he
  exact ⟨(Finset.mem_filter.mp h1).1,(Finset.mem_filter.mp h1).2,h2⟩

theorem orderSpacing {e f m : ℕ} (he : e < f) (h : e%m = f%m) : e+m ≤ f := by
  have h1 := Nat.mod_add_div e m
  have h2 := Nat.mod_add_div f m
  have h3 : e/m < f/m := by
    by_contra! hh;have := Nat.mul_le_mul_left m hh;omega
  have h4 := Nat.mul_le_mul_left m (show e/m+1 ≤ f/m from h3)
  rw [Nat.mul_add,Nat.mul_one] at h4;omega

theorem orderDistance {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (h : orderAt q p < orderAt q r) : (Nat.dist p r).factorization q = orderAt q p := by
  have h1 := hp.one_lt
  have h2 := hr.one_lt
  have h3 : p ≠ r := by intro hh;subst p;omega
  have he : Nat.dist p r ≠ 0 := by unfold Nat.dist;omega
  have hd : q^(orderAt q p+1) ∣ r-1 := (hq.pow_dvd_iff_le_factorization (by omega)).mpr h
  have hd' : q^(orderAt q p) ∣ r-1 := Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ _) hd
  have hv : q^(orderAt q p) ∣ p-1 := Nat.ordProj_dvd _ _
  apply le_antisymm
  · by_contra! hh
    have ha := (hq.pow_dvd_iff_le_factorization (k:=orderAt q p+1) he).mpr hh
    apply Nat.pow_succ_factorization_not_dvd (show p-1 ≠ 0 by omega) hq
    change q^(orderAt q p+1) ∣ p-1
    rcases le_total p r with hle|hle
    · rw [show p-1 = (r-1)-Nat.dist p r by unfold Nat.dist;omega]
      exact Nat.dvd_sub hd ha
    · rw [show p-1 = (r-1)+Nat.dist p r by unfold Nat.dist;omega]
      exact dvd_add hd ha
  · apply (hq.pow_dvd_iff_le_factorization he).mp
    rcases le_total p r with hle|hle
    · rw [show Nat.dist p r = (r-1)-(p-1) by unfold Nat.dist;omega];exact Nat.dvd_sub hd' hv
    · rw [show Nat.dist p r = (p-1)-(r-1) by unfold Nat.dist;omega];exact Nat.dvd_sub hv hd'

end Googology.PFR
