module
public import GoogologyProofs.PFR.SecondTransport

@[expose] public section

namespace Googology.PFR

/-! ## A maximal translated order recovers the complete family without deleting a tie -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem weakerOrder {q x y : ℕ} (hq : q.Prime) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < Nat.dist x y) (h : x.factorization q ≤ y.factorization q) :
    x.factorization q = min (y.factorization q) ((Nat.dist x y).factorization q) := by
  have h1 := (hq.pow_dvd_iff_le_factorization (k:=x.factorization q) hx.ne').mpr le_rfl
  have h2 := (hq.pow_dvd_iff_le_factorization hy.ne').mpr h
  have h3 : x.factorization q ≤ (Nat.dist x y).factorization q := by
    apply (hq.pow_dvd_iff_le_factorization hd.ne').mp
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy];exact Nat.dvd_sub h2 h1
    · rw [Nat.dist_eq_sub_of_le_right hyx];exact Nat.dvd_sub h1 h2
  rcases h.eq_or_lt with he | hl
  · omega
  rcases lt_or_gt_of_ne (show x ≠ y by intro he;subst y;exact (lt_irrefl _ hl)) with hxy | hyx
  · rw [Nat.dist_eq_sub_of_le hxy.le,unequalSubOrder hq hx hxy hl.ne'];omega
  · rw [Nat.dist_eq_sub_of_le_right hyx.le,unequalSubOrder hq hy hyx hl.ne];omega

theorem translatedCenter {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (h : RootFamily n q B v a b r c) (t : ℕ) :
    ∃ u ⊆ v, ∀ s ⊆ v,
      (atRoot a b v r c s+t).factorization q ≤ (atRoot a b v r c u+t).factorization q ∧
      ∀ i ∈ symmDiff s u, (∀ j ∈ symmDiff s u, i ≤ j) →
        (atRoot a b v r c s+t).factorization q =
          min ((atRoot a b v r c u+t).factorization q) (a.factorization q+i) := by
  obtain ⟨u,hu,hm⟩ := v.powerset.exists_max_image
    (fun s => (atRoot a b v r c s+t).factorization q) v.powerset_nonempty
  have hv := Finset.mem_powerset.mp hu
  refine ⟨u,hv,?_⟩
  intro s hs
  have hw := hm s (Finset.mem_powerset.mpr hs)
  refine ⟨hw,?_⟩
  intro i hi hmin
  have hi' : i ∈ v := by
    rcases Finset.mem_symmDiff.mp hi with h1 | h1
    · exact hs h1.1
    · exact hv h1.1
  have ha := (familyBase h).1
  have hc := h.2.2.2.1
  obtain ⟨hd,he⟩ := rootDistance (b:=b) hq ha hc hi' hi hmin
  have hp (w : Finset ℕ) := Nat.add_pos_left (rootRange (b:=b) ha hc w).1 t
  have hz := weakerOrder hq (hp s) (hp u) (by rw [Nat.dist_add_add_right];exact hd) hw
  rw [Nat.dist_add_add_right,he] at hz
  exact hz

end Googology.PFR
