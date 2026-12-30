module
public import GoogologyProofs.PFR.Peel
public import GoogologyProofs.PFR.OrbitEdges

@[expose] public section

namespace Googology.PFR

/-! ## Arithmetic separation for the whole set of distinct predecessor hits -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Rich (B n : ℕ) : Prop := ∀ s : Finset ℕ, Covers B n s → B < s.card

theorem richHits {B n : ℕ} (hn : 0 < n) (h : Rich B n) (c : ℕ) : B < (hitAbove B n c).card :=
  h _ (hitsCover _ _ _ hn)

theorem richDvd {B n y : ℕ} (hd : n ∣ y) (h : Rich B n) : Rich B y := by
  intro s hs
  exact h s ⟨fun p hp hpd hb => hs.1 p hp (hpd.trans hd) hb,hs.2⟩

/-- Integer consequence of the real logarithm estimate; see the paper for the analytic proof. -/
def ClosureSeparation : Prop :=
  ∀ B u m x y : ℕ, 257 ≤ B → sixCap B ≤ u → 0 < m → ShortSlopes u m → m ≤ 2^(u*u) →
    0 < x → x ≤ u*u+2*u → 0 < y → ¬ Rich B y → ¬ Peel B y (m*x) →
    2*u*m < 2^u*Nat.dist y (m*x)

theorem initialRich (gap : ClosureSeparation) {B : ℕ} (hb : 257 ≤ B)
    (ht : sixCap B ≤ T (2*longHorizon+85)) : Rich B (after 52969 0) := by
  change Rich B (finish 52969 0)
  obtain ⟨z,hz,he⟩ := lastEleven
  rw [he]
  intro s hs
  by_contra! h
  let u := z+10
  have hu : sixCap B ≤ u := (ht.trans hz).trans (Nat.le_add_right _ _)
  have huB := (capOrder B).1.trans ((capOrder B).2.trans hu)
  have hy : finish 11 z+6 = (3^u)*(2*u+6) := (eleven z).trans (Nat.mul_comm _ _)
  have hm : ShortSlopes u (3^u) := by
    intro p hp hd
    exact ⟨1,show 4 ≤ u by omega,hp.dvd_of_dvd_pow hd⟩
  have ha : 3^u ≤ 2^(u*u) := by
    have h1 : 3^u ≤ (2^2)^u := Nat.pow_le_pow_left (by decide) u
    rw [← pow_mul] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right u (by omega)))
  have h2 := Nat.mul_le_mul_right u (show 6 ≤ u by omega)
  have h3 := noDecrease 11 z (by decide)
  have h4 := gap B u (3^u) (2*u+6) (finish 11 z) hb hu (Nat.pow_pos (by decide)) hm ha
    (by omega) (by omega) (by unfold u at huB;omega)
    (fun hr => (not_lt.mpr h) (hr s hs)) (fun hv => by have := peelLe hv;omega)
  have hd : Nat.dist (finish 11 z) (3^u*(2*u+6)) = 6 := by unfold Nat.dist;omega
  rw [hd] at h4
  have hh := Nat.pow_le_pow_left (by decide : 2 ≤ 3) u
  exact (not_lt.mpr (by rw [Nat.mul_comm (2^u)];exact Nat.mul_le_mul (by omega) hh)) h4

def forestFloor := T (longHorizon+2)

theorem forestFloorSpec : edgeFloor < forestFloor ∧ sixCap forestFloor ≤ T (2*longHorizon+85) := by
  unfold forestFloor
  rw [sixTower,show edgeFloor = T longHorizon from Pstep (U+48)]
  exact ⟨tm (by omega),tm.monotone (by omega)⟩

theorem initialHitCount (gap : ClosureSeparation) (c : ℕ) :
    forestFloor < (hitAbove forestFloor (after 52969 0) c).card :=
  richHits (afterPos 0) (initialRich gap (edgeFloorSpec.1.trans forestFloorSpec.1.le) forestFloorSpec.2) c

end Googology.PFR
