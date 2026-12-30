module
public import GoogologyProofs.PFR.FermatLink

@[expose] public section

namespace Googology.PFR

/-! ## The arithmetic condition on the large primes and the integer gap it entails -/

set_option maxRecDepth 4096

def LargeSet (B y : ℕ) : Finset ℕ := y.primeFactors.filter (fun p => B < p)

def WideEdge (B y : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ p ∣ y ∧ B < p ∧ q.Prime ∧ q ∣ p-1 ∧ B < q

def RaisedPrime (B y : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ B < p ∧ Tall 1 (p-1)

def ManyFermat (B y : ℕ) : Prop :=
  B < (LargeSet B y).card ∧ ∀ p ∈ LargeSet B y, ∃ a : ℕ, p = FermatAt a

theorem lowWithoutRaised {B y : ℕ} (h : ¬ RaisedPrime B y) : LowAbove B y :=
  fun p hp hd hb ht => h ⟨p,hp,hd,hb,ht⟩

theorem lowMany {B y : ℕ} (hb : 257 ≤ B) (hl : LowAbove B y) (hn : B < (LargeSet B y).card) :
    ManyFermat B y := by
  refine ⟨hn,?_⟩
  intro p hp
  obtain ⟨hp',hpB⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp'
  exact fermatShape hpr (by omega) (hl _ hpr hd hpB)

theorem noEdgeOfLow {B y : ℕ} (hb : 257 ≤ B) (hl : LowAbove B y) : ¬ WideEdge B y := by
  rintro ⟨p,q,hp,hd,hb',hq,hd',hb''⟩
  exact hl p hp hd hb' ⟨q,hq,hd',show 1 < q-1 by omega⟩

/-- Integer consequence of Matveev's estimate, proved in the paper. -/
def SparseSeparation : Prop :=
  ∀ B u m x y : ℕ, 257 ≤ B → sixCap B ≤ u → 0 < m → ShortSlopes u m → m ≤ 2^(u*u) →
    u ≤ x → x ≤ u*u+2*u → 0 < y → (LargeSet B y).card ≤ B → ¬ WideEdge B y →
    (∀ w : ℕ, 0 < w → w ≤ y → (LowAbove B y → ∃ v : ℕ, w ∣ 2^v*y) → w ≠ m*x) →
    2*u*m < 2^u*Nat.dist y (m*x)

theorem generatedMany (gap : SparseSeparation) {B n t : ℕ} (hb : 257 ≤ B)
    (ht : sixCap B ≤ t) (hn : n ≤ t) (hpos : 0 < n) (hh : Tall 1 n)
    (hl : LowAbove B (finish (n^t) t)) : ManyFermat B (finish (n^t) t) := by
  obtain ⟨u,m,x,hu,hm,hs,hM,hx,hx',hmi,_,hw⟩ := sparseDescent (Q:=t) le_rfl hn hpos hh
    (fun _ _ hd => (Nat.le_of_dvd hpos hd).trans hn)
  apply lowMany hb hl
  by_contra! h
  have hy := (Nat.lt_of_lt_of_le (hpos.trans_le hn) (noDecrease _ t (Nat.pow_pos (n:=t) hpos)))
  have hne (w : ℕ) (_ : 0 < w) (hle : w ≤ finish (n^t) t)
      (hd : LowAbove B (finish (n^t) t) → ∃ v : ℕ, w ∣ 2^v*finish (n^t) t) : w ≠ m*x := by
    obtain ⟨_,hv⟩ := hd hl
    exact missAfterRemoval hmi hle hv
  have h1 := gap B u m x _ hb (ht.trans hu) hm hs (hM.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left u (hn.trans hu)))) hx (by omega)
    hy h (noEdgeOfLow hb hl) hne
  exact (not_lt.mpr ((movingScale hw).trans (Nat.mul_le_mul_right m (by omega)))) h1

theorem firstEdgeOrMany (gap : SparseSeparation) {B : ℕ} (hb : 257 ≤ B)
    (ht : sixCap B ≤ T (2*longHorizon+85)) :
    WideEdge B (after 52969 0) ∨ B < (LargeSet B (after 52969 0)).card := by
  change WideEdge B (finish 52969 0) ∨ B < (LargeSet B (finish 52969 0)).card
  obtain ⟨z,hz,he⟩ := lastEleven
  rw [he]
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
    (by omega) (by omega) (by unfold u at huB;omega) h.2 h.1 (fun w _ hw _ => by omega)
  have hd : Nat.dist (finish 11 z) (3^u*(2*u+6)) = 6 := by unfold Nat.dist;omega
  rw [hd] at h4
  have hh := Nat.pow_le_pow_left (by decide : 2 ≤ 3) u
  exact (not_lt.mpr (by rw [Nat.mul_comm (2^u)];exact Nat.mul_le_mul (by omega) hh)) h4

end Googology.PFR
