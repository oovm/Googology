module
public import GoogologyProofs.PFR.ReturnFilter
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace Googology.PFR

/-! ## An integer separation estimate with a variable support bound -/

def Supported (B n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B

theorem supportUp {B C n : ℕ} (h : Supported B n) (hb : B ≤ C) : Supported C n :=
  fun p hp hd => (h p hp hd).trans hb

theorem supportTimes {B m n : ℕ} (hm : Supported B m) (hn : Supported B n) :
    Supported B (m*n) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)

theorem supportPower {B m : ℕ} (hm : 0 < m) (hb : m ≤ B) (k : ℕ) : Supported B (m^k) :=
  fun _ hp hd => (Nat.le_of_dvd hm (hp.dvd_of_dvd_pow hd)).trans hb

/-- External input proved in the paper from Matveev's Corollary 2.3. -/
def VariableSeparation : Prop :=
  ∀ B u m x y : ℕ, 257 ≤ B → E (E B) ≤ u →
    0 < m → Supported B m → m ≤ 2^(u*u) → 2 ≤ x → x ≤ u*u+u →
    0 < y → Supported B y → y ≠ m*x → u*m < 2^u*Nat.dist y (m*x)

theorem largeSlopeIndex (sep : VariableSeparation) {B j : ℕ} (hb : 257 ≤ B)
    (hs : Supported B (2^j+1)) : j < E (E B) := by
  by_contra! hj
  have := doubleExp B;have := doubleExp (E B)
  let m := 2^(j-1)
  have hm : 0 < m := Nat.two_pow_pos _
  have he : 2^j = m*2 := by unfold m;rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hl : m ≤ 2^(j*j) := Nat.pow_le_pow_right (by decide)
    ((Nat.sub_le j 1).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hd := sep B j m 2 (2^j+1) hb hj hm (supportPower (by decide) (by omega) _) hl
    (by decide) (by omega) (by omega) hs (by omega)
  have hh : Nat.dist (2^j+1) (m*2) = 1 := by unfold Nat.dist;omega
  rw [hh,Nat.mul_one,he,Nat.mul_comm m] at hd
  exact (not_lt.mpr (Nat.mul_le_mul_right m (by omega : 2 ≤ j))) hd

theorem lastLinearCap (sep : VariableSeparation) {B q e : ℕ} (hb : 257 ≤ B)
    (hq : q.Prime) (hl : 2 < q) (he : q-1 = 2^e) {z : ℕ} (hs : Supported B (finish q z)) :
    q ≤ E (E (E (E B))) := by
  obtain ⟨j,rfl,_⟩ := blockIndex hq hl he
  have hh : Supported B (2^j+1) := by
    rw [fermatAction hq he] at hs
    exact fun r hr hd => hs _ hr (dvd_mul_of_dvd_left hd _)
  have hj := largeSlopeIndex sep hb hh
  have aux (k : ℕ) : 2^k ≤ E k := Nat.pow_le_pow_left (by decide) k
  have hi : 2^j < E (E (E B)) := (aux j).trans_lt (exp_m hj)
  have ht : 2^(2^j) < E (E (E (E B))) := (aux _).trans_lt (exp_m hi)
  omega

end Googology.PFR
