module
public import GoogologyProofs.PFR.ParentBlock

@[expose] public section

namespace Googology.PFR

/-! ## A parent of a terminal five cannot also supply a three in the first row -/

theorem fiveLengthBound {k t z a : ℕ} (ht : 16 ≤ t) (hk : t ≤ k)
    (he : 2^a*3*5 = (finish 5)^[k] z) : t ≤ a := by
  have hh := five k z;rw [← he] at hh
  have hv : 4*2^t ≤ 3^t := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
    rw [hr,pow_add,pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have h2 := Nat.mul_le_mul_right (3^k) (show 6 ≤ z+6 by omega)
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
  have := Nat.two_pow_pos a
  omega

theorem fiveParentPure {a t j m : ℕ} (ht : 16 ≤ t) (hj : 1 ≤ j)
    (hm : 0 < m) (hu : m*5^j ≤ t) (hl : ∀ r : ℕ, r.Prime → r ∣ m → r < 5)
    (he : 2^a*3*5 = (finish 5)^[j*t] (finish (m^t) t)) : ∃ i : ℕ, m = 2^i := by
  have hk : t ≤ j*t := Nat.le_mul_of_pos_left _ hj
  have ha := fiveLengthBound ht hk he
  have hv : j*t ≤ t*t := Nat.mul_le_mul_right t
    ((show j < 5^j from Nat.lt_pow_self (by decide)).le.trans ((Nat.le_mul_of_pos_left _ hm).trans hu))
  obtain ⟨i,l,h⟩ := twoThreeShape hm (fun r hr h => by have := hl _ hr h;have := hr.eq_two_or_odd;omega)
  by_cases h0 : l = 0
  · exact ⟨i,by rw [h,h0,pow_zero,Nat.mul_one]⟩
  have hz : 2^t ∣ finish (m^t) t+4 := by
    rw [h,Nat.mul_pow,← pow_mul 3,joined (a:=(2^i)^t) (b:=3^(l*t)) (Nat.pow_pos (Nat.two_pow_pos i))
      (Nat.pow_pos Nat.prime_three.pos) (q:=3) (fun r hr hd =>
        (Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hd))).trans (by decide))
      (fun _ hr hd => ((Nat.prime_three.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)).le),
      power Nat.prime_three,three]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_mul_of_pos_left t (by omega : 0 < l))) _
  have hn : 2^t ∣ 2^a*3*5 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _) _
  exact False.elim (noSharedThreeFive ht hk hv hz hn he)

set_option maxRecDepth 1024 in
theorem selectFiveParent {a d u s q e k z : ℕ} (he : TopEquation a 1 d u s)
    (hr : 3 ≤ a) (hq : q.Prime) (hq' : q-1 = 2^e) (hl : 2 < q)
    (hk : 16 ≤ k) (hs : SmallSupport ((finish q)^[k] z))
    (hn : 2^a*3*5 = (finish q)^[k] z) : q = 5 := by
  have hd : (e+1)^3 ∣ e*(2^a*3*5)+(e+1)*2^e := by
    rw [hn,affineBlock hq hq'];exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 3 ≤ k)) _
  have hv := smallBlockIndex hq hl hq' (by omega : 1 ≤ k) hs
  have h8 : 8 ∣ 2^a := pow_dvd_pow 2 hr
  clear hn hs hq
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · have h0 : 8 ∣ 2^a*3*5 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h8 _) _
    change 8 ∣ 1*(2^a*3*5)+4 at hd
    omega
  · clear hd;omega
  · have h25 : 25 ∣ 2^a*3+4 := by
      change 125 ∣ 4*(2^a*3*5)+80 at hd
      rw [show 4*(2^a*3*5)+80 = 5*(4*(2^a*3+4)) by ring] at hd
      exact (by decide : Nat.Coprime 25 4).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp (show 5*25 ∣ _ from hd))
    have h := topSeventeenRows he (by rw [pow_one];exact h25)
    simp [SeventeenRow] at h
  · have hh : 9 ∣ 8*(2^a*3*5) := (Nat.dvd_add_left (dvd_mul_right 9 (2^8))).mp
      ((by decide : 9 ∣ 9^3).trans hd)
    rw [show 8*(2^a*3*5) = 3*(40*2^a) by ring] at hh
    have hv : 3 ∣ 40*2^a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hh
    have ht := (by decide : Nat.Coprime 3 40).dvd_of_dvd_mul_left hv
    exact False.elim ((by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht))
  · have hh : 17 ∣ 16*(2^a*3*5) := (Nat.dvd_add_left (dvd_mul_right 17 (2^16))).mp
      ((by decide : 17 ∣ 17^3).trans hd)
    rw [show 16*(2^a*3*5) = 240*2^a by ring] at hh
    have ht := (by decide : Nat.Coprime 17 240).dvd_of_dvd_mul_left hh
    exact False.elim ((by decide : ¬ 17 ∣ 2) ((by decide : Nat.Prime 17).dvd_of_dvd_pow ht))

end Googology.PFR
