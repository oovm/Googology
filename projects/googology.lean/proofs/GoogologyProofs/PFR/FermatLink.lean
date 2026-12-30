module
public import GoogologyProofs.PFR.SlopeTwoPart

@[expose] public section

namespace Googology.PFR

/-! ## Only an exact pair of Fermat primes can survive a large terminal linear action -/

set_option maxRecDepth 4096

theorem oddFermatPower {a k : ℕ} (hk : Odd k) :
    (FermatAt a)^k ≡ FermatAt a [MOD 2^(2^a+1)] := by
  let x := 2^(2^a)
  have hx : 2 ∣ x := dvd_pow_self 2 (Nat.two_pow_pos _).ne'
  have h : (FermatAt a)^2 ≡ 1 [MOD 2^(2^a+1)] := by
    have hh : x*2 ∣ x*(x+2) := Nat.mul_dvd_mul_left _ (dvd_add hx (dvd_refl 2))
    rw [pow_succ]
    change (x+1)^2 ≡ 1 [MOD x*2]
    rw [show (x+1)^2 = x*(x+2)+1 by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr hh).add_right 1
  obtain ⟨v,rfl⟩ := hk
  rw [pow_succ (FermatAt a),pow_mul (FermatAt a)]
  simpa only [one_pow,one_mul] using (h.pow v).mul_right (FermatAt a)

theorem noFermatPower {a j k : ℕ} (ha : 0 < a) (he : 2^j+1 = (FermatAt a)^k) : j ≤ 2^a := by
  have ho : Odd k := by
    apply Nat.odd_iff.mpr
    by_contra! h
    obtain ⟨r,hr⟩ : 2 ∣ k := by omega
    have hm : ((FermatAt a)^2)%3 = 1 := by
      obtain ⟨s,hs⟩ : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
      have h : 2^(2^a) ≡ 1 [MOD 3] := by
        rw [hs,pow_mul];simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow s
      unfold FermatAt
      exact (h.add_right 1).pow 2
    have hc : 2^j+1 ≡ 1 [MOD 3] := by rw [he,hr,pow_mul];simpa using (show (FermatAt a)^2 ≡ 1 [MOD 3] from hm).pow r
    have hv : 3 ∣ 2^j := by change (2^j+1)%3 = 1%3 at hc;omega
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hv)
  by_contra! hj
  have h := oddFermatPower (a:=a) ho
  rw [← he] at h
  have hd := pow_dvd_pow 2 (show 2^a+1 ≤ j by omega)
  have heq := ((Nat.modEq_zero_iff_dvd.mpr hd).add_right 1).symm.trans h
  unfold FermatAt at heq
  have hm : 2^(2^a+1) ∣ 2^(2^a) := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 heq.symm)
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hm;omega

def FermatLink (B p y : ℕ) : Prop :=
  ∃ a : ℕ, B < 2^a ∧ p = FermatAt (2^a) ∧ (FermatAt a).Prime ∧ FermatAt a ∣ y

theorem linearLink (sep : VariableSeparation) {B p c : ℕ} (hb : 257 ≤ B) (hp : p.Prime)
    (hu : sixCap B < p) (hl : ¬ Tall 1 (p-1)) (hs : LowAbove B (finish p c)) :
    FermatLink B p (finish p c) := by
  have hB := capOrder B
  obtain ⟨j,hp'⟩ := fermatShape hp (by omega) hl
  have he : p-1 = 2^(2^j) := by rw [hp',FermatAt,Nat.add_sub_cancel]
  have hd : 2^j+1 ∣ finish p c := by rw [fermatAction hp he];exact dvd_mul_right _ _
  have hn : ¬ Supported (E B) (2^j+1) := by
    intro h
    have := doubleExp B
    have hj := largeSlopeIndex sep (by omega) h
    have hv : 2^j < fourCap B := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans_lt (exp_m hj)
    have hw : 2^(2^j) < E (fourCap B) := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans_lt (exp_m hv)
    have := doubleExp (E (fourCap B));unfold sixCap at hu;omega
  have hj : 0 < j := by
    by_contra! h;rw [show j = 0 by omega,pow_zero] at he;omega
  obtain ⟨a,d,ho,he'⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hf (r : ℕ) (hr : r.Prime) (hrd : r ∣ 2^j+1) (hrb : B < r) : r = FermatAt a := by
    obtain ⟨b,rfl⟩ := fermatShape hr (by omega) (hs r hr (hrd.trans hd) hrb)
    rw [he'] at hrd
    rw [fermatOfSlope ho hr hrd]
  have hBa : B < 2^a := by
    by_contra! h
    apply hn
    intro r hr hrd
    have := doubleExp B
    by_cases ht : B < r
    · rw [hf r hr hrd ht,FermatAt]
      have hm : 2^(2^a) ≤ 2^B := Nat.pow_le_pow_right (by decide) h
      have hv : 2^B < E B := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    · omega
  have ha (r : ℕ) (hr : r.Prime) (hrd : r ∣ 2^j+1) : r = FermatAt a := by
    apply hf r hr hrd
    rw [he'] at hrd
    have hv := orderTwoPart ho hr hrd
    rw [pow_succ] at hv
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hv;omega
  have hpw := Nat.eq_prime_pow_of_unique_prime_dvd (n:=2^j+1) (p:=FermatAt a) (Nat.succ_ne_zero _) (fun {r} => ha r)
  have hle := noFermatPower (a:=a) (by by_contra! h;rw [show a = 0 by omega,pow_zero] at hBa;omega) hpw
  have hge : 2^a ≤ j := by rw [he'];exact Nat.le_mul_of_pos_right _ (show 0 < d by have := Nat.odd_iff.mp ho;omega)
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show 2^j+1 ≠ 1 by have := Nat.two_pow_pos j;omega)
  exact ⟨a,hBa,by rw [hp',show j = 2^a by omega],ha r hr hrd ▸ hr,ha r hr hrd ▸ (hrd.trans hd)⟩

end Googology.PFR
