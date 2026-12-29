module
public import GoogologyProofs.PFR.Dyadic

@[expose] public section

namespace Googology.PFR

/-! ## The surviving prefix after deletion of any linear divisor -/

abbrev mask32 : ℕ := 4294967295

set_option exponentiation.threshold 1024

theorem restMask : rest ≡ 1598175446 [MOD mask32] := by
  have h : rest ≡ 1567661 [MOD 116396280] := restResidues.1
  have ha : rest ≡ 1598175446 [MOD 255] :=
    (h.of_dvd (by decide : 255 ∣ 116396280)).trans (by decide)
  have hb : rest ≡ 1598175446 [MOD pairMod] := restCombined.trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 255 pairMod)).mp ⟨ha,hb⟩

theorem linearBits {b : ℕ} (hb : 0 < b) (hd : b ∣ rest) (hs : LinearTail b) :
    b ≡ 1 [MOD 2^512] ∧ b ≡ 2^countFactors b [MOD mask32] := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hv : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hq := Nat.minFac_dvd b
      obtain ⟨e,he,hu⟩ := hs _ hp hq
      obtain ⟨⟨j,hj,rfl⟩,he',_⟩ := linearActual hp (dvd_trans hq hd) he hu
      have h1 : b.minFac ≡ 1 [MOD 2^512] := by
        apply (Nat.modEq_iff_dvd' hp.one_lt.le).mpr _ |>.symm
        rw [hu];exact pow_dvd_pow 2 (by omega)
      have h2 : b.minFac ≡ 2 [MOD mask32] := by
        have := hp.two_le
        obtain ⟨u,hw⟩ := (show 32 ∣ 2^j from pow_dvd_pow 2 (by omega : 5 ≤ j))
        rw [show b.minFac = 2^(2^j)+1 by omega,hw,pow_mul]
        have hf := (show 2^32 ≡ 1 [MOD mask32] by decide).pow u
        rw [one_pow] at hf;exact hf.add_right 1
      have hl := Nat.div_pos (Nat.le_of_dvd hb hq) hp.pos
      have hd' := Nat.div_dvd_of_dvd hq
      obtain ⟨ha,hc⟩ := ih _ (Nat.div_lt_self hb hp.one_lt) hl (dvd_trans hd' hd)
        (fun q hq' hq'' => hs _ hq' (dvd_trans hq'' hd'))
      have a := h1.mul ha
      have c := h2.mul hc
      rw [Nat.mul_div_cancel' hq,Nat.one_mul] at a
      rw [Nat.mul_div_cancel' hq,← pow_succ',← countStep hv] at c
      exact ⟨a,c⟩
    · rw [show b = 1 by omega,countFactors,Nat.primeFactorsList_one,List.length_nil,pow_zero]
      exact ⟨.rfl,.rfl⟩

theorem prefixBits {x b : ℕ} (hb : 0 < b) (he : rest = x*b) (hs : LinearTail b) :
    x%2^512 = residue512 ∧ x*2^(countFactors b%32) ≡ 1598175446 [MOD mask32] := by
  obtain ⟨ha,hc⟩ := linearBits hb (by rw [he];exact dvd_mul_left _ _) hs
  have h := ha.mul_left x
  rw [← he,Nat.mul_one] at h
  have hr := ((show 2^32 ≡ 1 [MOD mask32] by decide).pow (countFactors b/32)).mul_left
    (2^(countFactors b%32))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at hr
  have hd := (hc.trans hr).mul_left x
  rw [← he] at hd
  exact ⟨Eq.trans h.symm rest512,hd.symm.trans restMask⟩

/-- Since 2^512 is 1 modulo 2^32-1, the high quotient has a short residue table. -/
def highBits (i : ℕ) : ℕ :=
  (1598175446*2^(32-i)+mask32-residue512%mask32)%mask32

set_option maxHeartbeats 2000000 in
theorem prefixTable {x i : ℕ} (hi : i < 32) (hl : x%2^512 = residue512)
    (hh : x*2^i ≡ 1598175446 [MOD mask32]) :
    (x/2^512)%mask32 = highBits i ∧ residue512 + 66257423*2^512 ≤ x := by
  have hm := hh.mul_right (2^(32-i))
  rw [Nat.mul_assoc,← pow_add, Nat.add_sub_of_le hi.le] at hm
  have he := (show 2^32 ≡ 1 [MOD mask32] by decide).mul_left x
  rw [Nat.mul_one] at he
  have hv := (show 2^512 ≡ 1 [MOD mask32] by decide).mul_right (x/2^512)
  rw [Nat.one_mul] at hv
  have hr := hv.add_left (x%2^512)
  rw [Nat.mod_add_div,hl] at hr
  have ht := hr.symm.trans (he.symm.trans hm)
  have cert : ∀ j : Fin 32, residue512+highBits j.val ≡ 1598175446*2^(32-j.val) [MOD mask32] ∧
      highBits j.val < mask32 ∧ 66257423 ≤ highBits j.val := by decide +kernel
  obtain ⟨hc,hu,ha⟩ := cert ⟨i,hi⟩
  have hd : (x/2^512)%mask32 = highBits i :=
    Eq.trans (Nat.ModEq.add_left_cancel' residue512 (ht.trans hc.symm)) (Nat.mod_eq_of_lt hu)
  have hb := Nat.mod_le (x/2^512) mask32
  rw [hd] at hb
  have ho := Nat.mod_add_div x (2^512)
  rw [hl,Nat.mul_comm] at ho
  exact ⟨hd,(Nat.add_le_add_left (Nat.mul_le_mul_right _ (ha.trans hb)) _).trans_eq ho⟩

theorem prefixBound {x b : ℕ} (hb : 0 < b) (he : rest = x*b) (hs : LinearTail b) :
    (x/2^512)%mask32 = highBits (countFactors b%32) ∧ 2^537 < x := by
  obtain ⟨hl,hh⟩ := prefixBits hb he hs
  obtain ⟨hr,ht⟩ := prefixTable (Nat.mod_lt _ (by decide)) hl hh
  exact ⟨hr,lt_of_lt_of_le (by decide : 2^537 < residue512 + 66257423*2^512) ht⟩

end Googology.PFR
