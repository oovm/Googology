module
public import GoogologyProofs.PFR.ChainBudget
public import Mathlib.NumberTheory.Fermat

@[expose] public section

namespace Googology.PFR

/-! ## Actual height-one factors have large exponents and a fixed residue -/

set_option exponentiation.threshold 600000
set_option maxHeartbeats 4000000

def witnessAt : ℕ → ℕ
  | 5 => 641
  | 6 => 274177
  | 7 => 59649589127497217
  | 8 => 1238926361552897
  | 9 => 2424833
  | 10 => 45592577
  | 11 => 319489
  | 12 => 114689
  | 13 => 2710954639361
  | 14 => 116928085873074369829035993834596371340386703423373313
  | 15 => 1214251009
  | 16 => 825753601
  | 17 => 31065037602817
  | 18 => 13631489
  | 19 => 70525124609
  | _ => 1

theorem testedRange {j : ℕ} (hj : 5 ≤ j) (hp : (2^(2^j)+1).Prime) : 20 ≤ j := by
  have test : ∀ i : Fin 20, 5 ≤ i.val →
      1 < witnessAt i.val ∧ witnessAt i.val < 2^(2^i.val)+1 ∧
        (2^(2^i.val)+1)%witnessAt i.val = 0 := by decide +kernel
  by_contra! h
  obtain ⟨h1,h2,h3⟩ := test ⟨j,h⟩ hj
  exact (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)).elim (ne_of_gt h1) (ne_of_lt h2)

theorem linearActual {q e : ℕ} (hq : q.Prime) (hd : q ∣ rest) (he : 8 ≤ e) (eq : q-1 = 2^e) :
    (∃ j : ℕ, 20 ≤ j ∧ e = 2^j) ∧ 1048576 ≤ e ∧ q%16384 = 1 ∧ q ≡ 2 [MOD pairMod] := by
  have hv : q = 2^e+1 := by have := hq.two_le;omega
  have hp : (2^e+1).Prime := hv ▸ hq
  obtain ⟨j,rfl⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hp
  have h5 : 5 ≤ j := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 4 by omega)
    have hlt := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hh : q < D 1 := by rw [firstFixed];omega
    have hs := smallNonlinear hq hd hh
    have ht : LinearTail q := by
      intro r hr hrd
      rw [← (hq.dvd_iff_eq hr.ne_one).mp hrd]; exact ⟨_,he,eq⟩
    have := belowPrime (smallTail ht) hq (dvd_refl _)
    omega
  have hj := testedRange h5 hp
  have hu : 1048576 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  refine ⟨⟨j,hj,rfl⟩,hu,?_,?_⟩
  · have hm : 16384 ∣ q-1 := by rw [eq];exact pow_dvd_pow 2 (show 14 ≤ 2^j by omega)
    have := hq.two_le;omega
  · obtain ⟨v,hv'⟩ := (show 32 ∣ 2^j from pow_dvd_pow 2 h5)
    rw [hv,hv',pow_mul]
    have hpw := (show 2^32 ≡ 1 [MOD pairMod] by decide).pow v
    rw [one_pow] at hpw
    exact hpw.add_right 1

end Googology.PFR
