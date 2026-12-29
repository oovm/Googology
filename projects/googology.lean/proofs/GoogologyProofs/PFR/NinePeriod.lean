module
public import GoogologyProofs.PFR.NineResidue

@[expose] public section

namespace Googology.PFR

/-! ## Two small finite periods and the nine branch of the actual feedback -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem reduceTwoPeriod {m k : ℕ} (hm : 1 < m) (hk : 2^k%m = 1) (a : ℕ) :
    2^a%m = 2^(a%k)%m := by
  calc
    _ = (2^(a%k)*(2^k)^(a/k))%m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (2^k),hk,one_pow,Nat.mod_eq_of_lt hm,
      Nat.mul_one,Nat.mod_mod]

theorem secondNineExponent {v : ℕ} (he : after 52969 1 = 2^v*9) : v%486 = 248 := by
  have h := secondNine729 he
  rw [reduceTwoPeriod (by decide : 1 < 729) (by decide : 2^486%729 = 1)] at h
  have ht : ∀ r : Fin 486, 2^r.val%729 = 697 → r.val = 248 := by decide +kernel
  exact ht ⟨_,Nat.mod_lt v (by decide : 0 < 486)⟩ h

theorem fourthNineImpossible {v w d : ℕ} (he : after 52969 1 = 2^v*9)
    (hs : BinarySource w d) (hy : after 52969 2 = 2^w*d) : False := by
  have hv := secondNineExponent he
  have hf : 4*(v+4) = 2^w*d := by
    change finish (after 52969 1) 1 = _ at hy
    rw [he,binaryPrefix _ _ _ (by decide),show 9 = 3^2 by rfl,power Nat.prime_three] at hy
    have := three 2 (1+v);omega
  have hm : 9 ∣ d := oddDivisorCancel (v:=w) (by decide) (by rw [← hf];omega)
  have hd := sourceDigits hs
  rw [show d = 9 by omega] at hs hf
  have hw : 2^w%27 = 4 := by omega
  rw [reduceTwoPeriod (by decide : 1 < 27) (by decide : 2^18%27 = 1)] at hw
  have ht : ∀ r : Fin 18, 2^r.val%27 = 4 → r.val = 2 := by decide
  have hr := ht ⟨_,Nat.mod_lt w (by decide : 0 < 18)⟩ hw
  change w%18 = 2 at hr
  exact sourceNineMod hs (by omega)

end Googology.PFR
