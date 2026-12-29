module
public import GoogologyProofs.PFR.FourthInverse

@[expose] public section

namespace Googology.PFR

/-! ## The prefix immediately before a final 257 -/

theorem bigExponent {y w : ℕ} (hy : 0 < y) (he : y+256 = 2^w) (hb : BinaryValue (w+4)) :
    12 ≤ w ∧ 4 ∣ w ∧ 256 ∣ y := by
  have h9 : 9 ≤ w := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ 8);omega
  obtain ⟨k,hk⟩ := hb
  have h4 : 4 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 3);omega
  have h16 : 16 ∣ 2^k := pow_dvd_pow 2 h4
  have h256 : 256 ∣ 2^w := pow_dvd_pow 2 (by omega : 8 ≤ w)
  omega

theorem noDoubleSeventeen {y w : ℕ} (hb : BinaryValue (w+4))
    (he : finish 17 (finish 17 y)+256 = 2^w) : False := by
  rw [action17,action17] at he
  have hm : 2^w%25 = 11 := by omega
  rw [reduceTwoPeriod (by decide : 1 < 25) (by decide : 2^20%25 = 1)] at hm
  have ht : ∀ r : Fin 20, 2^r.val%25 = 11 → r.val = 16 := by decide
  have h := ht ⟨_,Nat.mod_lt w (by decide : 0 < 20)⟩ hm
  change w%20 = 16 at h
  exact binaryForbidden (n:=w+4) ⟨5,by decide,by decide,by omega⟩ hb

theorem affineBelow257 {q e : ℕ} (hq : q.Prime) (hl : 2 < q) (hu : q < 257)
    (he : q-1 = 2^e) : q = 3 ∨ q = 5 ∨ q = 17 := by
  obtain ⟨j,hj,_⟩ := blockIndex hq hl he
  have he' : e < 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh;omega
  have hj' : j < 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh;omega
  rw [hj] at he
  interval_cases j <;> norm_num at he <;> omega

theorem threeTailMod {k z : ℕ} (hk : 3 ≤ k) : (finish 3)^[k] z % 8 = 4 := by
  have h := three k z
  have : 8 ∣ (z+4)*2^k := dvd_mul_of_dvd_right (pow_dvd_pow 2 hk) _
  omega

theorem lastBeforeBig {p w c : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hu : p < 257)
    (hc : 0 < c) (hb : BinaryValue (w+4)) (he : finish p c+256 = 2^w) :
    p = 17 ∨ p = 5 ∨ ∃ k z : ℕ, c+(p-1) ≤ k ∧ k ≤ z ∧
      finish p c = (finish 5)^[k] z ∧ 2^w = (z+6)*3^k+250 := by
  have hv := (bigExponent (hc.trans_le (noDecrease _ _ hp.pos)) he hb).2.2
  by_cases ht : Tall 1 (p-1)
  · obtain ⟨q,e,k,z,hq,h1,h2,h3,h4,h5,hy⟩ := descendLast hp ht c
    rcases affineBelow257 hq h1 (by omega) h3 with rfl|rfl|rfl
    · rw [hy] at hv;have := threeTailMod (z:=z) (by omega : 3 ≤ k);omega
    · right;right;exact ⟨k,z,h4,h5,hy,by have := five k z;omega⟩
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
      rw [hy,hi,Nat.add_comm 2 i,Function.iterate_succ_apply',Function.iterate_succ_apply'] at he
      exact False.elim (noDoubleSeventeen hb he)
  · obtain ⟨e,he'⟩ := binaryOnly (p-1) (by omega) ht
    rcases affineBelow257 hp (by omega) hu he' with h|h|h
    · omega
    · exact .inr (.inl h)
    · exact .inl h

end Googology.PFR
