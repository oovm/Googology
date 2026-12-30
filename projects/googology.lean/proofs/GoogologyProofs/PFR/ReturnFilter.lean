module
public import GoogologyProofs.PFR.SlopeCap

@[expose] public section

namespace Googology.PFR

/-! ## Any actual binary return forces an empty original tail and a known terminal slope -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem returnSupport (hb : BinaryValue (after 52969 3)) : SmallSupport (after 52969 1) := by
  change BinaryValue (finish (finish (after 52969 1) 1) 1) at hb
  exact returnBound (afterPos 1) (afterPos 2) hb

theorem emptyLinearEnd {b : ℕ} (hp : 0 < b) (hd : b ∣ rest) (ht : LinearTail b)
    {c : ℕ} (hs : SmallSupport (finish b c)) : b = 1 := by
  by_contra! h
  obtain ⟨_,j,_,_,_,hj,_,hw⟩ := lastTailDivisor (by omega) hd ht c
  have := slopeCap (j:=j) (by omega) (supportDiv hs hw);omega

theorem smallBlockIndex {q e k z : ℕ} (hq : q.Prime) (hl : 2 < q) (he : q-1 = 2^e)
    (hk : 1 ≤ k) (hs : SmallSupport ((finish q)^[k] z)) :
    e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 ∨ e = 16 := by
  obtain ⟨j,hj,h⟩ := blockIndex hq hl he
  have hd : 2^j+1 ∣ (finish q)^[k] z := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
    rw [hi,Nat.add_comm 1 i,Function.iterate_succ_apply',fermatAction hq he,hj];exact dvd_mul_right _ _
  have h4 : j ≤ 4 := by
    rcases h with h|h
    · exact h
    · have := slopeCap (j:=j) (by omega) (supportDiv hs hd);omega
  interval_cases j <;> norm_num at hj <;> omega

theorem supportedTerminal (hs : SmallSupport (after 52969 1)) :
    ∃ q e k z : ℕ, q.Prime ∧ 2 < q ∧ q-1 = 2^e ∧ 2^528 < k ∧ k ≤ z ∧
      (e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 8 ∨ e = 16) ∧ after 52969 1 = (finish q)^[k] z := by
  obtain ⟨x,b,p,q,e,k,z,_,_,_,hb,hr,ht,_,_,_,_,_,hq,hl,_,he,hk,hz,hy,_,hc,_⟩ := terminalExists
  rw [hc] at hs
  have h1 := emptyLinearEnd hb (by rw [hr];exact dvd_mul_left _ _) ht hs
  rw [h1,finish.eq_1 1,dite_eq_right (by decide),hy] at hc hs
  exact ⟨q,e,k,z,hq,hl,he,hk,hz,smallBlockIndex hq hl he (by omega) hs,hc⟩

/-- Each condition is a genuine residue of the final block, without an affine suffix. -/
def EndFilter (n : ℕ) : Prop :=
  2^20 ∣ n+4 ∨ 3^4 ∣ n+6 ∨ 5^3 ∣ n+20 ∨ 9^3 ∣ n+288 ∨ 17^3 ∣ n+69632

theorem returnFilter (hs : SmallSupport (after 52969 1)) : EndFilter (after 52969 1) := by
  obtain ⟨q,e,k,z,hq,_,he,hk,_,hv,hf⟩ := supportedTerminal hs
  rw [hf]
  have h := affineBlock hq he k z
  have hd : (e+1)^20 ∣ e*(finish q)^[k] z+(e+1)*2^e := by
    rw [h];exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 20 ≤ k)) _
  generalize (finish q)^[k] z = y at hd ⊢
  clear h
  unfold EndFilter
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · left;rw [Nat.one_mul] at hd;exact hd
  · right;left
    rw [show 2*y+(2+1)*2^2 = 2*(y+6) by ring] at hd
    exact (by decide : Nat.Coprime (3^4) 2).dvd_of_dvd_mul_left ((pow_dvd_pow 3 (by decide : 4 ≤ 20)).trans hd)
  · right;right;left
    rw [show 4*y+(4+1)*2^4 = 4*(y+20) by ring] at hd
    exact (by decide : Nat.Coprime (5^3) 4).dvd_of_dvd_mul_left ((pow_dvd_pow 5 (by decide : 3 ≤ 20)).trans hd)
  · right;right;right;left
    rw [show 8*y+(8+1)*2^8 = 8*(y+288) by ring] at hd
    exact (by decide : Nat.Coprime (9^3) 8).dvd_of_dvd_mul_left ((pow_dvd_pow 9 (by decide : 3 ≤ 20)).trans hd)
  · right;right;right;right
    rw [show 16*y+(16+1)*2^16 = 16*(y+69632) by ring] at hd
    exact (by decide : Nat.Coprime (17^3) 16).dvd_of_dvd_mul_left ((pow_dvd_pow 17 (by decide : 3 ≤ 20)).trans hd)

end Googology.PFR
