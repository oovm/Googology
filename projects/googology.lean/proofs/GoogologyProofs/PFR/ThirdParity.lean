module
public import GoogologyProofs.PFR.OddCriterion

@[expose] public section

namespace Googology.PFR

/-! ## Reading the parity of the third round from the terminal block -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem thirdOddIff : after 52969 2 % 2 = 1 ↔
    (after 52969 1).factorization 2 % 2 = 0 ∧ ClearInput (after 52969 1) := by
  have h : 0 < after 52969 1 := by
    rw [second130];exact lt_of_lt_of_le (by decide : 0 < 130) (noDecrease rest 130 restPos)
  change finish (after 52969 1) 1 % 2 = 1 ↔ _
  rw [oddCriterion _ _ h];exact and_congr_left' (by omega)

theorem thirdFromThree (hd : 3 ∣ after 52969 1) : after 52969 2 % 2 = 0 := by
  by_contra! h
  have hh := (thirdOddIff.mp (by omega)).2 3 Nat.prime_three hd (by decide)
  have := (clearNode.mp hh).1
  rw [show 3-1 = 2 by rfl,Nat.prime_two.factorization_self] at this;omega

theorem peelFour {n : ℕ} (hn : 0 < n) (c : ℕ) : finish (4*n) c = finish n (c+2) := by
  rw [show 4 = 2^2 by rfl,joined (Nat.two_pow_pos _) hn (q:=2)
    (fun _ hp hd => Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd))
    (fun _ hp _ => hp.two_le),power Nat.prime_two,two]

theorem thirdFromSignal (hs : tailModulus ∣ after 52969 1 + 4) :
    (∃ n : ℕ, after 52969 1 = 4*n ∧ n%262144 = 262143) ∧ after 52969 2 % 2 = 0 := by
  unfold tailModulus at hs
  let n := after 52969 1 / 4
  have he : after 52969 1 = 4*n := by unfold n;omega
  have ht : n%262144 = 262143 := by omega
  refine ⟨⟨n,he,ht⟩,?_⟩
  change finish (after 52969 1) 1 % 2 = 0
  rw [he,peelFour (by omega)];exact residueEven (by omega) _

theorem oddIndexThree {j : ℕ} (h : j%2 = 1) : 3 ∣ 2^j+1 := by
  have h2 : 2^j % 3 = 2 := by
    rw [show j = 2*(j/2)+1 by omega,Nat.pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show 2^2%3 = 1 by decide,one_pow]
    decide
  omega

theorem lastTailDivisor {b : ℕ} (hb : 1 < b) (hd : b ∣ rest) (hs : LinearTail b) (c : ℕ) :
    ∃ r j : ℕ, r.Prime ∧ r ∣ b ∧ (∀ s : ℕ, s.Prime → s ∣ b → s ≤ r) ∧
      20 ≤ j ∧ r-1 = 2^(2^j) ∧ 2^j+1 ∣ finish b c := by
  obtain ⟨u,r,hu,hr,hb',hl⟩ := largestSplit hb
  have h : r ∣ b := by rw [hb'];exact dvd_mul_left _ _
  obtain ⟨e,he,he'⟩ := hs _ hr h
  obtain ⟨j,hj,hj'⟩ := (linearActual hr (h.trans hd) he he').1
  refine ⟨r,j,hr,h,hl,hj,by rw [← hj',he'],?_⟩
  have hm := lastPower hu hr hb' hl 1 c
  rw [pow_one,pow_one,Function.iterate_one] at hm
  rw [hm,fermatAction hr he',hj'];exact dvd_mul_right _ _

theorem pairAtEnd {q e k : ℕ} (hq : q.Prime) (he : q-1 = 2^e) (hk : 2 ≤ k) (z : ℕ) :
    ∃ u : ℕ, (finish q)^[k] z = (e+1)*((e+1)*u+2^e) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,Function.iterate_succ_apply',Function.iterate_succ_apply']
  rw [fermatAction hq he,fermatAction hq he];exact ⟨_,rfl⟩

theorem secondEndCases :
    tailModulus ∣ after 52969 1 + 4 ∨
    (∃ j : ℕ, 20 ≤ j ∧ 2^j+1 ∣ after 52969 1) ∨
    ∃ e j u : ℕ, e = 2^j ∧ 1 ≤ j ∧ (j ≤ 4 ∨ 20 ≤ j) ∧
      after 52969 1 = (e+1)*((e+1)*u+2^e) := by
  obtain ⟨x,b,p,q,e,k,z,a,d,h⟩ := terminalExists
  by_cases h3 : q = 3
  · subst q;exact .inl (terminalThree h)
  have hi := (terminalEquation h).1
  obtain ⟨_,hb,he,hs,_,_,_,_,_,hq,hl,_,he',hk,_,hy,_,hr,_⟩ := h
  right;rw [hr]
  by_cases hv : 1 < b
  · obtain ⟨_,j,_,_,_,hj,_,hd⟩ := lastTailDivisor hv (by rw [he];exact dvd_mul_left _ _) hs (finish x 130)
    exact .inl ⟨j,hj,hd⟩
  rw [show b = 1 by omega,finish.eq_1 1,dite_eq_right (by decide),hy]
  obtain ⟨j,hj,hh⟩ := hi
  obtain ⟨u,hu⟩ := pairAtEnd hq he' ((by decide : 2 ≤ 2^528).trans hk.le) z
  refine .inr ⟨e,j,u,hj,?_,hh,hu⟩
  by_contra! hj0
  rw [show j = 0 by omega,pow_zero] at hj
  rw [hj,pow_one] at he';omega

theorem thirdOddDivisor (h : after 52969 2 % 2 = 1) :
    ∃ j : ℕ, 2 ≤ j ∧ j%2 = 0 ∧ (j ≤ 4 ∨ 20 ≤ j) ∧
      2^j+1 ∣ after 52969 1 ∧ ClearInput (2^j+1) := by
  have key (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 4 ∨ 20 ≤ j) (hd : 2^j+1 ∣ after 52969 1) :
      2 ≤ j ∧ j%2 = 0 ∧ (j ≤ 4 ∨ 20 ≤ j) ∧
      2^j+1 ∣ after 52969 1 ∧ ClearInput (2^j+1) := by
    have h0 : j%2 ≠ 1 := fun hv => by
      have := thirdFromThree ((oddIndexThree hv).trans hd);omega
    exact ⟨by omega,by omega,hu,hd,fun p hp hv => (thirdOddIff.mp h).2 _ hp (hv.trans hd)⟩
  rcases secondEndCases with hs|⟨j,hj,hd⟩|⟨e,j,u,rfl,hj,hu,he⟩
  · have := (thirdFromSignal hs).2;omega
  · exact ⟨j,key j (by omega) (.inr hj) hd⟩
  · exact ⟨j,key j hj hu (by rw [he];exact dvd_mul_right _ _)⟩

end Googology.PFR
