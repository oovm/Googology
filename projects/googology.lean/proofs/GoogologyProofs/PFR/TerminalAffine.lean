module
public import GoogologyProofs.PFR.LastEntry

@[expose] public section

namespace Googology.PFR

/-! ## Exact terminal powers and the affine action of the remaining input -/

theorem fermatAction {q e : ℕ} (hq : q.Prime) (he : q-1 = 2^e) (c : ℕ) :
    finish q c = (e+1)*(c+2^e) := by
  rw [prime hq,he,← pow_mul,power Nat.prime_two,two];ring

theorem affineBlock {q e : ℕ} (hq : q.Prime) (he : q-1 = 2^e) (k z : ℕ) :
    e*(finish q)^[k] z+(e+1)*2^e = (e+1)^k*(e*z+(e+1)*2^e) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',fermatAction hq he,pow_succ',Nat.mul_assoc,← ih];ring

theorem blockIndex {q e : ℕ} (hq : q.Prime) (hl : 2 < q) (he : q-1 = 2^e) :
    ∃ j : ℕ, e = 2^j ∧ (j ≤ 4 ∨ 20 ≤ j) := by
  have hh : (2^e+1).Prime := by rw [show 2^e+1 = q by omega];exact hq
  have ht : e ≠ 0 := by intro h;rw [h,pow_zero] at he;omega
  obtain ⟨j,hj⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hh
  refine ⟨j,hj,?_⟩
  by_cases h : j ≤ 4
  · exact .inl h
  · rw [hj] at hh;exact .inr (testedRange (by omega) hh)

abbrev tailModulus : ℕ := 2^20

theorem oneTailAffine {q : ℕ} (hq : q.Prime) (hd : q ∣ rest)
    {e : ℕ} (he : 8 ≤ e) (hu : q-1 = 2^e) :
    tailModulus ∣ e ∧ 2^1048576 ∣ 2^e := by
  obtain ⟨⟨j,hj,h⟩,hl,_⟩ := linearActual hq hd he hu
  exact ⟨h.symm ▸ pow_dvd_pow 2 hj,pow_dvd_pow 2 hl⟩

/-- The affine offset is divisible by 2^1048576, even if the tail is empty. -/
def TailMap (b A D : ℕ) : Prop :=
  A ≡ 1 [MOD tailModulus] ∧ 1048577^countFactors b ≤ A ∧ 2^1048576 ∣ D ∧
    ∀ c : ℕ, finish b c = A*c+D

theorem affineTail {b : ℕ} (hb : 0 < b) (hd : b ∣ rest) (hs : LinearTail b) :
    ∃ A D : ℕ, TailMap b A D := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hv : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hq := Nat.minFac_dvd b
      obtain ⟨e,he,hu⟩ := hs _ hp hq
      obtain ⟨hm,ht⟩ := oneTailAffine hp (hq.trans hd) he hu
      have hd' := Nat.div_dvd_of_dvd hq
      obtain ⟨a,d,ha,hg,hk,hf⟩ := ih _ (Nat.div_lt_self hb hp.one_lt)
        (Nat.div_pos (Nat.minFac_le hb) hp.pos) (hd'.trans hd)
        (fun q hq' hq'' => hs _ hq' (hq''.trans hd'))
      refine ⟨a*(e+1),a*(e+1)*2^e+d,?_,?_,dvd_add (dvd_mul_of_dvd_right ht _) hk,?_⟩
      · have h : e+1 ≡ 1 [MOD tailModulus] := by
          symm;apply (Nat.modEq_iff_dvd' (by omega)).mpr;simpa using hm
        exact ha.mul h
      · have := (linearActual hp (hq.trans hd) he hu).2.1
        rw [countStep hv,pow_succ];exact Nat.mul_le_mul hg (by omega)
      · intro c;rw [consume hv,hf,fermatAction hp hu];ring
    · rw [show b = 1 by omega]
      refine ⟨1,0,.rfl,by simp [countFactors],dvd_zero _,?_⟩
      intro c;rw [finish,dite_eq_right (by decide),Nat.one_mul,Nat.add_zero]

end Googology.PFR
