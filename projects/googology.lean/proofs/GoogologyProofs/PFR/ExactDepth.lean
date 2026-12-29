module
public import GoogologyProofs.PFR.PrefixBits

@[expose] public section

namespace Googology.PFR

/-! ## Sharp precision of the first feedback, including the first failed bit -/

abbrev lastDepth := orbit (U+45)+22

theorem elevenReflect {k x y : ℕ} (h : x ≡ y [MOD 2^k])
    (hf : finish 11 x ≡ finish 11 y [MOD 2^(k+2)]) : x ≡ y [MOD 2^(k+1)] := by
  have he := extraExponent k (x+10)
  rw [show (x+10)%2^k = (y+10)%2^k from h.add_right 10] at he
  have hs := he.trans (extraExponent k (y+10)).symm
  have ht := hf.add_right 6
  rw [eleven,eleven,show 2*(x+10)+6 = 2*(x+13) by omega,
    show 2*(y+10)+6 = 2*(y+13) by omega,Nat.mul_assoc,Nat.mul_assoc 2 (y+13),
    pow_succ' 2 (k+1)] at ht
  have hv := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) ht
  have hw := hv.trans (hs.symm.mul_left (y+13))
  have hc : Nat.Coprime (2^(k+1)) (3^(x+10)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact Nat.ModEq.add_right_cancel' 13 (Nat.ModEq.cancel_right_of_coprime hc hw)

theorem depthStart : finish 11 (2*lastDepth) ≡ 2*lastDepth [MOD 2^3] ∧
    ¬ finish 11 (2*lastDepth) ≡ 2*lastDepth [MOD 2^4] := by
  have h : orbit (U+45)%32 = 28 := by
    rw [show U+45 = U+44+1 by omega,orbitStep];exact mod32pair _
  have hz : 2*lastDepth%16 = 4 := by unfold lastDepth;omega
  have hf := (step17 _ (Or.inl hz)).1
  change finish 11 (2*lastDepth)%8 = 2*lastDepth%8 ∧ ¬ finish 11 (2*lastDepth)%16 = 2*lastDepth%16
  omega

theorem orbitPrecision (n : ℕ) :
    let y := (finish 11)^[n] (2*lastDepth)
    finish 11 y ≡ y [MOD 2^(n+3)] ∧ ¬ finish 11 y ≡ y [MOD 2^(n+4)] := by
  induction n with
  | zero => exact depthStart
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact ⟨elevenLift ih.1,fun h => ih.2 (elevenReflect ih.1 h)⟩

theorem feedbackPrecision :
    finish 11 (finish 52969 0) ≡ finish 52969 0 [MOD 2^(lastDepth+3)] ∧
    ¬ finish 11 (finish 52969 0) ≡ finish 52969 0 [MOD 2^(lastDepth+4)] := by
  rw [orbitEnd,show U+46 = U+45+1 by omega,orbitStep,high p23 Nat.prime_eleven (by decide)]
  exact orbitPrecision lastDepth

theorem fixedUnique {x y k : ℕ} (hx : finish 11 x ≡ x [MOD 2^k])
    (hy : finish 11 y ≡ y [MOD 2^k]) : x ≡ y [MOD 2^k] :=
  (elevenLock hx k 0 le_rfl).symm.trans (elevenLock hy k 0 le_rfl)

theorem sharpReadout {x b e : ℕ} (he : rest = x*b) (hk : e ≤ lastDepth+1) :
    b ≡ 1 [MOD 2^e] ↔ finish 11 (204*x) ≡ 204*x [MOD 2^(e+2)] := by
  have ho : Nat.Coprime 2 rest := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have := restLow;omega
  have hx : Nat.Coprime 2 x := ho.of_dvd_right (by rw [he];exact dvd_mul_right _ _)
  have hc : Nat.Coprime (2^e) (51*x) := ((show Nat.Coprime 2 51 by decide).mul_right hx).pow_left e
  have ht : finish 11 (finish 52969 0) ≡ finish 52969 0 [MOD 2^(e+2)] :=
    feedbackPrecision.1.of_dvd (pow_dvd_pow 2 (by omega))
  have hu : finish 52969 0 ≡ 204*x [MOD 2^(e+2)] ↔ b ≡ 1 [MOD 2^e] := by
    rw [restProduct,he,show 204*x = 4*(51*x) by ring,
      show 204*(x*b) = 4*(51*x*b) by ring,pow_add,Nat.mul_comm (2^e)]
    constructor
    · intro h
      apply Nat.ModEq.cancel_left_of_coprime hc
      rw [Nat.mul_one];exact Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ) ≠ 0) h
    · intro h
      have := (h.mul_left (51*x)).mul_left' 4
      rw [Nat.mul_one] at this;exact this
  constructor
  · intro hb
    have ha := hu.mpr hb
    exact ((elevenLift ha.symm).of_dvd (pow_dvd_pow 2 (Nat.le_succ _))).trans (ht.trans ha)
  · intro hf;exact hu.mp (fixedUnique ht hf)

theorem readoutLimit : ¬ (1 ≡ 1 [MOD 2^(lastDepth+2)] ↔
    finish 11 (204*rest) ≡ 204*rest [MOD 2^(lastDepth+4)]) := by
  rw [← restProduct]
  exact fun h => feedbackPrecision.2 (h.mp .rfl)

end Googology.PFR
