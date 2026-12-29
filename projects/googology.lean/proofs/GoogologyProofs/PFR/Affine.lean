module
public import GoogologyProofs.PFR.Exclusions

@[expose] public section

namespace Googology.PFR

/-! ## Affine iteration with a stable low residue -/

abbrev lowMod : ℕ := 65536
abbrev pairMod : ℕ := 16843009

set_option exponentiation.threshold 70000
set_option maxHeartbeats 4000000

theorem exponentCycle {p a : ℕ} (h : a^lowMod ≡ 1 [MOD p]) (x : ℕ) :
    a^x ≡ a^(x%lowMod) [MOD p] := by
  have hh := (h.pow (x/lowMod)).mul_left (a^(x%lowMod))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, Nat.mul_one] at hh
  exact hh

theorem cycleAt {p a : ℕ} (h : a^lowMod ≡ 1 [MOD p]) {x y : ℕ}
    (he : x ≡ y [MOD lowMod]) : a^x ≡ a^y [MOD p] := by
  apply (exponentCycle h x).trans
  rw [show x%lowMod = y%lowMod from he]
  exact (exponentCycle h y).symm

theorem threeCycle : 3^lowMod ≡ 1 [MOD pairMod] := by decide +kernel

theorem lowStep {x z : ℕ} (hz : x%lowMod = z) :
    finish 11 x%lowMod = red11 lowMod z := by
  rw [red11Spec lowMod (by decide) (by decide +kernel),hz]

/-- Propagate a linear expression in the initial counter through the transient. -/
def phase : ℕ → ℕ → ℕ × ℕ × ℕ
  | z, 0 => ((2*z+44)%lowMod,2,44)
  | z, k+1 =>
    let (l,a,b) := phase z k
    let e := 3^(l+10)%pairMod
    (red11 lowMod l, 2*e*a%pairMod, ((2*b+26)*e+(pairMod-6))%pairMod)

theorem affineMod (m x a b : ℕ) : (a%m)*x+b%m ≡ a*x+b [MOD m] :=
  ((Nat.mod_modEq a m).mul_right x).add (Nat.mod_modEq b m)

theorem affineStep {x l a b v : ℕ} (hl : x%lowMod = l)
    (ha : x ≡ a*v+b [MOD pairMod]) :
    let e := 3^(l+10)%pairMod
    finish 11 x ≡ (2*e*a%pairMod)*v+(((2*b+26)*e+(pairMod-6))%pairMod) [MOD pairMod] := by
  let e := 3^(l+10)%pairMod
  have he : 3^(x+10) ≡ e [MOD pairMod] := by
    have hu : x ≡ l [MOD lowMod] := hl ▸ (Nat.mod_modEq x lowMod).symm
    exact (cycleAt threeCycle (hu.add_right 10)).trans (Nat.mod_modEq _ _).symm
  have hh := (((ha.mul_left 2).add_right 26).mul he).add_right (pairMod-6)
  have hx : finish 11 x + pairMod = (2*x+26)*3^(x+10)+(pairMod-6) := by
    have := eleven x; rw [show 2*(x+10)+6 = 2*x+26 by omega] at this; unfold pairMod; omega
  have hq : (2*(a*v+b)+26)*e+(pairMod-6) = 2*e*a*v+((2*b+26)*e+(pairMod-6)) := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_mul, Nat.add_assoc]
    rw [Nat.mul_comm (2*(a*v)) e, ← Nat.mul_assoc e 2, Nat.mul_comm e 2, ← Nat.mul_assoc (2*e)]
  rw [← hx,hq] at hh
  exact (show finish 11 x ≡ finish 11 x + pairMod [MOD pairMod] from
    (Nat.add_mod_right _ _).symm).trans (hh.trans (affineMod _ _ _ _).symm)

theorem phaseSpec (x z k : ℕ) (hz : x%lowMod = z) :
    let y := (finish 11)^[k] (2*(x+22))
    y%lowMod = (phase z k).1 ∧ y ≡ (phase z k).2.1*x+(phase z k).2.2 [MOD pairMod] := by
  induction k with
  | zero =>
    simp only [phase, Function.iterate_zero_apply]
    constructor
    · rw [← hz];unfold lowMod;omega
    · rw [show 2*(x+22) = 2*x+44 by omega]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨lowStep ih.1,affineStep ih.1 ih.2⟩

end Googology.PFR
