module
public import GoogologyProofs.PFR.FullTernary

@[expose] public section

namespace Googology.PFR

/-! ## Charging all odd predecessor exponents on the same path -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

inductive PrimeTrace : ℕ → List ℕ → Prop where
  | stop (w : ℕ) : PrimeTrace w []
  | next {w p : ℕ} {l : List ℕ} : p.Prime → 3 < p → p ∣ w → PrimeTrace (p-1) l →
      PrimeTrace w (p :: l)

def traceWeight (l : List ℕ) := (l.map (orderAt 3)).sum

theorem traceSlot {n w g b : ℕ} {l : List ℕ} (h : PrimeTrace w l) (hw : 0 < w)
    (hs : RootSlot n w g b) :
    ∃ x y z : ℕ, 0 < x ∧ RootSlot n x y z ∧
      (y*x).factorization 3 = (g*w).factorization 3+traceWeight l := by
  induction h generalizing g b with
  | stop w => exact ⟨w,g,b,hw,hs,by simp [traceWeight]⟩
  | @next w p l hp hp3 hd _ ih =>
    obtain ⟨f,hf⟩ := hd
    rw [Nat.mul_comm] at hf
    have hf0 : 0 < f := by rw [hf] at hw;exact Nat.pos_of_mul_pos_right hw
    have hp0 := Nat.sub_pos_of_lt hp.one_lt
    have h1 := RootSlot.descend hs hp hf0 hf
    obtain ⟨x,y,z,hx,h2,h3⟩ := ih hp0 h1
    have hg := Nat.mul_pos (slotIdentity hs).1 hf0
    have hv : ¬ 3 ∣ p := fun hh => (by omega : p ≠ 3) ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hh)
    refine ⟨x,y,z,hx,h2,?_⟩
    rw [h3,hf,← Nat.mul_assoc g f p,Nat.factorization_mul hg.ne' hp0.ne',
      Nat.factorization_mul hg.ne' hp.ne_zero,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hv]
    simp [traceWeight,orderAt,Nat.add_assoc]

theorem traceMargin {n u : ℕ} {l : List ℕ} (h : PrimeTrace n l) (hn : 12 ∣ n)
    (hn0 : 0 < n) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) :
    let z := n.factorization 3+traceWeight l
    z < u ∧ u < 9*(u-z)^2 := by
  obtain ⟨w,g,b,hw,hs,hz⟩ := traceSlot h hn0 (RootSlot.root (n:=n))
  rw [Nat.one_mul] at hz
  have hh := slotMargin hs hn hw he hu (Nat.ordProj_dvd (g*w) 3)
  rw [hz] at hh
  exact hh

end Googology.PFR
