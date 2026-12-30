module

public import GoogologyProofs.Fusible.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical semantics for the weighted model. Rate k on the left, rate 1 on
the right, total work k*a. Both starts must strictly precede completion. -/

@[expose] public section
namespace Googology.Fusible.Weighted

inductive Burn (a k : ℝ) : ℝ → Prop
  | zero : Burn a k 0
  | join {x y z} (l : Burn a k x) (r : Burn a k y) (xz : x < z) (yz : y < z)
      (work : k*(z-x) + (z-y) = k*a) : Burn a k z

variable {a k r x y : ℝ}

theorem unit_burn : Burn 1 1 x ↔ x ∈ numbers := by
  constructor
  · intro h
    induction h with
    | zero => exact Fusible.zero_mem
    | @join x y z _ _ l r work il ir =>
      rw [show z = fuse x y by unfold fuse; linarith]
      exact fuse_mem il ir (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rintro ⟨_,e⟩
  induction e with
  | leaf => exact .zero
  | node _ _ leg il ir =>
    obtain ⟨lo,hi⟩ := abs_lt.mp leg
    exact .join il ir (by unfold fuse; linarith) (by unfold fuse; linarith) (by unfold fuse; ring)

variable (ha : 0 < a) (hk : 0 < k) (hr : 0 < r) (bal : r*(1+k) = 1)

include ha hk hr bal in
private theorem child_bound (e : Eval a k r x y) : -a ≤ x → y ≤ a := by
  induction e with
  | neg h => intro; linarith
  | step hx l m il _ =>
    intro _
    have h := shrink ha hk hr bal hx
    rw [(eval ha hk hr _).unique (.step hx l m),(eval ha hk hr _).unique l] at h
    exact h.le.trans (il (by linarith))

include ha hk hr bal in
theorem Eval.burn (e : Eval a k r x y) : Burn a k (x+y) := by
  induction e with
  | neg h => rw [add_neg_cancel]; exact .zero
  | @step x u v hx l m il ir =>
    have b := child_bound ha hk hr bal l (by linarith)
    have pos := mul_pos hr (m.pos hr)
    have h := shrink ha hk hr bal hx
    rw [(eval ha hk hr _).unique (.step hx l m),(eval ha hk hr _).unique l] at h
    have eq : r*v+k*(r*v) = v := by linarith [congrArg (fun t : ℝ => t*v) bal]
    exact .join il ir (by linarith) (by linarith [mul_lt_mul_of_pos_left h hk]) (by linarith)

include bal in
theorem endpoint_burn (x : ℝ) : Burn a k (x + value ha hk hr x) :=
  (eval ha hk hr x).burn ha hk hr bal

end Googology.Fusible.Weighted
