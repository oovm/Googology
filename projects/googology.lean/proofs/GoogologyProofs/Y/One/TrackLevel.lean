import GoogologyProofs.Y.One.TrackGround

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Pitch

variable {P Q : Pred} {w v p : Word} {i r t b : ℕ} {f : Word → Word}

/-- One copy can be absorbed by a test at the preceding gap. -/
theorem absorb (hw : lift (t+1) P w) (s : Stable (lift t P) v) :
    Stable P (wrap (t+1) w ++ up t v) := by
  have h : lift t P (up 1 w) := by
    refine ⟨Scope.up_pos hw.1 _,?_⟩
    rw [wrap,Even.shifted];exact hw.2
  have u := (s _ h).2
  rw [wrap_plus,wrap,Even.shifted] at u
  exact u

theorem close (a : Ctx (i+3) r (i+3) f) (h : Positive w)
    (sub : ∀ d Q, Good i Q → Stable Q (chunks (wrap (i+3) (f w)) (i+2+r) d)) :
    Core (i+1) (f (w ++ [1])) := by
  refine ⟨pos a (by omega) (append_positive h (Scope.positive (Scope.single 0))),?_⟩
  intro P good
  refine local_limit (flatten good.1) (root_wrap (by omega) _)
    (g := fun d => chunks (wrap (i+3) (f w)) (i+2+r) d) ?_ (fun d => sub d _ good)
  intro s p hw u d
  have e : up (s+1) (wrap (i+3) (f (w ++ [1]))) =
      up (s+1) (wrap (i+3) (f w)) ++ [s+1+1+(i+3+r)] := by
    rw [translate a,wrap_plus,Even.shifted]
    simp [up];omega
  rw [e,← List.append_assoc] at hw u ⊢
  rw [Even.shift_chunks,show i+2+r = i+3+r-1 by omega]
  exact expand (wrap_path a (by omega) h _ (by omega)) (by omega) (by omega)
    (by rw [u]) hw d

def StepAt (i : ℕ) := ∀ P, Model i P → Stable (lift (i+2) P) [1]

theorem ready_lift (step : StepAt i) (m : Model i P) : Good i (lift (i+2) P) :=
  ⟨lifted m le_rfl,step _ m⟩

theorem nested_copies (step : StepAt i) (m : Model (i+1) P)
    (a : Ctx (i+3) r b f) (view : ∀ x, P x → Core (i+1) (f x))
    (hp : P p) (hw : lift (i+3) P w) (d Q) (q : Good i Q) :
    Stable Q (chunks (wrap (i+3) (f (p ++ wrap (i+3) w))) (i+2+(r+(i+3))) d) := by
  induction d generalizing Q with
  | zero => exact (view _ (hw.2 _ hp)).2 Q q
  | succ d ih =>
    have u := absorb hw (ih _ (ready_lift step (lower m)))
    have y := (view _ (u _ hp)).2 Q q
    rw [← List.append_assoc,translate a,wrap_plus,Even.shifted,Even.shifted,
      show i+3+r+(i+2) = i+2+(r+(i+3)) by omega] at y
    rw [Zeta.front];exact y

theorem all_steps (i) : StepAt i := by
  induction i with
  | zero => exact fun _ m => ground m
  | succ i ih =>
    intro P m w hw
    refine ⟨append_positive hw.1 (Scope.positive (Scope.single 0)),fun p hp =>
      m.check (append_positive (m.positive hp)
        (Nest.positive (root_wrap (by omega : 2 ≤ i+3) _))) ?_⟩
    intro r b f t _ view
    let g := fun v => f (p ++ wrap (i+3) v)
    have u : Ctx (i+3) (r+(i+3)) (i+3) g := .push t (m.positive hp) le_rfl
    exact close u hw.1 (nested_copies ih m t view hp hw)

theorem unit (i) : Stable (Core i) [1] := by
  intro w h
  cases i with
  | zero =>
    obtain ⟨α,c⟩ := (show Scope.Ranked w from h)
    exact ⟨α+1,fun B => Nest.one B (c B)⟩
  | succ i =>
    refine close (i := i) .root h.1 ?_
    intro d Q q
    induction d generalizing Q with
    | zero => exact h.2 Q q
    | succ d ih =>
      rw [Zeta.front]
      exact absorb ⟨h.1,h.2 Q q⟩ (ih _ (ready_lift (all_steps i) (forget q.1)))

theorem good (i) : Good i (Core i) := ⟨self i,unit i⟩

theorem nil (i) : Core i [] := by
  cases i with
  | zero => exact Scope.nil 0
  | succ i => exact ⟨Scope.positive (Scope.nil 0),fun _ q => q.2⟩

theorem descend (h : Core (i+1) w) : Core i (wrap (i+3) w) :=
  h.2 (Core i) (good i) [] (nil i)

end Googology.Y.One.Track
