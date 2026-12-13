import GoogologyProofs.Y.One.SpineMarkerCap

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p s v w u z W F : Word} {b : ℕ}

/-- A low digit written strictly inside a block can only come from
a plain copy. At its head, the same conclusion follows from the
preceding marker, when that marker exists. -/
theorem Node.marker_origin (g : Node w) (step : machine.Step W w)
    (before : w.dropLast ++ z = u) (after : u ++ [b] <+: W.dropLast)
    (high : ∀ y ∈ z, b ≤ y) :
    tip w = b+1 ∧ (z = [] ∨ Plain w) := by
  obtain ⟨t,out,above⟩ := g.block_min step
  obtain ⟨r,eq⟩ := after
  rw [← before,List.append_assoc,List.append_assoc,← out] at eq
  have part := List.append_cancel_left eq
  have big := g.tip_large
  cases z with
  | nil =>
    have first : b = tip w-1 := (List.cons.inj part).1
    exact ⟨by omega,.inl rfl⟩
  | cons y z =>
    have first : y = tip w-1 := (List.cons.inj part).1
    have lo := high y (by simp)
    have mem : b ∈ t := by rw [← (List.cons.inj part).2];simp
    rcases above b mem with gt|⟨pl,e⟩
    · omega
    exact ⟨e,.inr pl⟩

theorem Node.marker_cap (g : Node w) (step : machine.Step W w)
    (before : w.dropLast ++ z = p ++ b :: s)
    (after : p ++ (b :: s) ++ [b] <+: W.dropLast)
    (high : ∀ y ∈ z, b ≤ y) (old : ∀ y ∈ s, b < y)
    (good : Standard F) (lt : F < w) (le : p ++ (b :: s) ++ b :: v ≤ F)
    (above : ∀ y ∈ v, b < y) : v ≤ s := by
  have big := g.tip_large
  obtain ⟨top,split⟩ := g.marker_origin step before after high
  rcases split with rfl|⟨q,a,t,pos,hi,form⟩
  · rw [List.append_nil] at before
    have form := word_tip g
    rw [top,before] at form
    rw [form] at g lt
    exact copied_ceiling (k := 0) (by omega) old g good lt le above
  rw [form,tip_end] at top
  obtain rfl := Nat.succ.inj top
  rw [form] at g step lt
  rw [form,List.dropLast_concat] at before
  obtain ⟨⟨d,c⟩,_,_,_,rfl⟩ := step
  rw [List.dropLast_concat] at after
  obtain ⟨o,e,pre,_⟩ := observed g.std g.active d
  have out := e.2
  rw [plain_output pos hi] at out
  obtain rfl := Option.some.inj out.symm
  have size := congrArg List.length before
  rw [List.length_append] at size
  obtain ⟨k,id⟩ := copied_marker hi (after.trans pre) (by omega)
  have same : s = t := by
    cases k with
    | zero => exact marker_unique id old hi
    | succ k =>
      rw [copies_succ,← List.append_assoc] at id
      exact marker_unique id old hi
  rw [id] at le
  rw [same]
  exact copied_ceiling pos hi g good lt le above

end Googology.Y.One.Spine
