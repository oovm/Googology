import GoogologyProofs.Y.One.SpineDropRoutes

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {n h l d b : ℕ} {v w p s z W : Word}

/-- A prefix of a possible expansion that still bounds a later settled
word from below must already be covered by the actual instruction. -/
theorem Trace.cover_read (t : Trace x i r) (seed : x 0 = [1,n+3]) (hl : h < l)
    (out : instruction (x h) d = some w) (pre : v <+: w) (le : v ≤ (x l).dropLast) :
    v <+: (x (h+1)).dropLast := by
  have g := t.node seed h
  obtain ⟨_,_,cap,step⟩ := t h
  rw [step,List.dropLast_concat]
  have sub : v <+: read (x h) v.length := by
    obtain ⟨y,e,part,len⟩ := observed g.std g.active v.length
    rcases le_total d v.length with small|large
    · exact shorter_prefix (pre.trans (branches small out e.2)) part (by omega)
    exact shorter_prefix pre (part.trans (branches large e.2 out)) (by omega)
  rcases le_or_gt v.length (i h) with short|long
  · exact sub.trans (nested g.std g.active short)
  have upper : x (h+1) ≤ read (x h) (i h+1) := by
    rw [step,next g.std g.active]
    rcases cap.eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (at_digit lt)
  have inner := nested g.std g.active long
  by_cases sm : v.length ≤ (read (x h) (i h)).length
  · exact shorter_prefix sub (nested g.std g.active long.le) sm
  have short := shorter_prefix inner sub (by
    rw [length g.std g.active] at sm ⊢;omega)
  exact ((t.prefix_strict seed hl).not_ge (upper.trans ((prefix_le short).trans le))).elim

/-- The full native expansion continues through the old block and
the next marker, even if the given marker starts a later copy. -/
theorem Node.marker_stream (g : Node w) (step : machine.Step W w)
    (before : w.dropLast ++ z = p ++ b :: s)
    (after : p ++ (b :: s) ++ [b] <+: W.dropLast)
    (high : ∀ y ∈ z, b ≤ y) (old : ∀ y ∈ s, b < y) :
    ∃ d f, instruction w d = some f ∧
      p ++ (b :: s) ++ (b :: s) ++ [b] <+: f := by
  obtain ⟨top,split⟩ := g.marker_origin step before after high
  have bp := g.tip_large
  rcases split with rfl|⟨q,a,t,pos,hi,form⟩
  · rw [List.append_nil] at before
    have form := word_tip g
    rw [top,before] at form
    rw [form]
    refine ⟨2,_,plain_output (by omega) old p 2,s,?_⟩
    simp [copies]
  rw [form,tip_end] at top
  have ab : a = b := Nat.succ.inj top
  subst a
  rw [form] at g step ⊢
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
  subst s
  rw [id]
  refine ⟨k+2,_,plain_output pos hi q (k+2),t,?_⟩
  rw [copies_succ,copies_succ]
  simp

end Googology.Y.One.Spine
