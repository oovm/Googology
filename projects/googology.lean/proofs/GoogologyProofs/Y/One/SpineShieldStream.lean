import GoogologyProofs.Y.One.SpineShieldLaw

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {p w u v : Word} {a b h j d i k : ℕ}

/-- A ceiling cut out below a standard earlier tail lies strictly
above the whole context and no higher than that earlier word. -/
theorem Ceiling.extends_context (c : Ceiling p tail h w) (fall : StrictAnti tail)
    (old : Standard (p ++ tail k)) (lt : k < h) : p <+: w ∧ p.length < w.length := by
  have below : w ≤ p ++ tail k := le_of_not_gt fun gt =>
    (fall lt).not_ge (tail_cancel p (c.least h le_rfl _ old gt))
  have small := lt_of_le_of_lt (prefix_le (show p <+: p ++ tail h from ⟨_,rfl⟩)) c.above
  have pre := common_prefix (show p <+: p ++ tail k from ⟨_,rfl⟩) small.le below
  exact ⟨pre,lt_of_le_of_ne pre.length_le (fun e => small.ne (pre.eq_of_length e))⟩

/-- Once a read reaches the context boundary, all its remaining
digits are part of the same limiting tail. -/
theorem FollowsStream.align (f : FollowsStream p tail w) (g : Node w)
    (len : p.length < w.length) (j : ℕ) :
    ∃ u : Word, read w j = p ++ u ∧ StablePrefix tail u := by
  obtain ⟨m,pre⟩ := f j
  have hp : p <+: read w j :=
    shorter_prefix (show p <+: p ++ tail m from ⟨_,rfl⟩) (pre m le_rfl)
      (by rw [length g.std g.active];omega)
  obtain ⟨u,eq⟩ := hp
  refine ⟨u,eq.symm,m,fun l ml => ?_⟩
  obtain ⟨v,e⟩ := pre l ml
  rw [← eq,List.append_assoc] at e
  exact ⟨v,List.append_cancel_left e⟩

theorem FollowsStream.after_minimum (f : FollowsStream p tail w) (g : Node w)
    (atHead : read w j = p ++ u) (min : ∀ i > j, digit w j < digit w i)
    (stable : StablePrefix tail (u ++ digit w j :: v)) :
    ∀ y ∈ v, digit w j < y := by
  intro y hy
  obtain ⟨z,t,eq⟩ := List.append_of_mem hy
  rw [eq] at stable
  let q := u ++ digit w j :: z
  have st : StablePrefix tail (q ++ [y]) := stable.sub ⟨t,by simp [q]⟩
  have size : w.length-1+j = (p ++ u).length :=
    (length g.std g.active j).symm.trans (congrArg List.length atHead)
  have more : (p ++ u).length < (p ++ q).length := by simp [q]
  obtain ⟨i,_,_,l,ey⟩ := f.digit_at g.std g.active st (by omega)
  exact (min i (by omega)).trans_eq ey

/-- A strict right-hand minimum of the native read cannot be followed
anywhere by its immediate successor in a critical limiting tail. -/
theorem ShieldLaw.stream_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream p tail w) (g : Node w) (len : p.length < w.length)
    (min : ∀ i > j, digit w j < digit w i) (lt : j < i) :
    digit w j + 1 < digit w i := by
  obtain ⟨u,atHead,_⟩ := f.align g len j
  obtain ⟨v,e⟩ := nested g.std g.active (show j+1 ≤ i from lt)
  obtain ⟨s,eq,st⟩ := f.align g len (i+1)
  rw [next g.std g.active,← e,next g.std g.active,atHead,
    List.append_assoc p,List.append_assoc p,List.append_assoc p] at eq
  have form : s = u ++ digit w j :: (v ++ [digit w i]) := by
    simpa using (List.append_cancel_left eq).symm
  rw [form] at st
  have high := f.after_minimum g atHead min st
  apply law.minimum_gap chain st high _ _ (by simp)
  intro t stable y mem
  rw [List.append_assoc,List.cons_append] at stable
  exact f.after_minimum g atHead min stable y (List.mem_append_right _ mem)

end Googology.Y.One.Spine
