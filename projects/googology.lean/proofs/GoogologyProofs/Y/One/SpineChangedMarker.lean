import GoogologyProofs.Y.One.SpineRaisedPosition

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p s v w u z W : Word} {b : ℕ}

/-- If the third marker was written inside a copy, the two high
blocks immediately preceding it must coincide. -/
theorem Node.changed_marker (g : Node w) (step : machine.Step W w)
    (before : w.dropLast ++ z = p ++ (b :: s) ++ (b :: v))
    (after : p ++ (b :: s) ++ (b :: v) ++ [b] <+: W.dropLast)
    (high : ∀ y ∈ z, b ≤ y) (old : ∀ y ∈ s, b < y)
    (new : ∀ y ∈ v, b < y) (diff : v ≠ s) :
    w = p ++ (b :: s) ++ (b :: v) ++ [b+1] := by
  obtain ⟨top,split⟩ := g.marker_origin step before after high
  by_cases empty : z = []
  · rw [empty,List.append_nil] at before
    rw [← before,← top]
    exact word_tip g
  obtain ⟨q,a,t,pos,hi,form⟩ := split.resolve_left empty
  rw [form,tip_end] at top
  have ab : a = b := Nat.succ.inj top
  subst a
  rw [form] at g step
  rw [form,List.dropLast_concat] at before
  obtain ⟨⟨d,c⟩,_,_,_,rfl⟩ := step
  rw [List.dropLast_concat] at after
  obtain ⟨o,e,pre,_⟩ := observed g.std g.active d
  have out := e.2
  rw [plain_output pos hi] at out
  obtain rfl := Option.some.inj out.symm
  have size := congrArg List.length before
  rw [List.length_append] at size
  have ne := List.length_pos_iff.mpr empty
  obtain ⟨k,id⟩ := copied_marker hi (after.trans pre) (by omega)
  cases k with
  | zero =>
    change p ++ (b :: s) ++ (b :: v) = q ++ b :: t at id
    rw [id] at size
    omega
  | succ k =>
    rw [copies_succ,← List.append_assoc] at id
    have eq := marker_unique id new hi
    subst v
    have prev := List.append_cancel_right id
    apply (diff _).elim
    symm
    cases k with
    | zero => exact marker_unique prev old hi
    | succ k =>
      rw [copies_succ,← List.append_assoc] at prev
      exact marker_unique prev old hi

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a c k n : ℕ} {q : Word}

/-- Locate the writer of a particular stable low digit in the interval
of its last touch. The output can contain several such digits. -/
theorem TailChain.marker_writer (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (floor : StableFloor tail b c)
    (st : StablePrefix tail (v ++ [b])) (late : c < offset i time tail k)
    (le : offset i time tail k ≤ v.length+1)
    (last : ∀ l > k, v.length+1 < offset i time tail l)
    (ctx : AtContext x time tail a (k+1) q) :
    ∃ h, time k < h ∧ h < time (k+1) ∧ ∃ z, (x h).dropLast ++ z = q ++ [a] ++ v ∧
      (∀ y ∈ z, b ≤ y) ∧ q ++ [a] ++ v ++ [b] <+: (x (h+1)).dropLast := by
  let f := q ++ [a]
  have final : FinalChange i time tail k := fun l kl => le.trans_lt (last l kl)
  have here := chain.touch_prefix t seed pos st (k := k) (by simpa only [List.length_append,List.length_singleton] using last)
  obtain ⟨w,_,size,out⟩ := ctx.outgoing chain t seed pos final
  have start : (x (time k+1)).dropLast = f ++ w := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat];simp [f]
  have finish : (x (time (k+1))).dropLast = f ++ tail (k+1) := by
    rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat];simp [f]
  have clk : time k+1 ≤ time (k+1) := chain.rises (Nat.lt_succ_self k)
  have keep := t.keep seed clk
  rw [start,finish] at keep
  obtain ⟨z,eq⟩ : w <+: v := by
    obtain ⟨z,eq⟩ := keep
    rw [List.append_assoc] at eq
    exact shorter_prefix (show w <+: tail (k+1) from ⟨z,List.append_cancel_left eq⟩)
      ((show v <+: v ++ [b] from ⟨_,rfl⟩).trans here) (by omega)
  have high : ∀ y ∈ z, b ≤ y := by
    have low := floor v (st.sub (show v <+: v ++ [b] from ⟨_,rfl⟩))
    rw [← eq,List.drop_append_of_le_length (by omega : c ≤ w.length)] at low
    exact fun y hy => low y (List.mem_append_right _ hy)
  have before : (x (time k+1)).dropLast ++ z = f ++ v := by
    rw [start,List.append_assoc f,eq]
  have after : f ++ v ++ [b] <+: (x (time (k+1))).dropLast := by
    obtain ⟨z',ez⟩ := here
    exact ⟨z',by simp [finish,← ez]⟩
  obtain ⟨h,low,lt,_,left,hi,right⟩ := t.writes_marker seed clk before high after
  exact ⟨h,low,lt,_,left,hi,right⟩

/-- Every changed pair of successive blocks after the floor settles
gives the specified critical state, at the specified occurrence. -/
theorem TailChain.changed_tip (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (floor : StableFloor tail b c)
    (st : StablePrefix tail (p ++ (b :: s) ++ (b :: v) ++ [b]))
    (old : ∀ y ∈ s, b < y) (new : ∀ y ∈ v, b < y) (diff : v ≠ s)
    (late : c < offset i time tail k)
    (le : offset i time tail k ≤ (p ++ (b :: s) ++ (b :: v)).length+1)
    (last : ∀ l > k, (p ++ (b :: s) ++ (b :: v)).length+1 < offset i time tail l)
    (ctx : AtContext x time tail a (k+1) q) :
    ∃ h, time k < h ∧ h < time (k+1) ∧
      x h = (q ++ [a] ++ p) ++ (b :: s) ++ (b :: v) ++ [b+1] := by
  obtain ⟨h,low,lt,z,left,hi,right⟩ :=
    chain.marker_writer t seed pos floor st late le last ctx
  rw [← List.append_assoc (q ++ [a]),← List.append_assoc (q ++ [a])] at left right
  exact ⟨h,low,lt,(t.node seed h).changed_marker (t.step h) left right hi old new diff⟩

end Googology.Y.One.Spine
