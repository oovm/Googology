import GoogologyProofs.Y.One.SpineSourceBarrier

namespace Googology.Y.One.Spine

variable {p u v w : Word} {a b : ℕ}

/-- A common prefix of length e is traversed twice, even for a finite
transfer between two visits before the tail has stabilized. -/
theorem Runway.double_pass (run : Runway p u a b)
    (left : w <+: v) (old : a :: w <+: u) (high : ∀ y ∈ v, a < y)
    (fork : Fork p u a w.length v) :
    b + 2*(w.length+1) < v.length := by
  obtain ⟨t,s,j,ne,hi,g,big,jp,span,sub,lt,e,y,diff⟩ := fork
  obtain ⟨q,before,d,row,plan,_,_⟩ := run.crossing ne hi g big e y diff
  obtain ⟨r,B,rest,form,shape,len,_,_⟩ :=
    g.restart_shape ne jp e (fun _ hy => high _ (sub.mem hy)) plan before
  obtain ⟨f,pad,eq,nonempty,size,ins⟩ := run.before
  have root : q < f.length := by
    rw [eq] at g plan before
    exact (g.compress_plan (Nat.zero_lt_of_lt run.floor) nonempty ins hi plan before).1
  have sizeP : f.length+b ≤ p.length := by rw [eq,List.length_append];omega
  have ws := shorter_prefix left sub (by omega)
  have sr : r <+: s := by rw [shape];exact ⟨_,rfl⟩
  rw [shape,List.length_append,List.length_cons] at span
  have wr := shorter_prefix ws sr (by omega)
  have pw : p ++ a :: w <+: p ++ a :: t := by
    obtain ⟨x,ex⟩ := wr
    exact ⟨x ++ [B+1],by simp [form,← ex]⟩
  have pv : p ++ a :: w <+: p ++ u ++ a :: t := by
    obtain ⟨x,ex⟩ := old
    exact ⟨x ++ a :: t,by simp [← ex]⟩
  have dist : (p ++ a :: w).length-q ≤ j := by
    by_contra! early
    exact diff (g.source_digit big (by have := run.floor;omega) run.inserted hi
      (plan.hit (legal g.std)) before pw pv (by simp [form];omega) early)
  rw [List.length_append,List.length_cons] at dist
  rw [shape,List.length_append,List.length_cons] at lt
  omega

end Googology.Y.One.Spine
