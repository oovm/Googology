import GoogologyProofs.Y.One.SpineMarkerExact

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b k l h n m : ℕ} {p q v w : Word}

/-- When the next position can be raised and its lowered value survives,
the instruction covering the prefix must stop exactly there. -/
theorem Trace.force_next (t : Trace x i r) (seed : x 0 = [1,n+3]) (hm : h < m)
    (start : (x h).dropLast.length < v.length) (pre : v <+: (x (h+1)).dropLast)
    (finish : v ++ [b] <+: (x m).dropLast) (std : Standard (v ++ [b+1])) :
    x (h+1) = v ++ [b+1] := by
  obtain ⟨j,lo,_,eq⟩ := (t.raised_iff seed hm.le start.le finish).mp std
  have id : h+1 = j := by
    rcases lo.eq_or_lt with rfl|lt
    · rw [eq,List.dropLast_concat] at start;omega
    apply le_antisymm lt
    apply (t.grows seed).le_iff_le.mp
    change (x j).length ≤ (x (h+1)).length
    have sz := pre.length_le
    have nz := List.length_pos_iff.mpr (t.node seed (h+1)).single.1
    rw [List.length_dropLast] at sz
    rw [eq,List.length_append,List.length_singleton]
    omega
  rwa [id]

/-- On the next permanent change, the old branch is ready and the
new history has the exact raised state with its actual chosen digit. -/
theorem Consecutive.at_change (pair : Consecutive i time tail k l)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a (k+1) p) (new : AtContext x time tail a (l+1) q)
    (st : StablePrefix tail (w ++ [b])) (size : w.length+1 = offset i time tail l) :
    r (time l) = b+1 ∧ Ready (p ++ (a :: w) ++ [b+1]) ∧
      x (time l+1) = q ++ (a :: w) ++ [b+1] := by
  obtain ⟨u,_,_,len,next,_,_,_,_,_,ready,out⟩ := pair.route cut chain old new
  have sz : (w ++ [b]).length = (u ++ [r (time l)-1]).length := by simp;omega
  have eq := (st.compare next sz.le).eq_of_length sz
  have same := List.singleton_inj.mp (List.append_inj_right' eq (by simp))
  have id := List.append_inj_left' eq (by simp)
  subst u
  have gap := cut.final_gap chain pair.last
  have digit : r (time l) = b+1 := by omega
  rw [digit] at ready out
  exact ⟨digit,ready,out⟩

end Googology.Y.One.Spine
