import GoogologyProofs.Y.One.SpineCopyGrowth

namespace Googology.Y.One.Spine

variable {p w u : Word} {a b h j l : ℕ} {tail : ℕ → Word}

theorem Node.digit_drift (g : Node w) (hard : ¬Plain w) (b : ℕ) :
    ∃ k, ∀ i ≥ k, b < digit w i := by
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨j,root,_,_⟩ := RowScan.active (legal g.std) len g.active
  exact ⟨b*(w.length-1-j),fun i le => by
    have := g.copy_lower hard root le
    have := g.tip_large
    omega⟩

/-- Being a single block is reflected by the first lowered word.
The last digit also has to be strictly above two. -/
theorem node_of_first (g : Standard w) (h : Active w) (oneBlock : Prime.Single (read w 1)) :
    Node w := by
  cases w using List.reverseRecOn with
  | nil => exact (live h rfl).elim
  | append_singleton p b =>
    have big : 1 < b := by simpa [Active,initial] using h
    have ne : p ≠ [] := by
      rintro rfl
      have e := (legal g).2.resolve_left (by simp)
      simp at e
      omega
    cases b with
    | zero => omega
    | succ b =>
      rw [one g (by omega)] at oneBlock
      have hi := oneBlock.2 p.length (List.length_pos_iff.mpr ne) (by simp)
      have high : 1 < b := by simpa [initial] using hi
      exact ⟨g,single_append (single_prefix oneBlock ne ⟨_,rfl⟩) big,high_append (by omega)⟩

theorem FollowsStream.node (f : FollowsStream p tail w)
    (oneBlock : Prime.Single p) (hi : ∀ k, ∀ y ∈ tail k, 1 < y)
    (g : Standard w) (h : Active w) : Node w := by
  obtain ⟨k,pre⟩ := f 1
  have len := length g h 1
  exact node_of_first g h (single_prefix (single_extend oneBlock (hi k))
    (List.length_pos_iff.mp (by omega)) (pre k le_rfl))

/-- At any sufficiently long stable prefix, the following digit is
an actual native read, with its index determined by the two lengths. -/
theorem FollowsStream.digit_at (f : FollowsStream p tail w) (g : Standard w) (h : Active w)
    (st : StablePrefix tail (u ++ [a])) (size : w.length ≤ (p ++ u).length) :
    ∃ j > 0, read w j = p ++ u ∧ w.length-1+j = (p ++ u).length ∧ digit w j = a := by
  let d := (p ++ u ++ [a]).length
  obtain ⟨k,pre⟩ := f d
  obtain ⟨l,sub⟩ := st
  obtain ⟨v,e⟩ := sub (max k l) (le_max_right _ _)
  have full : p ++ u ++ [a] <+: p ++ tail (max k l) := ⟨v,by simp [← e]⟩
  have part := shorter_prefix full (pre _ (le_max_left _ _))
    (by rw [length g h];exact Nat.le_add_left _ _)
  obtain ⟨j,pos,eq⟩ := prefix_read g h ((show p ++ u <+: p ++ u ++ [a] from ⟨_,rfl⟩).trans part) size
  have len := length g h j
  rw [eq] at len
  have bd := part.length_le
  rw [List.length_append,List.length_singleton,length g h] at bd
  have fit : (read w (j+1)).length = (p ++ u ++ [a]).length := by
    rw [length g h,List.length_append,List.length_singleton];omega
  have same := (shorter_prefix (nested g h (by omega : j+1 ≤ d)) part fit.le).eq_of_length fit
  rw [next g h,eq] at same
  exact ⟨j,pos,eq,len.symm,List.singleton_inj.mp (List.append_cancel_left same)⟩

def StableDrift (tail : ℕ → Word) : Prop :=
  ∀ b : ℕ, ∃ k, ∀ u : Word, ∀ d : ℕ, k ≤ u.length → StablePrefix tail (u ++ [d]) → b < d

theorem FollowsStream.stable_lower (f : FollowsStream p tail w) (g : Node w) (hard : ¬Plain w)
    (root : RowScan.root w = some j) (st : StablePrefix tail (u ++ [a]))
    (le : w.length + h*(w.length-1-j) ≤ (p ++ u).length) :
    tip w - 1 + h < a := by
  obtain ⟨i,_,_,len,rfl⟩ := f.digit_at g.std g.active st (by omega)
  have ne := List.length_pos_iff.mpr g.single.1
  have lt : h*(w.length-1-j) < i := by omega
  exact lt_of_le_of_lt (g.head_lower hard root h) (g.head_strict hard root lt)

theorem FollowsStream.stable_drift (f : FollowsStream p tail w) (g : Node w) (hard : ¬Plain w) :
    StableDrift tail := by
  intro b
  obtain ⟨k,lim⟩ := g.digit_drift hard b
  refine ⟨w.length+k,fun u d le st => ?_⟩
  have size : w.length+k ≤ (p ++ u).length := by simp;omega
  obtain ⟨j,_,_,len,rfl⟩ := f.digit_at g.std g.active st (by omega)
  exact lim j (by omega)

end Googology.Y.One.Spine
