import GoogologyProofs.Y.One.SpineSeamCompare

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p u v z : Word} {a b n k j q : ℕ}

/-- Inserting a complete history block exposes the first position at
which the old tail exceeds the stable tail. Both read streams use
zero-based indices, whereas changes within a tail are one-based. -/
theorem TailChain.first_split (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (prev : AtContext x time tail a k p)
    (later : AtContext x time tail a (k+1) (p ++ u)) (st : StablePrefix tail (z ++ [b]))
    (form : v = z ++ [b+1]) (left : q < p.length) (unit : (initial p).next.value q = 1)
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (plan : Profile (p ++ a :: v) q 0 1) (other : Profile (p ++ u ++ a :: v) q 0 1)
    (pair : Matched p u a v j) (diff : digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j) :
    ∃ w : Word, ∃ lo hi, w ++ [lo] <+: z ++ [b] ∧ w ++ [hi] <+: tail k ∧ lo < hi ∧
      FutureMinimum i time tail k (w.length+1) ∧ j = p.length-q+(w.length+1) ∧
      digit (p ++ a :: v) j + hi = digit (p ++ u ++ a :: v) j + lo ∧
      digit (p ++ a :: v) j < digit (p ++ u ++ a :: v) j := by
  obtain ⟨d,eq⟩ := chain.blocks t seed pos prev later
  have ins := List.append_cancel_left eq
  have short : p ++ a :: v = p ++ (a :: z) ++ [b+1] := by simp [form]
  have long : p ++ u ++ a :: v = p ++ u ++ (a :: z) ++ [b+1] := by simp [form]
  have miss : ¬z ++ [b] <+: tail k := by
    intro sub
    have std := l.std
    rw [long,ins] at std
    exact copy_cap (prev.node t seed) pos (chain.high k) sub std
  obtain ⟨w,lo,hi,sl,bg,lt,minimum⟩ := chain.stable_difference t seed pos st miss
  have sub : p ++ (a :: w) ++ [lo] <+: p ++ (a :: z) ++ [b] := by
    obtain ⟨y,e⟩ := sl
    exact ⟨y,by simp [← e]⟩
  have big : p ++ (a :: w) ++ [hi] <+: p ++ u ++ (a :: z) ++ [b] := by
    have first : p ++ (a :: w) ++ [hi] <+: p ++ a :: tail k := by
      obtain ⟨y,e⟩ := bg
      exact ⟨y,by simp [← e]⟩
    have pre : p ++ a :: tail k <+: p ++ u := by
      rw [ins]
      cases d with
      | zero => exact List.prefix_refl _
      | succ d => exact ⟨_,List.append_assoc _ _ _⟩
    exact (first.trans pre).trans ⟨_,List.append_assoc _ _ _ |>.symm⟩
  have root : (initial (p ++ a :: v)).next.value q = 1 := by
    rw [prefix_difference (show p <+: p ++ a :: v from ⟨_,rfl⟩) left,unit]
  have ne : v ≠ [] := by simp [form]
  obtain ⟨eqj,val,dir⟩ := g.compare_lowered l short long plan other root
    (by simp;omega) sub big lt (fun _ h => pair.before g l ne h) diff
  simp only [List.length_append,List.length_cons] at eqj
  exact ⟨w,lo,hi,sl,bg,lt,minimum,by omega,val,dir⟩

end Googology.Y.One.Spine
