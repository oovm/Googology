import GoogologyProofs.Y.One.SpineReplayOrigin

namespace Googology.Y.One.Spine
open Prime (copies)

variable {p s u v w : Word} {a b q j y c d row h : ℕ}

/-- The low digit is the earlier choice minus one. It can be the
lowered tip itself or a column that was settled long ago. -/
theorem NearAnchor.compare_replay (anc : NearAnchor p a)
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (left : q < p.length) (plan : Profile (p ++ a :: v) q d row)
    (other : Profile (p ++ u ++ a :: v) q d row)
    (form : v = s ++ [b+1]) (hi : ∀ z ∈ s, a ≤ z) (big : a ≤ b)
    (old : w ++ [y] <+: u) (low : w ++ [c-1] <+: (a :: s) ++ [b])
    (pos : a < c) (cap : c ≤ y)
    (early : ∀ i < j, digit (p ++ a :: v) i = digit (p ++ u ++ a :: v) i)
    (diff : digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j) :
    d = 0 ∧ row = 1 ∧ (initial p).value q + 2 = a ∧ j = p.length-q+w.length ∧
      digit (p ++ a :: v) j + a = c+(b+1) ∧
      digit (p ++ u ++ a :: v) j + a = y+1+(b+1) := by
  have short : p ++ a :: v = p ++ (a :: s) ++ [b+1] := by simp [form]
  have long : p ++ u ++ a :: v = p ++ u ++ (a :: s) ++ [b+1] := by simp [form]
  obtain ⟨rfl,rfl,unit,val⟩ := anc.controls (short ▸ g) hi big (short ▸ plan) left
  have pre : p <+: p ++ a :: v := ⟨_,rfl⟩
  have one : (initial (p ++ a :: v)).next.value q = 1 := by
    rw [prefix_difference pre left,unit]
  have sl : p ++ w ++ [c-1] <+: p ++ (a :: s) ++ [b] := by
    obtain ⟨t,e⟩ := low
    exact ⟨t,by simpa using congrArg (p ++ ·) e⟩
  have bg : p ++ w ++ [y] <+: p ++ u ++ (a :: s) ++ [b] := by
    have part : p ++ w ++ [y] <+: p ++ u := by
      obtain ⟨t,e⟩ := old
      exact ⟨t,by simp [← e]⟩
    exact part.trans ⟨_,List.append_assoc _ _ _ |>.symm⟩
  have addr : q < (p ++ w).length := by simp;omega
  obtain ⟨idx,bal,_⟩ := g.compare_lowered l short long plan other one addr sl bg
    (by omega) early diff
  have bound := g.lowered_digit plan one short sl addr.le
  rw [← idx,prefix_value_eq pre left] at bound
  rw [List.length_append] at idx
  exact ⟨rfl,rfl,val,by omega,by omega,by omega⟩

end Googology.Y.One.Spine
