import GoogologyProofs.Y.One.SpineReplayExact

namespace Googology.Y.One.Spine

variable {p u w s v z : Word} {a b c y q n r : ℕ}

/-- When the two steps have the same suffix, a successful step cannot
use the first mismatching digit except as its final choice. -/
theorem NearAnchor.replay_limit (anc : NearAnchor p a)
    (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (left : q < p.length) (hit : RowScan.root (p ++ u ++ a :: v) = some q)
    (ins : ∀ t ∈ u, a ≤ t) (form : v = s ++ [b+1]) (hi : ∀ t ∈ s, a ≤ t) (big : a ≤ b)
    (old : w ++ [y] <+: u) (low : w ++ [c-1] <+: (a :: s) ++ [b])
    (pos : a < c) (cap : c ≤ y)
    (shortRun : machine.exec (p ++ a :: v) (n,r) (p ++ a :: z))
    (longRun : machine.exec (p ++ u ++ a :: v) (n,r) (p ++ u ++ a :: z)) :
    n < p.length-q+w.length ∨ (n = p.length-q+w.length ∧ r+a ≤ c+(b+1)) := by
  have short : p ++ a :: v = p ++ (a :: s) ++ [b+1] := by simp [form]
  have long : p ++ u ++ a :: v = p ++ u ++ (a :: s) ++ [b+1] := by simp [form]
  have ap : 0 < a := by obtain ⟨_,_,_,e,_⟩ := anc;omega
  have high : ∀ t ∈ v, a ≤ t := by
    rw [form,List.forall_mem_append]
    exact ⟨hi,by simp;omega⟩
  obtain ⟨d,row,other⟩ := l.profile hit
  have plan := (other.shorten ap ins high (by intro e;rw [e] at left;simp at left) l left).2
  obtain ⟨rfl,rfl,unit,val⟩ := anc.controls (short ▸ g) hi big (short ▸ plan) left
  have pre : p <+: p ++ a :: v := ⟨_,rfl⟩
  have pre' : p <+: p ++ u ++ a :: v := ⟨_,(List.append_assoc _ _ _).symm⟩
  have one : (initial (p ++ a :: v)).next.value q = 1 := by rw [prefix_difference pre left,unit]
  have two : (initial (p ++ u ++ a :: v)).next.value q = 1 := by rw [prefix_difference pre' left,unit]
  have sl : p ++ w ++ [c-1] <+: p ++ (a :: s) ++ [b] := by
    obtain ⟨t,e⟩ := low
    exact ⟨t,by simpa using congrArg (p ++ ·) e⟩
  have bg : p ++ w ++ [y] <+: p ++ u ++ (a :: s) ++ [b] := by
    have part : p ++ w ++ [y] <+: p ++ u := by
      obtain ⟨t,e⟩ := old
      exact ⟨t,by simp [← e]⟩
    exact part.trans ⟨_,List.append_assoc _ _ _ |>.symm⟩
  have addr : q < (p ++ w).length := by simp;omega
  have small := g.lowered_digit plan one short sl addr.le
  have large := l.lowered_digit other two long bg addr.le
  have eq : (p ++ w).length-q = p.length-q+w.length := by rw [List.length_append];omega
  rw [eq,prefix_value_eq pre left] at small
  rw [eq,prefix_value_eq pre' left] at large
  rcases lt_trichotomy n (p.length-q+w.length) with lt|e|lt
  · exact .inl lt
  · have le : r ≤ digit (p ++ a :: v) n := shortRun.2.2.1
    rw [e] at le
    exact .inr ⟨e,by omega⟩
  have a1 : p ++ a :: z = read (p ++ a :: v) n ++ [r] := shortRun.2.2.2
  have a2 : p ++ u ++ a :: z = read (p ++ u ++ a :: v) n ++ [r] := longRun.2.2.2
  have nonempty : z ≠ [] := by
    have sz := congrArg List.length a1
    rw [List.length_append,List.length_cons,List.length_append,List.length_singleton,
      length g.std g.active] at sz
    have := List.length_pos_iff.mpr (show v ≠ [] by simp [form])
    simp only [List.length_append,List.length_cons] at sz
    exact List.length_pos_iff.mp (by omega)
  have pair : Matched p u a v n := by
    refine ⟨z.dropLast,?_,?_⟩
    · have e := congrArg List.dropLast a1
      rw [List.dropLast_concat,List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil nonempty] at e
      exact e.symm
    · have e := congrArg List.dropLast a2
      rw [List.dropLast_concat,List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil nonempty] at e
      exact e.symm
  have same := pair.before g l (by simp [form]) lt
  omega

end Googology.Y.One.Spine
