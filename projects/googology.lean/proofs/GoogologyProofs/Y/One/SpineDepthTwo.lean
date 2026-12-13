import GoogologyProofs.Y.One.SpineDepthSplit

namespace Googology.Y.One.Spine
open RootSearch

variable {w : Word} {j k d r : ℕ}

/-- The split at distance two is determined by the left context of
the root. The witnessing right column need not be a search ancestor. -/
theorem Node.profile_two (g : Node w) (h : Profile w j d r)
    (hard : ¬Plain w) (lo : j < k) (hi : k < w.length)
    (two : (initial w).value k = (initial w).value j + 2) :
    (d = 0 ∧ r = 1 ∧ (initial w).next.value j = 1) ∨
    (d = 1 ∧ r = 0 ∧ (initial w).next.value j ≠ 1) := by
  let p := w.take (j+1)
  let u := (w.drop (j+1)).take (k-(j+1))
  let s := w.drop (k+1)
  let b := w[k]
  have len : p.length = j+1 := by simp [p,Nat.min_eq_left (by omega : j+1 ≤ w.length)]
  have lt : j < p.length := by omega
  have eq : b = (initial w).value j + 2 := by
    simpa [b,initial,List.getElem?_eq_getElem hi] using two
  have form : w = p ++ u ++ b :: s := by
    have e : p ++ u = w.take k := by
      unfold p u
      rw [← List.take_add,show j+1+(k-(j+1)) = k by omega]
    rw [e,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have high : ∀ y ∈ w.drop (j+1), b ≤ y := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hy
    have inside : j+1+q < w.length := by rw [List.length_drop] at hq;omega
    have big := g.root_separation (h.hit (legal g.std)) hard
      (by omega : j < j+1+q) inside
    rw [eq,List.getElem_drop]
    simp only [initial,List.getElem?_eq_getElem inside,Option.getD_some] at big ⊢
    omega
  have tail : ∀ y ∈ s, b ≤ y := by
    intro y hy
    apply high
    have sub : s = (w.drop (j+1)).drop (k-j) := by
      unfold s
      rw [List.drop_drop,show j+1+(k-j) = k+1 by omega]
    rw [sub] at hy
    exact List.mem_of_mem_drop hy
  have ins : ∀ y ∈ u, b ≤ y := fun _ hy => high _ (List.mem_of_mem_take hy)
  have long : Node (p ++ u ++ b :: s) := form ▸ g
  have hp : Profile (p ++ u ++ b :: s) j d r := form ▸ h
  obtain ⟨legal,short⟩ := hp.shorten (by omega) ins tail (by intro z;rw [z] at lt;simp at lt)
    long lt
  have left : p <+: w := List.take_prefix _ _
  have right : p <+: p ++ b :: s := ⟨_,rfl⟩
  have same := (prefix_difference right lt).trans (prefix_difference left lt).symm
  have value := (prefix_value_eq right lt).trans (prefix_value_eq left lt).symm
  have val : (initial (p ++ b :: s)).value (j+1) = b := by rw [← len];simp [initial]
  rw [← same]
  exact short.adjacent_two legal (by simp [len]) (by rw [val,value,eq]) (h.positive g hard)

end Googology.Y.One.Spine
