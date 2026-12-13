import GoogologyProofs.Y.One.SpineWindowDigit

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a l k m j q d row : ℕ} {p s : Word}

/-- The block is the one actually emitted at time l, and k is the
first failure of the shortened run starting at time l+1. -/
def CopyFault (x : ℕ → Word) (i r : ℕ → ℕ) (p s : Word) (a l k j q d row : ℕ) : Prop :=
  ∃ h : ℕ, let u := copies (a :: s) h;
    (∃ v : Word, x (l+1) = p ++ u ++ a :: v) ∧
    (∀ z, l < z → z < k → Replays x i r p u z) ∧
    Fault x i r p u a k j q d row ∧ p.length-q ≤ j ∧ j ≤ i k

theorem Cut.copy_fault (c : Cut x i r) (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (start : x l = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (l+1)) :
    ∃ k > l, ∃ j q d row, CopyFault x i r p s a l k j q d row := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨h,v,form,ins,old,ready,band⟩ := c.copy_start pos hi start floor
  have init : eraseAt p (copies (a :: s) h) (x (l+1)) = p ++ a :: v := by
    rw [form,eraseAt_eq]
  obtain ⟨k,lt,prev,_,j,q,d,row,fault⟩ :=
    c.trace.fault seed pos ins floor (by rwa [init]) (by rwa [init]) band
  exact ⟨k,lt,j,q,d,row,h,⟨v,form⟩,prev,fault,fault.distance (c.critical k).toNode pos ins⟩

theorem CopyFault.bounds (h : CopyFault x i r p s a l k j q d row) :
    q < p.length ∧ 0 < d+row ∧ (initial p).value q + d + row + 1 ≤ a ∧
      Profile (x k) q d row ∧ p.length-q ≤ j ∧ j ≤ i k := by
  obtain ⟨_,_,_,fault,le⟩ := h
  exact ⟨fault.left,fault.cost.1,fault.cost.2,fault.longPlan,le⟩

/-- Once the floor is permanent, no new column can serve as the
shared root of a failed replay. -/
theorem CopyFault.pinned {u : Word}
    (h : CopyFault x i r (p ++ u) s a l k j q d row) (hi : ∀ y ∈ u, a ≤ y) :
    q < p.length := by
  obtain ⟨inside,_,bound,_⟩ := h.bounds
  by_contra! ge
  rw [List.length_append] at inside
  have idx : q-p.length < u.length := by omega
  simp only [initial,List.getElem?_append_right ge,List.getElem?_eq_getElem idx,Option.getD_some]
    at bound
  have lower := hi _ (List.getElem_mem idx)
  omega

end Googology.Y.One.Spine
