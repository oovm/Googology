import GoogologyProofs.Y.One.SpineReplayFault

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s : Word} {a l k j q : ℕ}

/-- Exact failure data on the original trace, indexed from the
actual floor visit and its chosen column, not from a limiting tail. -/
def ReplayAt (x : ℕ → Word) (i r : ℕ → ℕ) (p s : Word) (a l k j q : ℕ) : Prop :=
  ∃ h : ℕ, ∃ w : Word, ∃ y : ℕ, let u := copies (a :: s) h
    w ++ [y] <+: s ∧ a < r l ∧ r l ≤ y ∧ i l % (s.length+1) = w.length+1 ∧
    x (l+1) = p ++ u ++ a :: (w ++ [r l]) ∧
    (∀ z, l < z → z < k → Replays x i r p u z) ∧
    Fault x i r p u a k j q 0 1 ∧ (initial p).value q + 2 = a ∧
    j = p.length-q+(w.length+1) ∧
    digit (eraseAt p u (x k)) j + a = r l + tip (x k) ∧
    digit (x k) j + a = y+1 + tip (x k)

theorem Cut.exact_replay (c : Cut x i r) (anc : NearAnchor p a) (hi : ∀ y ∈ s, a < y)
    (start : x l = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (l+1)) :
    ∃ k > l, ∃ j q, ReplayAt x i r p s a l k j q := by
  obtain ⟨n,seed⟩ := c.seed
  have pos : 0 < a := by obtain ⟨_,_,_,e,_⟩ := anc;omega
  obtain ⟨h,w,y,sub,large,cap,idx,out,ins,old,ready,band⟩ := c.replay_origin pos hi start floor
  have init : eraseAt p (copies (a :: s) h) (x (l+1)) = p ++ a :: (w ++ [r l]) := by
    rw [out,eraseAt_eq]
  obtain ⟨k,lk,prev,_,j,q,d,row,fault⟩ :=
    c.trace.fault seed pos ins floor (by rwa [init]) (by rwa [init]) band
  obtain ⟨rfl,rfl,val,eq,low,high⟩ := fault.exact_read c.trace seed anc lk floor sub large cap out
  exact ⟨k,lk,j,q,h,w,y,sub,large,cap,idx,out,prev,fault,val,eq,low,high⟩

theorem ReplayAt.bounds (h : ReplayAt x i r p s a l k j q) :
    CopyFault x i r p s a l k j q 0 1 ∧ (initial p).value q + 2 = a ∧
      j = p.length-q+i l % (s.length+1) ∧
      (j < i k ∨ (j = i k ∧ r l + tip (x k) < r k + a)) ∧
      r l + tip (x k) < digit (x k) j + a := by
  obtain ⟨h,w,y,_,_,cap,idx,out,prev,fault,val,eq,lo,up⟩ := h
  obtain ⟨v,z,form,_,_,_,mismatch⟩ := fault.mismatch
  have use : j < i k ∨ (j = i k ∧ r l + tip (x k) < r k + a) := by
    rcases mismatch.used with lt|⟨rfl,lt⟩
    · exact .inl lt
    rw [form,eraseAt_eq] at lo
    rw [form]
    exact .inr ⟨rfl,by omega⟩
  have le : j ≤ i k := by rcases use with h|h <;> omega
  exact ⟨⟨h,⟨_,out⟩,prev,fault,by omega,le⟩,val,by rw [idx,eq],use,by omega⟩

end Googology.Y.One.Spine
