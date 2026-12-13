import GoogologyProofs.Y.One.SpineTranslateBlock

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a : ℕ} {u v : Word}

theorem BlockEcho.again (h : BlockEcho tail a) (st : StablePrefix tail (u ++ v)) (c : ℕ) :
    ∃ z : Word, ∃ δ > 0, c ≤ z.length ∧ StablePrefix tail (z ++ v.map (· + δ)) := by
  obtain ⟨k,fix⟩ := st
  obtain ⟨t,eq⟩ := fix k le_rfl
  obtain ⟨w,δ,pos,len,stable⟩ := h k c
  refine ⟨w ++ (a :: u).map (· + δ),δ,pos,by simp;omega,stable.sub ?_⟩
  exact ⟨(t ++ [a]).map (· + δ),by simp [← eq]⟩

/-- Any historical block occurs arbitrarily far out and arbitrarily
high up. Each iteration translates all entries by the same amount. -/
theorem BlockEcho.high (h : BlockEcho tail a) (k c N : ℕ) :
    ∃ z : Word, ∃ δ > N, c ≤ z.length ∧
    StablePrefix tail (z ++ ((a :: tail k) ++ [a]).map (· + δ)) := by
  induction N with
  | zero => exact h k c
  | succ N ih =>
    obtain ⟨u,δ,gt,_,st⟩ := ih
    obtain ⟨z,e,pos,le,next⟩ := h.again st c
    refine ⟨z,δ+e,by omega,le,?_⟩
    simpa only [List.map_map,Function.comp_def,Nat.add_assoc] using next

/-- Both endpoints can exceed any given height. The interior contains
a digit arbitrarily far above them and stays strictly above them. -/
def HighExcursions (tail : ℕ → Word) : Prop :=
  ∀ c N : ℕ, ∃ z : Word, ∃ b > N, ∃ v : Word, c ≤ z.length ∧
    StablePrefix tail (z ++ ((b :: v) ++ [b])) ∧
    (∀ y ∈ v, b < y) ∧ ∃ y ∈ v, b+N < y

theorem BlockEcho.excursions (h : BlockEcho tail a) (chain : TailChain x a time tail) :
    HighExcursions tail := by
  intro c N
  obtain ⟨u,d,gt,_,l,stay⟩ := h.high 0 0 N
  have mem : a+d ∈ tail l := (stay l le_rfl).mem (by simp)
  obtain ⟨z,e,pos,le,st⟩ := h.high l c N
  refine ⟨z,a+e,by omega,(tail l).map (· + e),le,by simpa using st,?_,a+d+e,?_,by omega⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact Nat.add_lt_add_right (chain.high l v hv) _
  · exact List.mem_map.mpr ⟨_,mem,rfl⟩

end Googology.Y.One.Spine
