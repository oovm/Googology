import GoogologyProofs.Y.One.SpineForkPlan

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {f p u s v : Word} {a n c j k q d row : ℕ}

/-- Read length and starting position both refer to the same limiting
tail. The two lengths are measured before and after the lowered tip. -/
def StableRestart (f : Word) (a : ℕ) (tail : ℕ → Word) (c q d row : ℕ) : Prop :=
  ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ c ≤ t.length ∧
    StablePrefix tail (z ++ b :: t) ∧ (∀ y ∈ t, b < y) ∧
    Sequence.Legal (f ++ (a :: z) ++ [b+1]) ∧ Profile (f ++ (a :: z) ++ [b+1]) q d row

theorem Node.restart_shape (g : Node (p ++ a :: v)) (ne : v ≠ [])
    (pos : 0 < j) (e : read (p ++ a :: v) j = p ++ a :: s)
    (high : ∀ y ∈ s, a < y) (plan : Profile (p ++ a :: v) q d row) (lt : q < p.length) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, v = z ++ [b+1] ∧ s = z ++ b :: t ∧
      j = t.length+1 ∧ (∀ y ∈ t, b < y) ∧ 0 < d+row := by
  let w := p ++ a :: v
  have size := g.tip_large
  let b := tip w - 1
  have id : tip w = b+1 := by unfold b w;omega
  have decomp : v = v.dropLast ++ [b+1] := by
    have h := word_tip g
    rw [List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne,
      List.append_assoc,List.cons_append,id] at h
    exact (List.cons.inj (List.append_cancel_left h)).2
  have big : a < b := by
    have first := nested g.std g.active (show 1 ≤ j from pos)
    have zeroEq : digit (p ++ a :: v) 0 = b := Nat.succ.inj (g.digit_zero_eq.trans id)
    rw [show 1 = 0+1 from rfl,next g.std g.active,zero g.std g.active,e,zeroEq,
      List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne] at first
    obtain ⟨t,eq⟩ := first
    rw [List.append_assoc (p ++ a :: v.dropLast),List.append_assoc,List.cons_append] at eq
    apply high
    rw [← (List.cons.inj (List.append_cancel_left eq)).2]
    simp
  have hard : ¬Plain (p ++ a :: v) := by
    intro plain
    have hit := plan.hit (legal g.std)
    have below := g.root_minimum hit lt (by simp)
    rw [show (initial (p ++ a :: v)).value p.length = a by simp [initial]] at below
    have tipEq := plain.root_value g hit
    unfold w at id
    omega
  obtain ⟨t,eq,len,hi⟩ := g.read_high hard pos
  rw [e,List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne,
    List.append_assoc,List.cons_append] at eq
  refine ⟨_,b,t,decomp,(List.cons.inj (List.append_cancel_left eq)).2,len.symm,
    fun _ hy => ?_,plan.positive g hard⟩
  have := hi _ hy
  unfold w at id
  omega

theorem Cut.long_restart (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (c : ℕ) :
    ∃ q < f.length, ∃ d < a, ∃ row < a, 0 < d+row ∧
      (initial f).value q + d + row + 1 ≤ a ∧ StableRestart f a tail c q d row := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨m,cm,p,u,w,y,prev,_,h,st,v,s,j,ne,hi,g,l,pos,early,pre,lt,e,b,diff⟩ :=
    cut.stable_fork chain first c
  obtain ⟨q,left,d,row,plan,_,dist⟩ := h.crossing ne hi g l e b diff
  have sub := st.sub (shorter_prefix pre (show w <+: w ++ [y] from ⟨_,rfl⟩)
    (by simpa using lt))
  obtain ⟨z,B,t,form,shape,len,high,cost⟩ :=
    g.restart_shape ne pos e (chain.stable_high sub) plan left
  have lo := h.floor
  obtain ⟨pad,rfl,ins,padsize⟩ := chain.context_extension cut.trace seed lo first prev
  have fne : f ≠ [] := by
    obtain ⟨_,_,eq,ne,_,_⟩ := (chain.padding cut.trace seed lo first first).1
    rw [eq];simp [ne]
  obtain ⟨small,leg,base,budget⟩ :=
    g.compress_plan (Nat.zero_lt_of_lt lo) fne ins hi plan left
  rw [List.length_append] at dist
  rw [shape,List.length_append,List.length_cons] at early
  rw [form,← List.cons_append,← List.append_assoc] at leg base
  exact ⟨q,small,d,by omega,row,by omega,cost,budget,z,B,t,by omega,by omega,
    shape ▸ sub,high,leg,base⟩

end Googology.Y.One.Spine
