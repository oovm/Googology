import GoogologyProofs.Y.One.SpineSeamVisit

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f u v z : Word} {a b k h m c : ℕ}

/-- The first unequal read encountered on the way to a fixed rejection.
The prefix on the two machines is the same up to the inserted block. -/
def SplitAt (x : ℕ → Word) (i time : ℕ → ℕ) (tail : ℕ → Word)
    (a m : ℕ) (f p v : Word) : Prop :=
  ∃ u s t : Word, ∃ j q M : ℕ, AtContext x time tail a m p ∧
    AtContext x time tail a (m+1) (p ++ u) ∧ q < f.length ∧
    Profile (p ++ a :: t) q 0 1 ∧ Profile (p ++ u ++ a :: t) q 0 1 ∧
    read (p ++ a :: t) j = p ++ a :: s ∧ read (p ++ u ++ a :: t) j = p ++ u ++ a :: s ∧
    s <+: v ∧ FutureMinimum i time tail m M ∧ j = p.length-q+M ∧
    M ≤ t.length ∧ s.length+1 = t.length+j ∧
    digit (p ++ a :: t) j < digit (p ++ u ++ a :: t) j

theorem Cut.split_at_barrier (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a)
    (old : AtContext x time tail a k z) (bad : Barrier (z ++ [a]) tail v b h) :
    ∃ m ≥ k, ∃ p, SplitAt x i time tail a m f p v := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by obtain ⟨_,_,_,ha,_⟩ := anchor;omega
  have no : ¬Standard (z ++ a :: (v ++ [b])) := by
    intro good
    exact (bad.ceiling b (by simpa using good)).false
  obtain ⟨m,km,p,u,prev,later,run,t,s,j,ne,hi,g,l,pos,_,pre,lt,e,y,diff⟩ :=
    chain.fork_at cut.trace seed lo first old (le_max_left k h)
      (bad.fixed _ (le_max_right k h)) (w := []) (fun _ _ => List.nil_prefix) no
  have sub := shorter_prefix pre (show v <+: v ++ [b] from ⟨_,rfl⟩) (by simpa using lt)
  have stable : StablePrefix tail s :=
    ⟨h,fun _ h' => pre.trans (bad.fixed _ h')⟩
  obtain ⟨q,left,d,row,plan,other,_⟩ := run.crossing ne hi g l e y diff
  obtain ⟨w,B,rest,form,shape,len,_,_⟩ := g.restart_shape ne pos e (chain.stable_high stable) plan left
  obtain ⟨pad,eq,ins,_⟩ := chain.context_extension cut.trace seed lo first prev
  have mark : NearAnchor p a := eq.symm ▸ anchor.extend ins
  have before : q < f.length := by
    rw [eq] at g plan left
    obtain ⟨_,_,id,nonempty,_⟩ := (chain.padding cut.trace seed lo first first).1
    have fne : f ≠ [] := by rw [id];simp [nonempty]
    exact (g.compress_plan (Nat.zero_lt_of_lt lo) fne ins hi plan left).1
  have above := chain.stable_high stable
  rw [shape,List.forall_mem_append,List.forall_mem_cons] at above
  have force := g
  have search := plan
  rw [form,← List.cons_append,← List.append_assoc] at force search
  obtain ⟨rfl,rfl,unit⟩ := mark.forces force above.1 above.2.1 search left
  have st : StablePrefix tail (w ++ [B]) := stable.sub ⟨rest,by simp [shape]⟩
  obtain ⟨u',_,_,sl,_,_,minimum,index,_,dir⟩ :=
    chain.first_split cut.trace seed (by omega) prev later st form left unit g l plan other ⟨s,e,y⟩ diff
  have le := sl.length_le
  refine ⟨m,km,p,u,s,t,j,q,u'.length+1,prev,later,before,plan,other,e,y,sub,minimum,index,?_,?_,dir⟩
  · simpa [form] using le
  · simp only [shape,form,List.length_append,List.length_cons,List.length_nil];omega

/-- An old context cannot reject a stable digit too early. The minimum
contributes twice: once before restart and once in the new read. -/
theorem Cut.barrier_length (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a)
    (old : AtContext x time tail a k z) (bad : Barrier (z ++ [a]) tail v b h)
    (minimum : FutureMinimum i time tail k c) :
    z.length-f.length + 2*c ≤ v.length := by
  obtain ⟨m,km,p,u,s,t,j,q,M,prev,_,before,_,_,_,_,pre,future,index,sz,eq,_⟩ :=
    cut.split_at_barrier chain first anchor old bad
  obtain ⟨l,ml,e⟩ := future.2
  have lower := minimum.1 l (km.trans ml)
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by obtain ⟨_,_,_,ha,_⟩ := anchor;omega
  have grow : z.length ≤ p.length := by
    rcases km.eq_or_lt with rfl|lt
    · rw [old.unique prev]
    have sub := (chain.earlier_block cut.trace seed (by omega) old prev lt).length_le
    rw [List.length_append] at sub
    omega
  have start := (chain.padding cut.trace seed lo first old).2
  have := pre.length_le
  omega

end Googology.Y.One.Spine
