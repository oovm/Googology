import GoogologyProofs.Y.One.SpineForkLimit

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {f p u z t w : Word} {a b k n q d row : ℕ}

/-- Inserting columns before the marker preserves a plan whose
root lies strictly to the left, even on nonstandard inputs. -/
theorem Profile.insert_before (plan : Profile (f ++ a :: z) q d row)
    (left : q < f.length) (pos : 0 < a)
    (ins : ∀ y ∈ u, a ≤ y) (hi : ∀ y ∈ z, a ≤ y)
    (leg : Sequence.Legal (f ++ u ++ a :: z)) (live : Active (f ++ u ++ a :: z)) :
    Profile (f ++ u ++ a :: z) q d row := by
  let m := (f ++ a :: z).length-1
  have le : f.length ≤ m := by simp [m]
  have idx : (f ++ u ++ a :: z).length-1 = Insert.move f.length u.length m := by
    rw [Insert.after _ le]
    simp [m];omega
  have len : (f ++ u ++ a :: z).length = Insert.move f.length u.length m + 1 := by
    rw [← idx];simp;omega
  rw [Active,idx] at live
  obtain ⟨v,e,_⟩ := RootSearch.active leg len live
  obtain ⟨h,run,id,depth,last⟩ := plan
  obtain ⟨root,hd,hr⟩ := (Insert.weak_aligned f pos hi ins).plan run e
  unfold Profile
  rw [idx]
  exact ⟨v,e,root.trans (by rw [id,Insert.before _ left]),hd.trans depth,hr.trans last⟩

/-- A stable prefix and the plan on its raised last digit are shared
by all the contexts. Standardness is a separate question. -/
theorem TailChain.same_restart (chain : TailChain x a time tail) (trace : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (first : AtContext x time tail a 0 f)
    (ctx : AtContext x time tail a k p) (left : q < f.length)
    (st : StablePrefix tail (z ++ b :: t))
    (plan : Profile (f ++ (a :: z) ++ [b+1]) q d row) :
    Sequence.Legal (p ++ (a :: z) ++ [b+1]) ∧ Profile (p ++ (a :: z) ++ [b+1]) q d row := by
  have high := chain.stable_high st
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have big := high.2.1
  have hi : ∀ y ∈ z ++ [b+1], a ≤ y :=
    List.forall_mem_append.mpr ⟨fun _ h => (high.1 _ h).le,by simp;omega⟩
  obtain ⟨u,rfl,ins,_⟩ := chain.context_extension trace seed lo first ctx
  have old := legal (ctx.head trace seed)
  have leg : Sequence.Legal (f ++ u ++ a :: (z ++ [b+1])) := by
    refine ⟨List.forall_mem_append.mpr ⟨fun _ h => old.1 _ (List.mem_append_left _ h),
      List.forall_mem_cons.mpr ⟨by omega,fun _ h => by have := hi _ h;omega⟩⟩,.inr ?_⟩
    have head := old.2.resolve_left (by simp)
    cases f with
    | nil => simp at left
    | cons y f => exact head
  have live : Active (f ++ u ++ a :: (z ++ [b+1])) := by
    rw [← List.cons_append,← List.append_assoc]
    change 1 < tip ((f ++ u) ++ (a :: z) ++ [b+1])
    rw [tip_end];omega
  rw [List.append_assoc,List.cons_append] at plan
  rw [List.append_assoc (f ++ u),List.cons_append]
  exact ⟨leg,plan.insert_before left (by omega) ins hi leg live⟩

def UniformRestarts (x : ℕ → Word) (a : ℕ) (time : ℕ → ℕ) (tail : ℕ → Word) (f : Word) : Prop :=
  ∃ q < f.length, ∃ d row, 0 < d+row ∧ (initial f).value q + d + row + 1 ≤ a ∧
    ∀ c : ℕ, ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ c ≤ t.length ∧
      StablePrefix tail (z ++ b :: t) ∧ (∀ y ∈ t, b < y) ∧
      ∀ k p, AtContext x time tail a k p →
        Sequence.Legal (p ++ (a :: z) ++ [b+1]) ∧ Profile (p ++ (a :: z) ++ [b+1]) q d row

theorem Cut.uniform_restarts (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) : UniformRestarts x a time tail f := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have big := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at big
    omega
  obtain ⟨q,left,d,row,cost,budget,rep⟩ := cut.fixed_restart chain first
  refine ⟨q,left,d,row,cost,budget,fun c => ?_⟩
  obtain ⟨m,cm,z,b,t,len,size,st,hi,_,plan⟩ := rep c
  exact ⟨z,b,t,cm.trans len,cm.trans size,st,hi,
    fun _ _ ctx => chain.same_restart cut.trace seed lo first ctx left st plan⟩

end Googology.Y.One.Spine
