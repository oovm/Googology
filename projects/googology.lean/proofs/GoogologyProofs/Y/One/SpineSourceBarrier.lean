import GoogologyProofs.Y.One.SpineSourceDigit

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f u v z : Word} {a b k h m c : ℕ}

/-- A restart must first pass the minimum in the input, and then
pass it again in the first copy, independently of the search profile. -/
theorem Cut.source_barrier (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (old : AtContext x time tail a k z)
    (bad : Barrier (z ++ [a]) tail v b h) :
    ∃ m ≥ k, ∃ p M q j, AtContext x time tail a m p ∧ FutureMinimum i time tail m M ∧
      q < f.length ∧ p.length-q+M ≤ j ∧ M+j ≤ v.length+1 := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at this;omega
  have pos := Nat.zero_lt_of_lt lo
  have no : ¬Standard (z ++ a :: (v ++ [b])) := by
    intro good
    exact (bad.ceiling b (by simpa using good)).false
  obtain ⟨m,km,p,u,prev,later,run,t,s,j,ne,hi,g,l,jp,_,pre,lt,e,y,diff⟩ :=
    chain.fork_at cut.trace seed lo first old (le_max_left k h)
      (bad.fixed _ (le_max_right k h)) (w := []) (fun _ _ => List.nil_prefix) no
  have sub := shorter_prefix pre (show v <+: v ++ [b] from ⟨_,rfl⟩) (by simpa using lt)
  have stable : StablePrefix tail s := ⟨h,fun _ h' => pre.trans (bad.fixed _ h')⟩
  obtain ⟨q,left,d,row,plan,_,_⟩ := run.crossing ne hi g l e y diff
  obtain ⟨w,B,rest,form,shape,len,_,_⟩ := g.restart_shape ne jp e (chain.stable_high stable) plan left
  have before : q < f.length := by
    obtain ⟨pad,eq,ins,_⟩ := chain.context_extension cut.trace seed lo first prev
    rw [eq] at g plan left
    obtain ⟨_,_,id,nonempty,_⟩ := (chain.padding cut.trace seed lo first first).1
    have fne : f ≠ [] := by rw [id];simp [nonempty]
    exact (g.compress_plan pos fne ins hi plan left).1
  have st : StablePrefix tail (w ++ [B]) := stable.sub ⟨rest,by simp [shape]⟩
  obtain ⟨D,eq⟩ := chain.blocks cut.trace seed pos prev later
  have ins := List.append_cancel_left eq
  have miss : ¬w ++ [B] <+: tail m := by
    intro part
    have std := l.std
    rw [form,← List.cons_append,← List.append_assoc,ins] at std
    exact copy_cap (prev.node cut.trace seed) pos (chain.high m) part std
  obtain ⟨r,small,big,sl,bg,_,minimum⟩ := chain.stable_difference cut.trace seed pos st miss
  have inside : a :: tail m <+: u := by
    rw [ins]
    cases D with
    | zero => exact List.prefix_refl _
    | succ D => exact ⟨Prime.copies (a :: tail m) D,(copies_front _ _).symm⟩
  have prior : (a :: r) ++ [big] <+: u := by
    obtain ⟨w',er⟩ := bg
    exact List.IsPrefix.trans (show (a :: r) ++ [big] <+: a :: tail m from ⟨w',by simp [← er]⟩)
      inside
  have low : (a :: r) ++ [small] <+: (a :: w) ++ [B] := by
    obtain ⟨w',er⟩ := sl
    exact ⟨w',by simpa using congrArg (a :: ·) er⟩
  have bound := g.source_distance l pos run.inserted hi (plan.hit (legal g.std)) left form prior low diff
  refine ⟨m,km,p,r.length+1,q,j,prev,minimum,before,bound,?_⟩
  have sz := sl.length_le
  have sz' := sub.length_le
  rw [shape] at sz'
  simp only [List.length_append,List.length_cons,List.length_nil] at sz sz';omega

theorem Cut.double_minimum (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (old : AtContext x time tail a k z)
    (bad : Barrier (z ++ [a]) tail v b h) (minimum : FutureMinimum i time tail k c) :
    z.length-f.length + 2*c ≤ v.length := by
  obtain ⟨m,km,p,M,q,j,prev,future,before,lower,upper⟩ := cut.source_barrier chain first old bad
  obtain ⟨l,ml,e⟩ := future.2
  have le := minimum.1 l (km.trans ml)
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at this;omega
  have grow : z.length ≤ p.length := by
    rcases km.eq_or_lt with rfl|lt
    · rw [old.unique prev]
    have sub := (chain.earlier_block cut.trace seed (by omega) old prev lt).length_le
    rw [List.length_append] at sub;omega
  have start := (chain.padding cut.trace seed lo first old).2
  omega

end Googology.Y.One.Spine
