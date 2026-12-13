import GoogologyProofs.Y.One.SpineTransferCone

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l n b : ℕ} {p q v : Word}

def Pad (p : Word) (a b : ℕ) : Prop :=
  ∃ f u : Word, p = f ++ u ∧ f ≠ [] ∧ b ≤ u.length ∧ ∀ y ∈ u, a ≤ y

theorem Pad.append {u : Word} (pad : Pad p a b) (hi : ∀ y ∈ u, a ≤ y) :
    Pad (p ++ u) a (b+u.length) := by
  obtain ⟨f,w,rfl,ne,le,h⟩ := pad
  exact ⟨f,w ++ u,List.append_assoc _ _ _,ne,by simp [le],List.forall_mem_append.mpr ⟨h,hi⟩⟩

theorem Pad.shrink (pad : Pad p a b) (le : n ≤ b) : Pad p a n := by
  obtain ⟨f,w,e,ne,size,hi⟩ := pad
  exact ⟨f,w,e,ne,le.trans size,hi⟩

theorem AtContext.node (ctx : AtContext x time tail a k p) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) : Node (p ++ (a :: tail k) ++ [a+1]) := by
  rw [← show x (time k) = _ from ctx]
  exact t.node seed _

theorem AtContext.head (ctx : AtContext x time tail a k p) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) : Standard (p ++ a :: tail k) :=
  prefix_standard (ctx.node t seed).std ⟨_,rfl⟩

theorem AtContext.single (ctx : AtContext x time tail a k p) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (ne : p ≠ []) : Prime.Single p :=
  single_prefix (ctx.node t seed).single ne ⟨_,List.append_assoc _ _ _ |>.symm⟩

/-- The old tail itself occurs in both contexts, even when the actual
run stopped midway through a copy and then chose different roots. -/
theorem TailChain.bridge (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (new : AtContext x time tail a (k+1) q) (pad : Pad p a b) :
    ∃ u : Word, q = p ++ u ∧ Runway p u a b ∧ Standard (q ++ a :: tail k) ∧
      Pad q a (b + ((tail k).length+1)) := by
  have pos := Nat.zero_lt_of_lt lo
  obtain ⟨d,rfl⟩ := chain.blocks t seed pos old new
  let s := a :: tail k
  have high : ∀ y ∈ s, a-1 < y :=
    List.forall_mem_cons.mpr ⟨by omega,fun y hy => by have := chain.high k y hy;omega⟩
  have ins : ∀ y ∈ copies s d, a ≤ y := fun y hy => by
    have := many_above high d y hy
    omega
  have ne : p ≠ [] := by
    obtain ⟨_,_,e,h,_⟩ := pad
    rw [e];simp [h]
  have out := plain_output pos (chain.high k) p (d+1)
  have g := old.node t seed
  have std : Standard (p ++ copies (a :: tail k) (d+1)) := .next g.std ⟨_,g.single.1,out⟩
  rw [copies_succ,← List.append_assoc] at std
  refine ⟨_,rfl,⟨lo,old.single t seed ne,new.single t seed (by simp [ne]),ins,pad⟩,std,?_⟩
  apply (pad.append ins).shrink
  rw [block_size]
  simp [s]

/-- For any number of intervening visits, transfer all admissible
shorter tails below the current one, with a single fixed length bound. -/
theorem TailChain.transfer (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (new : AtContext x time tail a l q)
    (small : v ≤ tail l) (high : ∀ y ∈ v, a < y) (size : v.length ≤ b+1)
    (std : Standard (q ++ a :: v)) : Standard (p ++ a :: v) := by
  have pads (j) (kj : k ≤ j) (w : Word) (ctx : AtContext x time tail a j w) : Pad w a b := by
    induction kj generalizing w with
    | refl => rwa [ctx.unique old]
    | @step j kj ih =>
      obtain ⟨z,prev⟩ := chain.context j
      obtain ⟨_,_,_,_,more⟩ := chain.bridge t seed lo prev ctx (ih z prev)
      exact more.shrink (by omega)
  induction kl generalizing q with
  | refl => rwa [old.unique new]
  | @step l kl ih =>
    obtain ⟨w,prev⟩ := chain.context l
    obtain ⟨u,rfl,h,right,_⟩ := chain.bridge t seed lo prev new (pads l kl w prev)
    have bound := small.trans (chain.falls.antitone (Nat.le_succ l))
    exact ih prev bound (h.cone (prev.head t seed) right bound high size std)

theorem TailChain.project (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (pre : v <+: tail l) (size : v.length ≤ b+1) :
    Standard (p ++ a :: v) := by
  obtain ⟨q,ctx⟩ := chain.context l
  apply chain.transfer t seed lo old pad kl ctx (prefix_le pre) (fun y hy => chain.high l y (pre.mem hy)) size
  obtain ⟨u,e⟩ := pre
  exact prefix_standard (ctx.head t seed) ⟨u,by simp [e]⟩

end Googology.Y.One.Spine
