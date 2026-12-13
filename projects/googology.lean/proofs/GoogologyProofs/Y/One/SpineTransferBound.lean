import GoogologyProofs.Y.One.SpineTransferChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l n b j : ℕ} {p q u v : Word}

/-- All columns between the first and present marker count, including
every completed copy, with no estimate on the intervening searches. -/
theorem TailChain.padding (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (first : AtContext x time tail a 0 q)
    (old : AtContext x time tail a k p) :
    Pad p a (p.length - q.length) ∧ q.length + k ≤ p.length := by
  induction k generalizing p with
  | zero =>
    rw [old.unique first,Nat.sub_self]
    have ne : q ≠ [] := by
      rintro rfl
      have eq := (legal (first.head t seed)).2.resolve_left (by simp)
      simp at eq
      omega
    exact ⟨⟨q,[],by simp,ne,le_rfl,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨z,prev⟩ := chain.context k
    obtain ⟨pad,le⟩ := ih prev
    obtain ⟨u,rfl,h,_,_⟩ := chain.bridge t seed lo prev old pad
    obtain ⟨d,e⟩ := chain.blocks t seed (Nat.zero_lt_of_lt lo) prev old
    have len := congrArg List.length (List.append_cancel_left e)
    rw [block_size] at len
    rw [List.length_append]
    exact ⟨(pad.append h.inserted).shrink (by omega),by simp at len;omega⟩

/-- One bridge suffices for the entire common prefix: the next context
has gained at least one full old block, so it can already project the
requested prefix through any number of later visits. -/
theorem TailChain.project_common (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (pre : v <+: tail l)
    (left : u <+: tail k) (right : u <+: v) (size : v.length ≤ u.length+1+b) :
    Standard (p ++ a :: v) := by
  rcases kl.eq_or_lt with rfl|lt
  · obtain ⟨w,e⟩ := pre
    exact prefix_standard (old.head t seed) ⟨w,by simp [e]⟩
  obtain ⟨z,ctx⟩ := chain.context (k+1)
  obtain ⟨w,rfl,h,upper,more⟩ := chain.bridge t seed lo old ctx pad
  have small := (prefix_le pre).trans (chain.falls lt).le
  have long := chain.project t seed lo ctx more lt pre (by have := left.length_le;omega)
  exact h.common (old.head t seed) upper small (fun y hy => chain.high l y (pre.mem hy))
    right left size long

/-- Every disagreement, including transient ones, has to occur after
a protected interval starting at the first future change. -/
theorem TailChain.rejection (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (pre : v <+: tail l)
    (bad : ¬Standard (p ++ a :: v)) (low : ∀ h ≥ k, j ≤ offset i time tail h) :
    j + b < v.length := by
  have gt : b+1 < v.length := lt_of_not_ge fun le =>
    bad (chain.project t seed lo old pad kl pre le)
  obtain ⟨w,first,_,len⟩ := (chain.pivot t seed (Nat.zero_lt_of_lt lo) k).prefix
  change w.length+1 = offset i time tail k at len
  have bound := low k le_rfl
  let u := (tail k).take (j-1)
  have size : u.length = j-1 := by
    have := first.length_le
    simp only [u,List.length_take];omega
  have left : u <+: tail k := List.take_prefix _ _
  by_cases zero : j = 0
  · omega
  have right := chain.keep_prefix t seed (Nat.zero_lt_of_lt lo) left
    (fun h kh => by have := low h kh;omega) l kl
  rcases le_total u.length v.length with le|le
  · exact lt_of_not_ge fun lim => bad (chain.project_common t seed lo old pad kl pre left
      (shorter_prefix right pre le) (by omega))
  · have sub := (shorter_prefix pre right le).trans left
    obtain ⟨s,e⟩ := sub
    exact (bad (prefix_standard (old.head t seed) ⟨s,by simp [e]⟩)).elim

end Googology.Y.One.Spine
