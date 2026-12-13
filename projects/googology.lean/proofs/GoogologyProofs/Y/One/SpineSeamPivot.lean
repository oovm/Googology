import GoogologyProofs.Y.One.SpineSeamRead

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p s z u v : Word} {a b d k n : ℕ}

/-- An extra whole copy cannot license a digit larger than the
one in the old block, as long as its preceding prefix is unchanged. -/
theorem copy_cap (g : Node (p ++ (a :: s) ++ [a+1])) (pos : 0 < a)
    (hi : ∀ y ∈ s, a < y) (pre : z ++ [b] <+: s) :
    ¬Standard (p ++ copies (a :: s) d ++ (a :: z) ++ [b+1]) := by
  let w := p ++ (a :: s) ++ [a+1]
  let v := p ++ copies (a :: s) d ++ (a :: z)
  have out := original g.std g.active (plain_output pos hi p (d+1))
  have part : v ++ [b] <+: p ++ copies (a :: s) (d+1) := by
    obtain ⟨t,e⟩ := pre
    refine ⟨t,?_⟩
    rw [copies_succ,← List.append_assoc p,List.append_assoc (p ++ copies (a :: s) d),
      List.cons_append,List.append_assoc (p ++ copies (a :: s) d),List.cons_append,e]
  have sub : v <+: p ++ copies (a :: s) (d+1) := (show v <+: v ++ [b] from ⟨_,rfl⟩).trans part
  have sz : w.length ≤ v.length := by
    simp only [w,v,List.length_append,List.length_cons,List.length_nil,block_size]
    omega
  rw [← out] at sub part
  obtain ⟨j,jp,e⟩ := prefix_read g.std g.active sub sz
  have len := part.length_le
  rw [← e,List.length_append,List.length_singleton,length g.std g.active,length g.std g.active] at len
  rw [← e] at part
  have equalSize : (read w (j+1)).length = (read w j ++ [b]).length := by
    simp only [List.length_append,List.length_singleton]
    unfold w
    rw [length g.std g.active, length g.std g.active];omega
  have pair := shorter_prefix (nested g.std g.active (m := j+1) (n :=
    (p ++ copies (a :: s) (d+1)).length - ((p ++ (a :: s) ++ [a+1]).length-1)) (by omega)) part
    equalSize.le
  have eq := pair.eq_of_length equalSize
  rw [next g.std g.active] at eq
  have val := List.singleton_inj.mp (List.append_cancel_left eq)
  intro std
  change Standard (v ++ [b+1]) at std
  rw [← e] at std
  have := maximal g.std g.active jp std
  omega

theorem TailChain.stable_difference (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (st : StablePrefix tail v) (sub : ¬v <+: tail k) :
    ∃ u : Word, ∃ lo hi, u ++ [lo] <+: v ∧ u ++ [hi] <+: tail k ∧ lo < hi ∧
      FutureMinimum i time tail k (u.length+1) := by
  obtain ⟨m,fix⟩ := st
  have small := (prefix_le (fix (max k m) (le_max_right _ _))).trans
    (chain.falls.antitone (le_max_left _ _))
  obtain ⟨u,lo,hi,w,rfl,old,lt,_⟩ := first_lower small List.nil_prefix List.nil_prefix sub
  have early := (show u <+: u ++ [hi] from ⟨_,rfl⟩).trans old
  have keep (l) (kl : k ≤ l) : u <+: tail l := by
    have late := (show u <+: u ++ lo :: w from ⟨_,rfl⟩).trans (fix (max l m) (le_max_right _ _))
    exact common_prefix early ((prefix_le late).trans (chain.falls.antitone (le_max_left _ _)))
      (chain.falls.antitone kl)
  have low (l) (kl : k ≤ l) : u.length < offset i time tail l :=
    (chain.pivot t seed pos l).shared (keep l kl) (keep _ (by omega))
  refine ⟨u,lo,hi,⟨w,by simp⟩,old,lt,low,?_⟩
  by_contra! miss
  have stayed := chain.keep_prefix t seed pos old (fun l kl => by
    have := low l kl
    have := miss l kl
    rw [List.length_append,List.length_singleton];omega) (max k m) (le_max_left _ _)
  have new := (show u ++ [lo] <+: u ++ lo :: w from ⟨w,by simp⟩).trans
    (fix (max k m) (le_max_right _ _))
  exact lt.ne (List.singleton_inj.mp (List.append_cancel_left
    ((shorter_prefix new stayed (by simp)).eq_of_length (by simp))))

end Googology.Y.One.Spine
