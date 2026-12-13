import GoogologyProofs.Y.One.SpineTailGap

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n b : ℕ} {p u v : Word}

theorem first_rejection (std : Standard p) (no : ¬Standard (p ++ v)) :
    ∃ u : Word, ∃ b : ℕ, u ++ [b] <+: v ∧ Standard (p ++ u) ∧
      ¬Standard (p ++ u ++ [b]) := by
  induction v generalizing p with
  | nil => exact (no (by simpa using std)).elim
  | cons d v ih =>
    by_cases s : Standard (p ++ [d])
    · obtain ⟨u,b,pre,ok,bad⟩ := ih s (by simpa using no)
      obtain ⟨w,eq⟩ := pre
      exact ⟨d :: u,b,⟨w,by simp [← eq]⟩,by simpa using ok,by simpa using bad⟩
    · exact ⟨[],d,⟨v,rfl⟩,by simpa using std,by simpa using s⟩

/-- The rejected entry and its whole left context remain fixed.
All standard digits in that context must be strictly smaller. -/
structure Barrier (p : Word) (tail : ℕ → Word) (u : Word) (b k : ℕ) : Prop where
  valid : Standard (p ++ u)
  ceiling : ∀ d, Standard (p ++ u ++ [d]) → d < b
  fixed : ∀ l ≥ k, u ++ [b] <+: tail l

theorem stabilize_digit (fall : StrictAnti tail) (sub : ∀ l ≥ n, u <+: tail l) :
    ∃ k ≥ n, ∃ b : ℕ, ∀ l ≥ k, u ++ [b] <+: tail l := by
  classical
  have h (l) (nl : n ≤ l) : ∃ b : ℕ, u ++ [b] <+: tail l := by
    obtain ⟨v,e⟩ := sub l nl
    cases v with
    | nil =>
      have eq : u = tail l := by simpa using e
      have le := prefix_le (sub (l+1) (by omega))
      rw [eq] at le
      exact ((fall (Nat.lt_succ_self l)).not_ge le).elim
    | cons d v => exact ⟨d,v,by simpa using e⟩
  have ex : ∃ b : ℕ, ∃ k ≥ n, u ++ [b] <+: tail k := by
    obtain ⟨b,hb⟩ := h n le_rfl
    exact ⟨b,n,le_rfl,hb⟩
  obtain ⟨k,nk,v,hv⟩ := Nat.find_spec ex
  refine ⟨k,nk,Nat.find ex,fun l kl => ?_⟩
  obtain ⟨d,hd⟩ := h l (nk.trans kl)
  have le : Nat.find ex ≤ d := Nat.find_min' ex ⟨l,nk.trans kl,hd⟩
  rcases le.eq_or_lt with eq|lt
  · rwa [eq]
  obtain ⟨s,hs⟩ := hd
  have dec := fall.antitone kl
  rw [← hv,← hs,List.append_assoc,List.append_assoc,List.singleton_append,
    List.singleton_append] at dec
  exact (dec.not_gt (at_digit lt)).elim

def StablePrefix (tail : ℕ → Word) (u : Word) : Prop :=
  ∃ k, ∀ l ≥ k, u <+: tail l

theorem stable_length (fall : StrictAnti tail) (d : ℕ) :
    ∃ u : Word, u.length = d ∧ StablePrefix tail u := by
  induction d with
  | zero => exact ⟨[],rfl,0,fun _ _ => List.nil_prefix⟩
  | succ d ih =>
    obtain ⟨u,len,k,sub⟩ := ih
    obtain ⟨l,_,b,h⟩ := stabilize_digit fall sub
    exact ⟨u ++ [b],by simp [len],l,h⟩

theorem TailChain.barrier_or_prefixes (c : TailChain x a time tail) (std : Standard p) :
    (∃ u b k, Barrier p tail u b k) ∨
    (∀ u, StablePrefix tail u → Standard (p ++ u)) := by
  by_cases h : ∀ u, StablePrefix tail u → Standard (p ++ u)
  · exact .inr h
  push Not at h
  obtain ⟨v,⟨k,sub⟩,no⟩ := h
  obtain ⟨u,b,pre,ok,bad⟩ := first_rejection std no
  have pos : 0 < b := by
    obtain ⟨_,_,high⟩ := c.visits k
    exact Nat.zero_lt_of_lt (high b ((pre.trans (sub k le_rfl)).mem (by simp)))
  exact .inl ⟨u,b,k,ok,fun d s => lt_of_not_ge fun le => bad (Fan.lower_to s pos le),
    fun l kl => pre.trans (sub l kl)⟩

end Googology.Y.One.Spine
