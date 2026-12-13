import GoogologyProofs.Y.One.SpineInnerGap

namespace Googology.Y.One.Spine

/-- The target prefix is written by a single instruction at h, in the
history f. Positions in A are one-based starts, relative to f. A later
settled prefix at l bounds every finite part of the limiting word. -/
structure Writer (x T : ℕ → Word) (A : ℕ → Prop) (v f : Word) (h l : ℕ) : Prop where
  later : h < l
  before : (x h).dropLast.length < f.length + v.length
  written : f ++ v <+: (x (h+1)).dropLast
  upper : ∀ w, StablePrefix T w → f ++ w ≤ (x l).dropLast
  starts : A ((x h).dropLast.length + 1 - f.length)
  inside : ∀ w, StablePrefix T w → f ++ w <+: (x (h+1)).dropLast →
    A w.length → f.length + w.length ≤ (x h).dropLast.length + 1

/-- The sources of sufficiently late digits start past every fixed
prefix. Different instructions need not use the same history. -/
def WrittenLimit (x T : ℕ → Word) (A : ℕ → Prop) : Prop :=
  ∀ c, ∃ N, ∀ v : Word, N ≤ v.length → StablePrefix T v →
    ∃ f h l, f.length + c ≤ (x h).dropLast.length ∧ Writer x T A v f h l

variable {x T : ℕ → Word} {i r time : ℕ → ℕ}
variable {a b j k h n l : ℕ} {u v f p : Word}

def VisitStart (x : ℕ → Word) (i time : ℕ → ℕ) (T : ℕ → Word) (a j : ℕ) : Prop :=
  ∃ k p h, AtContext x time T a (k+1) p ∧
    offset i time T k ≤ j ∧ (∀ m > k, j < offset i time T m) ∧
    time k < h ∧ h < time (k+1) ∧ (p ++ [a]).length + j = (x h).length

theorem StablePrefix.below (st : StablePrefix T v) (anti : Antitone T) (k : ℕ) :
    v ≤ T k := by
  obtain ⟨m,fix⟩ := st
  exact (prefix_le (fix (max m k) (le_max_left _ _))).trans (anti (le_max_right _ _))

theorem prefix_context_le (f : Word) (le : u ≤ v) : f ++ u ≤ f ++ v := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact le_of_lt (List.Lex.append_left (· < ·) lt f)

theorem VisitStart.inside (start : VisitStart x i time T a v.length)
    (chain : TailChain x a time T) (t : Trace x i r) (seed : x 0 = [1,n+3])
    (pos : 0 < a) (ctx : AtContext x time T a (k+1) p)
    (high : h < time (k+1)) (low : offset i time T k ≤ (x h).length - (p ++ [a]).length)
    (st : StablePrefix T v) (part : p ++ [a] ++ v <+: (x (h+1)).dropLast) :
    (p ++ [a]).length + v.length ≤ (x h).dropLast.length + 1 := by
  obtain ⟨m,q,g,new,bound,last,_,_,sz⟩ := start
  have here := part.trans (t.keep seed high)
  rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat,
    show p ++ a :: T (k+1) = p ++ [a] ++ T (k+1) by simp] at here
  obtain ⟨z,eq⟩ := here
  rw [List.append_assoc (p ++ [a])] at eq
  have far := chain.after_prefix t seed pos st (k := k) ⟨z,List.append_cancel_left eq⟩
  rw [List.length_dropLast]
  rcases lt_trichotomy m k with lt|eq|gt
  · have := last k lt
    omega
  · subst m
    rw [new.unique ctx] at sz
    have len := part.length_le
    rw [List.length_append,List.length_dropLast] at len
    have gl : g < h+1 := (t.grows seed).lt_iff_lt.mp (by
      change (x g).length < (x (h+1)).length
      have := List.length_pos_iff.mpr (t.node seed (h+1)).single.1
      omega)
    have le : (x g).length ≤ (x h).length := (t.grows seed).monotone (Nat.le_of_lt_succ gl)
    omega
  · exact ((far m gt).not_ge bound).elim

end Googology.Y.One.Spine
