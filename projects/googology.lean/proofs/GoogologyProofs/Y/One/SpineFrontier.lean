import GoogologyProofs.Y.One.SpineGaps

namespace Googology.Y.One.Spine
open Prime (Single)

variable {w p u : Word} {a b : ℕ} {n : ℕ}

def advance (h x : ℕ) := if x ≤ h then x+1 else h

/-- Largest supported digit. The leading entry is not a parent above 1. -/
def frontier (w : Word) := w.tail.foldl advance 2

theorem frontier_append (ne : p ≠ []) (u : Word) :
    frontier (p ++ u) = u.foldl advance (frontier p) := by
  cases p with
  | nil => contradiction
  | cons a p => simp [frontier]

theorem fold_floor (l : a ≤ b) (h : ∀ y ∈ u, a ≤ y+1) :
    a ≤ u.foldl advance b := by
  induction u generalizing b with
  | nil => exact l
  | cons x u ih =>
    rw [List.foldl_cons]
    rw [List.forall_mem_cons] at h
    exact ih (by unfold advance;split <;> [exact h.1;exact l]) h.2

theorem Chain.single (h : Chain w a) : Single w := by
  cases h.weaken (by decide : 2 ≤ 2) h.large with
  | base g => exact g
  | step t _ => have := t.large;omega

theorem Chain.le_frontier (h : Chain w a) : a ≤ frontier w := by
  induction h with
  | @base p s =>
    cases p with
    | nil => exact (s.1 rfl).elim
    | cons x p =>
      change 2 ≤ p.foldl advance 2
      apply fold_floor le_rfl
      intro y m
      obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp m
      have k := s.2 (j+1) (by omega) (by simp;omega)
      simp [initial,List.getElem?_eq_getElem l] at k
      omega
  | @step p a s f hi ih =>
    rw [frontier_append f.single.1,List.foldl_cons,advance,ite_eq_left ih]
    exact fold_floor le_rfl fun x m => by have := hi x m;omega

theorem frontier_chain (g : Single w) : Chain w (frontier w) := by
  induction w using List.reverseRecOn with
  | nil => exact (g.1 rfl).elim
  | append_singleton w b ih =>
    by_cases ne : w = []
    · subst w;exact Chain.base g
    have l := List.length_pos_iff.mpr ne
    have old := ih (single_prefix g ne ⟨_,rfl⟩)
    have big : 1 < b := by simpa [initial] using g.2 w.length l (by simp)
    rw [frontier_append ne,List.foldl_cons,List.foldl_nil,advance]
    split
    next le => exact Chain.step (old.weaken big le) (s := []) (by simp)
    next gt => exact old.extend (by simp;omega)

theorem chain_iff (g : Single w) : Chain w a ↔ 2 ≤ a ∧ a ≤ frontier w :=
  ⟨fun h => ⟨h.large,h.le_frontier⟩,fun h => (frontier_chain g).weaken h.1 h.2⟩

theorem gaps_exec (g : Node w) (e : machine.exec w (n,b) p) :
    gaps.exec w (n,b) p ↔ frontier p.dropLast < b := by
  have s : Single p.dropLast := by
    rw [e.2.2.2,List.dropLast_concat]
    exact g.single_read e.1
  exact ⟨fun h => lt_of_not_ge fun le => h.2 ((chain_iff s).mpr ⟨e.2.1.le,le⟩),
    fun l => ⟨e,fun f => l.not_ge f.le_frontier⟩⟩

theorem frontier_criterion : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i d, x 0 = [1,n+3] ∧ Trace x i d ∧
      ∀ k, frontier (x (k+1)).dropLast < d k := by
  rw [gaps_criterion]
  constructor
  · rintro h ⟨n,x,i,d,z,t,gate⟩
    exact h ⟨n,x,i,d,z,t,fun k f => (gate k).not_ge f.le_frontier⟩
  · rintro h ⟨n,x,i,d,z,t,gate⟩
    exact h ⟨n,x,i,d,z,t,fun k => (gaps_exec (t.node z k)
      (show machine.exec (x k) (i k,d k) (x (k+1)) from t k)).mp ⟨t k,gate k⟩⟩

end Googology.Y.One.Spine
