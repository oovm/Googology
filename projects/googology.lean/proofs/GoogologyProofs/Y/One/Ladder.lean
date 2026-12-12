import GoogologyProofs.Y.One.PanelBoundary

namespace Googology.Y.One.Ladder
open BM4

def Twin (c : Column) (j : ℕ) := c.height = 2 ∧ ∀ r, r < 2 → c.parent r = j

def PairAt (s : Tape) (j : ℕ) :=
  (cell s j).height = 1 ∧ (cell s j).parent 0 = j-2 ∧ Twin (cell s (j+1)) j

private theorem keep {s : Tape} {i : ℕ} (h : i+1 < s.length) (d : ℕ) :
    cell (BM4.expand s d) i = cell s i := by
  have pre : s.dropLast <+: BM4.expand s d := by
    induction d with
    | zero => exact List.prefix_rfl
    | succ d step =>
      unfold BM4.expand
      rw [Function.iterate_succ_apply']
      exact step.trans (grow_prefix _)
  unfold cell
  rw [List.prefix_iff_getElem?.mp pre _ (by simp;omega),List.getElem_dropLast,
    List.getElem?_eq_getElem (by omega)]

theorem pairs {s : Tape} {j : ℕ} (len : s.length = j+3)
    (base : (cell s j).height = 1) (mid : Twin (cell s (j+1)) j)
    (last : Twin (cell s (j+2)) j) (d : ℕ) :
    ∀ k, k < d → PairAt (BM4.expand s d) (j+2+k*2) := by
  induction d generalizing s j with
  | zero => intros;omega
  | succ d ih =>
    have g : grow s = BM4.insert s (j+2) j 1 := by simp [grow,len,last.1,last.2 1 (by decide)]
    have l : (grow s).length = j+2+3 := by simp [g,BM4.insert]
    have head : cell (grow s) (j+2) = splice 1 (cell s j) (cell s (j+2)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    have move (i : ℕ) (a : j < i) (b : i ≤ j+2) (u : Twin (cell s i) j) :
        Twin (cell (grow s) (i+2)) (j+2) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel]
      refine ⟨u.1,fun r h => ?_⟩
      simp [shift,bump,u.2 r h]
    have m : Twin (cell (grow s) (j+2+1)) (j+2) := by
      rw [show j+2+1 = j+1+2 by omega];exact move _ (by omega) (by omega) mid
    have t := move _ (by omega) le_rfl last
    have ht : (cell (grow s) (j+2)).height = 1 := by rw [head];simp [splice,base]
    intro k b
    rw [BM4.expand,Function.iterate_succ_apply]
    cases k with
    | succ k =>
      rw [show j+2+(k+1)*2 = j+2+2+k*2 by omega]
      exact ih l ht m t k (by omega)
    | zero =>
      change PairAt (BM4.expand (grow s) d) (j+2)
      unfold PairAt
      rw [keep (by omega),keep (i := j+2+1) (by omega),Nat.add_sub_cancel]
      exact ⟨ht,by rw [head];exact last.2 _ (by decide),m⟩

end Googology.Y.One.Ladder
