import GoogologyProofs.Y.One.BandLimit

namespace Googology.Y.One.Cascade
open BM4

theorem columns {s : Tape} {j h : ℕ} (len : s.length = j+2)
    (base : (cell s j).height = h) (ht : (cell s (j+1)).height = h+1)
    (p : ∀ i, i < h+1 → (cell s (j+1)).parent i = j)
    (d : ℕ) : ∀ k, k < d →
      (cell (BM4.expand s d) (j+1+k)).height = h ∧
      ∀ r, r < h → (cell (BM4.expand s d) (j+1+k)).parent r = j+k := by
  induction d generalizing s j with
  | zero => intros;omega
  | succ d ih =>
    have g : grow s = BM4.insert s (j+1) j h := by simp [grow,len,ht,p h (by omega)]
    have l : (grow s).length = j+1+2 := by simp [g,BM4.insert]
    have tip : cell (grow s) (j+1+1) = shift j 1 (cell s (j+1)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have head : cell (grow s) (j+1) = splice h (cell s j) (cell s (j+1)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    intro k b
    rw [BM4.expand,Function.iterate_succ_apply]
    cases k with
    | succ k =>
      have v := ih (s := grow s) (j := j+1) l (by rw [head];simp [splice,base]) (by rw [tip];exact ht)
        (fun i a => by rw [tip];simp [shift,bump,p i a]) k (by omega)
      rw [show j+1+(k+1) = j+1+1+k by omega,show j+(k+1) = j+1+k by omega]
      exact v
    | zero =>
      have pre : (grow s).dropLast <+: BM4.expand (grow s) d := by
        clear ih b
        induction d with
        | zero => exact List.prefix_rfl
        | succ d step =>
          unfold BM4.expand
          rw [Function.iterate_succ_apply']
          exact step.trans (grow_prefix _)
      have same : cell (BM4.expand (grow s) d) (j+1) = cell (grow s) (j+1) := by
        unfold cell
        rw [List.prefix_iff_getElem?.mp pre _ (by simp [l]),List.getElem_dropLast,List.getElem?_eq_getElem (by omega)]
      change (cell (BM4.expand (grow s) d) (j+1)).height = h ∧
        ∀ r, r < h → (cell (BM4.expand (grow s) d) (j+1)).parent r = j
      rw [same,head]
      refine ⟨by simp [splice,base],fun r l => ?_⟩
      simp [splice,l,p r (by omega)]

/-- Each row is the running sum of the one above, starting at a power of two. -/
def entry : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, 0 => 2^(h+1)
  | h+1, i+1 => entry h (i+1) + entry (h+1) i

theorem start (h) : entry h 0 = 2^h := by cases h <;> rw [entry]; decide

theorem first (h) : entry h 1 + 1 = 2^(h+1) := by
  induction h with
  | zero => rw [entry];decide
  | succ h ih =>
    rw [entry,start,Nat.pow_succ 2 (h+1),show 0+1 = (1 : ℕ) from rfl]
    omega

theorem height_two (i) : 2 * entry 2 i = (i+2)*(i+3)+2 := by
  have one (j) : entry 1 j = j+2 := by
    induction j with
    | zero => rw [start];decide
    | succ j ih => rw [entry,entry,ih];omega
  induction i with
  | zero => rw [start];decide
  | succ i ih =>
    rw [entry,one,show i+1+2 = i+2+1 by omega,show i+1+3 = i+3+1 by omega,
      Nat.succ_mul (i+2) (i+3+1),Nat.mul_succ (i+2) (i+3),show 1+1 = (2 : ℕ) by rfl]
    omega

end Googology.Y.One.Cascade
