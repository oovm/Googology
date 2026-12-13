import GoogologyProofs.Y.One.RayLimit

namespace Googology.Y.One.Band
open BM4 Ladder

def Fan (s : Tape) (j w : ℕ) :=
  (cell s j).height = 1 ∧ ∀ i, 0 < i → i ≤ w → Twin (cell s (j+i)) j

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

theorem grow_fan {s : Tape} {j w : ℕ} (l : s.length = j+w+1)
    (p : 0 < w) (a : Fan s j w) :
    (grow s).length = j+w+w+1 ∧ Fan (grow s) (j+w) w ∧
      (cell (grow s) (j+w)).parent 0 = j := by
  have tip := a.2 w p le_rfl
  have eq : grow s = BM4.insert s (j+w) j 1 := by simp [grow,l,tip.1,tip.2 1 (by decide)]
  have head : cell (grow s) (j+w) = splice 1 (cell s j) (cell s (j+w)) := by
    rw [eq]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  refine ⟨by simp [eq,BM4.insert],⟨by rw [head];simp [splice,a.1],?_⟩,by rw [head];exact tip.2 _ (by decide)⟩
  intro i u b
  have move : cell (grow s) (j+w+i) = shift j w (cell s (j+i)) := by
    rw [eq]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel_left,show j+w+i-w = j+i by omega]
  rw [move]
  have f := a.2 i u b
  exact ⟨f.1,fun r h => by simp [shift,bump,f.2 r h]⟩

theorem copied {s : Tape} {j w : ℕ} (l : s.length = j+w+1)
    (p : 0 < w) (a : Fan s j w) (d k : ℕ) (b : k < d) :
    let t := BM4.expand s d
    let z := j+(k+1)*w
    (cell t z).height = 1 ∧ (cell t z).parent 0 = j+k*w ∧
      ∀ i, 0 < i → i < w → Twin (cell t (z+i)) z := by
  induction d generalizing s j k with
  | zero => omega
  | succ d ih =>
    obtain ⟨len,f,h⟩ := grow_fan l p a
    simp only [BM4.expand,Function.iterate_succ_apply]
    cases k with
    | zero =>
      simp only [Nat.zero_add,one_mul,Nat.zero_mul,Nat.add_zero]
      change (cell (BM4.expand (grow s) d) (j+w)).height = 1 ∧
        (cell (BM4.expand (grow s) d) (j+w)).parent 0 = j ∧ _
      rw [keep (by omega)]
      refine ⟨f.1,h,fun i u v => ?_⟩
      change Twin (cell (BM4.expand (grow s) d) (j+w+i)) (j+w)
      rw [keep (by omega)]
      exact f.2 i u v.le
    | succ k =>
      have z (i) : j+(i+1)*w = j+w+i*w := by rw [Nat.succ_mul];omega
      rw [z (k+1),z k]
      exact ih len f k (by omega)

end Googology.Y.One.Band
