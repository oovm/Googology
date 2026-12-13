import GoogologyProofs.Y.One.CascadeLimit

namespace Googology.Y.One.Ribbon
open BM4 Ladder

/-- The upper link goes to the root. The bottom link may land q columns later. -/
structure Stage (s t : Tape) (j w a q : ℕ) : Prop where
  len : t.length = j+a+w+1
  base : (cell t (j+a)).height = (cell s j).height
  high : ∀ r, 0 < r → (cell t (j+a)).parent r = (cell s j).parent r
  copy : ∀ i, 0 < i → i ≤ w → cell t (j+a+i) = shift j a (cell s (j+i))
  prev : 0 < a → (cell t (j+a)).parent 0 = j+a-w+q

variable {s t : Tape} {j w a q : ℕ}

theorem shift_twice (c : Column) (j a w) :
    shift (j+a) w (shift j a c) = shift j (a+w) c := by
  unfold shift
  congr 1
  funext r
  change bump (j+a) w (bump j a (c.parent r)) = bump j (a+w) (c.parent r)
  unfold bump
  split_ifs <;> omega

theorem advance (p : 0 < w) (base : 0 < (cell s j).height) (ht : (cell s (j+w)).height = 2)
    (lo : (cell s (j+w)).parent 0 = j+q) (hi : (cell s (j+w)).parent 1 = j)
    (st : Stage s t j w a q) : Stage s (grow t) j w (a+w) q := by
  let z := j+a
  have last : (cell t (z+w)).height = 2 ∧ (cell t (z+w)).parent 0 = z+q ∧
      (cell t (z+w)).parent 1 = z := by
    rw [st.copy _ p le_rfl]
    simp [shift,bump,ht,lo,hi,z,Nat.add_right_comm j q a]
  have eq : grow t = BM4.insert t (z+w) z 1 := by
    have len : t.length = z+w+1 := st.len
    simp [grow,len,last.1,last.2.2]
  have head : cell (grow t) (j+(a+w)) = splice 1 (cell t z) (cell t (z+w)) := by
    rw [← Nat.add_assoc,eq]
    unfold BM4.insert
    rw [read_tab (by unfold z;omega),ite_eq_right (by unfold z;omega),ite_eq_left rfl]
  refine ⟨by rw [eq];simp [BM4.insert,z,Nat.add_assoc];omega,?_,?_,?_,?_⟩
  · rw [head];simp only [splice,z,st.base];omega
  · intro r l
    rw [head];simp only [splice,ite_eq_right (by omega : ¬ r < 1)]
    exact st.high r l
  · intro i u b
    have move : cell (grow t) (j+(a+w)+i) = shift z w (cell t (z+i)) := by
      rw [show j+(a+w) = z+w by unfold z;omega,eq]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        Nat.add_sub_cancel_left,show z+w+i-w = z+i by omega]
    rw [move,st.copy i u b,shift_twice]
  · intro _
    rw [head,← Nat.add_assoc,Nat.add_sub_cancel]
    exact last.2.1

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

theorem copied_rows (len : s.length = j+w+1) (p : 0 < w)
    (base : 0 < (cell s j).height) (ht : (cell s (j+w)).height = 2)
    (lo : (cell s (j+w)).parent 0 = j+q) (hi : (cell s (j+w)).parent 1 = j)
    (d b : ℕ) (le : b ≤ d) :
    let z := j+b*w
    let u := BM4.expand s d
    (cell u z).height = (cell s j).height ∧
    (∀ r, 0 < r → (cell u z).parent r = (cell s j).parent r) ∧
    (0 < b → (cell u z).parent 0 = z-w+q) ∧
    ∀ i, 0 < i → i < w → cell u (z+i) = shift j (b*w) (cell s (j+i)) := by
  have stages (i) : Stage s (grow^[i] s) j w (i*w) q := by
    induction i with
    | zero =>
      rw [Nat.zero_mul,Function.iterate_zero_apply]
      refine ⟨len,rfl,fun _ _ => rfl,fun i _ _ => ?_,fun h => (lt_irrefl _ h).elim⟩
      simp [shift,bump]
    | succ i ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact advance p base ht lo hi ih
  have st := stages b
  have l := st.len
  have e (i) (h : i < j+b*w+w) : cell (BM4.expand s d) i = cell (grow^[b] s) i := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold BM4.expand
    rw [Nat.add_comm b a,Function.iterate_add_apply]
    exact keep (by omega) a
  simp only
  rw [e _ (by omega)]
  refine ⟨st.base,st.high,fun h => st.prev (Nat.mul_pos h p),fun i a b => ?_⟩
  rw [e _ (by omega)]
  exact st.copy i a b.le

theorem copied_offset (len : s.length = j+w+1) (p : 0 < w)
    (base : (cell s j).height = 1) (ht : (cell s (j+w)).height = 2)
    (lo : (cell s (j+w)).parent 0 = j+q) (hi : (cell s (j+w)).parent 1 = j)
    (d b : ℕ) (le : b ≤ d) :
    let z := j+b*w
    let u := BM4.expand s d
    (cell u z).height = 1 ∧ (0 < b → (cell u z).parent 0 = z-w+q) ∧
    ∀ i, 0 < i → i < w → cell u (z+i) = shift j (b*w) (cell s (j+i)) := by
  obtain ⟨ht',_,par,inner⟩ := copied_rows len p (by omega) ht lo hi d b le
  exact ⟨ht'.trans base,par,inner⟩

theorem copied (len : s.length = j+w+1) (p : 0 < w)
    (base : (cell s j).height = 1) (tip : Twin (cell s (j+w)) j)
    (d b : ℕ) (le : b ≤ d) :
    let z := j+b*w
    let u := BM4.expand s d
    (cell u z).height = 1 ∧ (0 < b → (cell u z).parent 0 = z-w) ∧
    ∀ i, 0 < i → i < w → cell u (z+i) = shift j (b*w) (cell s (j+i)) := by
  exact copied_offset (q := 0) len p base tip.1 (tip.2 0 (by decide)) (tip.2 1 (by decide)) d b le

end Googology.Y.One.Ribbon
