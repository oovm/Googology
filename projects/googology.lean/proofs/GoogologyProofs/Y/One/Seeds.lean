import GoogologyProofs.Y.One.Progress

namespace Googology.Y.One
open BM4

def geometric (b d : ℕ) := (List.range (d+1)).map fun i => b^i

namespace Pair

/-- Extraction preserves the search edge of a two-column seed. -/
structure Input (m : Layer) (k : ℕ) : Prop where
  unit : m.value 0 = 1
  last : m.value 1 = k+2
  edge : m.prior 1 = 0

variable {m : Layer} {k : ℕ} (h : Input m k)
include h

theorem left : (m.col 0).height = 0 ∧ m.roof 0 = 1 := by
  unfold Layer.col Layer.roof
  rw [Layer.climb,Layer.stop h.unit.le]
  exact ⟨rfl,h.unit⟩

theorem right : (m.col 1).height = 1 ∧ (m.col 1).parent 0 = 0 ∧ m.roof 1 = k+1 := by
  have hit : m.parent 1 = some 0 := by
    rw [Layer.parent,Layer.seek,dite_eq_left (by rw [h.edge];decide),h.edge,h.unit,h.last,
      ite_eq_left (by omega)]
  have no : m.next.parent 1 = none := by
    have p : m.next.prior 1 = 0 := by simp [Layer.next,hit]
    have z : m.next.value 0 = 0 := by simp [Layer.next,Layer.stop h.unit.le]
    rw [Layer.parent,Layer.seek,dite_eq_left (by rw [p];decide),p,z,
      ite_eq_right (by omega),Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
  unfold Layer.col Layer.roof
  rw [Layer.climb,hit]
  simp only
  rw [Layer.climb,no]
  simp [blank,Layer.next,hit,h.unit,h.last]

theorem descend {j} (eq : k = j+1) : Input m.extract j := by
  refine ⟨(left h).2,(right h).2.2.trans (by omega),?_⟩
  have := Layer.extract_prior (m := m) (i := 1) (by rw [(right h).1];decide)
  omega

theorem diagram : Zero.Same (m.diagram 1) (BM4.seed 1) := by
  refine ⟨by simp [Layer.diagram,BM4.seed],?_⟩
  intro i hi
  change i < 2 at hi
  unfold Layer.diagram
  rw [read_tab hi]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨(left h).1,fun r u => (Nat.not_lt_zero _ u).elim⟩
  · refine ⟨(right h).1,?_⟩
    intro r u
    change r < 1 at u
    rw [show r = 0 by omega]
    exact (right h).2.1

theorem base (d : ℕ) : (terminal m 1 d).root = 0 ∧
    ∀ i, i ≤ d → (terminal m 1 d).value i = 1 := by
  have rt : (terminal m 1 d).root = 0 := by simp [terminal,(right h).1,(right h).2.1]
  refine ⟨rt,?_⟩
  intro i hi
  obtain ⟨_,mk⟩ := seed_marked 1
  have eq := (diagram h).expand mk (by simp [BM4.seed]) d
  have len : (BM4.expand (BM4.seed 1) d).length = d+1 := (diagonal_shape 0 d).1
  have z : (cell (BM4.expand (BM4.seed 1) d) i).height = 0 := by
    obtain ⟨_,a,b⟩ := diagonal_shape 0 d
    cases i with
    | zero => exact a
    | succ i => exact (b i hi).1
  have ht : (cell (BM4.expand (m.diagram 1) d) i).height = 0 :=
    (eq.cols i (by omega)).height.trans z
  change integrate _ _ i 0 = 1
  rw [integrate,dite_eq_right (by omega)]
  have origin0 : origin 1 (terminal m 1 d).root i = 0 := by
    have := origin_lt (rt.trans_lt Nat.zero_lt_one) i
    omega
  change m.roof (origin 1 (terminal m 1 d).root i) = 1
  rw [origin0]
  exact (left h).2

def tape (s : Layer) (d : ℕ) := tab (1+d) (lifted s 1 0)

theorem column (d i : ℕ) (hi : i ≤ d) :
    (cell (tape m d) i).height = i ∧
    ∀ r, r < i → (cell (tape m d) i).parent r = i-1 := by
  unfold tape
  rw [read_tab (by omega)]
  cases i with
  | zero => exact ⟨(left h).1,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ i =>
    simp only [lifted,origin,show ¬ i+1 < 1 by omega,ite_false,Nat.add_sub_cancel,
      Nat.sub_zero,Nat.mod_one,Nat.zero_add,(left h).1,(right h).1,Nat.div_one,mul_one,ite_true,stretch]
    refine ⟨by omega,?_⟩
    intro r hr
    simp [show r-i = 0 by omega,(right h).2.1,bump]

/-- Each return from a deeper layer raises the geometric base by one. -/
theorem integrate_pow (d b : ℕ) (cap : ℕ → ℕ) (top : ∀ i, i ≤ d → cap i = b^i)
    (i r : ℕ) (hi : i ≤ d) (hr : r ≤ i) :
    integrate (tape m d) cap i r = b^r * (b+1)^(i-r) := by
  induction i generalizing r with
  | zero =>
    rw [integrate,dite_eq_right (by have := (column h d 0 hi).1;omega),top _ hi]
    simp [show r = 0 by omega]
  | succ i ih =>
    obtain ⟨height,p⟩ := column h d (i+1) hi
    induction hr using Nat.decreasingInduction with
    | self =>
      rw [integrate,dite_eq_right (by omega),top _ hi]
      simp
    | of_succ r lt up =>
      have e : (cell (tape m d) (i+1)).parent r = i := p r lt
      rw [integrate,dite_eq_left ⟨by omega,by omega⟩,e,up,ih _ (by omega) (by omega),
        show i+1-r = i-r+1 by omega,show i+1-(r+1) = i-r by omega,
        Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,← Nat.mul_add,
        Nat.mul_add ((b+1)^(i-r)) b 1,Nat.mul_one]
      ac_rfl

theorem resolve_pow (d : ℕ) :
    ∃ out, resolve m 1 d = some out ∧ out.root = 0 ∧ ∀ i, i ≤ d → out.value i = (k+1)^i := by
  induction k generalizing m with
  | zero =>
    refine ⟨terminal m 1 d,?_,(base h d).1,fun i hi => ?_⟩
    · rw [resolve,dite_eq_left (by rw [(right h).1];decide),ite_eq_left (right h).2.2]
    · rw [(base h d).2 i hi, Nat.zero_add,one_pow]
  | succ k ih =>
    obtain ⟨o,eq,root,top⟩ := ih (descend h rfl)
    refine ⟨rebuild m 1 d o,?_,root,?_⟩
    · rw [resolve,dite_eq_left (by rw [(right h).1];decide),
        ite_eq_right (by rw [(right h).2.2];omega),eq];rfl
    intro i hi
    simp only [rebuild,root,Nat.sub_zero,mul_one]
    simpa [tape] using integrate_pow h d (k+1) o.value top i 0 hi (Nat.zero_le _)

end Pair

theorem seed_instruction (k d : ℕ) : instruction [1,k+2] d = some (geometric (k+1) d) := by
  have pair : Pair.Input (initial [1,k+2]) k := ⟨rfl,rfl,rfl⟩
  obtain ⟨o,eq,root,top⟩ := Pair.resolve_pow pair d
  change (resolve (initial [1,k+2]) 1 d).map (emit 1 d) = _
  rw [eq,Option.map_some]
  apply congrArg some
  simp only [emit,root,Nat.sub_zero,mul_one,Nat.add_comm 1 d,geometric]
  apply List.map_congr_left
  intro i hi
  exact top i (Nat.le_of_lt_succ (List.mem_range.mp hi))

end Googology.Y.One
