import GoogologyProofs.Y.One.Addition

namespace Googology.Y.One.Repeat
open BM4

def pairs (p : ℕ) : ℕ → List ℕ
  | 0 => [1,p]
  | d+1 => pairs p d ++ [1,p]

theorem length (p d) : (pairs p d).length = 2+2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pairs,ih];omega

theorem at_pair (p d i) (hi : i < (pairs p d).length) :
    (pairs p d)[i] = if i % 2 = 0 then 1 else p := by
  induction d with
  | zero =>
    rw [length] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  | succ d ih =>
    simp only [pairs] at hi ⊢
    by_cases l : i < (pairs p d).length
    · rw [List.getElem_append_left l,ih l]
    rw [List.getElem_append_right (le_of_not_gt l)]
    simp only [List.length_append,List.length_cons,List.length_nil] at hi
    have e := length p d
    by_cases z : i % 2 = 0
    · simp [show i - (pairs p d).length = 0 by omega,z]
    · simp [show i - (pairs p d).length = 1 by omega,z]

structure Live (s : Tape) (n : ℕ) : Prop where
  len : s.length = n+1
  two : 2 ≤ n
  even : n % 2 = 0
  blank : ∀ i, i < n → i % 2 = 0 → (cell s i).height = 0
  edge : ∀ i, i < n → i % 2 ≠ 0 →
    (cell s i).height = 1 ∧ (cell s i).parent 0 = i-1
  tip : (cell s n).height = 1
  root : (cell s n).parent 0 = n-2

variable {s : Tape} {n : ℕ}

theorem Live.grows (a : Live s n) : Live (grow s) (n+2) := by
  have e := a.even
  have b := a.two
  have g : grow s = BM4.insert s n (n-2) 0 := by simp [grow,a.len,a.tip,a.root]
  have get (i) (hi : i ≤ n+2) : cell (grow s) i =
      if i < n then cell s i else if i = n then splice 0 (cell s (n-2)) (cell s n)
        else shift (n-2) 2 (cell s (i-2)) := by
    rw [g]
    unfold BM4.insert
    simp only [show n-(n-2) = 2 by omega]
    exact read_tab (by omega)
  have tip : cell (grow s) (n+2) = shift (n-2) 2 (cell s n) := by
    rw [get _ le_rfl];simp
  refine ⟨by simp [g,BM4.insert,show n-(n-2) = 2 by omega],by omega,by omega,?_,?_,?_,?_⟩
  · intro i hi hz
    rw [get _ hi.le]
    split
    next l => exact a.blank _ l hz
    next l =>
      rw [ite_eq_left (show i = n by omega)]
      simp [splice,a.blank (n-2) (by omega) (by omega)]
  · intro i hi hz
    rw [get _ hi.le]
    split
    next l => exact a.edge _ l hz
    next l =>
      have v := a.edge (i-2) (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      simp only [shift,v.1,v.2,bump]
      refine ⟨trivial,?_⟩
      split <;> omega
  · rw [tip];exact a.tip
  · rw [tip];simp [shift,a.root,bump];omega

theorem shape (a : Live s n) (d) (i) (hi : i < n+2*d) :
    let c := cell (BM4.expand s d) i
    if i % 2 = 0 then c.height = 0 else c.height = 1 ∧ c.parent 0 = i-1 := by
  induction d generalizing s n with
  | zero =>
    have h : i < n := by omega
    have v : cell (BM4.expand s 0) i = cell s i := by
      simp only [cell,BM4.expand,Function.iterate_zero_apply,List.getElem?_dropLast,a.len, Nat.add_sub_cancel,ite_eq_left h]
    simp only [v]
    split
    · exact a.blank _ h (by assumption)
    · exact a.edge _ h (by assumption)
  | succ d ih =>
    simp only [BM4.expand,Function.iterate_succ_apply]
    exact ih a.grows (by omega)

theorem output {m : Layer} {p : ℕ} (a : Live (m.diagram 2) 2)
    (b : (m.col 2).height = 1) (r : (m.col 2).parent 0 = 0)
    (z : m.roof 0 = 1) (u : m.roof 1 = p-1) (lo : 2 ≤ p) (d) :
    emit 2 d (terminal m 2 d) = pairs p d := by
  let s := BM4.expand (m.diagram 2) d
  let f := fun i => m.roof (origin 2 0 i)
  have orig (i) : origin 2 0 i = i % 2 := by unfold origin;split <;> omega
  have one (i) (h : i < 2+2*d) (e : i % 2 = 0) : integrate s f i 0 = 1 := by
    have v : (cell s i).height = 0 := by simpa only [e,ite_true] using shape a d i h
    rw [integrate,dite_eq_right (by omega)]
    unfold f
    rw [orig,e,z]
  simp only [emit,terminal,b,r,show 1-1 = (0 : ℕ) from rfl,Nat.sub_zero]
  apply List.ext_getElem
  · simp [length,Nat.mul_comm]
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,at_pair p d i hj]
  rw [length] at hj
  change integrate s f i 0 = _
  split
  next e => exact one i hj e
  next e =>
    have v : (cell s i).height = 1 ∧ (cell s i).parent 0 = i-1 := by
      simpa only [ite_eq_right e] using shape a d i hj
    rw [integrate,dite_eq_left (by omega),v.2,integrate,dite_eq_right (by omega),
      one (i-1) (by omega) (by omega)]
    unfold f
    rw [orig,show i%2 = 1 by omega,u]
    omega

theorem instruction_eq (k d : ℕ) :
    instruction [1,k+2,2] d = some (pairs (k+2) d) := by
  let m := initial [1,k+2,2]
  have u : Pair.Input m k := ⟨rfl,rfl,rfl⟩
  obtain ⟨z,l⟩ := Pair.left u
  obtain ⟨h,p,v⟩ := Pair.right u
  have e : m.parent 2 = some 0 := by
    have p2 : m.prior 2 = 1 := rfl
    have v2 : m.value 2 = 2 := rfl
    rw [Layer.parent,Layer.seek,p2,dite_eq_left (by decide),u.last,v2,ite_eq_right (by omega),
      Layer.seek,u.edge,dite_eq_left (by decide),u.unit,ite_eq_left (by decide)]
  have g : m.next.value 2 = 1 := by
    have v2 : m.value 2 = 2 := rfl
    simp [Layer.next,e,v2,u.unit]
  have tip : (m.col 2).height = 1 ∧ (m.col 2).parent 0 = 0 ∧ m.roof 2 = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,e]
    simp only
    rw [Layer.climb,Layer.stop g.le]
    exact ⟨rfl,rfl,g⟩
  have same (i) (hi : i ≤ 2) : cell (m.diagram 2) i = m.col i := read_tab (by omega)
  have a : Live (m.diagram 2) 2 := by
    refine ⟨tab_length _ _,le_rfl,rfl,?_,?_,by rw [same _ le_rfl];exact tip.1,
      by rw [same _ le_rfl];exact tip.2.1⟩
    · intro i hi hz
      rw [show i = 0 by omega,same _ (by decide)]
      exact z
    · intro i hi hz
      rw [show i = 1 by omega,same _ (by decide)]
      exact ⟨h,p⟩
  change (resolve m 2 d).map (emit 2 d) = _
  rw [resolve,dite_eq_left (by rw [tip.1];decide),ite_eq_left tip.2.2,Option.map_some]
  exact congrArg some (output a tip.1 tip.2.1 l v (by omega) d)

end Googology.Y.One.Repeat
