import GoogologyProofs.Y.One.RibbonRead

namespace Googology.Y.One.Ribbon
open Tower Batch

def block (k : ℕ) (v : List ℕ) := [k+2,k+5] ++ v.map (· + (k+3))
def Positive (v : List ℕ) := ∀ i, i < v.length → 0 < (initial v).value i

variable {p v : List ℕ} {k : ℕ}

theorem size (k v) : (block k v).length = v.length+2 := by simp [block]

theorem tall (k) (a : Positive v) (i) (u : 0 < i) (b : i < (block k v).length) :
    k+4 ≤ (block k v)[i]?.getD 1 := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => exact Nat.le_succ _
    | succ i =>
      rw [size] at b
      have l : i < v.length := by omega
      have h := a i l
      simp [initial,List.getElem?_eq_getElem l] at h
      simp [block,List.getElem?_eq_getElem l];omega

theorem rooted (k) (a : Positive v) : Rooted (block k v) (k+2) :=
  ⟨by omega,rfl,fun i u b => by have := tall k a i u b;omega⟩

theorem search {m : Layer} {j w : ℕ} (prev : ∀ i, m.prior (i+1) = i)
    (base : m.value j = k+2) (tall : ∀ i, j < i → i < j+w → k+4 ≤ m.value i)
    (i z : ℕ) (l : j < i) (u : i ≤ j+w) (b : k+4 ≤ z) :
    ∃ q, m.seek i z = some q ∧ j ≤ q ∧ (z = k+4 → q = j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Layer.seek,prev,dite_eq_left (by omega)]
    by_cases h : j = i
    · subst i;rw [base,ite_eq_left (by omega)];exact ⟨_,rfl,le_rfl,fun _ => rfl⟩
    have a := tall i (by omega) (by omega)
    split
    · exact ⟨_,rfl,by omega,by omega⟩
    · exact ih (by omega) (by omega)

abbrev input (p : List ℕ) (k : ℕ) (v : List ℕ) := initial (p ++ block k v ++ [k+4])

theorem shape (a : Positive v) (ctx : Context k p)
    (hw : Sequence.Legal (p ++ block k v ++ [k+4])) :
    Shape (input p k v) p.length (block k v).length := by
  let m := input p k v
  let j := p.length
  let w := (block k v).length
  have pos : 0 < w := nonempty (rooted k a)
  obtain ⟨base,cap⟩ := root_shape (rooted k a) ctx hw
  have val : m.value j = k+2 := root_value (rooted k a) _ _
  have high (i) (l : j < i) (u : i < j+w) : k+4 ≤ m.value i := by
    have hi : i < (p ++ block k v).length := by rw [List.length_append];exact u
    simp only [m,initial,List.getElem?_append_left hi,List.getElem?_append_right l.le]
    exact tall k a (i-j) (by omega) (by unfold w at u;omega)
  have tip : m.value (j+w) = k+4 := by
    rw [show j+w = (p ++ block k v).length from (List.length_append).symm]
    simp [m,initial]
  have parent (i) (l : j < i) (u : i ≤ j+w) (b : k+4 ≤ m.value i) :
      ∃ q, m.parent i = some q ∧ j ≤ q ∧ (m.value i = k+4 → q = j) :=
    search (fun _ => rfl) val high _ _ l u b
  obtain ⟨q,e,_,r⟩ := parent (j+w) (by omega) le_rfl tip.ge
  rw [r tip] at e
  obtain ⟨t,f⟩ := Band.column (m := m) base cap e (by rw [tip,val])
  refine ⟨pos,base,cap,t,f,fun i l u => ?_⟩
  obtain ⟨q,g,b,_⟩ := parent i l u.le (high _ l u)
  change 0 < (m.col i).height ∧ j ≤ (m.col i).parent 0
  unfold Layer.col
  rw [Layer.climb,g]
  exact ⟨Nat.succ_pos _,b⟩

end Googology.Y.One.Ribbon
