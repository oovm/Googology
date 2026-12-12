import GoogologyProofs.Y.One.Period

namespace Googology.Y.One.Period
open BM4

def push (p v : List ℕ) := p ++ v.map Nat.succ

theorem value (p v : List ℕ) {i : ℕ} (h : i < v.length) :
    (initial (push p v)).value (p.length+i) = (initial v).value i + 1 := by
  simp [push,initial,List.getElem?_append_right,List.getElem?_eq_getElem h]

theorem seek (p v : List ℕ) (pos : ∀ k, k < v.length → 0 < (initial v).value k) {i j : ℕ} (h : i < v.length) (z : ℕ)
    (e : (initial v).seek i z = some j) :
    (initial (push p v)).seek (p.length+i) (z+1) = some (p.length+j) := by
  induction i with
  | zero => simp [Layer.seek,initial] at e
  | succ i ih =>
    have a : (initial (push p v)).prior (p.length+(i+1)) = p.length+i := rfl
    have b : (initial v).prior (i+1) = i := rfl
    rw [Layer.seek,b,dite_eq_left (by omega)] at e
    rw [Layer.seek,a,dite_eq_left (by omega),value p v (by omega : i < v.length)]
    have g := pos i (by omega)
    split at e
    next u => rw [ite_eq_left (by omega),Option.some.inj e]
    next u => rw [ite_eq_right (by omega)];exact ih (by omega) e

theorem tip {m : Layer} {n j : ℕ} (e : m.parent n = some j)
    (u : m.value n = 1 + m.value j) :
    (m.col n).height = 1 ∧ (m.col n).parent 0 = j ∧ m.roof n = 1 := by
  have g : m.next.value n = 1 := by simp [Layer.next,e,u]
  unfold Layer.col Layer.roof
  rw [Layer.climb,e]
  simp only
  rw [Layer.climb,Layer.stop g.le]
  exact ⟨rfl,rfl,g⟩

theorem output {v : List ℕ} {n j : ℕ} (len : v.length = n+1)
    (h : ((initial v).col n).height = 1) (e : ((initial v).col n).parent 0 = j)
    (r : (initial v).roof n = 1) (d : ℕ) :
    instruction v d = some ((List.range (n+d*(n-j))).map
      (fun i => (initial v).value (origin n j i))) := by
  let m := initial v
  have l : j < n := e ▸ m.backward n 0 (by rw [h];decide)
  have v1 := m.split_value n 0 (by rw [h];decide)
  rw [show 0+1 = (m.col n).height from h.symm,m.cap,r] at v1
  have pos : 0 < m.value j := (Layer.hit (e ▸ m.edge n 0 (by rw [h];decide))).2.1
  rw [e] at v1
  change m.value n = 1 + m.value j at v1
  simp only [instruction,len,Nat.add_sub_cancel]
  change (if m.value n = 1 then _ else (resolve m n d).map _) = _
  rw [ite_eq_right (by omega),resolve,dite_eq_left (by rw [h];decide),ite_eq_left r,Option.map_some]
  apply congrArg some
  have root : (terminal m n d).root = j := by simp [terminal,m,h,e]
  rw [emit,root]
  exact List.map_congr_left fun i hi => read l h e d i (List.mem_range.mp hi)

theorem shifted {v : List ℕ} (pos : ∀ k, k < v.length → 0 < (initial v).value k) {n : ℕ} (len : v.length = n+1)
    (h : ((initial v).col n).height = 1) (r : (initial v).roof n = 1)
    (p : List ℕ) (d : ℕ) :
    instruction (push p v) d = (instruction v d).map (push p) := by
  let m := initial v
  let t := initial (push p v)
  let j := (m.col n).parent 0
  have l : j < n := m.backward n _ (by rw [h];decide)
  have edge : m.parent n = some j := m.edge n 0 (by rw [h];decide)
  have q : t.parent (p.length+n) = some (p.length+j) := by
    unfold Layer.parent t
    rw [value p v (by omega : n < v.length)]
    exact seek p v pos (by omega) _ edge
  have split := m.split_value n 0 (by rw [h];decide)
  rw [show 0+1 = (m.col n).height from h.symm,m.cap,r] at split
  change m.value n = 1 + m.value j at split
  have same : t.value (p.length+n) = 1 + t.value (p.length+j) := by
    rw [value p v (by omega : n < v.length),value p v (by omega : j < v.length),split]
    exact (Nat.add_assoc _ _ _)
  obtain ⟨ht,par,roof⟩ := tip q same
  have size : (push p v).length = p.length+n+1 := by simp [push,len,Nat.add_assoc]
  rw [output len h (j := j) rfl r,output size ht par roof,Option.map_some]
  apply congrArg some
  apply List.ext_getElem
  · simp [push,Nat.add_assoc,Nat.add_sub_add_left]
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases b : i < p.length
  · rw [origin,ite_eq_left (by omega)]
    simp [initial,push,List.getElem_append_left b,List.getElem?_append_left b,List.getElem?_eq_getElem b]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
    have o : origin (p.length+n) (p.length+j) (p.length+k) = p.length + origin n j k := by
      simp only [origin,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,Nat.add_assoc]
      split <;> rfl
    rw [o,value p v (i := origin n j k) (by have := origin_lt l k;omega)]
    simp [push,List.getElem_append_right (Nat.le_add_right p.length k)]

theorem flat {v : List ℕ} (g : Flat.Standard v) {n} (len : v.length = n+1)
    (b : 1 < (initial v).value n) (p : List ℕ) (d : ℕ) :
    instruction (push p v) d = some (push p (Flat.instruction v d)) := by
  obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp g
  rw [Zero.word_length] at len
  have ne := List.length_pos_iff.mp (by omega : 0 < x.val.val.length)
  obtain ⟨c,r⟩ := flat_column x n (by omega)
  have u : ((initial (Zero.word x.val.val)).col n).height = 1 := by
    have h := (below_seed_iff _ _).mp x.property n (by omega)
    have p := c.height
    by_contra k
    have z : ((initial (Zero.word x.val.val)).col n).height = 0 := by omega
    have e := (initial (Zero.word x.val.val)).cap n
    rw [z,r] at e
    change (initial (Zero.word x.val.val)).value n = 1 at e
    omega
  have pos (k) (b : k < (Zero.word x.val.val).length) :
      0 < (initial (Zero.word x.val.val)).value k := by
    simp only [initial,List.getElem?_eq_getElem b,Zero.word_get,Option.getD_some]
    exact Zero.positive _ _ _
  rw [shifted pos (by rw [Zero.word_length,len]) u r,flat_instruction x ne];rfl

end Googology.Y.One.Period
