import GoogologyProofs.Y.One.CopyOffset

namespace Googology.Y.One.Offset
open BM4
variable {k : ℕ} {m t : Layer}

theorem source (k n j i : ℕ) :
    origin (k+n) (k+j) (k+i) = k + origin n j i := by
  simp [origin,Nat.add_sub_add_left,Nat.add_assoc];split <;> rfl

theorem climb (a : Aligned k m t) (r j i : ℕ) :
    ascends t r (k+j) (k+i) = ascends m r j i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends,ascends.eq_1 m,a.edge]
    by_cases l : link m.col r i < i
    · simp only [Nat.add_le_add_iff_left,Nat.add_left_cancel_iff,dite_eq_left l,
        dite_eq_left (show k+link m.col r i < k+i by omega),ih _ l]
    · simp only [Nat.add_le_add_iff_left,Nat.add_left_cancel_iff,dite_eq_right l,
        dite_eq_right (show ¬ k+link m.col r i < k+i by omega)]

theorem elongated {c b : Column} (h : Moved k c b) (j o r e : ℕ)
    (bound : 0 < e → r < c.height) :
    Moved k (stretch c j o r e) (stretch b (k+j) o r e) := by
  refine ⟨by simp [stretch,h.ht],fun i hi => ?_⟩
  change i < c.height + e at hi
  have l : (if i < r then i else max r (i-e)) < c.height := by
    split <;> omega
  simp only [stretch,h.par _ l,bump_eq]

theorem raised (a : Aligned k m t) (n j i : ℕ) :
    Moved k (lifted m n j i) (lifted t (k+n) (k+j) (k+i)) := by
  simp only [lifted,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,source,
    (a.summit j).2.ht,(a.summit n).2.ht,Nat.add_left_cancel_iff,climb a]
  split
  · exact (a.summit i).2
  split
  · apply elongated (a.summit n).2
    intro pos
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,Nat.mul_zero] at pos
    omega
  next ne =>
    apply elongated (a.summit _).2
    intro pos
    split at pos
    next up =>
      rw [ascends] at up
      split at up
      · simp [ne] at up
      split at up
      next l =>
        unfold link at l
        split at l
        · assumption
        · omega
      · contradiction
    · omega

structure Result (k n d : ℕ) (a b : Output) : Prop where
  root : b.root = k+a.root
  values : ∀ i, i < n+d*(n-a.root) → b.value (k+i) = a.value i

theorem last (a : Aligned k m t) (n d : ℕ) (u : 0 < (m.col n).height) :
    Result k n d (terminal m n d) (terminal t (k+n) d) := by
  let r := (m.col n).height - 1
  let j := (m.col n).parent r
  have b := (a.summit n).2
  have p : (t.col (k+n)).parent ((t.col (k+n)).height-1) = k+j := by
    rw [b.ht];exact b.par _ (by omega)
  refine ⟨p,fun i hi => ?_⟩
  simp only [terminal,p]
  have same : Columns k (m.diagram n) (t.diagram (k+n)) (n+1) := by
    intro x hx
    unfold Layer.diagram
    rw [read_tab hx,read_tab (by omega)]
    exact (a.summit x).2
  have c : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have l : j < n := m.backward n _ (by omega)
  have copy := expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [c];omega) (by rw [c]) l d
  apply read_eq copy _ hi
  intro x _
  rw [source];exact (a.summit _).1

theorem rebuild_eq {n d : ℕ} {p q : Output} (a : Aligned k m t) (e : Result k n d p q) :
    Result k n d (rebuild m n d p) (rebuild t (k+n) d q) := by
  refine ⟨e.root,fun i hi => ?_⟩
  simp only [rebuild,e.root,Nat.add_sub_add_left]
  refine read_eq ?_ e.values hi 0
  intro x hx
  rw [read_tab hx,read_tab (by omega)]
  exact raised a _ _ _

theorem resolve_eq {m t : Layer} {n d : ℕ} {p : Output} (a : Aligned k m t)
    (e : resolve m n d = some p) :
    ∃ q, resolve t (k+n) d = some q ∧ Result k n d p q := by
  rw [resolve] at e
  rw [resolve]
  have h := a.summit n
  split at e
  next u =>
    rw [dite_eq_left (by rw [h.2.ht];exact u),h.1]
    split at e
    next one =>
      obtain rfl := Option.some.inj e
      exact ⟨_,ite_eq_left one,last a n d u⟩
    next ne =>
      rw [ite_eq_right ne]
      obtain ⟨x,ex,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,ey,b⟩ := resolve_eq a.extract ex
      exact ⟨rebuild t (k+n) d y,by rw [ey];rfl,rebuild_eq a b⟩
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

theorem append_exec {u w v : List ℕ} {d : ℕ}
    (good : Sequence.Legal (u ++ w)) (hw : Sequence.Legal w) (e : raw.exec w d v) :
    raw.exec (u ++ w) d (u ++ v) := by
  obtain ⟨ne,eq⟩ := e
  have live : u ++ w ≠ [] := by simp [ne]
  have a := start u w (hw.2.resolve_left ne)
  let n := w.length-1
  have len : w.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
  have total : (u ++ w).length = u.length+n+1 := by rw [List.length_append,len,Nat.add_assoc]
  have v0 : (u ++ w)[u.length+n]?.getD 1 = w[n]?.getD 1 := a.val n
  refine ⟨live,?_⟩
  simp only [instruction,total,len,Nat.add_sub_cancel,v0] at eq ⊢
  split at eq
  next one =>
    rw [ite_eq_left one,← Option.some.inj eq,List.dropLast_append_of_ne_nil ne]
  next lo =>
    obtain ⟨p,ep,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨q,eq,b⟩ := resolve_eq a ep
    rw [ite_eq_right lo,eq,Option.map_some]
    have full : instruction (u ++ w) d = some (emit (u.length+n) d q) := by
      simp only [instruction,total,Nat.add_sub_cancel,v0,ite_eq_right lo,eq,Option.map_some]
    have previous := (shape good total full).2.2.1
    apply congrArg some
    apply List.ext_getElem
    · simp [emit,b.root,Nat.add_sub_add_left,Nat.add_assoc]
    intro i hi hj
    by_cases l : i < u.length
    · rw [List.getElem_append_left l]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem hi,previous _ (by omega),
        List.getElem?_append_left l,List.getElem?_eq_getElem l])
    · rw [List.getElem_append_right (le_of_not_gt l)]
      simp only [emit,List.getElem_map,List.getElem_range]
      simp only [List.length_append,emit,List.length_map,List.length_range] at hj
      exact (congrArg q.value (Nat.add_sub_of_le (le_of_not_gt l)).symm).trans
        (b.values _ (by omega))

end Googology.Y.One.Offset
