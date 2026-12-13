import GoogologyProofs.Y.One.SpineInsert

namespace Googology.Y.One.Spine.Insert
open BM4

variable {m t : Layer} {c k n j i d : ℕ} {p q : Output}

theorem pair_link (h : Pair c k m t) (r i : ℕ) :
    link t.col r (move c k i) = move c k (link m.col r i) := by
  have a := (h.summit i).2
  rw [link,link,a.ht]
  split
  next u => exact a.par _ u
  · rfl

theorem pair_ancestor (h : Pair c k m t) (r i : ℕ) :
    ancestor t.col r (move c k i) = move c k (ancestor m.col r i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ancestor,ancestor.eq_1 m.col,pair_link h]
    by_cases u : link m.col r i < i
    · rw [dite_eq_left (mono c k u),dite_eq_left u,ih _ u]
    · rw [dite_eq_right (mt (mono c k).lt_iff_lt.mp u),dite_eq_right u]

theorem pair_extract (h : Pair c k m t) : Pair c k m.extract t.extract := by
  apply of_prior (fun i => (h.summit i).1)
  intro i
  change (match (t.col (move c k i)).height with
    | 0 => move c k i | r+1 => ancestor t.col r (move c k i)) =
    move c k (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i)
  rw [(h.summit i).2.ht]
  cases (m.col i).height with
  | zero => rfl
  | succ r => exact pair_ancestor h r i

theorem pair_ascends (h : Pair c k m t) (r j i : ℕ) :
    ascends t r (move c k j) (move c k i) = ascends m r j i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends,ascends.eq_1 m,pair_link h]
    by_cases le : i ≤ j
    · rw [ite_eq_left ((mono c k).monotone le),ite_eq_left le]
      simp only [(mono c k).injective.eq_iff]
    rw [ite_eq_right (mt (mono c k).le_iff_le.mp le),ite_eq_right le]
    by_cases g : link m.col r i < i
    · rw [dite_eq_left (mono c k g),dite_eq_left g,ih _ g]
    · rw [dite_eq_right (mt (mono c k).lt_iff_lt.mp g),dite_eq_right g]

theorem pair_stretch {src b : Column} (h : Match c k src b) (l : c ≤ j) (w r e : ℕ)
    (bound : 0 < e → r < src.height) :
    Match c k (stretch src j w r e) (stretch b (k+j) w r e) := by
  refine ⟨by simp [stretch,h.ht],fun i hi => ?_⟩
  change i < src.height + e at hi
  have u : (if i < r then i else max r (i-e)) < src.height := by split <;> omega
  simp only [stretch,h.par _ u,shift_parent _ _ _ l]

theorem pair_lift (h : Pair c k m t) (lo : c ≤ j) (lt : j < n) (i : ℕ) :
    Match c k (lifted m n j i) (lifted t (k+n) (k+j) (move c k i)) := by
  by_cases b : i < n
  · have e := mono c k b
    rw [after k (lo.trans lt.le)] at e
    rw [lifted,ite_eq_left b,lifted,ite_eq_left e]
    exact (h.summit i).2
  have pos : c ≤ i := by omega
  have ox : c ≤ origin n j i := by simp [origin,b];omega
  have up := pair_ascends h (m.col j).height j (origin n j i)
  have atX := (h.summit (origin n j i)).2
  have atJ := (h.summit j).2
  have atN := (h.summit n).2
  rw [after _ lo,after _ ox] at up
  rw [after _ lo] at atJ
  rw [after _ (lo.trans lt.le)] at atN
  rw [after _ ox] at atX
  simp only [after k pos,lifted,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,
    Offset.source,atJ.ht,atN.ht,Nat.add_left_cancel_iff,up,ite_eq_right b]
  split
  · apply pair_stretch atN lo
    intro l
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,Nat.mul_zero] at l
    omega
  next ne =>
    apply pair_stretch atX lo
    intro l
    split at l
    next a =>
      rw [ascends] at a
      split at a
      · simp [ne] at a
      split at a
      next e =>
        unfold link at e
        split at e
        · assumption
        · omega
      · contradiction
    · omega

theorem last (a : Pair c k m t) (u : 0 < (m.col n).height)
    (lo : c ≤ (m.col n).parent ((m.col n).height-1)) (d : ℕ) :
    let s := terminal m n d
    let v := terminal t (k+n) d
    v.root = k+s.root ∧ ∀ i, i < n+d*(n-s.root) → v.value (move c k i) = s.value i := by
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have hj : c ≤ j := lo
  have lt : j < n := m.backward n _ (by omega)
  have pos : c ≤ n := hj.trans lt.le
  have b := (a.summit n).2
  rw [after k pos] at b
  have p : (t.col (k+n)).parent ((t.col (k+n)).height-1) = k+j := by
    rw [b.ht,b.par _ (by omega),after _ lo]
  refine ⟨p,fun i hi => ?_⟩
  simp only [terminal,p]
  have same : Maps c k (m.diagram n) (t.diagram (k+n)) (n+1) := by
    intro i h
    have le : move c k i ≤ k+i := bound c k i
    unfold Layer.diagram
    rw [read_tab h,read_tab (by omega)]
    exact (a.summit i).2
  have col : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have copy := expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [col];omega) (by rw [col]) lo lt d
  apply read_eq copy _ hi
  intro i _
  have orig : origin (k+n) (k+j) (move c k i) = move c k (origin n j i) := by
    by_cases e : i < n
    · have le := bound c k i
      simp only [origin,ite_eq_left e,ite_eq_left (show move c k i < k+n by omega)]
    rw [after _ (by omega : c ≤ i),Offset.source,after _ (by unfold origin;split <;> omega)]
  rw [orig];exact (a.summit _).1

def PairedResult (c k n d : ℕ) (p q : Output) :=
  q.root = k+p.root ∧ ∀ i, i < n+d*(n-p.root) → q.value (move c k i) = p.value i

theorem pair_rebuild (a : Pair c k m t) (l : c ≤ p.root) (lt : p.root < n)
    (e : PairedResult c k n d p q) :
    PairedResult c k n d (rebuild m n d p) (rebuild t (k+n) d q) := by
  refine ⟨e.1,fun i hi => ?_⟩
  simp only [rebuild,e.1,Nat.add_sub_add_left]
  refine read_eq ?_ e.2 hi 0
  intro x hx
  have le : move c k x ≤ k+x := bound c k x
  rw [read_tab hx,read_tab (by omega)]
  exact pair_lift a l lt x

theorem pair_resolve {m t : Layer} {p : Output} (a : Pair c k m t) (anc : Anchored m n)
    (e : resolve m n d = some p) (lo : c ≤ p.root) (lt : p.root < n) :
    ∃ q, resolve t (k+n) d = some q ∧ PairedResult c k n d p q := by
  have h := a.summit n
  rw [after _ (lo.trans lt.le)] at h
  rw [resolve] at e
  rw [resolve]
  split at e
  next u =>
    rw [dite_eq_left (by rw [h.2.ht];exact u),h.1]
    split at e
    next one =>
      obtain rfl := Option.some.inj e
      exact ⟨_,ite_eq_left one,last a u lo d⟩
    next ne =>
      rw [ite_eq_right ne]
      obtain ⟨x,ex,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,ey,b⟩ := pair_resolve (p := x) (pair_extract a) anc.extract ex lo lt
      exact ⟨rebuild t (k+n) d y,by rw [ey];rfl,pair_rebuild a lo lt b⟩
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

end Googology.Y.One.Spine.Insert
