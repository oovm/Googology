import GoogologyProofs.Y.One.SpineCrossing

namespace Googology.Y.One.Spine
open BM4 Graft

variable {m t : Layer} {k n j i d : ℕ} {p q : Output}

theorem pair_link (h : Pair k m t) (r i : ℕ) :
    link t.col r (addr k i) = addr k (link m.col r i) := by
  have a := (h.summit i).2
  rw [link,link,a.ht]
  split
  next u => exact a.par _ u
  · rfl

theorem pair_ancestor (h : Pair k m t) (r i : ℕ) :
    ancestor t.col r (addr k i) = addr k (ancestor m.col r i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ancestor,ancestor.eq_1 m.col,pair_link h]
    by_cases u : link m.col r i < i
    · rw [dite_eq_left (strict k u),dite_eq_left u,ih _ u]
    · rw [dite_eq_right (mt (strict k).lt_iff_lt.mp u),dite_eq_right u]

theorem pair_extract (h : Pair k m t) : Pair k m.extract t.extract := by
  apply Graft.of_prior (fun i => (h.summit i).1)
  intro i
  change (match (t.col (addr k i)).height with
    | 0 => addr k i | r+1 => ancestor t.col r (addr k i)) =
    addr k (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i)
  rw [(h.summit i).2.ht]
  cases (m.col i).height with
  | zero => rfl
  | succ r => exact pair_ancestor h r i

theorem pair_ascends (h : Pair k m t) (r j i : ℕ) :
    ascends t r (addr k j) (addr k i) = ascends m r j i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends,ascends.eq_1 m,pair_link h]
    by_cases le : i ≤ j
    · rw [ite_eq_left ((strict k).monotone le),ite_eq_left le]
      simp only [(strict k).injective.eq_iff]
    rw [ite_eq_right (mt (strict k).le_iff_le.mp le),ite_eq_right le]
    by_cases g : link m.col r i < i
    · rw [dite_eq_left (strict k g),dite_eq_left g,ih _ g]
    · rw [dite_eq_right (mt (strict k).lt_iff_lt.mp g),dite_eq_right g]

theorem pair_bump (k w a : ℕ) (l : 0 < j) :
    bump (k+j) w (addr k a) = addr k (bump j w a) := by
  by_cases b : a = 0
  · subst a;simp [bump,l,show 0 < k+j by omega]
  rw [Graft.positive k (Nat.pos_of_ne_zero b),
    Graft.positive k (show 0 < bump j w a by unfold bump;split <;> omega),Offset.bump_eq]

theorem pair_stretch {c b : Column} (h : Match k c b) (l : 0 < j) (w r e : ℕ)
    (bound : 0 < e → r < c.height) :
    Match k (stretch c j w r e) (stretch b (k+j) w r e) := by
  refine ⟨by simp [stretch,h.ht],fun i hi => ?_⟩
  change i < c.height + e at hi
  have u : (if i < r then i else max r (i-e)) < c.height := by split <;> omega
  simp only [stretch,h.par _ u,pair_bump _ _ _ l]

theorem pair_lift (h : Pair k m t) (lo : 0 < j) (lt : j < n) (i : ℕ) :
    Match k (lifted m n j i) (lifted t (k+n) (k+j) (addr k i)) := by
  by_cases b : i < n
  · have e := strict k b
    rw [Graft.positive k (lo.trans lt)] at e
    rw [lifted,ite_eq_left b,lifted,ite_eq_left e]
    exact (h.summit i).2
  have pos : 0 < i := by omega
  have ox : 0 < origin n j i := by simp [origin,b];omega
  have up := pair_ascends h (m.col j).height j (origin n j i)
  have atX := (h.summit (origin n j i)).2
  have atJ := (h.summit j).2
  have atN := (h.summit n).2
  rw [Graft.positive _ lo,Graft.positive _ ox] at up
  rw [Graft.positive _ lo] at atJ
  rw [Graft.positive _ (lo.trans lt)] at atN
  rw [Graft.positive _ ox] at atX
  simp only [Graft.positive k pos,lifted,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,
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

def PairedResult (k n d : ℕ) (p q : Output) :=
  q.root = k+p.root ∧ ∀ i, i < n+d*(n-p.root) → q.value (addr k i) = p.value i

theorem pair_rebuild (a : Pair k m t) (l : 0 < p.root) (lt : p.root < n)
    (e : PairedResult k n d p q) :
    PairedResult k n d (rebuild m n d p) (rebuild t (k+n) d q) := by
  refine ⟨e.1,fun i hi => ?_⟩
  simp only [rebuild,e.1,Nat.add_sub_add_left]
  refine Graft.read_eq ?_ e.2 hi 0
  intro x hx
  have le : addr k x ≤ k+x := by unfold addr;split <;> omega
  rw [read_tab hx,read_tab (by omega)]
  exact pair_lift a l lt x

theorem pair_resolve {m t : Layer} {p : Output} (a : Pair k m t) (anc : Anchored m n)
    (e : resolve m n d = some p) (lo : 0 < p.root) (lt : p.root < n) :
    ∃ q, resolve t (k+n) d = some q ∧ PairedResult k n d p q := by
  have h := a.summit n
  rw [Graft.positive _ (lo.trans lt)] at h
  rw [resolve] at e
  rw [resolve]
  split at e
  next u =>
    rw [dite_eq_left (by rw [h.2.ht];exact u),h.1]
    split at e
    next one =>
      obtain rfl := Option.some.inj e
      exact ⟨_,ite_eq_left one,Graft.last a u lo d⟩
    next ne =>
      rw [ite_eq_right ne]
      obtain ⟨x,ex,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,ey,b⟩ := pair_resolve (p := x) (pair_extract a) anc.extract ex lo lt
      exact ⟨rebuild t (k+n) d y,by rw [ey];rfl,pair_rebuild a lo lt b⟩
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

end Googology.Y.One.Spine
