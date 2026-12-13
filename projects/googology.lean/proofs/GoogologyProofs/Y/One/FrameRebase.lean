import GoogologyProofs.Y.One.FrameExample

namespace Googology.Y.One.Level.Rebase
open Spine Graft
variable {s : Word} {i n j r : ℕ} {m t : Layer}

abbrev src (s : Word) := initial (1 :: 2 :: s)
abbrev dst (s : Word) := initial (Period.push [1] (1 :: 2 :: s))
abbrev endAt (s : Word) := s.length + 1

/-- A unit cannot start a search, and a search reaching a unit stops there. -/
private theorem guarded (v : ∀ i, t.value (addr 1 i) = m.value i)
    (p : ∀ i, m.value i ≠ 1 → t.prior (addr 1 i) = addr 1 (m.prior i)) :
    Pair 1 m t := by
  refine ⟨v,fun i => ?_⟩
  by_cases h : 1 < m.value i
  · rw [Layer.parent,Layer.parent,v]
    generalize e : m.value i = z at h ⊢
    have ne : m.value i ≠ 1 := by omega
    clear e
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [Layer.seek,Layer.seek.eq_1 m,p i ne,v]
      by_cases l : m.prior i < i
      · rw [dite_eq_left (Graft.strict 1 l),dite_eq_left l]
        split
        · rfl
        next miss => exact ih _ l (by omega)
      · rw [dite_eq_right (mt (Graft.strict 1).lt_iff_lt.mp l),dite_eq_right l];rfl
  · rw [Layer.stop (by rw [v];omega),Layer.stop (by omega)];rfl

theorem value (u : i ≤ endAt s) : (dst s).value (1+i) = (src s).value i + 1 :=
  Period.value [1] _ (by simp [endAt] at u ⊢;omega)

theorem wall (h : Tail s) : Wall (src s) 1 (endAt s) :=
  h.boundary.wall h.legal (by simp [endAt])

private theorem bottom (h : Tail s) (l : 0 < i) (u : i ≤ endAt s) :
    ∃ j, (src s).parent i = some j ∧ (dst s).parent (1+i) = some (1+j) ∧
      (1 < i → 0 < j) := by
  have a : Anchored (src s) (endAt s) := anchored h.legal (by simp [endAt])
  have b : 1 < (src s).value i := by
    rcases (show 1 ≤ i from l).eq_or_lt with rfl|lt
    · exact Nat.lt_succ_self 1
    · exact lt_trans (by decide : 1 < 2) (h.above lt (by simp [endAt] at u ⊢;omega))
  have e : (src s).parent i = some (((src s).col i).parent 0) :=
    (src s).edge i 0 (a.active u b)
  refine ⟨_,e,?_,fun lt => ((wall h).edge _ lt u).2⟩
  rw [Layer.parent,value u]
  exact Period.seek [1] (1 :: 2 :: s) (fun k hk => a.pos k (by simp [endAt] at hk ⊢;omega))
    (by simp [endAt] at u ⊢;omega) _ e

private theorem outside (u : endAt s < i) :
    (src s).value i = 1 ∧ (dst s).value (1+i) = 1 := by
  have l : (1 :: 2 :: s).length ≤ i := by simp [endAt] at u ⊢;omega
  have b : (Period.push [1] (1 :: 2 :: s)).length ≤ 1+i := by
    simp [Period.push] at l ⊢;omega
  simp only [src,dst,initial,List.getElem?_eq_none l,List.getElem?_eq_none b,Option.getD_none,and_self]

theorem diff (h : Tail s) : Pair 1 (src s).next (dst s).next := by
  have zero (a : Layer) : a.parent 0 = none := by
    rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
  apply guarded
  · intro i
    rcases Nat.eq_zero_or_pos i with rfl|l
    · simp [Layer.next,zero]
    rw [Graft.positive _ l]
    by_cases u : i ≤ endAt s
    · obtain ⟨j,e,f,_⟩ := bottom h l u
      simp only [Layer.next,e,f,value u,value ((Layer.hit e).1.le.trans u)]
      omega
    obtain ⟨x,y⟩ := outside (lt_of_not_ge u)
    simp [Layer.next,Layer.stop x.le,Layer.stop y.le]
  · intro i ne
    rcases Nat.eq_zero_or_pos i with rfl|l
    · simp [Layer.next,zero]
    rw [Graft.positive _ l]
    by_cases u : i ≤ endAt s
    · obtain ⟨j,e,f,p⟩ := bottom h l u
      have lt : 1 < i := by
        by_contra! le
        exact ne (by rw [show i = 1 by omega];exact (wall h).base)
      simp [Layer.next,e,f,Graft.positive _ (p lt)]
    obtain ⟨x,y⟩ := outside (lt_of_not_ge u)
    simp [Layer.next,Layer.stop x.le,Layer.stop y.le,Graft.positive _ l]

theorem summit (h : Tail s) (l : 0 < i) (u : i ≤ endAt s) :
    (dst s).roof (1+i) = (src s).roof i ∧
    Offset.Moved 1 ((src s).col i) ((dst s).col (1+i)) := by
  obtain ⟨j,e,f,_⟩ := bottom h l u
  have b := (diff h).summit i
  rw [Graft.positive _ l] at b
  unfold Layer.roof Layer.col
  rw [Layer.climb,f,Layer.climb.eq_1 (src s),e]
  refine ⟨b.1,congrArg Nat.succ b.2.ht,?_⟩
  intro r hr
  cases r with
  | zero => rfl
  | succ r =>
    have k := b.2.par r (Nat.lt_of_succ_lt_succ hr)
    have g : r+1 < ((src s).col i).height := by
      unfold Layer.col;rw [Layer.climb,e];exact hr
    have pos := (wall h).high_edge l u g
    unfold Layer.col at pos
    rw [Layer.climb,e] at pos
    rw [Graft.positive _ (show 0 < ((src s).next.col i).parent r from pos)] at k
    exact k

private theorem upAncestor (h : Tail s) (l : 0 < i) (u : i ≤ endAt s) (r : ℕ) :
    ancestor (dst s).col (r+1) (addr 1 i) =
      addr 1 (ancestor (src s).col (r+1) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have b := (summit h l u).2
    have eq : link (dst s).col (r+1) (addr 1 i) = addr 1 (link (src s).col (r+1) i) := by
      rw [Graft.positive _ l,link,link,b.ht]
      split
      next edge => rw [b.par _ edge,Graft.positive _ ((wall h).high_edge l u edge)]
      · exact (Graft.positive _ l).symm
    rw [ancestor,ancestor.eq_1 (src s).col,eq]
    by_cases lt : link (src s).col (r+1) i < i
    · have pos : 0 < link (src s).col (r+1) i := by
        unfold link
        split
        · exact (wall h).high_edge l u (by assumption)
        · exact l
      rw [dite_eq_left (Graft.strict 1 lt),dite_eq_left lt,ih _ lt pos (lt.le.trans u)]
    · rw [dite_eq_right (mt (Graft.strict 1).lt_iff_lt.mp lt),dite_eq_right lt]

theorem extract (h : Tail s) : Pair 1 (src s).extract (dst s).extract := by
  have one {a : Layer} {k : ℕ} (e : a.value k = 1) : a.extract.value k = 1 := by
    change a.roof k = 1
    unfold Layer.roof
    rw [Layer.climb,Layer.stop e.le];exact e
  apply guarded
  · intro i
    rcases Nat.eq_zero_or_pos i with rfl|l
    · rw [Graft.zero,one (show (dst s).value 0 = 1 from rfl),one (show (src s).value 0 = 1 from rfl)]
    rw [Graft.positive _ l]
    by_cases u : i ≤ endAt s
    · exact (summit h l u).1
    obtain ⟨x,y⟩ := outside (lt_of_not_ge u)
    rw [one x,one y]
  intro i ne
  have l : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;exact ne (one rfl))
  have u : i ≤ endAt s := le_of_not_gt fun lt => ne (one (outside lt).1)
  have b := (summit h l u).2.ht
  rw [← Graft.positive 1 l] at b
  change (match ((dst s).col (addr 1 i)).height with
    | 0 => addr 1 i | r+1 => ancestor (dst s).col r (addr 1 i)) =
    addr 1 (match ((src s).col i).height with | 0 => i | r+1 => ancestor (src s).col r i)
  rw [b]
  cases e : ((src s).col i).height with
  | zero => rfl
  | succ r =>
    cases r with
    | zero =>
      have a : Anchored (src s) (endAt s) := anchored h.legal (by simp [endAt])
      exact (ne ((wall h).unit l u e (((src s).climb_le i).2.2 (a.pos i u)))).elim
    | succ r => exact upAncestor h l u r

end Googology.Y.One.Level.Rebase
