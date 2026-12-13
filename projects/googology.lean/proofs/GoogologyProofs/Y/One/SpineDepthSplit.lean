import GoogologyProofs.Y.One.SpineDepthCost

namespace Googology.Y.One.Spine
open RootSearch

variable {w : Word} {m : Layer} {j n d r : ℕ} {t : Plan}

theorem Profile.direct (h : Profile w j 0 r) :
    let a := initial w
    let i := w.length-1
    (a.col i).height = r+1 ∧ (a.col i).parent r = j ∧ a.roof i = 1 := by
  obtain ⟨t,e,id,depth,row⟩ := h
  rw [search] at e
  split at e
  next live =>
    split at e
    next one =>
      obtain rfl := Option.some.inj e
      simp only [terminalRow] at row
      subst r
      exact ⟨by omega,id,one⟩
    next =>
      obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp e
      simp [Plan.depth] at depth
  · contradiction

theorem Profile.zero_plain (g : Node w) (h : Profile w j 0 0) : Plain w := by
  obtain ⟨ht,p,one⟩ := h.direct
  let n := w.length-1
  let m := initial w
  have edge : 0 < (m.col n).height := by rw [ht];decide
  have lt : j < n := p ▸ m.backward n 0 edge
  apply g.plain_of_root (h.hit (legal g.std)) lt
  have eq := m.split_value n 0 edge
  rw [← ht,m.cap,one,p] at eq
  exact eq.trans (Nat.add_comm _ _)

theorem Profile.positive (g : Node w) (h : Profile w j d r) (hard : ¬Plain w) : 0 < d+r := by
  by_contra! small
  rw [show d = 0 by omega,show r = 0 by omega] at h
  exact hard (h.zero_plain g)

theorem Profile.neighbour_roof (g : Sequence.Legal w) (h : Profile w j d r)
    (live : j+1 < w.length) (deep : 0 < d) :
    1 < (initial w).roof (j+1) := by
  obtain ⟨t,e,id,rfl,_⟩ := h
  have len : w.length = w.length-1+1 := by omega
  rw [search] at e
  split at e
  · split at e
    · obtain rfl := Option.some.inj e
      simp [Plan.depth] at deep
    obtain ⟨u,k,rfl⟩ := Option.map_eq_some_iff.mp e
    have charge := (neighbour_budget (RowScan.initial_first w g).sparse
      (sparse_anchored (anchored g len)) k).2.2
    change u.root (w.length-1) = j at id
    rw [id] at charge
    exact lt_of_lt_of_le (by omega) charge
  · contradiction

/-- At distance two the first difference at the root separates the
only two nonperiodic profiles. The input need only be legal. -/
theorem Profile.adjacent_two (legal : Sequence.Legal w) (h : Profile w j d r)
    (live : j+1 < w.length) (two : (initial w).value (j+1) = (initial w).value j + 2)
    (positive : 0 < d+r) :
    (d = 0 ∧ r = 1 ∧ (initial w).next.value j = 1) ∨
    (d = 1 ∧ r = 0 ∧ (initial w).next.value j ≠ 1) := by
  let m := initial w
  have bound := h.next_bound legal live (by omega)
  have sum : d+r = 1 := by omega
  have pos := (anchored legal (show w.length = w.length-1+1 by omega)).pos j (by omega)
  have edge : m.parent (j+1) = some j := by
    have prior : m.prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,prior,dite_eq_left (by omega),ite_eq_left]
    exact ⟨pos,by change (initial w).value j < (initial w).value (j+1);omega⟩
  have diff : m.next.value (j+1) = 2 := by
    change m.value (j+1) = m.value j + 2 at two
    simp [Layer.next,edge,two]
  by_cases zero : d = 0
  · have one : r = 1 := by omega
    refine .inl ⟨zero,one,?_⟩
    rw [zero,one] at h
    obtain ⟨ht,p,_⟩ := h.direct
    have hit : m.next.parent (w.length-1) = some j := by
      rw [← p]
      exact m.edge _ 1 (by rw [ht];decide)
    have adj := (RowScan.initial_first w legal).next hit
    obtain ⟨_,lo,lt⟩ := Layer.hit adj.1
    change 0 < m.next.value j at lo
    change m.next.value j < m.next.value (j+1) at lt
    change m.next.value j = 1
    omega
  refine .inr ⟨by omega,by omega,?_⟩
  intro unit
  have high : 1 < m.roof (j+1) := h.neighbour_roof legal live (by omega)
  have prior : m.next.prior (j+1) = j := by simp [Layer.next,edge]
  have upper : m.next.parent (j+1) = some j := by
    change m.next.value j = 1 at unit
    rw [Layer.parent,Layer.seek,prior,dite_eq_left (by omega),ite_eq_left (by omega)]
  have roof := (Period.tip upper (by rw [diff,unit])).2.2
  unfold Layer.roof at high roof
  rw [Layer.climb,edge] at high
  exact (lt_irrefl 1) (high.trans_eq roof)

end Googology.Y.One.Spine
