import GoogologyProofs.Y.One.SpineTipFloor

namespace Googology.Y.One.Spine

variable {w : Word} {j k b n : ℕ}

theorem Node.unit_after_minimum (g : Node w)
    (minimum : ∀ q, j < q → q < w.length → (initial w).value j < (initial w).value q)
    (lo : j < k) (hi : k < w.length)
    (eq : (initial w).value k = (initial w).value j + 1) :
    (initial w).next.value k = 1 := by
  have len : w.length = w.length-1+1 := by omega
  have anc := anchored (legal g.std) len
  have pos := anc.pos j (by omega)
  have live := anc.active (by omega : k ≤ w.length-1) (by omega : 1 < (initial w).value k)
  let q := ((initial w).col k).parent 0
  have p : (initial w).parent k = some q := (initial w).edge k 0 live
  have l : j ≤ q := seek_floor lo pos (by omega : (initial w).value j < (initial w).value k) p
  obtain ⟨lt,_,small⟩ := Layer.hit p
  have id : j = q := l.eq_or_lt.resolve_right fun h => by
    have := minimum _ h (lt.trans hi)
    omega
  simp only [Layer.next,p,← id,eq]
  omega

/-- A root one below a later column forces a unit first difference
at that column, independently of the entries in between. -/
theorem Node.unit_after_root (g : Node w) (hit : RowScan.root w = some j)
    (lo : j < k) (hi : k < w.length)
    (eq : (initial w).value k = (initial w).value j + 1) :
    (initial w).next.value k = 1 := by
  exact g.unit_after_minimum (fun _ => g.root_minimum hit) lo hi eq

/-- Every strict suffix minimum at or beyond the root, with at least
two units to the tip, is separated from its whole suffix by two. -/
theorem Node.suffix_separation {p : ℕ} (g : Node w) (hit : RowScan.root w = some p)
    (left : p ≤ j)
    (minimum : ∀ q, j < q → q < w.length → (initial w).value j < (initial w).value q)
    (high : (initial w).value j + 1 < tip w) (lo : j < k) (hi : k < w.length) :
    (initial w).value j + 1 < (initial w).value k := by
  let m := initial w
  let n := w.length-1
  have len : w.length = n+1 := by unfold n;omega
  have active : 1 < m.value n := g.active
  have anc := anchored (legal g.std) len
  obtain ⟨o,e,lt⟩ := resolve_ok 0 anc active
  have root := hit
  rw [RowScan.root_eq (legal g.std) 0,e,Option.map_some] at root
  have id : o.root ≤ j := (Option.some.inj root).le.trans left
  have jn : j < n := by omega
  change m.value j + 1 < m.value n at high
  suffices all : ∀ a, j < a → a ≤ n →
      ∀ q, a ≤ q → q ≤ n → m.value j + 1 < m.value q from
    all k lo (by omega) k le_rfl (by omega)
  intro a l u
  induction u using Nat.decreasingInduction with
  | self =>
    intro q l u
    rw [le_antisymm u l];exact high
  | of_succ a h ih =>
    have tail : ∀ q, a < q → q ≤ n → m.value j + 1 < m.value q := by
      intro q aq qn
      exact ih (by omega) q aq qn
    intro q aq qn
    by_cases gt : a < q
    · exact tail q gt qn
    have same : q = a := by omega
    subst q
    have lower := minimum _ l (by omega)
    apply lt_of_le_of_ne lower
    intro eq
    have wall : Boundary w a := by
      refine ⟨by omega,g.unit_after_minimum minimum l (by omega) eq.symm,?_⟩
      intro q aq ql
      rw [← eq]
      exact tail q aq (by omega)
    have last : m.value a < m.value n := wall.above n h (by omega)
    by_cases big : m.value a+1 < m.value n
    · have bound := Insert.root wall (legal g.std) len h big e
      omega
    have endval : m.value n = m.value a+1 := by omega
    have parent : m.parent n = some a := by
      rw [Layer.parent,endval]
      exact seek_at h rfl (anc.pos a h.le) fun q aq qn => wall.above q aq (by omega)
    obtain ⟨height,par,one⟩ := Period.tip parent (by omega)
    have z : 0 < (m.col n).height := by omega
    change resolve m n 0 = some o at e
    rw [resolve,dite_eq_left z,ite_eq_left one] at e
    obtain rfl := Option.some.inj e
    simp [terminal,height,par] at id
    omega

/-- On a nonperiodic step the successor of the root value cannot
occur anywhere to its right. Otherwise its last occurrence is a wall. -/
theorem Node.root_separation (g : Node w) (hit : RowScan.root w = some j)
    (hard : ¬Plain w) (lo : j < k) (hi : k < w.length) :
    (initial w).value j + 1 < (initial w).value k := by
  have jn : j < w.length-1 := by omega
  have high : (initial w).value j + 1 < tip w := by
    have h := g.root_minimum hit jn (by omega)
    exact lt_of_le_of_ne h fun eq => hard (g.plain_of_root hit jn eq.symm)
  exact g.suffix_separation hit le_rfl (fun _ => g.root_minimum hit) high lo hi

end Googology.Y.One.Spine
