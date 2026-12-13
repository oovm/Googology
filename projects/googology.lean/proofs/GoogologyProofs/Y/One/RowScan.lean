import GoogologyProofs.Y.One.Diagonal

namespace Googology.Y.One.RowScan

/-- The first column after a parent reaches the same parent, and
dominates each of its later direct children. -/
def First (m : Layer) : Prop :=
  ∀ ⦃i p⦄, m.parent i = some p →
    m.parent (p+1) = some p ∧ m.value i ≤ m.value (p+1)

def Guide (m : Layer) : Prop :=
  ∀ ⦃i⦄, m.prior i < i →
    m.prior (m.prior i + 1) = m.prior i ∧ m.value i ≤ m.value (m.prior i + 1) ∧
    (m.value (m.prior i) = 0 → m.prior (m.prior i) = m.prior i)

theorem Guide.first {m : Layer} (g : Guide m) : First m := by
  suffices ∀ i p z, z ≤ m.value i → m.seek i z = some p →
      m.parent (p+1) = some p ∧ z ≤ m.value (p+1) from
    fun i p h => this i p _ le_rfl h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro p z le h
    rw [Layer.seek] at h
    split at h
    next lt =>
      obtain ⟨adj,b,endAt⟩ := g lt
      split at h
      next hit =>
        obtain rfl := Option.some.inj h
        refine ⟨?_,le.trans b⟩
        rw [Layer.parent,Layer.seek,adj,dite_eq_left (Nat.lt_succ_self _),
          ite_eq_left ⟨hit.1,hit.2.trans_le (le.trans b)⟩]
      next miss =>
        by_cases pos : 0 < m.value (m.prior i)
        · exact ih _ lt p z (by omega) h
        · rw [Layer.seek,endAt (by omega),dite_eq_right (lt_irrefl _)] at h
          contradiction
    · contradiction

theorem initial_first (w : List ℕ) (legal : Sequence.Legal w) : First (initial w) := by
  apply Guide.first
  intro i h
  change i-1 < i at h
  have eq : (initial w).prior i + 1 = i := by change i-1+1 = i; omega
  rw [eq]
  refine ⟨rfl,le_rfl,?_⟩
  intro hz
  change w[i-1]?.getD 1 = 0 at hz
  by_cases b : i-1 < w.length
  · rw [List.getElem?_eq_getElem b] at hz
    exact False.elim ((legal.1 _ (List.getElem_mem b)).ne' hz)
  · simp [List.getElem?_eq_none (by omega : w.length ≤ i-1)] at hz

theorem First.next_guide {m : Layer} (g : First m) : Guide m.next := by
  intro i lt
  simp only [Layer.next] at lt ⊢
  cases e : m.parent i with
  | none => simp [e] at lt
  | some p =>
    obtain ⟨a,b⟩ := g e
    simp only [Option.getD_some,a]
    refine ⟨trivial,Nat.sub_le_sub_right b _,?_⟩
    cases v : m.parent p with
    | none => simp
    | some q => have := Layer.hit v; simp only [Option.getD_some]; omega

theorem First.next {m : Layer} (g : First m) : First m.next := g.next_guide.first

theorem First.row {m : Layer} (g : First m) (r : ℕ) : First (m.atRow r) := by
  induction r with
  | zero => exact g
  | succ r ih =>
    rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    exact ih.next

theorem stopped (m : Layer) {i r : ℕ} (h : (m.col i).height ≤ r) :
    (m.atRow r).parent i = none := by
  induction h with
  | refl => exact Diagonal.peak m i
  | @step r _ ih =>
    rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    apply Layer.stop
    simp [Layer.next,ih]

theorem at_edge {m : Layer} {i r p : ℕ} (e : (m.atRow r).parent i = some p) :
    r < (m.col i).height ∧ (m.col i).parent r = p := by
  have u : r < (m.col i).height := by
    by_contra! low
    rw [stopped m low] at e
    contradiction
  exact ⟨u,Option.some.inj ((m.edge i r u).symm.trans e)⟩

private theorem inherit {m : Layer} {r i p : ℕ} (e : (m.atRow r).parent i = some p) :
    (m.atRow (r+1)).prior i = p := by
  rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
  simp [Layer.next,e]

private theorem skip {m : Layer} {r i p : ℕ} (e : (m.atRow r).parent i = some p) :
    ancestor m.col r i = ancestor m.col r p := by
  obtain ⟨u,h⟩ := at_edge e
  rw [ancestor,link,ite_eq_left u,h,dite_eq_left (Layer.hit e).1]

private theorem end_column {m : Layer} (f : First m) {r i p : ℕ}
    (e : (m.atRow r).parent i = some p) (endAt : (m.atRow r).parent p = none) :
    (m.col (p+1)).height = r+1 ∧ ancestor m.col r (p+1) = p ∧
      (m.atRow (r+1)).value i ≤ m.roof (p+1) := by
  obtain ⟨child,b⟩ := f.row r e
  have absent : ¬ r < (m.col p).height := by
    intro u
    have := m.edge p r u
    rw [endAt] at this
    contradiction
  have last : (m.atRow (r+1)).parent (p+1) = none := by
    rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    rw [Layer.parent,Layer.seek]
    have miss : (m.atRow r).next.value p = 0 := by simp [Layer.next,endAt]
    have adj : (m.atRow r).next.prior (p+1) = p := by simp [Layer.next,child]
    rw [adj,dite_eq_left (Nat.lt_succ_self _),miss,ite_eq_right (by omega)]
    exact Layer.seek.eq_1 _ _ _ |>.trans (by simp [Layer.next,endAt])
  have high := (at_edge child).1
  have bound : (m.col (p+1)).height = r+1 := by
    by_contra ne
    have up := m.edge (p+1) (r+1) (by omega)
    rw [last] at up
    contradiction
  refine ⟨bound,?_,?_⟩
  · rw [skip child,ancestor,link,ite_eq_right absent,dite_eq_right (lt_irrefl _)]
  · have cap := m.cap (p+1)
    rw [bound] at cap
    rw [← cap,show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    simp only [Layer.next,child,e]
    exact Nat.sub_le_sub_right b _

theorem boundary {m : Layer} (f : First m) {r i z : ℕ}
    (u : r < (m.col i).height) (miss : (m.atRow (r+1)).seek i z = none)
    (le : z ≤ (m.atRow (r+1)).value i) :
    let p := ancestor m.col r i
    (m.col (p+1)).height = r+1 ∧ ancestor m.col r (p+1) = p ∧ z ≤ m.roof (p+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e := m.edge i r u
    let p := (m.col i).parent r
    have lt : p < i := m.backward i r u
    dsimp only
    rw [skip e]
    by_cases act : r < (m.col p).height
    · have pos : 0 < (m.atRow (r+1)).value p := by
        rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
        exact (Layer.decreases (m.edge p r act)).1
      rw [Layer.seek,inherit e,dite_eq_left lt] at miss
      split at miss
      · contradiction
      next bad =>
        exact ih p lt act miss (le_of_not_gt (fun h => bad ⟨pos,h⟩))
    · have last := stopped m (le_of_not_gt act)
      obtain ⟨height,root,top⟩ := end_column f e last
      have eq : ancestor m.col r p = p := by
        rw [ancestor,link,ite_eq_right act,dite_eq_right (lt_irrefl _)]
      rw [eq]
      exact ⟨height,root,le.trans top⟩

theorem First.extract_guide {m : Layer} (f : First m) : Guide m.extract := by
  intro i hi
  have linkAt (a r : ℕ) (h : (m.col a).height = r+1) :
      m.extract.prior a = ancestor m.col r a := by
    change (match (m.col a).height with | 0 => a | k+1 => ancestor m.col k a) = _
    rw [h]
  have zero (a : ℕ) (h : (m.col a).height = 0) : m.extract.prior a = a := by
    change (match (m.col a).height with | 0 => a | k+1 => ancestor m.col k a) = _
    rw [h]
  cases h : (m.col i).height with
  | zero => rw [zero _ h] at hi; omega
  | succ r =>
    have miss := Diagonal.peak m i
    have cap := m.cap i
    rw [h] at miss cap
    unfold Layer.parent at miss
    obtain ⟨height,root,top⟩ := boundary f (by omega : r < (m.col i).height) miss le_rfl
    rw [cap] at top
    rw [linkAt _ _ h]
    refine ⟨(linkAt _ _ height).trans root,top,?_⟩
    intro hz
    apply zero
    by_contra ne
    have lt := Layer.extract_lt (m := m) (i := ancestor m.col r i)
      (Nat.pos_of_ne_zero ne)
    have pos := (m.climb_le _).2.2 (Nat.zero_lt_of_lt lt)
    exact pos.ne' hz

theorem First.extract {m : Layer} (f : First m) : First m.extract := f.extract_guide.first

theorem First.sparse {m : Layer} (f : First m) : First (Diagonal.sparse m) := by
  intro i p e
  rw [Diagonal.parent] at e ⊢
  exact f.extract e

end Googology.Y.One.RowScan
