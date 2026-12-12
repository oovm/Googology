import GoogologyProofs.Y.One.Plateau

namespace Googology.Y.One.Triangle

variable {m : Layer} {f : ℕ → ℕ} {i r j n : ℕ}

/-- The triangular part and the flat part have the same valid rows
as long as the row number is at most j. -/
structure Shelf (m : Layer) (f : ℕ → ℕ) (j n : ℕ) : Prop where
  limit : j ≤ n
  pos : ∀ i, i ≤ j → 0 < f i
  val : ∀ i, i ≤ n → m.value i = plateauRead f j i 0
  prior : ∀ i, i ≤ n → m.prior i = i-1

structure Row (m : Layer) (f : ℕ → ℕ) (j n r : ℕ) : Prop where
  val : ∀ i, i ≤ n → m.value i = if r ≤ i then plateauRead f j i r else 0
  prior : ∀ i, i ≤ n → m.prior i = if r ≤ i then i-1 else i

theorem plateau_pos {i : ℕ} (p : ∀ l, l ≤ j → 0 < f l) (r : ℕ) :
    0 < plateauRead f j i r := by
  rw [plateauRead]
  split
  · exact Nat.add_pos_left (plateau_pos p _) _
  · exact p _ (min_le_right _ _)
termination_by min i j-r
decreasing_by omega

theorem Row.hit (a : Row m f j n r) (p : ∀ l, l ≤ j → 0 < f l)
    (hi : i ≤ n) (hr : r < min i j) : m.parent i = some (i-1) := by
  rw [Layer.parent,Layer.seek,a.prior i hi,ite_eq_left (by omega),dite_eq_left (by omega),
    a.val i hi,a.val (i-1) (by omega),ite_eq_left (show r ≤ i by omega),
    ite_eq_left (show r ≤ i-1 by omega),plateauRead.eq_1 f j i r,ite_eq_left hr,ite_eq_left]
  exact ⟨plateau_pos p _,Nat.lt_add_of_pos_left (plateau_pos p _)⟩

theorem Row.missing (a : Row m f j n r) (hi : i ≤ n) (hr : i < r) :
    m.parent i = none :=
  Layer.stop (by rw [a.val _ hi,ite_eq_right (by omega)];omega)

theorem Row.diagonal (a : Row m f j n i) (hi : i ≤ n) : m.parent i = none := by
  cases i with
  | zero => rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
  | succ b =>
    have z : m.value b = 0 := by rw [a.val _ (by omega),ite_eq_right (by omega)]
    rw [Layer.parent,Layer.seek,a.prior _ hi,ite_eq_left le_rfl,Nat.add_sub_cancel,
      dite_eq_left (by omega),z,ite_eq_right (by omega),Layer.seek,a.prior b (by omega),
      ite_eq_right (by omega),dite_eq_right (lt_irrefl _)]

theorem Row.flat (a : Row m f j n j) (hi : i ≤ n) : m.parent i = none := by
  by_cases u : i < j
  · exact a.missing hi u
  have same (b) (lo : j ≤ b) (up : b ≤ n) : m.value b = f j := by
    rw [a.val b up,ite_eq_left lo,plateauRead,min_eq_right lo,ite_eq_right (lt_irrefl _)]
  rw [Layer.parent,same i (by omega) hi]
  suffices ∀ b, b ≤ n → m.seek b (f j) = none from this _ hi
  intro b le
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rw [Layer.seek]
    split
    next l =>
      rw [ite_eq_right]
      · exact ih _ l (l.le.trans le)
      · by_cases h : j ≤ m.prior b
        · rw [same _ h (l.le.trans le)];omega
        · rw [a.val _ (l.le.trans le),ite_eq_right h];omega
    · rfl

namespace Shelf
variable (h : Shelf m f j n)
include h

theorem rows (hr : r ≤ j) : Row (m.atRow r) f j n r := by
  induction r with
  | zero => exact ⟨fun i l => (h.val i l).trans (ite_eq_left (Nat.zero_le _)).symm,
      fun i l => (h.prior i l).trans (ite_eq_left (Nat.zero_le _)).symm⟩
  | succ r ih =>
    have a := ih (by omega)
    rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    have stopped (i) (hi : i ≤ n) (l : i ≤ r) : (m.atRow r).parent i = none := by
      rcases l.lt_or_eq with lt | rfl
      · exact a.missing hi lt
      exact a.diagonal hi
    constructor
    · intro i hi
      by_cases u : r < i
      · simp only [Layer.next,a.hit h.pos hi (by omega),a.val i hi,a.val (i-1) (by omega),
          ite_eq_left u.le,ite_eq_left (show r ≤ i-1 by omega),ite_eq_left (show r+1 ≤ i from u)]
        rw [plateauRead.eq_1 f j i r,ite_eq_left (by omega),Nat.add_sub_cancel]
      · simp [Layer.next,stopped i hi (by omega),show ¬ r+1 ≤ i by omega]
    · intro i hi
      by_cases u : r < i
      · simp [Layer.next,a.hit h.pos hi (by omega),show r+1 ≤ i from u]
      · simp [Layer.next,stopped i hi (by omega),show ¬ r+1 ≤ i by omega]

theorem stop (hi : i ≤ n) : (m.atRow (min i j)).parent i = none := by
  by_cases l : j ≤ i
  · rw [min_eq_right l];exact (h.rows le_rfl).flat hi
  rw [min_eq_left (by omega)]
  exact (h.rows (show i ≤ j by omega)).diagonal hi

theorem height (hi : i ≤ n) : (m.col i).height = min i j := by
  apply le_antisymm
  · by_contra! lt
    have e := m.edge _ _ lt
    rw [h.stop hi] at e
    contradiction
  · by_contra! lt
    have e := (h.rows (r := (m.col i).height) (by omega)).hit h.pos hi lt
    rw [Layer.no_edge] at e
    contradiction

theorem parent (hi : i ≤ n) (hr : r < min i j) : (m.col i).parent r = i-1 :=
  Option.some.inj ((m.edge i r (by rw [h.height hi];exact hr)).symm.trans
    ((h.rows (by omega : r ≤ j)).hit h.pos hi hr))

theorem roof (hi : i ≤ n) : m.roof i = f (min i j) := by
  rw [← m.cap,h.height hi,(h.rows (min_le_right i j)).val i hi,ite_eq_left (min_le_left _ _),
    plateauRead,ite_eq_right (lt_irrefl _)]

theorem root (hi : i ≤ n) (hr : r ≤ min i j) (lo : r < j) : ancestor m.col r i = r := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ancestor,link,h.height hi]
    by_cases b : i = r
    · subst i
      rw [ite_eq_right (by omega),dite_eq_right (lt_irrefl _)]
    rw [ite_eq_left (by omega),h.parent hi (by omega),dite_eq_left (by omega)]
    exact ih (i-1) (by omega) (by omega) (by omega)

theorem prior_extract (pos : 0 < j) (hi : i ≤ n) :
    m.extract.prior i = min i j - 1 := by
  change (match (m.col i).height with
    | 0 => i
    | k+1 => ancestor m.col k i) = _
  rw [h.height hi]
  cases eq : min i j with
  | zero => change i = 0;omega
  | succ r =>
    change ancestor m.col r i = r
    exact h.root hi (by omega) (by omega)

end Shelf

theorem plateau_shelf {w : List ℕ} (a : Standard w) (l : w.length = j+1) (d : ℕ) :
    Shelf (initial (plateau w d)) (initial w).value j (j+d) := by
  refine ⟨by omega,(anchored (One.legal a) l).pos,?_,fun _ _ => rfl⟩
  intro i hi
  have e : i < w.length+d := by omega
  simp only [initial,plateau,List.getElem?_map,List.getElem?_range e,Option.map_some,
    Option.getD_some,show w.length-1 = j by omega]

end Googology.Y.One.Triangle
