import GoogologyProofs.Y.One.Limit

namespace Googology.Y.One
open BM4

/-- Every active link points to a column that contains the referenced row.
A column of height h has values at rows 0 through h, inclusive. -/
def Supported (s : Tape) : Prop :=
  ∀ i, i < s.length → ∀ r, r < (cell s i).height → r ≤ (cell s ((cell s i).parent r)).height

structure Chart (s : Tape) : Prop where
  marked : ∃ f, Marked s f
  stack : Zero.Stacked s
  support : Supported s

variable {s : Tape} {f : Room.Clock}

theorem Supported.grow (h : Supported s) (m : Marked s f) (live : s ≠ []) :
    Supported (BM4.grow s) := by
  let n := s.length-1
  have := List.length_pos_iff.mpr live
  have len : s.length = n+1 := by omega
  cases e : (cell s n).height with
  | zero =>
    have fix : BM4.grow s = s := by simp only [BM4.grow,show s.length-1 = n from rfl,e]
    rwa [fix]
  | succ k =>
    let j := (cell s n).parent k
    let w := n-j
    let t := BM4.insert s n j k
    have lt : j < n := (m.back n (by omega) k (by omega)).1
    have eq : BM4.grow s = t := by
      simp only [BM4.grow,show s.length-1 = n from rfl,e];rfl
    have old (i) (a : i < n) : cell t i = cell s i := by
      unfold t BM4.insert
      rw [read_tab (by omega),ite_eq_left a]
    have center : cell t n = splice k (cell s j) (cell s n) := by
      unfold t BM4.insert
      rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    have moved (i) (a : j < i) (b : i ≤ n) : cell t (i+w) = shift j w (cell s i) := by
      unfold t BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [w,Nat.add_sub_cancel]
    have height (i) (a : i ≤ n) :
        (cell s i).height ≤ (cell t (bump j w i)).height := by
      rcases lt_trichotomy i j with l | rfl | g
      · rw [bump,ite_eq_left l,old _ (l.trans lt)]
      · rw [bump,ite_eq_right (lt_irrefl _),show j+w = n by omega,center]
        exact le_max_right _ _
      · rw [bump,ite_eq_right (by omega),moved i g a]
        exact le_rfl
    rw [eq]
    intro i hi r u
    have out : t.length = n+w+1 := by simp [t,BM4.insert,w]
    rcases lt_trichotomy i n with l | rfl | g
    · rw [old i l] at u ⊢
      have b := (m.back i (by omega) r u).1
      rw [old _ (b.trans l)]
      exact h i (by omega) r u
    · rw [center] at u ⊢
      simp only [splice] at u ⊢
      split
      next low =>
        have act : r < (cell s n).height := by omega
        rw [old _ (m.back n (by omega) r act).1]
        exact h n (by omega) r act
      next high =>
        have act : r < (cell s j).height := by omega
        rw [old _ ((m.back j (by omega) r act).1.trans lt)]
        exact h j (by omega) r act
    · let a := i-w
      have ae : a+w = i := by omega
      rw [← ae,moved a (by omega) (by omega)] at u ⊢
      have b := (m.back a (by omega) r u).1
      exact (h a (by omega) r u).trans (height _ (by omega))

theorem Supported.expand (h : Supported s) (m : Marked s f) (live : s ≠ []) (d : ℕ) :
    Supported (BM4.expand s d) := by
  induction d generalizing s f with
  | zero =>
    intro i hi r u
    change i < s.dropLast.length at hi
    rw [List.length_dropLast] at hi
    have old (a) (ha : a < s.length-1) : cell (BM4.expand s 0) a = cell s a := by
      change cell s.dropLast a = cell s a
      simp only [cell,List.getElem?_dropLast,ite_eq_left ha]
    rw [old i hi] at u ⊢
    rw [old _ ((m.back i (by omega) r u).1.trans hi)]
    exact h i (by omega) r u
  | succ d ih =>
    obtain ⟨_,g,l,_⟩ := grow_marked m live
    rw [BM4.expand,Function.iterate_succ_apply]
    exact ih (h.grow m live) g l

theorem Chart.expand (c : Chart s) (live : s ≠ []) (d : ℕ) : Chart (BM4.expand s d) := by
  obtain ⟨_,m⟩ := c.marked
  obtain ⟨g,v,_⟩ := smaller m (t := BM4.expand s d) ⟨d,live,rfl⟩
  exact ⟨⟨g,v⟩,c.stack.expand m live d,c.support.expand m live d⟩

/-- The taper has an extra active link at every successive column. -/
def taper (n : ℕ) : Tape := tab (n+1) fun i => ⟨i,fun _ => i-1⟩

theorem taper_at {n i : ℕ} (h : i ≤ n) :
    cell (taper n) i = ⟨i,fun _ => i-1⟩ := read_tab (Nat.lt_succ_of_le h)

theorem taper_chart (n : ℕ) : Chart (taper n) := by
  obtain ⟨f,m⟩ := BM4.marked (diagonal n n)
  obtain ⟨len,_,cols⟩ := diagonal_shape n n
  have l : (taper n).length = n+1 := tab_length _ _
  refine ⟨⟨f,?_,?_⟩,?_,?_⟩
  · exact fun i j ij hj => m.inc i j ij (by omega)
  · intro i hi r u
    rw [taper_at (show i ≤ n by omega)] at u ⊢
    change r < i at u
    cases i with
    | zero => omega
    | succ i =>
      have e := cols i (by omega)
      have b := m.back (i+1) (by omega) r (by rw [e.1];omega)
      rw [e.2 r (by omega)] at b
      exact b
  · intro i hi r _
    left
    cases r <;> simp [Zero.candidate,Zero.par,taper_at (show i ≤ n by omega)]
  · intro i hi r u
    rw [taper_at (show i ≤ n by omega)] at u ⊢
    change r < i at u
    change r ≤ (cell (taper n) (i-1)).height
    rw [taper_at (by omega)]
    exact Nat.le_sub_one_of_lt u

theorem taper_read {n i r : ℕ} (hi : i ≤ n) (hr : r ≤ i) :
    Zero.read (taper n) i r = 2^(i-r) := by
  obtain ⟨_,m⟩ := (taper_chart n).marked
  induction i generalizing r with
  | zero =>
    rw [Zero.past (by rw [taper_at hi];exact Nat.zero_le _)]
    simp
  | succ i ih =>
    induction hr using Nat.decreasingInduction with
    | self => rw [Zero.past (by rw [taper_at hi])];simp
    | of_succ r lt up =>
      rw [Zero.active m (by simp [taper];exact hi) (by rw [taper_at hi];exact lt),
        taper_at hi,up]
      change 2^(i+1-(r+1)) + Zero.read (taper n) i r = _
      rw [ih (by omega) (by omega),show i+1-r = i-r+1 by omega,
        show i+1-(r+1) = i-r by omega,Nat.pow_succ,Nat.mul_two]

theorem taper_word (n : ℕ) : Zero.word (taper n) = Lift.branch n := by
  simp only [Zero.word,taper,tab_length,Lift.branch]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact (taper_read (n := n) (i := i) (r := 0) (by omega) (by omega)).trans
    (Lift.double_eq i).symm

end Googology.Y.One
