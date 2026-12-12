import GoogologyProofs.Y.Search

namespace Googology.Y.Zero
open BM4

/-- The height can be read from a finite number of differences: each
active subtraction consumes at least one unit of the original entry. -/
def depth (w : List ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => if ((row w r).parent i).isSome then r+1 else depth w i r

def mountain (w : List ℕ) : Tape :=
  tab w.length fun i =>
    ⟨depth w i (w[i]?.getD 1),fun r => ((row w r).parent i).getD i⟩

theorem height_lt (x : State) {i} (hi : i < x.val.length) :
    ht x.val i < read x.val i 0 := by
  obtain ⟨_,m⟩ := marked x
  suffices ∀ r, r ≤ ht x.val i → ht x.val i < read x.val i r + r by
    simpa using this 0 (Nat.zero_le _)
  intro r hr
  induction hr using Nat.decreasingInduction with
  | self => have := positive x.val i (ht x.val i);omega
  | of_succ r u ih =>
    rw [active m hi u]
    have := positive x.val (par x.val i r) r
    unfold par at this
    omega

theorem depth_eq (x : State) {i} (hi : i < x.val.length) (r) :
    depth (word x.val) i r = min r (ht x.val i) := by
  induction r with
  | zero => simp [depth]
  | succ r ih =>
    rw [depth,recover_parent x r i hi]
    by_cases u : r < ht x.val i
    · simp [u]
    · simp [u,ih,min_eq_right (le_of_not_gt u),min_eq_right (show ht x.val i ≤ r+1 by omega)]

/-- Column equality is observational: unused parent addresses carry no data. -/
structure SameColumn (a b : Column) : Prop where
  height : a.height = b.height
  parent : ∀ r, r < b.height → a.parent r = b.parent r

structure Same (s t : Tape) : Prop where
  length : s.length = t.length
  cols : ∀ i, i < t.length → SameColumn (cell s i) (cell t i)

theorem reconstruct (x : State) : Same (mountain (word x.val)) x.val := by
  refine ⟨by simp [mountain],?_⟩
  intro i hi
  unfold mountain
  rw [read_tab (by simpa using hi)]
  constructor
  · simp only [List.getElem?_eq_getElem (by simpa using hi : i < (word x.val).length),
      Option.getD_some,word_get,depth_eq x hi,min_eq_right (height_lt x hi).le]
  · intro r u
    simp only [recover_parent x r i hi,ite_eq_left (show r < ht x.val i from u),Option.getD_some]

namespace SameColumn
variable {a b x y : Column}

theorem move (h : SameColumn a b) (j w) : SameColumn (shift j w a) (shift j w b) :=
  ⟨h.height,fun r u => congrArg (bump j w) (h.parent r u)⟩

theorem join (h : SameColumn a b) (l : SameColumn x y) {k} (z : k < y.height) :
    SameColumn (splice k a x) (splice k b y) := by
  constructor
  · simp [splice,h.height]
  · intro r u
    simp only [splice] at u ⊢
    split
    next g => exact l.parent _ (g.trans z)
    next g => exact h.parent _ (by omega)

end SameColumn

namespace Same
variable {s t : Tape} (h : Same s t)
include h

theorem reads (i r : ℕ) (hi : i < t.length) : read s i r = read t i r := by
  have e := h.cols i hi
  rw [read,read.eq_1 t i r,e.height]
  by_cases u : r < (cell t i).height
  · rw [e.parent _ u]
    split
    next v => rw [reads i (r+1) hi,reads _ r (v.2.trans hi)]
    · rfl
  · simp [u]
termination_by (i, (cell t i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem words : word s = word t := by
  unfold word
  rw [h.length]
  exact List.map_congr_left fun i hi => h.reads _ _ (List.mem_range.mp hi)

theorem drop : Same s.dropLast t.dropLast := by
  refine ⟨by simp [h.length],?_⟩
  intro i hi
  rw [List.length_dropLast] at hi
  simp only [cell,List.getElem?_dropLast,h.length,ite_eq_left hi]
  exact h.cols i (by omega)

theorem grow {f} (m : Marked t f) (live : t ≠ []) : Same (BM4.grow s) (BM4.grow t) := by
  let n := t.length-1
  have pos := List.length_pos_iff.mpr live
  have hn : n < t.length := by omega
  have e := h.cols n hn
  simp only [BM4.grow,h.length,show t.length-1 = n from rfl,e.height]
  cases z : (cell t n).height with
  | zero => exact h
  | succ k =>
    let j := (cell t n).parent k
    have u : k < (cell t n).height := by omega
    have lt : j < n := (m.back n hn k u).1
    change Same (BM4.insert s n ((cell s n).parent k) k) (BM4.insert t n j k)
    rw [e.parent k u]
    refine ⟨by simp [BM4.insert,j],?_⟩
    intro i hi
    simp only [BM4.insert,tab_length] at hi
    unfold BM4.insert
    rw [read_tab hi,read_tab hi]
    split
    · exact h.cols i (by omega)
    split
    · exact (h.cols j (by omega)).join e u
    · exact (h.cols _ (by omega)).move _ _

theorem expand {f} (m : Marked t f) (live : t ≠ []) (d : ℕ) :
    Same (BM4.expand s d) (BM4.expand t d) := by
  induction d generalizing s t f with
  | zero => exact h.drop
  | succ d ih =>
    obtain ⟨_,g,l,_⟩ := grow_marked m live
    simp only [BM4.expand,Function.iterate_succ_apply]
    exact ih (h.grow m live) g l

end Same

/-- One command starts with the numerical word alone. The pending tip
is discarded once after the requested number of block copies. -/
def instruction (w : List ℕ) (d : ℕ) : List ℕ := word (BM4.expand (mountain w) d)

theorem commute (x : State) (live : x.val ≠ []) (d : ℕ) :
    instruction (word x.val) d = word (BM4.expand x.val d) := by
  obtain ⟨_,m⟩ := marked x
  exact ((reconstruct x).expand m live d).words

end Googology.Y.Zero
