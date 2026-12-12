import GoogologyProofs.Y.One.First

namespace Googology.Y.One.Triangle
open BM4

/-- Reconstruct a triangular array from an arbitrary positive diagonal. -/
def read (f : ℕ → ℕ) (i r : ℕ) : ℕ :=
  if r < i then read f i (r+1) + read f (i-1) r else f i
termination_by (i,i-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

def encode (w : List ℕ) : List ℕ :=
  (List.range w.length).map (fun i => read (initial w).value i 0)

@[simp] theorem length (w) : (encode w).length = w.length := by simp [encode]

theorem at_index {w : List ℕ} {i} (hi : i < w.length) :
    (initial (encode w)).value i = read (initial w).value i 0 := by
  simp [initial,encode,List.getElem?_range hi]

theorem positive {f : ℕ → ℕ} {i} (hi : 0 < f i) (r : ℕ) : 0 < read f i r := by
  rw [read]
  split
  · exact Nat.add_pos_left (positive hi _) _
  · exact hi
termination_by i-r
decreasing_by omega

structure Input (m : Layer) (f : ℕ → ℕ) (n : ℕ) : Prop where
  pos : ∀ i, i ≤ n → 0 < f i
  val : ∀ i, i ≤ n → m.value i = read f i 0
  prev : ∀ i, i ≤ n → m.prior i = i-1

structure Line (m : Layer) (f : ℕ → ℕ) (n r : ℕ) : Prop where
  val : ∀ i, i ≤ n → m.value i = if r ≤ i then read f i r else 0
  prev : ∀ i, i ≤ n → m.prior i = if r ≤ i then i-1 else i

variable {m : Layer} {n r i : ℕ} {f : ℕ → ℕ}

theorem Line.edge (a : Line m f n r) (pos : ∀ i, i ≤ n → 0 < f i)
    (hi : i ≤ n) (hr : r < i) : m.parent i = some (i-1) := by
  rw [Layer.parent,Layer.seek,a.prev i hi,ite_eq_left hr.le,dite_eq_left (by omega),
    a.val i hi,a.val (i-1) (by omega),ite_eq_left hr.le,ite_eq_left (show r ≤ i-1 by omega),
    read.eq_1 f i r,ite_eq_left hr,ite_eq_left]
  exact ⟨positive (pos _ (by omega)) _, Nat.lt_add_of_pos_left (positive (pos _ hi) _)⟩

theorem Line.stop (a : Line m f n r) (hi : i ≤ n) (hr : i ≤ r) : m.parent i = none := by
  rcases hr.lt_or_eq with lt | rfl
  · exact Layer.stop (by rw [a.val _ hi,ite_eq_right (by omega)];omega)
  cases i with
  | zero => rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
  | succ i =>
    have z : m.value i = 0 := by rw [a.val _ (by omega),ite_eq_right (by omega)]
    rw [Layer.parent,Layer.seek,a.prev _ hi,ite_eq_left le_rfl,Nat.add_sub_cancel,
      dite_eq_left (by omega),z,ite_eq_right (by omega),Layer.seek,a.prev i (by omega),
      ite_eq_right (by omega),dite_eq_right (lt_irrefl _)]

namespace Input
variable (h : Input m f n)
include h

theorem rows (r : ℕ) : Line (m.atRow r) f n r := by
  induction r with
  | zero => exact ⟨fun i l => (h.val i l).trans (ite_eq_left (Nat.zero_le _)).symm,
      fun i l => (h.prev i l).trans (ite_eq_left (Nat.zero_le _)).symm⟩
  | succ r ih =>
    rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
    constructor
    · intro i hi
      by_cases u : r < i
      · simp only [Layer.next,ih.edge h.pos hi u,ih.val i hi,ih.val (i-1) (by omega),
          ite_eq_left u.le,ite_eq_left (show r ≤ i-1 by omega),ite_eq_left (show r+1 ≤ i from u)]
        rw [read.eq_1 f i r,ite_eq_left u,Nat.add_sub_cancel]
      · simp [Layer.next,ih.stop hi (le_of_not_gt u),show ¬ r+1 ≤ i by omega]
    · intro i hi
      by_cases u : r < i
      · simp [Layer.next,ih.edge h.pos hi u,show r+1 ≤ i from u]
      · simp [Layer.next,ih.stop hi (le_of_not_gt u),show ¬ r+1 ≤ i by omega]

theorem height (hi : i ≤ n) : (m.col i).height = i := by
  apply le_antisymm
  · by_contra! lt
    have e := m.edge _ _ lt
    rw [(h.rows i).stop hi le_rfl] at e
    contradiction
  · by_contra! lt
    have e := (h.rows _).edge h.pos hi lt
    rw [Layer.no_edge] at e
    contradiction

theorem parent (hi : i ≤ n) (hr : r < i) : (m.col i).parent r = i-1 :=
  Option.some.inj ((m.edge i r (by rw [h.height hi];exact hr)).symm.trans
    ((h.rows r).edge h.pos hi hr))

theorem roof (hi : i ≤ n) : m.roof i = f i := by
  rw [← m.cap,h.height hi,(h.rows _).val i hi,ite_eq_left le_rfl,read,ite_eq_right (lt_irrefl _)]

theorem prior (hi : i ≤ n) : m.extract.prior i = i-1 := by
  change (match (m.col i).height with
    | 0 => i
    | k+1 => ancestor m.col k i) = _
  rw [h.height hi]
  cases i with
  | zero => rfl
  | succ i =>
    have p : link m.col i (i+1) = i := by
      rw [link,h.height hi,ite_eq_left (by omega),h.parent hi (by omega),Nat.add_sub_cancel]
    have q : link m.col i i = i := by
      rw [link,h.height (by omega),ite_eq_right (lt_irrefl _)]
    change ancestor m.col i (i+1) = i
    rw [ancestor,p,dite_eq_left (by omega),ancestor,q,dite_eq_right (lt_irrefl _)]

end Input

theorem input {w : List ℕ} (a : Sequence.Legal w) (l : w.length = n+1) :
    Input (initial (encode w)) (initial w).value n :=
  ⟨(anchored a l).pos,fun _ _ => at_index (by omega),fun _ _ => rfl⟩

theorem outside {w : List ℕ} {i} (hi : w.length ≤ i) :
    (initial w).climb i = ⟨blank,1⟩ := by
  have e : (initial w).value i = 1 := by simp [initial,List.getElem?_eq_none hi]
  rw [Layer.climb,Layer.stop e.le]
  simp [e]

theorem recover {w : List ℕ} (a : Sequence.Legal w) :
    (initial (encode w)).extract.value = (initial w).value := by
  funext i
  by_cases u : i < w.length
  · exact (input (n := w.length-1) a (by omega)).roof (i := i) (by omega)
  · change ((initial (encode w)).climb i).top = _
    rw [outside (by rw [length];omega)]
    simp [initial,List.getElem?_eq_none (le_of_not_gt u)]

theorem recover_climb {w : List ℕ} (a : Sequence.Legal w) :
    (initial (encode w)).extract.climb = (initial w).climb := by
  let m := (initial (encode w)).extract
  let t := initial w
  have v : m.value = t.value := recover a
  have prior (i) (hi : i < w.length) : m.prior i = t.prior i :=
    (input (n := w.length-1) a (by omega)).prior (i := i) (by omega)
  have seek (i z) (hi : i < w.length) : m.seek i z = t.seek i z := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [Layer.seek,Layer.seek.eq_1 t i z,prior _ hi,v]
      split
      next b => rw [ih _ b (b.trans hi)]
      · rfl
  have p : m.parent = t.parent := by
    funext i
    by_cases hi : i < w.length
    · rw [Layer.parent,v,seek _ _ hi];rfl
    · have e : t.value i = 1 := by simp [t,initial,List.getElem?_eq_none (le_of_not_gt hi)]
      rw [Layer.stop (m := m) (by rw [v,e]),Layer.stop e.le]
  have next : m.next = t.next := by simp only [Layer.next,p,v]
  funext i
  change m.climb i = t.climb i
  rw [Layer.climb,Layer.climb.eq_1 t i,p,next,v]

theorem recover_resolve {w : List ℕ} (a : Sequence.Legal w) (n d : ℕ) :
    resolve (initial (encode w)).extract n d = resolve (initial w) n d := by
  have eq {m t : Layer} (e : m.climb = t.climb) : resolve m n d = resolve t n d := by
    have col : m.col = t.col := by funext i; simp [Layer.col,e]
    have cap : m.roof = t.roof := by funext i; simp [Layer.roof,e]
    have ex : m.extract = t.extract := by simp only [Layer.extract,e]
    have lift : lifted m = lifted t := by
      funext u j i
      have asc (r) (l) : ascends m r j l = ascends t r j l := by
        induction l using Nat.strongRecOn with
        | ind l ih =>
          rw [ascends,ascends.eq_1 t r j l,col]
          split
          · rfl
          split
          next b => exact ih _ b
          · rfl
      simp only [lifted,col,asc]
    have back : rebuild m n d = rebuild t n d := by
      funext o
      simp only [rebuild,lift]
    rw [resolve,resolve.eq_1 t n d]
    simp only [terminal,Layer.diagram,col,cap,ex,back]
  exact eq (recover_climb a)

end Googology.Y.One.Triangle
