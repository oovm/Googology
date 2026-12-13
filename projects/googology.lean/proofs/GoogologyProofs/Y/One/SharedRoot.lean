import GoogologyProofs.Y.One.SumCode

namespace Googology.Y.One.SharedRoot
open BM4 Spine

/-- The pending column and every waiting sibling refer to the same root.
The height of the root is the starting row of the computation. -/
structure Frame (m : Layer) (j w : ℕ) : Prop where
  width : 0 < w
  base : (m.col j).height = j
  cap : m.roof j = 1
  small : j ≤ 1
  value : m.value j = 2^j
  ht : ∀ k, 0 < k → k ≤ w → (m.col (j+k)).height = j+1
  par : ∀ k, 0 < k → k ≤ w → ∀ r ≤ j, (m.col (j+k)).parent r = j
  roof : ∀ k, 0 < k → k ≤ w → m.roof (j+k) = 2

variable {m : Layer} {j w d i k : ℕ}

def up (m : Layer) (j w d : ℕ) := terminal m.extract (j+w) d
def tape (m : Layer) (j w d : ℕ) := tab (j+w+d*w) (lifted m (j+w) j)
def val (m : Layer) (j w d t r : ℕ) := integrate (tape m j w d) (up m j w d).value t r

/-- Only the pending column must return straight to the root.
Interior columns may follow different parent chains. -/
structure Head (m : Layer) (j w : ℕ) : Prop where
  width : 0 < w
  base : (m.col j).height = j
  cap : m.roof j = 1
  small : j ≤ 1
  value : m.value j = 2^j
  ht : (m.col (j+w)).height = j+1
  par : ∀ r ≤ j, (m.col (j+w)).parent r = j
  roof : m.roof (j+w) = 2

theorem Frame.headData {m : Layer} {j w : ℕ} (h : Frame m j w) : Head m j w :=
  ⟨h.width,h.base,h.cap,h.small,h.value,h.ht w h.width le_rfl,
    h.par w h.width le_rfl,h.roof w h.width le_rfl⟩

namespace Head
variable (h : Head m j w)
include h

theorem upper : (m.extract.col (j+w)).height = 1 ∧
    (m.extract.col (j+w)).parent 0 = j ∧ m.extract.roof (j+w) = 1 := by
  have pos := h.width
  have p : m.extract.prior (j+w) = j := by
    have a : link m.col j (j+w) = j := by simp [link,h.ht,h.par j le_rfl]
    have b : link m.col j j = j := by simp [link,h.base]
    change (match (m.col (j+w)).height with
      | 0 => j+w | r+1 => ancestor m.col r (j+w)) = j
    rw [h.ht]
    change ancestor m.col j (j+w) = j
    rw [ancestor,a,dite_eq_left (by omega),ancestor,b,dite_eq_right (lt_irrefl _)]
  have x : m.extract.value j = 1 := h.cap
  have y : m.extract.value (j+w) = 2 := h.roof
  have e : m.extract.parent (j+w) = some j := by
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),x,y,ite_eq_left (by decide)]
  exact Period.tip e (by rw [x,y])

theorem root (d) : (up m j w d).root = j := by simp [up,terminal,h.upper.1,h.upper.2.1]

theorem run (d) : resolve m (j+w) d = some (rebuild m (j+w) d (up m j w d)) := by
  rw [resolve,dite_eq_left (by rw [h.ht];omega),
    ite_eq_right (by rw [h.roof];decide)]
  rw [resolve,dite_eq_left (by rw [h.upper.1];decide),ite_eq_left h.upper.2.2];rfl

omit h in
theorem inside (a : i ≤ d) (b : k < w) : j+i*w+k < j+w+d*w := by
  have := Nat.mul_le_mul_right w a
  omega

omit h in
theorem src (i) (b : k < w) : origin (j+w) j (j+i*w+k) = j+k := by
  cases i with
  | zero => simp [origin,b]
  | succ i =>
    have e : j+(i+1)*w+k-(j+w) = i*w+k := by rw [Nat.succ_mul];omega
    rw [origin,ite_eq_right (by rw [Nat.succ_mul];omega),e,Nat.add_sub_cancel_left,
      Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt b]

theorem ceiling (a : i ≤ d) (b : k < w) :
    (up m j w d).value (j+i*w+k) = m.roof (j+k) := by
  unfold up
  rw [Period.read (Nat.lt_add_of_pos_right h.width) h.upper.1 h.upper.2.1 d _
    (by rw [Nat.add_sub_cancel_left];exact inside a b),src i b]
  rfl

theorem head (a : i+1 ≤ d) :
    (cell (tape m j w d) (j+(i+1)*w)).height = j+i+1 ∧
    ∀ r, r < j+i+1 → (cell (tape m j w d) (j+(i+1)*w)).parent r = j+i*w := by
  have pos := h.width
  have eq : origin (j+w) j (j+(i+1)*w) = j := src _ pos
  have q : (j+(i+1)*w-(j+w))/w = i := by
    rw [show j+(i+1)*w-(j+w) = i*w by rw [Nat.succ_mul];omega,Nat.mul_div_cancel _ pos]
  unfold tape
  rw [read_tab (show j+(i+1)*w < j+w+d*w from inside a pos)]
  simp only [lifted,ite_eq_right (by rw [Nat.succ_mul];omega : ¬ j+(i+1)*w < j+w),
    eq,ite_true,Nat.add_sub_cancel_left,q,h.base,h.ht,stretch,mul_one]
  refine ⟨by omega,fun r l => ?_⟩
  rw [h.par _ (by split <;> omega)]
  simp [bump]

theorem first (anc : Anchored m (j+w)) (big : 1 < m.value (j+w)) (a : i ≤ d)
    {r : ℕ} (l : r ≤ j+i) : val m j w d (j+i*w) r = 2^(j+i-r) := by
  have cap0 (u) (b : u ≤ d) : (up m j w d).value (j+u*w) = 1 :=
    (h.ceiling b h.width).trans h.cap
  have pos := h.width
  unfold val
  induction i generalizing r with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at l ⊢
    rcases l.eq_or_lt with eq|lt
    · subst r
      have ht : (cell (tape m j w d) j).height = j := by
        unfold tape
        rw [read_tab (by omega),lifted,ite_eq_left (by omega)];exact h.base
      rw [integrate,dite_eq_right (by omega),Nat.sub_self,pow_zero]
      simpa using cap0 0 a
    · have e := (correct anc big (h.run d)).before j (by omega)
      rw [show r = 0 by have := h.small;omega,Nat.sub_zero,← h.value]
      simpa only [rebuild,tape,h.root,Nat.add_sub_cancel_left] using e
  | succ i ih =>
    obtain ⟨ht,par⟩ := h.head a
    rw [← Nat.add_assoc] at l ⊢
    induction l using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap0 _ a];simp
    | of_succ r lt next =>
      have back : j+i*w < j+(i+1)*w := by rw [Nat.succ_mul];omega
      rw [integrate,dite_eq_left ⟨by omega,by rwa [par r lt]⟩,par r lt,next,
        ih (by omega) (by omega),show j+i+1-(r+1) = j+i-r by omega,
        show j+i+1-r = j+i-r+1 by omega,Nat.pow_succ,Nat.mul_two]

end Head

namespace Frame
variable (h : Frame m j w)
include h

theorem upper : (m.extract.col (j+w)).height = 1 ∧
    (m.extract.col (j+w)).parent 0 = j ∧ m.extract.roof (j+w) = 1 := h.headData.upper

theorem root (d) : (up m j w d).root = j := h.headData.root d

theorem run (d) : resolve m (j+w) d = some (rebuild m (j+w) d (up m j w d)) :=
  h.headData.run d

omit h in
theorem inside (a : i ≤ d) (b : k < w) : j+i*w+k < j+w+d*w := Head.inside a b

omit h in
theorem src (i) (b : k < w) : origin (j+w) j (j+i*w+k) = j+k := Head.src i b

theorem ceiling (a : i ≤ d) (b : k < w) :
    (up m j w d).value (j+i*w+k) = m.roof (j+k) := h.headData.ceiling a b

theorem head (a : i+1 ≤ d) :
    (cell (tape m j w d) (j+(i+1)*w)).height = j+i+1 ∧
    ∀ r, r < j+i+1 → (cell (tape m j w d) (j+(i+1)*w)).parent r = j+i*w :=
  h.headData.head a

theorem first (anc : Anchored m (j+w)) (big : 1 < m.value (j+w)) (a : i ≤ d)
    {r : ℕ} (l : r ≤ j+i) : val m j w d (j+i*w) r = 2^(j+i-r) :=
  h.headData.first anc big a l

theorem sibling (a : i ≤ d) (p : 0 < k) (b : k < w) :
    (cell (tape m j w d) (j+i*w+k)).height = j+i+1 ∧
    ∀ r, r < j+i+1 → (cell (tape m j w d) (j+i*w+k)).parent r = j+i*w := by
  have pos := h.width
  unfold tape
  rw [read_tab (inside a b)]
  cases i with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,lifted,ite_eq_left (by omega : j+k < j+w)]
    exact ⟨h.ht k p b.le,fun r l => h.par k p b.le r (by omega)⟩
  | succ i =>
    have q : (j+(i+1)*w+k-(j+w))/w = i := by
      rw [show j+(i+1)*w+k-(j+w) = w*i+k by rw [Nat.succ_mul,Nat.mul_comm w i];omega,
        Nat.mul_add_div pos,Nat.div_eq_of_lt b,Nat.add_zero]
    have asc : ascends m j j (j+k) = true := by
      have e : link m.col j (j+k) = j := by simp [link,h.ht k p b.le,h.par k p b.le j le_rfl]
      rw [ascends,ite_eq_right (by omega),e,dite_eq_left (by omega),ascends,ite_eq_left le_rfl]
      simp
    simp only [lifted,ite_eq_right (by rw [Nat.succ_mul];omega : ¬ j+(i+1)*w+k < j+w),
      src (i+1) b,ite_eq_right (by omega : j+k ≠ j),Nat.add_sub_cancel_left,q,
      h.base,h.ht w pos le_rfl,h.ht k p b.le,asc,ite_true,stretch,mul_one]
    refine ⟨by omega,fun r l => ?_⟩
    rw [h.par k p b.le _ (by split <;> omega)]
    simp [bump]

theorem other (anc : Anchored m (j+w)) (big : 1 < m.value (j+w)) (a : i ≤ d)
    (p : 0 < k) (b : k < w) {r : ℕ} (l : r ≤ j+i+1) :
    val m j w d (j+i*w+k) r = 2^(j+i+1-r)+1 := by
  obtain ⟨ht,par⟩ := h.sibling a p b
  unfold val
  induction l using Nat.decreasingInduction with
  | self =>
    rw [integrate,dite_eq_right (by omega),h.ceiling a b,h.roof k p b.le];simp
  | of_succ r lt next =>
    have f := h.first anc big a (show r ≤ j+i by omega)
    unfold val at f
    rw [integrate,dite_eq_left ⟨by omega,by rw [par r lt];omega⟩,par r lt,next,f,
      show j+i+1-(r+1) = j+i-r by omega,show j+i+1-r = j+i-r+1 by omega,
      Nat.pow_succ,Nat.mul_two]
    omega

end Frame

def digit (j w t : ℕ) := if t%w = 0 then 2^(j+t/w) else 2^(j+t/w+1)+1
def rows (j w d : ℕ) := (List.range (w+d*w)).map (digit j w)

theorem Frame.output {s : Word} (h : Frame (initial s) j w) (g : Sequence.Legal s)
    (len : s.length = j+w+1) (big : 1 < (initial s).value (j+w)) (d) :
    instruction s d = some (s.take j ++ rows j w d) := by
  have pos := h.width
  have anc := anchored g len
  have top : s[j+w]?.getD 1 ≠ 1 := big.ne'
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right top,h.run,Option.map_some]
  apply congrArg some
  have rt : (rebuild (initial s) (j+w) d (up (initial s) j w d)).root = j := h.root d
  rw [emit,rt,Nat.add_sub_cancel_left,Nat.add_assoc j w,List.range_add,List.map_append,List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply List.ext_getElem
    · simp [len];omega
    intro t u v
    have l : t < j := by simpa using u
    rw [List.getElem_map,List.getElem_range,(correct anc big (h.run d)).before t (by omega),
      List.getElem_take]
    simp [initial,List.getElem?_eq_getElem (by omega : t < s.length)]
  · apply List.map_congr_left
    intro t ht
    have a : t/w ≤ d := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
      (by rw [Nat.succ_mul,Nat.add_comm];exact List.mem_range.mp ht))
    have b := Nat.mod_lt t pos
    simp only [Function.comp_apply,rebuild,h.root,Nat.add_sub_cancel_left]
    change val (initial s) j w d (j+t) 0 = digit j w t
    have e : j+t/w*w+t%w = j+t := by rw [Nat.add_assoc,Nat.div_add_mod']
    rcases Nat.eq_zero_or_pos (t%w) with z|p
    · rw [z,Nat.add_zero] at e
      rw [digit,ite_eq_left z,← e,h.first anc big a (Nat.zero_le _),Nat.sub_zero]
    · rw [digit,ite_eq_right p.ne',← e,h.other anc big a p b (Nat.zero_le _),Nat.sub_zero]

end Googology.Y.One.SharedRoot
