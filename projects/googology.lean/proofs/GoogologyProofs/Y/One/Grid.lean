import GoogologyProofs.Y.One.Countdown

namespace Googology.Y.One.Grid
open BM4 Spine

/-- The last 3 sees the unique unit, with no intervening 2.
The old columns need not be increasing. -/
structure Frame (m : Layer) (n : ℕ) : Prop extends ZeroLift m n where
  height : (m.col n).height = 1
  parent : (m.col n).parent 0 = 0
  bottom : Bottom m 0 n

variable {m : Layer} {n d i j r : ℕ} {w : Word}

theorem frame (start : (initial w).value 0 = 1)
    (last : (initial w).value n = 3)
    (large : ∀ j, 0 < j → j < n → 2 < (initial w).value j) : Frame (initial w) n := by
  let m := initial w
  change m.value 0 = 1 at start
  change m.value n = 3 at last
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro e;rw [e,start] at last;contradiction)
  have anc : Anchored m n := by
    constructor
    · intro j l
      rcases Nat.eq_zero_or_pos j with rfl|p
      · omega
      rcases l.eq_or_lt with rfl|lt
      · omega
      exact lt_trans (by decide : 0 < 2) (large j p lt)
    · intro j _ hi
      change j-1 < j
      have : j ≠ 0 := by intro e;rw [e,start] at hi;omega
      omega
  have edge : m.parent n = some 0 := by
    obtain ⟨q,e⟩ := seek_hit anc (i := n) le_rfl (show 1 < m.value n by omega) le_rfl
    change m.parent n = some q at e
    rcases Nat.eq_zero_or_pos q with rfl|p
    · exact e
    have a := Layer.hit e
    have u : 2 < m.value q := large q p a.1
    omega
  have z : (m.col 0).height = 0 ∧ m.roof 0 = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,Layer.stop start.le]
    exact ⟨rfl,start⟩
  have stop : m.next.parent n = none := by
    have e : m.next.prior n = 0 := by simp [Layer.next,edge]
    have t : m.next.prior 0 = 0 := by simp [Layer.next,Layer.stop start.le]
    have a : m.next.value 0 = 0 := by simp [Layer.next,Layer.stop start.le]
    rw [Layer.parent,Layer.seek,e,dite_eq_left pos,ite_eq_right (by omega),Layer.seek,t,
      dite_eq_right (lt_irrefl _)]
  have shape : (m.col n).height = 1 ∧ (m.col n).parent 0 = 0 ∧ m.roof n = 2 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,edge]
    simp only
    rw [Layer.climb,stop]
    exact ⟨rfl,rfl,by simp [Layer.next,edge,start,last]⟩
  have prior : m.extract.prior n = 0 := by
    change (match (m.col n).height with
      | 0 => n
      | k+1 => ancestor m.col k n) = 0
    rw [shape.1]
    change ancestor m.col 0 n = 0
    have a : link m.col 0 n = 0 := by simp [link,shape.1,shape.2.1]
    rw [ancestor,a,dite_eq_left pos,ancestor,dite_eq_right (Nat.not_lt_zero _)]
  have unit : m.extract.value 0 = 1 := z.2
  have two : m.extract.value n = 2 := shape.2.2
  have next : m.extract.parent n = some 0 := by
    rw [Layer.parent,Layer.seek,prior,dite_eq_left pos,unit,two,ite_eq_left (by decide)]
  obtain ⟨a,b,c⟩ := Period.tip next (by rw [unit,two])
  refine ⟨⟨by rw [shape.1];decide,z.1,z.2,shape.2.2,a,b,c⟩,shape.1,shape.2.1,?_⟩
  intro k p hi
  have l : 1 < m.value k := by
    rcases hi.eq_or_lt with rfl|lt
    · omega
    exact lt_trans (by decide : 1 < 2) (large k p lt)
  have h := anc.active hi l
  exact ⟨h,Nat.zero_le _,m.backward k 0 h⟩

def tape (m : Layer) (n d : ℕ) := tab (n+d*n) (lifted m n 0)
def cap (m : Layer) (n d : ℕ) := (One.terminal m.extract n d).value
def readAt (m : Layer) (n d i j r : ℕ) := integrate (tape m n d) (cap m n d) (i*n+j) r

theorem origin_eq (h : j < n) : origin n 0 (i*n+j) = j := by
  cases i with
  | zero => simp [origin,h]
  | succ i =>
    rw [Nat.succ_mul,Nat.add_right_comm,origin,ite_eq_right (by omega),Nat.add_sub_cancel,
      Nat.sub_zero,Nat.zero_add,Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem inside (a : i ≤ d) (b : j < n) : i*n+j < n+d*n := by
  have := Nat.mul_le_mul_right n a
  omega

variable (h : Frame m n)
include h

theorem ceiling (a : i ≤ d) (b : j < n) : cap m n d (i*n+j) = m.roof j := by
  unfold cap
  rw [Period.read h.positive h.ht h.par d _ (by rw [Nat.sub_zero];exact inside a b),origin_eq b]
  rfl

theorem head (a : i+1 ≤ d) :
    (cell (tape m n d) ((i+1)*n)).height = i+1 ∧
    ∀ r < i+1, (cell (tape m n d) ((i+1)*n)).parent r = i*n := by
  have pos := h.positive
  have eq : origin n 0 ((i+1)*n) = 0 := origin_eq (i := i+1) pos
  have k : ((i+1)*n-n)/n = i := by rw [Nat.succ_mul,Nat.add_sub_cancel,Nat.mul_div_cancel _ pos]
  unfold tape
  rw [read_tab (show (i+1)*n < n+d*n from inside a pos)]
  simp only [lifted,ite_eq_right (by rw [Nat.succ_mul];omega : ¬(i+1)*n < n),eq,
    ite_true,Nat.sub_zero,k,h.start,h.height,mul_one,stretch]
  exact ⟨by omega,fun r b => by simp [show r-i = 0 by omega,h.parent,bump]⟩

theorem column (a : i ≤ d) (p : 0 < j) (b : j < n) :
    cell (tape m n d) (i*n+j) = stretch (m.col j) 0 (i*n) 0 i := by
  unfold tape
  rw [read_tab (inside a b)]
  cases i with
  | zero => simp [lifted,b,stretch,bump]
  | succ i =>
    have k : ((i+1)*n+j-n)/n = i := by
      rw [Nat.succ_mul,Nat.add_right_comm,Nat.add_sub_cancel,Nat.mul_comm i,
        Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt b,Nat.add_zero]
    simp only [lifted,ite_eq_right (by rw [Nat.succ_mul];omega : ¬(i+1)*n+j < n),
      origin_eq b,ite_eq_right p.ne',Nat.sub_zero,k,h.start,h.height,
      h.bottom.to_zero b.le,ite_true,mul_one]

theorem first (a : i ≤ d) (u : r ≤ i) : readAt m n d i 0 r = 2^(i-r) := by
  have cap0 (k) (l : k ≤ d) : cap m n d (k*n) = 1 :=
    (ceiling h l h.positive).trans h.base
  unfold readAt
  simp only [Nat.add_zero]
  induction i generalizing r with
  | zero =>
    have eq : (cell (tape m n d) (0*n)).height = 0 := by
      unfold tape
      rw [read_tab (show 0*n < n+d*n from inside a h.positive)]
      simp [lifted,h.positive,h.start]
    rw [integrate,dite_eq_right (by omega),cap0 0 a];simp
  | succ i ih =>
    obtain ⟨ht,par⟩ := head h a
    induction u using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap0 _ a];simp
    | of_succ r lt next =>
      have p := par r lt
      have back : i*n < (i+1)*n := by rw [Nat.succ_mul];exact Nat.lt_add_of_pos_right h.positive
      rw [integrate,dite_eq_left ⟨by omega,by rwa [p]⟩,p,next,ih (by omega) (by omega),
        show i+1-(r+1) = i-r by omega,show i+1-r = i-r+1 by omega,Nat.pow_succ,Nat.mul_two]

theorem original (a : i ≤ d) (b : j < n) (row : r ≤ (m.col j).height) :
    readAt m n d i j (i+r) = (m.atRow r).value j := by
  induction j using Nat.strongRecOn generalizing r with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · rw [h.start] at row
      rw [Nat.eq_zero_of_le_zero row,Nat.add_zero,first h a le_rfl,Nat.sub_self,pow_zero]
      have eq := m.cap 0
      rw [h.start,h.base] at eq
      exact eq.symm
    have c := column h a pos b
    induction row using Nat.decreasingInduction with
    | self =>
      unfold readAt
      rw [integrate,dite_eq_right (by rw [c];simp only [stretch];omega),ceiling h a b,m.cap]
    | of_succ r lt next =>
      let p := (m.col j).parent r
      have back : p < j := m.backward j r lt
      have par : (cell (tape m n d) (i*n+j)).parent (i+r) = i*n+p := by
        rw [c];simp [stretch,bump,p,Nat.add_comm]
      have prev := ih p back (back.trans b) (m.parent_height _ _ lt)
      unfold readAt at next prev ⊢
      rw [integrate,dite_eq_left ⟨by rw [c];simp only [stretch];omega,by rw [par];omega⟩,
        par,prev,Nat.add_assoc i r 1,m.split_value _ _ lt,next]

theorem sum (a : i ≤ d) (p : 0 < j) (b : j < n) (low : r < i) :
    readAt m n d i j r =
      readAt m n d i j (r+1) + readAt m n d i ((m.col j).parent 0) r := by
  have c := column h a p b
  have back := (h.bottom p b.le).2.2
  have par : (cell (tape m n d) (i*n+j)).parent r = i*n+(m.col j).parent 0 := by
    rw [c];simp [stretch,bump,Nat.sub_eq_zero_of_le low.le,Nat.add_comm]
  unfold readAt
  rw [integrate,dite_eq_left ⟨by rw [c];simp only [stretch];omega,by rw [par];omega⟩,par]

/-- Iterate one sum along the original bottom tree per copy. -/
def entry (m : Layer) : ℕ → ℕ → ℕ
  | 0, j => m.value j
  | i+1, 0 => 2^(i+1)
  | i+1, j+1 => entry m i (j+1) + entry m (i+1) (min j ((m.col (j+1)).parent 0))
termination_by i j => (i,j)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem entry_step (p : 0 < j) (b : j < n) (i : ℕ) :
    entry m (i+1) j = entry m i j + entry m (i+1) ((m.col j).parent 0) := by
  cases j with
  | zero => omega
  | succ j =>
    have back : (m.col (j+1)).parent 0 ≤ j := Nat.le_of_lt_succ (h.bottom p b.le).2.2
    rw [entry,min_eq_right back]

theorem values (a : i ≤ d) (b : j < n) (row : r ≤ i) :
    readAt m n d i j r = entry m (i-r) j := by
  induction j using Nat.strongRecOn generalizing r with
  | ind j ih =>
    induction row using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,entry]
      exact original h a b (Nat.zero_le _)
    | of_succ r lt next =>
      have e : i-r = i-(r+1)+1 := by omega
      cases j with
      | zero => rw [first h a lt.le,e,entry]
      | succ j =>
        have back := (h.bottom (Nat.succ_pos j) b.le).2.2
        have prev := ih _ back (back.trans b) lt.le
        rw [sum h a (Nat.succ_pos j) b lt,next,prev,e,entry_step h (Nat.succ_pos j) b]

def flatten (n d : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range (n+d*n)).map fun k => f (k/n) (k%n)

theorem expand (len : w.length = n+1) (src : initial w = m) (d : ℕ) :
    instruction w d = some (flatten n d (entry m)) := by
  have pos := h.positive
  have run : resolve m n d = some (rebuild m n d (One.terminal m.extract n d)) := by
    rw [resolve,dite_eq_left h.live,ite_eq_right (by rw [h.peak];decide),
      resolve,dite_eq_left (by rw [h.ht];decide),ite_eq_left h.cap]
    rfl
  have root : (One.terminal m.extract n d).root = 0 := by
    simp [One.terminal,h.ht,h.par]
  have nz : w[n]?.getD 1 ≠ 1 := by
    change (initial w).value n ≠ 1
    rw [src]
    exact ne_of_gt (show 1 < m.value n from by
      have a := Layer.extract_lt (m := m) (i := n) h.live
      change m.roof n < _ at a
      rw [h.peak] at a;omega)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right nz,src,run,Option.map_some]
  apply congrArg some
  simp only [emit,rebuild,root,Nat.sub_zero,flatten]
  apply List.map_congr_left
  intro k hk
  have l : k/n < d+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.succ_mul,Nat.add_comm];exact List.mem_range.mp hk)
  have t := values h (Nat.le_of_lt_succ l) (Nat.mod_lt k pos) (Nat.zero_le _)
  unfold readAt at t
  rw [Nat.sub_zero,Nat.div_add_mod' k n] at t
  exact t

end Googology.Y.One.Grid
