import GoogologyProofs.Y.One.EpsilonIndex

namespace Googology.Y.One.Period
open BM4

variable {m : Layer} {n j : ℕ}

/-- For a terminal copy at row zero, addresses wrap around the original
block. A parent before the root must remain an absolute address. -/
theorem wrap (l : j < n) {i : ℕ} (h : j ≤ i) :
    origin n j (i + (n-j)) = origin n j i := by
  let w := n-j
  unfold origin
  rw [ite_eq_right (by omega),show i+(n-j)-n = i-j by omega]
  split
  next t => rw [Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le h]
  next t =>
    have e : i-j = i-n + (n-j) := by omega
    rw [e,Nat.add_mod_right]

structure Cycle (m : Layer) (n j : ℕ) (s : Tape) (a : ℕ) : Prop where
  len : s.length = a+1
  start : n ≤ a
  tip : (cell s a).height = 1
  root : (cell s a).parent 0 = a-(n-j)
  ht : ∀ i, i < a → (cell s i).height = (m.col (origin n j i)).height
  par : ∀ i, i < a → ∀ r, r < (cell s i).height →
    (cell s i).parent r < i ∧
    origin n j ((cell s i).parent r) = (m.col (origin n j i)).parent r

variable {s : Tape} {a : ℕ} (l : j < n)

theorem beginCycle (u : (m.col n).height = 1) (p : (m.col n).parent 0 = j) (l : j < n) :
    Cycle m n j (m.diagram n) n := by
  have e (i) (h : i ≤ n) : cell (m.diagram n) i = m.col i := read_tab (by omega)
  refine ⟨tab_length _ _,le_rfl,by rwa [e n le_rfl],by rw [e n le_rfl,p];omega,?_,?_⟩
  · intro i h
    simp [e i h.le,origin,h]
  · intro i h r b
    rw [e i h.le] at b ⊢
    have v := m.backward i r b
    exact ⟨v,by simp [origin,h,v.trans h]⟩

include l

theorem Cycle.grow (c : Cycle m n j s a) : Cycle m n j (BM4.grow s) (a+(n-j)) := by
  let w := n-j
  let b := a-w
  have start := c.start
  have g : BM4.grow s = BM4.insert s a b 0 := by simp [BM4.grow,c.len,c.tip,c.root,b,w]
  have old (i) (h : i < a) : cell (BM4.grow s) i = cell s i := by
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_left h]
  have new (i) (lo : b < i) (hi : i ≤ a) :
      cell (BM4.grow s) (i+w) = shift b w (cell s i) := by
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show a-b = w by omega,Nat.add_sub_cancel]
  have first : cell (BM4.grow s) a = cell s b := by
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    simp [splice]
  have back : origin n j a = origin n j b := by
    have h := wrap l (i := b) (by omega)
    rwa [show b+(n-j) = a by omega] at h
  refine ⟨by simp [g,BM4.insert];omega,by omega,?_,?_,?_,?_⟩
  · rw [new a (by omega) le_rfl];exact c.tip
  · rw [new a (by omega) le_rfl]
    simp only [shift,c.root,bump]
    split <;> omega
  · intro i h
    rcases lt_trichotomy i a with t | rfl | t
    · rw [old i t,c.ht i t]
    · rw [first,c.ht b (by omega),back]
    · have e := new (i-w) (by omega) (by omega)
      have q := wrap l (i := i-w) (by omega)
      rw [Nat.sub_add_cancel (by omega : w ≤ i)] at e
      rw [Nat.sub_add_cancel (by omega : n-j ≤ i)] at q
      rw [e,q]
      exact c.ht _ (by omega)
  · intro i h r u
    rcases lt_trichotomy i a with t | rfl | t
    · rw [old i t] at u ⊢
      exact c.par i t r u
    · rw [first] at u ⊢
      rw [back]
      obtain ⟨t,e⟩ := c.par b (by omega) r u
      exact ⟨by omega,e⟩
    · have e := new (i-w) (by omega) (by omega)
      have q := wrap l (i := i-w) (by omega)
      rw [Nat.sub_add_cancel (by omega : w ≤ i)] at e
      rw [Nat.sub_add_cancel (by omega : n-j ≤ i)] at q
      rw [e] at u ⊢
      obtain ⟨lt,eq⟩ := c.par (i-w) (by omega) r u
      rw [q,← eq]
      simp only [shift,bump]
      split
      · exact ⟨by omega,rfl⟩
      · exact ⟨by omega,wrap l (by omega)⟩

theorem cycle (u : (m.col n).height = 1) (p : (m.col n).parent 0 = j) (d : ℕ) :
    Cycle m n j (BM4.grow^[d] (m.diagram n)) (n+d*(n-j)) := by
  induction d with
  | zero => simpa using beginCycle u p l
  | succ d ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact ih.grow l

theorem read (u : (m.col n).height = 1) (p : (m.col n).parent 0 = j) (d i : ℕ)
    (h : i < n+d*(n-j)) : (terminal m n d).value i = m.value (origin n j i) := by
  let t := BM4.expand (m.diagram n) d
  let f := fun k => m.roof (origin n j k)
  have c := cycle l u p d
  have col (k) (b : k < n+d*(n-j)) :
      cell t k = cell (BM4.grow^[d] (m.diagram n)) k := by
    simp only [t,BM4.expand,cell,List.getElem?_dropLast,c.len,Nat.add_sub_cancel,ite_eq_left b]
  have atRow (k) (b : k < n+d*(n-j)) (r) (hr : r ≤ (cell t k).height) :
      integrate t f k r = (m.atRow r).value (origin n j k) := by
    induction k using Nat.strongRecOn generalizing r with
    | ind k ih =>
      have height := (congrArg Column.height (col k b)).trans (c.ht k b)
      induction hr using Nat.decreasingInduction with
      | self =>
        rw [integrate,dite_eq_right (fun h => (lt_irrefl _ h.1)),height,m.cap]
      | of_succ r hr next =>
        have a := c.par k b r (by rwa [← col k b])
        rw [← col k b] at a
        have v : r < (m.col (origin n j k)).height := hr.trans_eq height
        rw [integrate,dite_eq_left ⟨hr,a.1⟩,m.split_value _ _ v,next]
        have z := a.1.trans b
        have g := m.parent_height _ _ v
        rw [← a.2,← c.ht _ z,← col _ z] at g
        rw [ih _ a.1 z r g,a.2]
  simp only [terminal,u,show 1-1 = (0 : ℕ) from rfl,p]
  exact atRow _ h 0 (Nat.zero_le _)

end Googology.Y.One.Period
