import GoogologyProofs.Z.Table

namespace Googology.Z.Table
open Z2

/-- One column contributes a new position and one cell of a previously
    opened comparison. Cell (i,j) is strictly to the right of position i. -/
def pos (f : Stream) (i : Nat) := (f i).unpair.1
def cell (f : Stream) (i j : Nat) := (f (Nat.pair i j + 1)).unpair.2
def args (f : Stream) (i : Nat) := push (pos f (i+1)) (push (pos f i) (fun _ => 0))
def edge (p : Formula) (f : Stream) (i n : Nat) :=
  test p true (args f i) (cell f (i+1)) n
def last (p : Formula) (i n : Nat) := Nat.pair (i+1) (reach p n) + 1

def Pass (p : Formula) (f : Stream) (k : Nat) :=
  ∀ i < k, ∀ n < k, last p i n < k → edge p f i n

def Same (f g : Stream) (k : Nat) := ∀ j < k, f j = g j

theorem edge_same {p f g i n k} (h : Same f g k) (l : last p i n < k) :
    edge p f i n ↔ edge p g i n := by
  unfold last at l
  have b := Nat.left_le_pair (i+1) (reach p n)
  have eq : args f i = args g i := by
    simp only [args,pos,h i (by omega),h (i+1) (by omega)]
  unfold edge
  rw [eq]
  apply finite_read
  intro j a
  have u : Nat.pair (i+1) j ≤ Nat.pair (i+1) (reach p n) := by
    rcases a.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ lt).le
  unfold cell
  rw [h _ (by omega)]

theorem Pass.initial {p f g k l} (h : Pass p f l) (e : Same f g k) (b : k ≤ l) :
    Pass p g k := fun i u n v w => (edge_same e w).mp
      (h i (u.trans_le b) n (v.trans_le b) (w.trans_le b))

theorem branch_descends {p} (a : Formula.arithmetic 2 p) {f}
    (h : ∀ k, Pass p f k) (i : Nat) : rel p (pos f (i+1)) (pos f i) := by
  apply ((represent a true (args f i)).mpr ⟨cell f (i+1),?_⟩).mpr rfl
  intro n
  exact h (i+n+last p i n+1) i (by omega) n (by omega) (by omega)

theorem no_branch {p} (a : Formula.arithmetic 2 p) (w : WellFounded (rel p))
    (f : Stream) : ¬∀ k, Pass p f k := fun h =>
  (wellFounded_iff_isEmpty_descending_chain.mp w).false ⟨pos f,branch_descends a h⟩

/-- A proof witness is a stream only in the completeness argument.
    The numerical comparison reads finite columns. -/
def Settled (p : Formula) (f : Stream) (i : Nat) := ∀ j < i, ∀ n, edge p f j n

theorem Settled.pass {p f i} (h : Settled p f i) : Pass p f (i+1) := by
  intro j _ n _ l
  have := Nat.left_le_pair (j+1) (reach p n)
  unfold last at l
  exact h j (by omega) n

def put (f : Stream) (i y : Nat) (u : Stream) (j : Nat) :=
  Nat.pair (if j = i then y else pos f j)
    (if j ≠ 0 ∧ (j-1).unpair.1 = i then u (j-1).unpair.2 else (f j).unpair.2)

@[simp] theorem pos_put (f i y u j) :
    pos (put f i y u) j = if j = i then y else pos f j := by
  simp [pos,put]

@[simp] theorem cell_put (f i y u j k) :
    cell (put f i y u) j k = if j = i then u k else cell f j k := by
  simp [cell,put]

theorem put_same (f i y u) : Same f (put f i y u) i := by
  intro j l
  have ne : (j-1).unpair.1 ≠ i := by have := Nat.unpair_left_le (j-1); omega
  simp [put,l.ne,ne,pos]

theorem Settled.extend {p f i} (h : Settled p f i) (a : Formula.arithmetic 2 p)
    {y} (l : rel p y (pos f i)) :
    ∃ g, Same f g (i+1) ∧ pos g (i+1) = y ∧ Settled p g (i+1) := by
  obtain ⟨u,r⟩ := (represent a true (push y (push (pos f i) (fun _ => 0)))).mp
    ⟨fun _ => rfl,fun _ => l⟩
  refine ⟨put f (i+1) y u,put_same f (i+1) y u,by simp,?_⟩
  intro j m n
  rcases Nat.lt_succ_iff_lt_or_eq.mp m with b|rfl
  · have c : j+1 ≠ i+1 := by omega
    have eq : cell (put f (i+1) y u) (j+1) = cell f (j+1) := by funext t; simp [b.ne]
    simpa only [edge,args,eq,pos_put,ite_eq_right c,ite_eq_right m.ne] using h j b n
  · have eq : cell (put f (j+1) y u) (j+1) = u := by funext t; simp
    simpa [edge,args,eq] using r n

end Googology.Z.Table
