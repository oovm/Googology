import GoogologyProofs.Z2.Scan

namespace Googology.Z2.Radix
open Formula Extend Product Digits

def remF (a m d : Term) :=
  both (lt d m) (someN (eq a.shift (.add d.shift (.mul m.shift (v 0)))))

def fetch (x i d : Term) :=
  someN (someN (both (addr x.shift.shift (v 1) (v 0))
    (both (imp (lt i.shift.shift (v 1))
      (someN (someN (both (addr (v 2) (v 1) (v 0))
        (remF (v 1) (.succ (.mul (.succ i.shift.shift.shift.shift) (v 0)))
          d.shift.shift.shift.shift)))))
      (imp (neg (lt i.shift.shift (v 1))) (eq d.shift.shift .zero)))))

def atDigit (r : Term → Term → Formula) (i y x : Term) :=
  someN (someN (both (fetch y.shift.shift i.shift.shift (v 1))
    (both (fetch x.shift.shift i.shift.shift (v 0)) (r (v 1) (v 0)))))

def pivot (p : Formula) (i y x : Term) :=
  both (atDigit lt i y x) (all (imp (pair p i.shift (v 0))
    (atDigit eq (v 0) y.shift x.shift)))

def far (p : Formula) (i y x : Term) :=
  someN (both (pair p i.shift (v 0)) (pivot p (v 0) y.shift x.shift))

def raw (p : Formula) (y x : Term) :=
  imp (neg (someN (pivot p (v 0) y.shift x.shift)))
    (both (all (atDigit eq (v 0) y.shift x.shift)) (lt y x))

def key (i x d : Term) :=
  someN (both (fetch x.shift i.shift (v 0)) (addr d.shift (v 0) x.shift))

theorem eval_shift (x : Term) (n env) : x.shift.eval (push n env) = x.eval env := by
  rw [Term.shift,Term.eval_sub];rfl

theorem rem_iff (env S a m d) : holds env S (remF a m d) ↔
    d.eval env < m.eval env ∧ a.eval env % m.eval env = d.eval env := by
  simp only [remF,holds_both,holds_someN,holds,Term.eval,eval_shift,v,push]
  apply and_congr_right
  intro l
  constructor
  · rintro ⟨q,e⟩
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  · intro e
    exact ⟨_,by rw [← e];exact (Nat.mod_add_div _ _).symm⟩

theorem unpack (n : ℕ) (r : ℕ → ℕ → Prop) :
    (∃ a b, n = Nat.pair a b ∧ r a b) ↔ r n.unpair.1 n.unpair.2 := by
  constructor
  · rintro ⟨a,b,rfl,h⟩;simpa using h
  · exact fun h => ⟨_,_,(Nat.pair_unpair n).symm,h⟩

theorem fetch_iff (env S x i d) :
    holds env S (fetch x i d) ↔ d.eval env = digit (x.eval env) (i.eval env) := by
  simp only [fetch,holds_someN,holds_both,addr_holds,rem_iff,holds_neg,holds,Term.eval,
    eval_shift,v,push,unpack]
  unfold digit Nat.beta
  split
  next l =>
    simp only [l,not_true_eq_false,IsEmpty.forall_iff,true_implies,and_true]
    exact ⟨fun t => t.2.symm,fun e => ⟨e.symm ▸ Nat.mod_lt _ (Nat.succ_pos _),e.symm⟩⟩
  next l => simp [l]

theorem at_lt (env S i y x) : holds env S (atDigit lt i y x) ↔
    digit (y.eval env) (i.eval env) < digit (x.eval env) (i.eval env) := by
  simp [atDigit,holds_someN,holds_both,fetch_iff,holds,Term.eval,eval_shift,v,push]

theorem at_eq (env S i y x) : holds env S (atDigit eq i y x) ↔
    digit (y.eval env) (i.eval env) = digit (x.eval env) (i.eval env) := by
  simp [atDigit,holds_someN,holds_both,fetch_iff,holds,Term.eval,eval_shift,v,push]

/-- The coordinate relation need not have a well-foundedness proof. -/
structure Strict (r : ℕ → ℕ → Prop) : Prop where
  linear : ∀ i j, r i j ∨ i = j ∨ r j i
  trans : ∀ {i j k}, r i j → r j k → r i k
  irrefl : ∀ i, ¬r i i

theorem Strict.maximum {r : ℕ → ℕ → Prop} (h : Strict r) (f : Finset ℕ)
    (ne : f.Nonempty) : ∃ j ∈ f, ∀ i ∈ f, ¬r j i := by
  classical
  induction f using Finset.induction_on with
  | empty => simp at ne
  | @insert x f _ ih =>
    by_cases e : f.Nonempty
    · obtain ⟨j,u,m⟩ := ih e
      by_cases l : r j x
      · refine ⟨x,Finset.mem_insert_self _ _,fun i a => ?_⟩
        rcases Finset.mem_insert.mp a with rfl | a
        · exact h.irrefl _
        · exact fun k => m i a (h.trans l k)
      · refine ⟨j,Finset.mem_insert_of_mem u,fun i a => ?_⟩
        rcases Finset.mem_insert.mp a with rfl | a
        · exact l
        · exact m i a
    · simp [Finset.not_nonempty_iff_eq_empty.mp e,h.irrefl]

structure Axis where
  code : Formula
  arith : arithmetic 2 code
  strict : Strict (rel code)

namespace Axis
abbrev earlier (P : Axis) := rel P.code

def ofPresentation (P : Presentation) : Axis :=
  ⟨P.code,P.arith,P.linear,P.trans,P.wf.irrefl.irrefl⟩

theorem linear (P : Axis) (x y) : P.earlier x y ∨ x = y ∨ P.earlier y x :=
  P.strict.linear x y

theorem trans (P : Axis) {x y z} (h : P.earlier x y) (k : P.earlier y z) : P.earlier x z :=
  P.strict.trans h k
end Axis

def Pivot (P : Axis) (i y x : ℕ) :=
  digit y i < digit x i ∧ ∀ j, P.earlier i j → digit y j = digit x j
def Far (P : Axis) (i y x : ℕ) := ∃ k, P.earlier i k ∧ Pivot P k y x
def Compare (P : Axis) (y x : ℕ) := (∃ i, Pivot P i y x) ∨ (digit y = digit x ∧ y < x)

def value (i x : ℕ) := Nat.pair (digit x i) x

theorem key_iff (env S i x d) : holds env S (key i x d) ↔
    d.eval env = value (i.eval env) (x.eval env) := by
  simp [key,holds_someN,holds_both,fetch_iff,addr_holds,eval_shift,Term.eval,v,push,value]

variable (P : Axis)

theorem pivot_iff (env S i y x) : holds env S (pivot P.code i y x) ↔
    Pivot P (i.eval env) (y.eval env) (x.eval env) := by
  simp only [pivot,holds_both,at_lt,holds,pair_holds P.arith,at_eq,eval_shift,Term.eval,v,push];rfl

theorem far_iff (env S i y x) : holds env S (far P.code i y x) ↔
    Far P (i.eval env) (y.eval env) (x.eval env) := by
  simp only [far,holds_someN,holds_both,pair_holds P.arith,pivot_iff P,eval_shift,Term.eval,v,push];rfl

theorem raw_iff (env S y x) : holds env S (raw P.code y x) ↔
    Compare P (y.eval env) (x.eval env) := by
  simp only [raw,holds_neg,holds_someN,holds_both,holds,pivot_iff P,at_eq,eval_shift,Term.eval,v,push]
  change (¬(∃ i, Pivot P i _ _) → _) ↔ (∃ i, Pivot P i _ _) ∨ _
  rw [← or_iff_not_imp_left]
  exact or_congr Iff.rfl (and_congr funext_iff.symm Iff.rfl)

end Googology.Z2.Radix
