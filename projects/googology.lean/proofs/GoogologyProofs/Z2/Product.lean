import GoogologyProofs.Z2.Induct

namespace Googology.Z2
open Formula Extend

theorem Term.scoped_sub {n k : Nat} {t : Term} {σ : Nat → Term}
    (h : t.scopedAt n) (s : ∀ i, i < n → (σ i).scopedAt k) : (t.sub σ).scopedAt k := by
  induction t with
  | var i => exact s i h
  | zero => trivial
  | succ _ ih => exact ih h
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

theorem Formula.arith_sub {n k : Nat} {p : Formula} {σ : Nat → Term}
    (h : arithmetic n p) (s : ∀ i, i < n → (σ i).scopedAt k) : arithmetic k (p.sub σ) := by
  induction p generalizing n k σ with
  | bot => trivial
  | eq _ _ | lt _ _ => exact ⟨Term.scoped_sub h.1 s,Term.scoped_sub h.2 s⟩
  | mem _ _ | sets _ _ => exact False.elim h
  | imp _ _ ih jh => exact ⟨ih h.1 s,jh h.2 s⟩
  | all _ ih =>
    apply ih (n := n+1) (k := k+1) h
    intro i l
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Term.scoped_sub (s i (by omega)) (fun j b => Nat.succ_lt_succ b)

namespace Product
def addr (x a b : Term) :=
  both (imp (lt a b) (eq x (.add (.mul b b) a)))
    (imp (neg (lt a b)) (eq x (.add (.add (.mul a a) a) b)))

def missing (y : Term) := all (all (neg (addr y.shift.shift (v 1) (v 0))))
def outer (p : Formula) (y a : Term) :=
  all (imp (pair p (v 0) a.shift) (all (neg (addr y.shift.shift (v 1) (v 0)))))
def inner (q : Formula) (y a b : Term) :=
  all (imp (pair q (v 0) b.shift) (neg (addr y.shift a.shift (v 0))))
def test (p q : Formula) (y x : Term) :=
  all (all (imp (addr x.shift.shift (v 1) (v 0))
    (neg (both (outer p y.shift.shift (v 1)) (inner q y.shift.shift (v 1) (v 0))))))
def edge (p q : Formula) (y x : Term) := both (neg (missing y)) (test p q y x)
def code (p q : Formula) := edge p q (v 0) (v 1)

variable {p q : Formula}

theorem pair_arith (a : arithmetic 2 p) {n x y} (u : Term.scopedAt n x) (w : Term.scopedAt n y) :
    arithmetic n (pair p x y) := by
  apply arith_sub a
  intro i h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact u
  · exact w

theorem arith (a : arithmetic 2 p) (b : arithmetic 2 q) : arithmetic 2 (code p q) := by
  have hp : arithmetic 5 (pair p (v 0) (v 2)) := pair_arith a (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have hq : arithmetic 5 (pair q (v 0) (v 1)) := pair_arith b (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  simp [code,edge,missing,test,outer,inner,addr,both,neg,arithmetic,Term.scopedAt,
    Term.shift,Term.sub,v,hp,hq]

theorem edge_sub (a : arithmetic 2 p) (b : arithmetic 2 q) (y x : Term) (σ : Nat → Term) :
    (edge p q y x).sub σ = edge p q (y.sub σ) (x.sub σ) := by
  simp only [edge,missing,test,outer,inner,addr,neg,both,sub,pair_sub a,pair_sub b,
    Term.sub,Term.shift_sub]
  rfl

theorem pair_holds (a : arithmetic 2 p) (v S x y) :
    holds v S (pair p x y) ↔ rel p (x.eval v) (y.eval v) := by
  rw [pair,holds_sub]
  apply agree a
  intro i h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem addr_holds (v S x a b) :
    holds v S (addr x a b) ↔ x.eval v = Nat.pair (a.eval v) (b.eval v) := by
  rw [addr,holds_both]
  simp only [holds_neg,holds,Term.eval,Nat.pair]
  split <;> simp_all

theorem relation (a : arithmetic 2 p) (b : arithmetic 2 q) (i j k l : Nat) :
    rel (code p q) (Nat.pair i j) (Nat.pair k l) ↔
      rel p i k ∨ (i = k ∧ rel q j l) := by
  have same (x y z w : Nat) : Nat.pair x y = Nat.pair z w ↔ x = z ∧ y = w := by
    constructor
    · intro h
      have e := congrArg Nat.unpair h
      simpa using e
    · rintro ⟨rfl,rfl⟩;rfl
  unfold rel code edge test missing outer inner
  rw [holds_both]
  simp only [holds_neg,holds_both,addr_holds,pair_holds a,pair_holds b,holds,Term.eval,
    Term.shift,Term.sub,push,v,same]
  constructor
  · rintro ⟨_,h⟩
    have h' := h k l ⟨rfl,rfl⟩
    by_contra! no
    apply h'
    constructor
    · rintro x e y ⟨rfl,rfl⟩
      exact no.1 e
    · rintro y e ⟨rfl,rfl⟩
      exact no.2 rfl e
  · intro h
    refine ⟨fun m => m i j ⟨rfl,rfl⟩,?_⟩
    rintro x y ⟨rfl,rfl⟩ ⟨f,g⟩
    rcases h with h | ⟨rfl,h⟩
    · exact f i h j ⟨rfl,rfl⟩
    · exact g j h ⟨rfl,rfl⟩

end Product
end Googology.Z2
