import GoogologyProofs.Z.Language

namespace Googology.Z.Arithmetic
open Z2 Form

def inductionF (p : Form) :=
  imp (p.inst .zero) (imp (all (imp p (p.sub (push (.succ (.var 0)) (fun i => .var (i+1))))))
    (all p))

/-- At sort k+1, collect the objects of sort k satisfying p.
    The new predicate is fresh; p already has its argument in slot zero. -/
def collect : Nat → Form → Form
  | 0,p => existsS 0 (all (iffF (mem (.var 0) 0) (p.liftAt 0)))
  | k+1,p => existsS (k+1) (sets k (iffF (member k 0 0) (p.liftAt (k+1))))

theorem collect_true (k : Nat) (p : Form) (v E) : holds v E (collect k p) := by
  cases k with
  | zero =>
    apply (holds_exists ..).mpr
    let X : Obj 1 := fun n => holds (push n v) E p
    refine ⟨X,?_⟩
    intro n
    rw [holds_iff,holds_lift,holds,put_same]
    exact Iff.rfl
  | succ k =>
    apply (holds_exists ..).mpr
    let X : Obj (k+2) := fun a => holds v (put E k a) p
    refine ⟨X,?_⟩
    intro a
    have comm : put (put E (k+1) X) k a = put (put E k a) (k+1) X := by
      funext j
      by_cases h : k = j
      · subst j; rw [put_other _ _ (Nat.succ_ne_self _), put_same, put_same,
          put_other _ _ (Nat.succ_ne_self _)]
      by_cases g : k+1 = j
      · subst j; rw [put_other _ _ h,put_same,put_same,put_other _ _ h]
      rw [put_other _ _ h,put_other _ _ g,put_other _ _ g,put_other _ _ h]
    rw [holds_iff,comm,holds_lift,holds,put_same,put_other _ _ (Nat.succ_ne_self _),put_same,
        put_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact Iff.rfl

inductive Rule where
  | konst (p q : Form)
  | s (p q r : Form)
  | dne (p : Form)
  | spec (p : Form) (t : Term)
  | setSpec (k : Nat) (p : Form) (i : Nat)
  | dist (p q : Form)
  | setDist (k : Nat) (p q : Form)
  | refl (t : Term)
  | replace (p : Form) (a b : Term)
  | nonzero (a : Term)
  | injective (a b : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  | ltZero (a : Term)
  | ltSucc (a b : Term)
  | induction (p : Form)
  | comprehension (k : Nat) (p : Form)

def Rule.out : Rule → Form
  | .konst p q => imp p (imp q p)
  | .s p q r => imp (imp p (imp q r)) (imp (imp p q) (imp p r))
  | .dne p => imp (neg (neg p)) p
  | .spec p t => imp (all p) (inst p t)
  | .setSpec k p i => imp (sets k p) (instAt k i p)
  | .dist p q => imp (all (imp p.shift q)) (imp p (all q))
  | .setDist k p q => imp (sets k (imp (p.liftAt k) q)) (imp p (sets k q))
  | .refl t => eq t t
  | .replace p a b => imp (eq a b) (imp (inst p a) (inst p b))
  | .nonzero a => neg (eq (.succ a) .zero)
  | .injective a b => imp (eq (.succ a) (.succ b)) (eq a b)
  | .addZero a => eq (.add a .zero) a
  | .addSucc a b => eq (.add a (.succ b)) (.succ (.add a b))
  | .mulZero a => eq (.mul a .zero) .zero
  | .mulSucc a b => eq (.mul a (.succ b)) (.add (.mul a b) a)
  | .ltZero a => neg (lt a .zero)
  | .ltSucc a b => iffF (lt a (.succ b)) (imp (neg (lt a b)) (eq a b))
  | .induction p => inductionF p
  | .comprehension k p => collect k p

theorem Rule.sound (a : Rule) (v E) : holds v E a.out := by
  cases a with
  | konst => exact fun a _ => a
  | s => exact fun h g a => h a (g a)
  | dne => exact Classical.byContradiction
  | spec p t => exact fun h => (holds_inst p t v E).mpr (h _)
  | setSpec k p i => exact fun h => (holds_instAt p k i v E).mpr (h _)
  | dist p q => exact fun h a x => h x ((holds_sub p (fun i => .var (i+1)) (push x v) E).mpr a)
  | setDist k p q => exact fun h a X => h X ((holds_lift p k v E X).mpr a)
  | refl => exact Eq.refl _
  | replace p a b =>
    intro e h
    rw [holds_inst] at h ⊢
    exact (show a.eval v = b.eval v from e) ▸ h
  | nonzero => exact Nat.succ_ne_zero _
  | injective => exact Nat.succ.inj
  | addZero => exact Nat.add_zero _
  | addSucc => exact Nat.add_succ _ _
  | mulZero => exact Nat.mul_zero _
  | mulSucc => exact Nat.mul_succ _ _
  | ltZero => exact Nat.not_lt_zero _
  | ltSucc a b =>
    rw [out,holds_iff]
    change (a.eval v < (b.eval v).succ) ↔ (¬a.eval v < b.eval v → a.eval v = b.eval v)
    omega
  | induction p =>
    intro base step x
    induction x with
    | zero => exact (holds_inst p .zero v E).mp base
    | succ x ih =>
      have h := (holds_sub _ _ _ _).mp (step x ih)
      have e : (fun i => (push (.succ (.var 0) : Term) (fun j => .var (j+1)) i).eval (push x v)) =
          push (x+1) v := by funext i; cases i <;> rfl
      rwa [e] at h
  | comprehension k p => exact collect_true k p v E

/-- A finite tree of applications. In particular, a cut cannot hide the
    sorts used by either premise. -/
inductive Deriv : Form → Type where
  | ax (a : Rule) : Deriv a.out
  | mp {p q} : Deriv (imp p q) → Deriv p → Deriv q
  | gen {p} : Deriv p → Deriv (all p)
  | setGen (k) {p} : Deriv p → Deriv (sets k p)

def Deriv.cost {p} : Deriv p → Nat
  | .ax a => a.out.level
  | .mp d e => max d.cost e.cost
  | .gen d => d.cost
  | .setGen k d => max (k+2) d.cost

theorem Deriv.sound {p} (d : Deriv p) (v E) : holds v E p := by
  induction d generalizing v E with
  | ax a => exact a.sound v E
  | mp _ _ ih jh => exact ih v E (jh v E)
  | gen _ ih => exact fun x => ih (push x v) E
  | setGen k _ ih => exact fun X => ih v (put E k X)

theorem Deriv.level_le {p} (d : Deriv p) : p.level ≤ d.cost := by
  induction d with
  | ax => exact le_rfl
  | mp _ _ ih _ => exact (le_max_right _ _).trans (ih.trans (le_max_left _ _))
  | gen _ ih => exact ih
  | setGen _ _ ih => exact max_le_max le_rfl ih

def Provable (n : Nat) (p : Form) := ∃ d : Deriv p, d.cost ≤ n

theorem Provable.weaken {n m p} (h : Provable n p) (l : n ≤ m) : Provable m p :=
  let ⟨d,e⟩ := h; ⟨d,e.trans l⟩

theorem finite_support (p : Form) : Nonempty (Deriv p) ↔ ∃ n, Provable n p :=
  ⟨fun ⟨d⟩ => ⟨d.cost,d,le_rfl⟩,fun ⟨_,d,_⟩ => ⟨d⟩⟩

end Googology.Z.Arithmetic
