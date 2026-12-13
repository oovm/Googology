import GoogologyProofs.Z2.Calculus

namespace Googology.Z2
open Formula

/-- Block budget in universal (true) or existential (false) position.
Number binders over a set-quantifier-free body cost nothing. -/
def Formula.blocks (positive : Bool) : Formula → Nat
  | .bot | .eq .. | .lt .. | .mem .. => 0
  | .imp p q => max (blocks (!positive) p) (blocks positive q)
  | .all p =>
    let n := blocks true p
    if n = 0 ∨ positive then n else n+1
  | .sets p =>
    let n := max 1 (blocks true p)
    if positive then n else n+1

def Formula.firstOrder : Formula → Prop
  | .bot | .eq .. | .lt .. | .mem .. => True
  | .imp p q => firstOrder p ∧ firstOrder q
  | .all p => firstOrder p
  | .sets _ => False

theorem Formula.blocks_zero (p : Formula) (b : Bool) : blocks b p = 0 ↔ p.firstOrder := by
  induction p generalizing b with
  | imp p q ih jh =>
    simp only [blocks,firstOrder,Nat.max_eq_zero_iff,ih,jh]
  | all p ih =>
    simp only [blocks,firstOrder,← ih true]
    split <;> simp_all
  | sets => cases b <;> simp [blocks,firstOrder]
  | _ => simp [blocks,firstOrder]

theorem Formula.blocks_neg (p : Formula) (b : Bool) : blocks b p.neg = blocks (!b) p := by
  simp [neg,blocks]

theorem Formula.blocks_sub (p : Formula) (σ : Nat → Term) (b : Bool) :
    blocks b (p.sub σ) = blocks b p := by
  induction p generalizing σ b <;> cases b <;> simp_all [sub,blocks]

theorem Formula.blocks_rename (p : Formula) (σ : Nat → Nat) (b : Bool) :
    blocks b (p.rename σ) = blocks b p := by
  induction p generalizing σ b <;> cases b <;> simp_all [rename,blocks]

theorem Formula.open_arithmetic {p : Formula} {k : Nat} (h : arithmetic k p) :
    p.firstOrder := by
  induction p generalizing k with
  | imp p q ih jh => exact ⟨ih h.1,jh h.2⟩
  | all p ih => exact ih h
  | sets | mem => exact False.elim h
  | _ => exact True.intro

namespace Fragment

/-- The budget is checked only at schema instances. Logical
quantification and equality substitution remain unrestricted. -/
inductive Proof (n : Nat) : Formula → Prop where
  | k (p q) : Proof n (imp p (imp q p))
  | s (p q r) : Proof n (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | dne (p) : Proof n (imp (neg (neg p)) p)
  | mp {p q} : Proof n (imp p q) → Proof n p → Proof n q
  | gen {p} : Proof n p → Proof n (all p)
  | setGen {p} : Proof n p → Proof n (sets p)
  | spec (p t) : Proof n (imp (all p) (inst p t))
  | setSpec (p i) : Proof n (imp (sets p) (instSet p i))
  | dist (p q) : Proof n (imp (all (imp p.shift q)) (imp p (all q)))
  | setDist (p q) : Proof n (imp (sets (imp p.shiftSet q)) (imp p (sets q)))
  | refl (t) : Proof n (eq t t)
  | replace (p a b) : Proof n (imp (eq a b) (imp (inst p a) (inst p b)))
  | nonzero (a) : Proof n (neg (eq (.succ a) .zero))
  | injective (a b) : Proof n (imp (eq (.succ a) (.succ b)) (eq a b))
  | addZero (a) : Proof n (eq (.add a .zero) a)
  | addSucc (a b) : Proof n (eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZero (a) : Proof n (eq (.mul a .zero) .zero)
  | mulSucc (a b) : Proof n (eq (.mul a (.succ b)) (.add (.mul a b) a))
  | ltZero (a) : Proof n (neg (lt a .zero))
  | ltSucc (a b) : Proof n (iffF (lt a (.succ b)) (imp (neg (lt a b)) (eq a b)))
  | induction (p) : blocks true p ≤ n → Proof n (inductionF p)
  | collect (p) : blocks true p ≤ n → Proof n (comprehension p)

variable {p : Formula} {n m : Nat}

theorem Proof.raise (le : n ≤ m) (h : Proof n p) : Proof m p := by
  induction h with
  | k p q => exact .k p q
  | s p q r => exact .s p q r
  | dne p => exact .dne p
  | spec p t => exact .spec p t
  | setSpec p i => exact .setSpec p i
  | dist p q => exact .dist p q
  | setDist p q => exact .setDist p q
  | refl t => exact .refl t
  | replace p a b => exact .replace p a b
  | nonzero a => exact .nonzero a
  | injective a b => exact .injective a b
  | addZero a => exact .addZero a
  | addSucc a b => exact .addSucc a b
  | mulZero a => exact .mulZero a
  | mulSucc a b => exact .mulSucc a b
  | ltZero a => exact .ltZero a
  | ltSucc a b => exact .ltSucc a b
  | mp _ _ l r => exact .mp l r
  | gen _ h => exact .gen h
  | setGen _ h => exact .setGen h
  | induction p b => exact .induction p (Nat.le_trans b le)
  | collect p b => exact .collect p (Nat.le_trans b le)

theorem Proof.forget (h : Proof n p) : Proves p := by
  induction h with
  | k p q => exact .k p q
  | s p q r => exact .s p q r
  | dne p => exact .dne p
  | spec p t => exact .spec p t
  | setSpec p i => exact .setSpec p i
  | dist p q => exact .dist p q
  | setDist p q => exact .setDist p q
  | refl t => exact .refl t
  | replace p a b => exact .replace p a b
  | nonzero a => exact .nonzero a
  | injective a b => exact .injective a b
  | addZero a => exact .addZero a
  | addSucc a b => exact .addSucc a b
  | mulZero a => exact .mulZero a
  | mulSucc a b => exact .mulSucc a b
  | ltZero a => exact .ltZero a
  | ltSucc a b => exact .ltSucc a b
  | mp _ _ l r => exact .mp l r
  | gen _ h => exact .gen h
  | setGen _ h => exact .setGen h
  | induction p _ => exact .induction p
  | collect p _ => exact .collect p

/-- The bound belongs to a finite derivation, not to its conclusion. -/
theorem exhaust (d : Proves p) : ∃ n, Proof n p := by
  induction d with
  | k p q => exact ⟨0,.k p q⟩
  | s p q r => exact ⟨0,.s p q r⟩
  | dne p => exact ⟨0,.dne p⟩
  | spec p t => exact ⟨0,.spec p t⟩
  | setSpec p i => exact ⟨0,.setSpec p i⟩
  | dist p q => exact ⟨0,.dist p q⟩
  | setDist p q => exact ⟨0,.setDist p q⟩
  | refl t => exact ⟨0,.refl t⟩
  | replace p a b => exact ⟨0,.replace p a b⟩
  | nonzero a => exact ⟨0,.nonzero a⟩
  | injective a b => exact ⟨0,.injective a b⟩
  | addZero a => exact ⟨0,.addZero a⟩
  | addSucc a b => exact ⟨0,.addSucc a b⟩
  | mulZero a => exact ⟨0,.mulZero a⟩
  | mulSucc a b => exact ⟨0,.mulSucc a b⟩
  | ltZero a => exact ⟨0,.ltZero a⟩
  | ltSucc a b => exact ⟨0,.ltSucc a b⟩
  | mp _ _ l r =>
    obtain ⟨a,h⟩ := l
    obtain ⟨b,k⟩ := r
    exact ⟨max a b,.mp (h.raise (Nat.le_max_left _ _)) (k.raise (Nat.le_max_right _ _))⟩
  | gen _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n,.gen h⟩
  | setGen _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n,.setGen h⟩
  | induction p => exact ⟨_,.induction p (Nat.le_refl _)⟩
  | collect p => exact ⟨_,.collect p (Nat.le_refl _)⟩

theorem finite_iff : Proves p ↔ ∃ n, Proof n p :=
  ⟨exhaust,fun ⟨_,h⟩ => h.forget⟩

end Fragment
end Googology.Z2
