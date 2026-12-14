import GoogologyProofs.Z.Derivation

/-! Finite-order arithmetic with full comprehension in the chosen language.
    Sort 0 is the number domain. Predicate sort k+1 ranges over predicates
    on sort k. A language selects the available predicate sorts, without
    assigning costs to derivations. -/
namespace Googology.Z.Sorts
open Z2 Arithmetic Form

abbrev Language := Nat → Prop
def finite (n : Nat) : Language := fun k => k ≤ n
def unrestricted : Language := fun _ => True

def InLang (L : Language) : Form → Prop
  | .bot | .eq .. | .lt .. => True
  | .mem .. => L 0
  | .member k _ _ => L k ∧ L (k+1)
  | .imp p q => InLang L p ∧ InLang L q
  | .all p => InLang L p
  | .sets k p => L k ∧ InLang L p

/-- Only quantifiers and formulas of the chosen language may be used.
    Comprehension can use all its sorts, including the sort being defined. -/
inductive Proves (L : Language) : Form → Prop where
  | k {p q} : InLang L p → InLang L q → Proves L (imp p (imp q p))
  | s {p q r} : InLang L p → InLang L q → InLang L r →
      Proves L (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | dne {p} : InLang L p → Proves L (imp (neg (neg p)) p)
  | mp {p q} : Proves L (imp p q) → Proves L p → Proves L q
  | gen {p} : Proves L p → Proves L (all p)
  | setGen {k p} : L k → Proves L p → Proves L (sets k p)
  | spec {p} (t) : InLang L p → Proves L (imp (all p) (inst p t))
  | setSpec {k p} (i) : L k → InLang L p → Proves L (imp (sets k p) (instAt k i p))
  | dist {p q} : InLang L p → InLang L q → Proves L (imp (all (imp p.shift q)) (imp p (all q)))
  | setDist {k p q} : L k → InLang L p → InLang L q →
      Proves L (imp (sets k (imp (p.liftAt k) q)) (imp p (sets k q)))
  | refl (t) : Proves L (eq t t)
  | replace {p} (a b) : InLang L p → Proves L (imp (eq a b) (imp (inst p a) (inst p b)))
  | nonzero (a) : Proves L (neg (eq (.succ a) .zero))
  | injective (a b) : Proves L (imp (eq (.succ a) (.succ b)) (eq a b))
  | addZero (a) : Proves L (eq (.add a .zero) a)
  | addSucc (a b) : Proves L (eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZero (a) : Proves L (eq (.mul a .zero) .zero)
  | mulSucc (a b) : Proves L (eq (.mul a (.succ b)) (.add (.mul a b) a))
  | ltZero (a) : Proves L (neg (lt a .zero))
  | ltSucc (a b) : Proves L (iffF (lt a (.succ b)) (imp (neg (lt a b)) (eq a b)))
  | induction {p} : InLang L p → Proves L (Arithmetic.inductionF p)
  | comprehend {k p} : L k → InLang L p → Proves L (collect k p)

theorem in_finite (p : Form) (n : Nat) : InLang (finite n) p ↔ p.level ≤ n+2 := by
  induction p <;> simp_all [InLang,finite,level]
  omega

theorem in_all (p : Form) : InLang unrestricted p := by
  induction p <;> simp_all [InLang,unrestricted]

@[simp] theorem level_sub (p : Form) (σ) : (p.sub σ).level = p.level := by
  induction p generalizing σ <;> simp_all [Form.sub,level]

@[simp] theorem level_rename (p : Form) (σ) : (p.rename σ).level = p.level := by
  induction p generalizing σ <;> simp_all [Form.rename,level]

theorem project_ax (a : Rule) (n : Nat) (h : a.out.level ≤ n+2) :
    Proves (finite n) a.out := by
  cases a
  case' konst p q => apply Proves.k
  case' s p q r => apply Proves.s
  case' dne p => apply Proves.dne
  case' spec p t => apply Proves.spec
  case' setSpec k p i => apply Proves.setSpec
  case' dist p q => apply Proves.dist
  case' setDist k p q => apply Proves.setDist
  case' refl => exact .refl _
  case' replace p a b => apply Proves.replace
  case' nonzero => exact .nonzero _
  case' injective => exact .injective _ _
  case' addZero => exact .addZero _
  case' addSucc => exact .addSucc _ _
  case' mulZero => exact .mulZero _
  case' mulSucc => exact .mulSucc _ _
  case' ltZero => exact .ltZero _
  case' ltSucc => exact .ltSucc _ _
  case' induction p => apply Proves.induction
  case' comprehension k p => apply Proves.comprehend (k := k) (p := p) <;> cases k
  all_goals
    simp only [Rule.out,level,Form.neg,Form.inst,Form.shift,Form.instAt,Form.liftAt,
      level_sub,level_rename,Arithmetic.inductionF,collect,existsS,Form.iffF,Form.both,
      in_finite,finite,max_le_iff] at h ⊢
    omega

theorem project {p} (n : Nat) (h : Provable (n+2) p) : Proves (finite n) p := by
  obtain ⟨d,b⟩ := h
  induction d with
  | ax a => exact project_ax a n b
  | mp _ _ ih jh =>
    obtain ⟨l,r⟩ := max_le_iff.mp b
    exact .mp (ih l) (jh r)
  | gen _ ih => exact .gen (ih b)
  | setGen k _ ih =>
    obtain ⟨l,r⟩ := max_le_iff.mp b
    exact .setGen (show k ≤ n by omega) (ih r)

end Googology.Z.Sorts
