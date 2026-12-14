import GoogologyProofs.Z2.Natural

/-! Number variables and each successive sort have their own index space.
The variable of sort k+1 ranges over predicates of objects of sort k. -/
namespace Googology.Z.Arithmetic
open Z2

def Obj : Nat → Type
  | 0 => Nat
  | k+1 => Obj k → Prop

abbrev Env := ∀ k : Nat, Nat → Obj (k+1)
abbrev Ren := Nat → Nat → Nat

def put (E : Env) (k : Nat) (X : Obj (k+1)) : Env :=
  fun j => if e : k = j then e ▸ push X (E k) else E j

@[simp] theorem put_same (E : Env) (k) (X : Obj (k+1)) :
    put E k X k = push X (E k) := by simp [put]

@[simp] theorem put_other (E : Env) {k j} (X : Obj (k+1)) (h : k ≠ j) :
    put E k X j = E j := by simp [put,h]

def changeAt (k : Nat) (f : Nat → Nat) : Ren := fun j => if k = j then f else id
def up (k : Nat) (f : Ren) : Ren :=
  fun j => if k = j then Formula.upSet (f j) else f j
def reindex (E : Env) (f : Ren) : Env := fun k i => E k (f k i)

theorem reindex_put (E : Env) (f : Ren) (k) (X : Obj (k+1)) :
    reindex (put E k X) (up k f) = put (reindex E f) k X := by
  funext j i
  by_cases h : k = j
  · subst j
    simp only [reindex,put_same,up,ite_true]
    cases i <;> rfl
  · simp [reindex,up,h]

inductive Form where
  | bot
  | eq (a b : Term)
  | lt (a b : Term)
  | mem (a : Term) (i : Nat)
  | member (k i j : Nat)
  | imp (p q : Form)
  | all (p : Form)
  | sets (k : Nat) (p : Form)
  deriving DecidableEq

namespace Form

def level : Form → Nat
  | .bot | .eq .. | .lt .. | .mem .. => 1
  | .member k _ _ => k+3
  | .imp p q => max p.level q.level
  | .all p => p.level
  | .sets k p => max (k+2) p.level

def neg (p : Form) := imp p bot
def both (p q : Form) := neg (imp p (neg q))
def iffF (p q : Form) := both (imp p q) (imp q p)
def existsS (k : Nat) (p : Form) := neg (sets k (neg p))

def sub (σ : Nat → Term) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ) (b.sub σ)
  | .lt a b => .lt (a.sub σ) (b.sub σ)
  | .mem a i => .mem (a.sub σ) i
  | .member k i j => .member k i j
  | .imp p q => .imp (sub σ p) (sub σ q)
  | .all p => .all (sub (Term.up σ) p)
  | .sets k p => .sets k (sub σ p)

def rename (f : Ren) : Form → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .mem a i => .mem a (f 0 i)
  | .member k i j => .member k (f k i) (f (k+1) j)
  | .imp p q => .imp (rename f p) (rename f q)
  | .all p => .all (rename f p)
  | .sets k p => .sets k (rename (up k f) p)

def shift := sub (fun i => .var (i+1))
def inst (p : Form) (t : Term) := p.sub (push t Term.var)
def liftAt (k : Nat) := rename (changeAt k Nat.succ)
def instAt (k i : Nat) := rename (changeAt k (push i id))

def holds (v : Nat → Nat) (E : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval v = b.eval v
  | .lt a b => a.eval v < b.eval v
  | .mem a i => E 0 i (a.eval v)
  | .member k i j => E (k+1) j (E k i)
  | .imp p q => holds v E p → holds v E q
  | .all p => ∀ x, holds (push x v) E p
  | .sets k p => ∀ X : Obj (k+1), holds v (put E k X) p

theorem holds_sub (p) (σ) (v) (E) :
    holds v E (sub σ p) ↔ holds (fun i => (σ i).eval v) E p := by
  induction p generalizing σ v E with
  | all p ih => simp only [sub,holds,ih,Term.eval_up]
  | _ => simp_all [sub,holds,Term.eval_sub]

theorem holds_rename (p) (f) (v) (E) :
    holds v E (rename f p) ↔ holds v (reindex E f) p := by
  induction p generalizing f v E with
  | sets k p ih => simp only [rename,holds,ih,reindex_put]
  | _ => simp_all [rename,holds,reindex]

theorem holds_lift (p k v E X) :
    holds v (put E k X) (p.liftAt k) ↔ holds v E p := by
  rw [liftAt,holds_rename]
  have e : reindex (put E k X) (changeAt k Nat.succ) = E := by
    funext j a
    by_cases h : k = j
    · subst j; simp only [reindex,put_same,changeAt,ite_true]; rfl
    · simp [reindex,changeAt,h]
  rw [e]

theorem holds_instAt (p k i v E) :
    holds v E (p.instAt k i) ↔ holds v (put E k (E k i)) p := by
  rw [instAt,holds_rename]
  have e : reindex E (changeAt k (push i id)) = put E k (E k i) := by
    funext j a
    by_cases h : k = j
    · subst j; simp only [reindex,put_same,changeAt,ite_true]; cases a <;> rfl
    · simp [reindex,changeAt,h]
  rw [e]

theorem holds_inst (p : Form) (t v E) :
    holds v E (p.inst t) ↔ holds (push (t.eval v) v) E p := by
  rw [inst,holds_sub]
  have e : (fun i => (push t Term.var i).eval v) = push (t.eval v) v := by
    funext i; cases i <;> rfl
  rw [e]

theorem holds_iff (v E p q) : holds v E (iffF p q) ↔ (holds v E p ↔ holds v E q) := by
  change (¬((holds v E p → holds v E q) → ¬(holds v E q → holds v E p))) ↔ _
  simp [iff_iff_implies_and_implies]

theorem holds_exists (k v E p) :
    holds v E (existsS k p) ↔ ∃ X, holds v (put E k X) p := by
  change (¬∀ X, ¬holds v (put E k X) p) ↔ _
  simp

def include₂ : Formula → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .mem a i => .mem a i
  | .imp p q => .imp (include₂ p) (include₂ q)
  | .all p => .all (include₂ p)
  | .sets p => .sets 0 (include₂ p)

def erase : Form → Formula
  | .bot | .member .. | .sets (_+1) _ => .bot
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .mem a i => .mem a i
  | .imp p q => .imp p.erase q.erase
  | .all p => .all p.erase
  | .sets 0 p => .sets p.erase

@[simp] theorem erase_include (p : Formula) : (include₂ p).erase = p := by
  induction p <;> simp_all [include₂,erase]

theorem include_level (p : Formula) : (include₂ p).level ≤ 2 := by
  induction p <;> simp_all [include₂,level]

theorem include_sub (p : Formula) (σ) :
    include₂ (p.sub σ) = (include₂ p).sub σ := by
  induction p generalizing σ <;> simp_all [include₂,Formula.sub,sub]

theorem include_rename (p : Formula) (f : Ren) :
    include₂ (p.rename (f 0)) = (include₂ p).rename f := by
  induction p generalizing f with
  | sets p ih => exact congrArg (sets 0) (ih (up 0 f))
  | _ => simp_all [include₂,Formula.rename,rename]

theorem erase_sub (p : Form) (σ) : (p.sub σ).erase = p.erase.sub σ := by
  induction p generalizing σ with
  | sets k p ih => cases k <;> simp [erase,sub,Formula.sub,ih]
  | _ => simp_all [erase,sub,Formula.sub]

theorem erase_rename (p : Form) (f : Ren) :
    (p.rename f).erase = p.erase.rename (f 0) := by
  induction p generalizing f with
  | sets k p ih =>
    cases k with
    | zero => exact congrArg Formula.sets (ih (up 0 f))
    | succ k => rfl
  | _ => simp_all [erase,rename,Formula.rename]

theorem holds_include (p : Formula) (v E) :
    holds v E (include₂ p) ↔ Formula.holds v (E 0) p := by
  induction p generalizing v E with
  | sets p ih => simp only [include₂,holds,ih,put_same,Formula.holds]; rfl
  | _ => simp_all [include₂,holds,Formula.holds]

end Form
end Googology.Z.Arithmetic
