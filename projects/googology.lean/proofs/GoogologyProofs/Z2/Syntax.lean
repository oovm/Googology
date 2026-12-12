import Mathlib.Logic.Function.Basic

namespace Googology.Z2

/-- Number and set variables use separate de Bruijn indices. -/
inductive Term where
  | var (i : Nat)
  | zero
  | succ (t : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq

inductive Formula where
  | bot
  | eq (a b : Term)
  | lt (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (p q : Formula)
  | all (p : Formula)
  | sets (p : Formula)
  deriving DecidableEq

def push {α : Type} (x : α) (v : Nat → α) : Nat → α
  | 0 => x
  | i+1 => v i

namespace Term

def sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ a => .succ (sub σ a)
  | .add a b => .add (sub σ a) (sub σ b)
  | .mul a b => .mul (sub σ a) (sub σ b)

def shift := sub (fun i => .var (i+1))
def up (σ : Nat → Term) := push (.var 0) (fun i => (σ i).shift)

def scopedAt (k : Nat) : Term → Prop
  | .var i => i < k
  | .zero => True
  | .succ a => scopedAt k a
  | .add a b | .mul a b => scopedAt k a ∧ scopedAt k b

def eval (v : Nat → Nat) : Term → Nat
  | .var i => v i
  | .zero => 0
  | .succ a => (eval v a).succ
  | .add a b => eval v a + eval v b
  | .mul a b => eval v a * eval v b

theorem eval_sub (σ : Nat → Term) (v : Nat → Nat) (a : Term) :
    (a.sub σ).eval v = a.eval (fun i => (σ i).eval v) := by
  induction a <;> simp_all [sub,eval]

theorem eval_up (σ : Nat → Term) (v : Nat → Nat) (x : Nat) :
    (fun i => (up σ i).eval (push x v)) = push x (fun i => (σ i).eval v) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).shift).eval _ = (σ i).eval v
    rw [shift,eval_sub];rfl

theorem agree {a : Term} {k} (s : scopedAt k a) {v u : Nat → Nat}
    (e : ∀ i, i < k → v i = u i) : a.eval v = a.eval u := by
  induction a with
  | var i => exact e i s
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ (ih s)
  | add a b ih jh => exact congrArg₂ Nat.add (ih s.1) (jh s.2)
  | mul a b ih jh => exact congrArg₂ Nat.mul (ih s.1) (jh s.2)

end Term

abbrev Sets := Nat → Nat → Prop
namespace Formula

def neg (p : Formula) := imp p bot
def both (p q : Formula) := neg (imp p (neg q))
def iffF (p q : Formula) := both (imp p q) (imp q p)
def someN (p : Formula) := neg (all (neg p))
def someS (p : Formula) := neg (sets (neg p))

def sub (σ : Nat → Term) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (a.sub σ) (b.sub σ)
  | .lt a b => .lt (a.sub σ) (b.sub σ)
  | .mem a i => .mem (a.sub σ) i
  | .imp p q => .imp (sub σ p) (sub σ q)
  | .all p => .all (sub (Term.up σ) p)
  | .sets p => .sets (sub σ p)

def upSet (σ : Nat → Nat) := push 0 (fun i => σ i + 1)

def rename (σ : Nat → Nat) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .mem a i => .mem a (σ i)
  | .imp p q => .imp (rename σ p) (rename σ q)
  | .all p => .all (rename σ p)
  | .sets p => .sets (rename (upSet σ) p)

def shift := sub (fun i => .var (i+1))
def shiftSet := rename Nat.succ
def inst (p : Formula) (t : Term) := p.sub (push t Term.var)
def instSet (p : Formula) (i : Nat) := p.rename (push i id)

/-- Arithmetical comparisons may quantify over numbers, never over sets.
No free number variable outside the indicated context is available. -/
def arithmetic (k : Nat) : Formula → Prop
  | .bot => True
  | .eq a b | .lt a b => a.scopedAt k ∧ b.scopedAt k
  | .mem .. | .sets .. => False
  | .imp p q => arithmetic k p ∧ arithmetic k q
  | .all p => arithmetic (k+1) p

def holds (v : Nat → Nat) (S : Sets) : Formula → Prop
  | .bot => False
  | .eq a b => a.eval v = b.eval v
  | .lt a b => a.eval v < b.eval v
  | .mem a i => S i (a.eval v)
  | .imp p q => holds v S p → holds v S q
  | .all p => ∀ x, holds (push x v) S p
  | .sets p => ∀ X, holds v (push X S) p

theorem holds_sub (p) (σ) (v) (S) :
    holds v S (sub σ p) ↔ holds (fun i => (σ i).eval v) S p := by
  induction p generalizing σ v S with
  | all p ih => simp only [sub,holds,ih,Term.eval_up]
  | _ => simp_all [sub,holds,Term.eval_sub]

theorem holds_rename (p) (σ) (v) (S) :
    holds v S (rename σ p) ↔ holds v (fun i => S (σ i)) p := by
  induction p generalizing σ v S with
  | sets p ih =>
    have e (X : Nat → Prop) :
        (fun i => push X S (upSet σ i)) = push X (fun i => S (σ i)) := by
      funext i;cases i <;> rfl
    simp only [rename,holds,ih,e]
  | _ => simp_all [rename,holds]

theorem holds_inst (p : Formula) (t v S) :
    holds v S (p.inst t) ↔ holds (push (t.eval v) v) S p := by
  rw [inst,holds_sub]
  have e : (fun i => (push t Term.var i).eval v) = push (t.eval v) v := by
    funext i;cases i <;> rfl
  rw [e]

theorem holds_instSet (p : Formula) (i v S) :
    holds v S (p.instSet i) ↔ holds v (push (S i) S) p := by
  rw [instSet,holds_rename]
  have e : (fun k => S (push i id k)) = push (S i) S := by
    funext k;cases k <;> rfl
  rw [e]

theorem agree {p : Formula} {k} (a : arithmetic k p) {v u : Nat → Nat}
    (e : ∀ i, i < k → v i = u i) (S T : Sets) : holds v S p ↔ holds u T p := by
  induction p generalizing k v u with
  | bot => rfl
  | eq x y | lt x y => simp only [holds,Term.agree a.1 e,Term.agree a.2 e]
  | mem _ _ => exact False.elim a
  | sets _ _ => exact False.elim a
  | imp p q ih jh => exact imp_congr (ih a.1 e) (jh a.2 e)
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih a
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)

end Formula
end Googology.Z2
