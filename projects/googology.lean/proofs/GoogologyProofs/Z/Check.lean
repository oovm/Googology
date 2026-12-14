import GoogologyProofs.Z.Arithmetic

namespace Googology.Z.Arithmetic
open Z2 Form

/-- The input does not contain any typing, correctness or provability proofs. -/
inductive Tree where
  | ax (a : Rule)
  | mp (left right : Tree)
  | gen (child : Tree)
  | setGen (k : Nat) (child : Tree)

def Tree.check : Tree → Option (Form × Nat)
  | .ax a => some (a.out,a.out.level)
  | .mp left right => do
    let (.imp p q,l) ← left.check | none
    let (r,m) ← right.check
    if p = r then some (q,max l m) else none
  | .gen child => do
    let (p,l) ← child.check
    return (.all p,l)
  | .setGen k child => do
    let (p,l) ← child.check
    return (.sets k p,max (k+2) l)

def Deriv.tree {p} : Deriv p → Tree
  | .ax a => .ax a
  | .mp d e => .mp d.tree e.tree
  | .gen d => .gen d.tree
  | .setGen k d => .setGen k d.tree

theorem Deriv.checked {p} (d : Deriv p) : d.tree.check = some (p,d.cost) := by
  induction d <;> simp_all [tree,Tree.check,cost]

theorem Tree.correct (t : Tree) {p l} (e : t.check = some (p,l)) :
    ∃ d : Deriv p, d.cost = l := by
  induction t generalizing p l with
  | ax a => cases e; exact ⟨.ax a,rfl⟩
  | gen t ih =>
    cases h : t.check with
    | none => simp [check,h] at e
    | some u =>
      obtain ⟨a,i⟩ := u
      obtain ⟨d,rfl⟩ := ih h
      simp [check,h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨.gen d,rfl⟩
  | setGen k t ih =>
    cases h : t.check with
    | none => simp [check,h] at e
    | some u =>
      obtain ⟨a,i⟩ := u
      obtain ⟨d,rfl⟩ := ih h
      simp [check,h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨.setGen k d,rfl⟩
  | mp t u ih jh =>
    cases h : t.check with
    | none => simp [check,h] at e
    | some z =>
      obtain ⟨a,i⟩ := z
      cases a <;> simp [check,h] at e
      case imp b c =>
        cases g : u.check with
        | none => simp [g] at e
        | some z =>
          obtain ⟨a,j⟩ := z
          obtain ⟨d,rfl⟩ := ih h
          obtain ⟨f,rfl⟩ := jh g
          simp [g] at e
          obtain ⟨rfl,rfl,rfl⟩ := e
          exact ⟨.mp d f,rfl⟩

def Tree.accepts (t : Tree) (n : Nat) (p : Form) : Bool :=
  match t.check with
  | none => false
  | some (q,k) => decide (p = q ∧ k ≤ n)

theorem checked_iff (n : Nat) (p : Form) :
    (∃ t : Tree, t.accepts n p = true) ↔ Provable n p := by
  constructor
  · rintro ⟨t,h⟩
    unfold Tree.accepts at h
    split at h
    · cases h
    · rename_i q k e
      obtain ⟨rfl,l⟩ := of_decide_eq_true h
      obtain ⟨d,rfl⟩ := t.correct e
      exact ⟨d,l⟩
  · rintro ⟨d,h⟩
    exact ⟨d.tree,by simp [Tree.accepts,d.checked,h]⟩

theorem checked_second (p : Formula) :
    (∃ t : Tree, t.accepts 2 (include₂ p) = true) ↔ Proves p :=
  (checked_iff ..).trans (second_order p)

end Googology.Z.Arithmetic
