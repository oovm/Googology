import GoogologyProofs.Z.Uniform
import GoogologyProofs.Z2.Presentation

noncomputable section
namespace Googology.Z.Uniform
open Ordinal

/-- Comparison presentations live independently of the machine. -/
structure Theory where
  Entry : Nat → Type
  rel : ∀ {n}, Entry n → Nat → Nat → Prop
  recursive : ∀ {n} (P : Entry n), ComputablePred (fun a : Nat × Nat => rel P a.1 a.2)
  wellOrder : ∀ {n} (P : Entry n), IsWellOrder Nat (rel P)
  weaken : ∀ {n m}, n ≤ m → ∀ P : Entry n, ∃ Q : Entry m, rel Q = rel P

namespace Theory
variable (T : Theory)

def height {n : Nat} (P : T.Entry n) : O := @Ordinal.type Nat (T.rel P) (T.wellOrder P)

def pto (n : Nat) : O := ⨆ P : T.Entry n, T.height P

def family : Family where
  allow i p := ∃ P : T.Entry i, before p = T.rel P
  sound := by
    rintro i p ⟨P,e⟩
    rw [e]
    exact T.wellOrder P

theorem same_type {r s : Nat → Nat → Prop} (h : IsWellOrder Nat r)
    (k : IsWellOrder Nat s) (e : r = s) :
    @Ordinal.type Nat r h = @Ordinal.type Nat s k := by subst s; rfl

theorem finite (n : Nat) : T.family.rank (.inl (.finite (n+1))) = T.pto n := by
  rw [Family.seed_rank]
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨⟨i,p⟩,fit,v⟩
    obtain ⟨P,e⟩ := v
    obtain ⟨Q,h⟩ := T.weaken (show i ≤ n from Nat.le_of_succ_le_succ fit) P
    exact (same_type _ (T.wellOrder Q) (e.trans h.symm)).le.trans
      (Ordinal.le_iSup (fun q : T.Entry n => T.height q) Q)
  · apply Ordinal.iSup_le
    intro P
    obtain ⟨p,e⟩ := compile (T.recursive P)
    let j : {j : Nat × Nat // (Bound.finite (n+1)).fits (j.1+1) ∧ T.family.allow j.1 j.2} :=
      ⟨(n,p),le_rfl,P,e⟩
    exact (same_type (T.wellOrder P) (T.family.sound _ _ j.property.2) e.symm).le.trans
      (Ordinal.le_iSup (fun t : {j : Nat × Nat // (Bound.finite (n+1)).fits (j.1+1) ∧
        T.family.allow j.1 j.2} =>
        @Ordinal.type Nat (before t.val.2) (T.family.sound _ _ t.property.2)) j)

theorem limit : T.family.rank (.inl .omega) = ⨆ n, T.pto n := by
  rw [Family.omega_rank]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    cases n with
    | zero =>
      rw [Family.seed_rank]
      apply Ordinal.iSup_le
      rintro ⟨⟨i,p⟩,fit,_⟩
      exact (Nat.not_succ_le_zero i fit).elim
    | succ n => rw [T.finite]; exact Ordinal.le_iSup _ n
  · apply Ordinal.iSup_le
    intro n
    rw [← T.finite]
    exact Ordinal.le_iSup _ (n+1)

theorem sequence_finite (n : Nat) :
    T.family.sequence.ordinalRank T.family.word_wf [1,n+1] = T.pto n :=
  (T.family.word_rank (.inl (.finite (n+1)))).trans (T.finite n)

theorem sequence_limit :
    T.family.sequence.ordinalRank T.family.word_wf [1] = ⨆ n, T.pto n :=
  (T.family.word_rank (.inl .omega)).trans T.limit

end Theory

/-- A fixed-theory control: repeating identical permissions on every row
    does not create a stronger machine. -/
def constantTwo : Theory where
  Entry _ := Z2.Presentation
  rel P := P.earlier
  recursive P := P.recursive
  wellOrder _ := inferInstance
  weaken := fun _ P => ⟨P,rfl⟩

theorem constant_two_rank (n : Nat) :
    constantTwo.family.rank (.inl (.finite (n+1))) = Z2.pto :=
  constantTwo.finite n

end Googology.Z.Uniform
