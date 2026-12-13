import GoogologyProofs.Y.One.FrameMachine

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal

variable {x y : Job} {n : ℕ} {s : Word}

abbrev Less := Prod.Lex (α := O) (β := ℕ) (· < ·) (· < ·)

def label (j : Job) (a : Ready j) : O × ℕ :=
  ((show Acc (vm (j.1+1)).Step j.2 from a).rank,j.2.length)

theorem smaller (a : Ready x) (e : Edge y x) :
    ∃ b : Ready y, Less (label y b) (label x a) := by
  cases e with
  | @left n p s hp h =>
    exact ⟨((split hp h).mp a).1,Prod.Lex.left _ _ (strict hp h a).1⟩
  | @right n p s hp h =>
    refine ⟨((split hp h).mp a).2,?_⟩
    rcases (strict hp h a).2.lt_or_eq with lt|eq
    · exact Prod.Lex.left _ _ lt
    unfold label
    dsimp only
    rw [eq]
    exact Prod.Lex.right _ (by simp;omega)
  | @promote n s h i =>
    have step := promoted_lt h a i
    have eq : n+1+i = n+i+1 := by omega
    have aux {u v : ℕ} (e : u = v) (b : Acc (vm u).Step (Nest.up i s)) :
        ∃ c : Acc (vm v).Step (Nest.up i s), c.rank = b.rank := by
      cases e;exact ⟨b,rfl⟩
    obtain ⟨b,r⟩ := aux eq ((promotion h).mp a i)
    exact ⟨b,Prod.Lex.left _ _ (r.trans_lt step)⟩
  | @native n s t h big e =>
    change Acc (vm (n+1)).Step s at a
    exact ⟨a.inv e,Prod.Lex.left _ _ (a.rank_lt_of_rel e)⟩

def descent : machine.Descent Less where
  holds j r := ∃ a : Ready j, label j a = r
  lower := by
    rintro x y _ ⟨a,rfl⟩ ⟨_,e⟩
    obtain ⟨b,l⟩ := smaller a e
    exact ⟨_,l,b,rfl⟩

theorem wellFounded : WellFounded Less := by
  constructor
  rintro ⟨r,k⟩
  induction r using (wellFounded_lt (α := O)).induction generalizing k with
  | h r outer =>
    induction k using Nat.strongRecOn with
    | ind k inner =>
      constructor
      rintro ⟨s,m⟩ e
      cases e with
      | left _ _ l => exact outer _ l _
      | right _ l => exact inner _ l

theorem compile (a : Acc (vm (n+1)).Step s) : Acc machine.Step (n,s) :=
  descent.accessible (wellFounded.apply _) ⟨a,rfl⟩

theorem equivalence (h : Above (n+1) s) :
    Acc machine.Step (n,s) ↔ Acc (vm (n+1)).Step s := ⟨restore h,compile⟩

end Googology.Y.One.Level
end
