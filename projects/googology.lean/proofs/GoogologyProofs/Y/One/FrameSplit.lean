import GoogologyProofs.Y.One.FrameCost

namespace Googology.Y.One.Level
open Spine Ordinal

variable {n : ℕ} {p s t : Word}

/-- Every child call can be performed inside any waiting caller.
A return uses the branch with just one copy. -/
def inside (n : ℕ) (p : Word) (hp : Above n p) : (vm (n+1)).Descent (vm n).Step where
  holds s w := Above (n+1) s ∧ w = p ++ (n+2) :: s
  lower := by
    rintro s t _ ⟨h,rfl⟩ ⟨d,⟨rfl,rfl⟩|⟨big,run⟩⟩
    · have g : Above (n+1) t := fun _ m => h _ (List.mem_append_left _ m)
      exact ⟨_,⟨0,repeat_call p g 0⟩,g,rfl⟩
    obtain ⟨u,g,e,f⟩ := call h big d
    obtain rfl := unique big (.inr ⟨big,run⟩) e
    exact ⟨_,⟨d,f p hp⟩,g,rfl⟩

theorem caller (h : Above n (p ++ t)) (a : Acc (vm n).Step (p ++ t)) :
    Acc (vm n).Step p := by
  have g := trim h
  generalize p ++ t = w at a g
  clear h
  induction g with
  | refl => exact a
  | tail _ e ih => exact ih (a.inv e)

theorem split (hp : Above n p) (h : Above (n+1) s) :
    Acc (vm n).Step (p ++ (n+2) :: s) ↔ Acc (vm n).Step p ∧ Acc (vm (n+1)).Step s := by
  constructor
  · intro a
    exact ⟨caller (hp.join h) a,(inside n p hp).accessible a ⟨h,rfl⟩⟩
  · rintro ⟨a,b⟩
    exact (price h b p hp a).choose

theorem height (hp : Above n p) (h : Above (n+1) s)
    (a : Acc (vm n).Step (p ++ (n+2) :: s)) (b : Acc (vm n).Step p)
    (c : Acc (vm (n+1)).Step s) : a.rank = b.rank + ω ^ c.rank :=
  (price h c p hp b).choose_spec

theorem strict (hp : Above n p) (h : Above (n+1) s)
    (a : Acc (vm n).Step (p ++ (n+2) :: s)) :
    ((split hp h).mp a).1.rank < a.rank ∧ ((split hp h).mp a).2.rank ≤ a.rank := by
  obtain ⟨b,c⟩ := (split hp h).mp a
  rw [height hp h a b c]
  exact ⟨lt_add_of_pos_right _ (opow_pos _ omega0_pos),
    (isNormal_opow one_lt_omega0).strictMono.le_apply.trans le_add_self⟩

end Googology.Y.One.Level
