import GoogologyProofs.Y.One.StridePower

noncomputable section
namespace Googology.Y.One.Nest
open Batch Tower Prime Ordinal Double

abbrev Word := List ℕ
abbrev Action := Word → Ordinal.{0} → Prop
def up (s : ℕ) (w : Word) := w.map (· + s)

variable {w v : Word} {k j i : ℕ} {α β : Ordinal.{0}}

theorem root_up (a : Rooted w k) (s : ℕ) : Rooted (up s w) (k+s) := by
  refine ⟨by have := a.1;omega,by simp [up,a.2.1],?_⟩
  intro i l h
  simp only [up,List.length_map] at h
  have u := a.2.2 _ l h
  simp only [List.getElem?_eq_getElem h,Option.getD_some] at u
  simp [up,List.getElem?_eq_getElem h,u]

theorem positive (a : Rooted w k) : Ribbon.Positive w := by
  intro i h
  change 0 < w[i]?.getD 1
  cases i with
  | zero => rw [← List.head?_eq_getElem?,a.2.1];exact a.1
  | succ i => exact a.1.trans (a.2.2 _ (by omega) h)

def Runs (k : ℕ) (v : Word) (f : ℕ → Word) :=
  ∀ s p, Context (k+s) p → Sequence.Legal (p ++ up s v) → ∀ d,
    instruction (p ++ up s v) d = some (p ++ up s (f d))

def Closed (k : ℕ) (F : Action) : Prop :=
  ∀ {v j}, Rooted v (k+2) → v.length = j+1 → 2 < (initial v).value j →
    ∀ f (b : ℕ → Ordinal.{0}), Runs k v f → (∀ d, F (f d) (b d)) → F v (⨆ d, b d)

structure Base where
  act : Action
  lim : Closed 0 act
  finite : ∀ {v α}, act v α → 1 < α → Rooted v 2 → ∀ d : ℕ, act (copies v d) (α ^ (d+1))
  pair : act [2,5] H

def native : Base where
  act := Factor
  lim := by
    intro v j _ len big f b run ih
    refine Acts.limit (n := 0) len big f b ?_ ih
    intro p ctx hw d
    simpa [up] using run 0 p ctx (by simpa [up] using hw) d
  finite := fun f _ _ d => Factor.finite f d
  pair := initial_factor

def level (B : Base) : ℕ → Action
  | 0 => B.act
  | n+1 => fun v α => ∀ {w β}, Rooted w (n+2) → 1 < β → level B n w β →
      level B n (w ++ v) (β ^ α)

variable (B : Base)

theorem finite (f : level B k v α) (h : 1 < α) (r : Rooted v (k+2)) (d : ℕ) :
    level B k (copies v d) (α ^ (d+1)) := by
  cases k with
  | zero => exact B.finite f h r d
  | succ n =>
    rw [level] at f
    induction d with
    | zero => rw [pow_one];exact f
    | succ d ih =>
      rw [level] at ih ⊢
      intro w β a b c
      rw [copies_succ,← List.append_assoc,pow_succ α (d+1),opow_mul]
      exact f (extend_copies a r d) (one_lt_opow.mpr ⟨b,(pow_pos (zero_lt_one.trans h) _).ne'⟩) (ih a b c)

theorem closed (k) : Closed k (level B k) := by
  induction k with
  | zero => exact B.lim
  | succ k ih =>
    intro v j r len big f b run sub
    rw [level]
    intro w β a h c
    have eq : β ^ (⨆ d, b d) = ⨆ d, β ^ b d :=
      (isNormal_opow h).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [eq]
    refine ih (j := w.length+j) (extend a (all_gt r)) (by simp [len,Nat.add_assoc])
      (by simpa [initial,List.getElem?_append_right] using big) (fun d => w ++ f d) _ ?_ ?_
    · intro s p _ hw d
      have ctx : Context (k+1+s) (p ++ up s w) := by
        rw [show k+1+s = k+s+1 by omega]
        exact ⟨p,up s w,rfl,by rw [show k+s+2 = k+2+s by omega];exact root_up a s⟩
      simp only [up,List.map_append,← List.append_assoc] at hw ⊢
      exact run s _ ctx hw d
    · intro d
      exact sub d a h c

end Googology.Y.One.Nest
