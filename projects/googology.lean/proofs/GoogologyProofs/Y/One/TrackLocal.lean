import GoogologyProofs.Y.One.TrackTest

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Batch Prime Tower

variable {P : Pred} {cond : ℕ → Prop} {w v : Word} {g : ℕ → Word} {r i : ℕ}

theorem suffix (k r : ℕ) (v w) :
    block k (v ++ up r w) = block k v ++ up (k+3+r) w := by
  rw [Ribbon.join]
  change block k v ++ up (k+3) (up r w) = _
  rw [Even.shifted]

theorem local_limit (m : Tests 2 Scope.Ranked P cond) (a : Rooted w 1)
    (run : ∀ s p, Sequence.Legal (p ++ up (s+1) w) →
      cond ((initial (p ++ up (s+1) w)).next.value p.length) → ∀ d,
      instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (g d)))
    (sub : ∀ d, Stable P (g d)) : Stable P w := by
  intro p c
  refine m.check (append_positive (m.positive c) (Nest.positive a)) ?_
  intro r b f t z view
  have h := m.positive c
  have ok := pos t le_rfl (append_positive h (Nest.positive a))
  refine Scope.ranked_limit (g := fun d => f (p ++ g d)) ok ?_ (fun d => view _ (sub d _ c))
  intro k s q ctx hw d
  rw [up,← Ribbon.raised,translate t,suffix,← List.append_assoc] at hw ⊢
  rw [show up s (block k (f (p ++ g d))) = block (k+s) (f (p ++ g d)) from
    (Ribbon.raised _ _ _).symm,translate t,suffix,← List.append_assoc]
  let j := k+s+2+r
  have e : k+s+3+r = j+1 := by unfold j;omega
  rw [e] at hw ⊢
  refine run j _ hw ?_ d
  obtain ⟨u,eq⟩ : ∃ u, w = 1 :: u := by
    have y := a.2.1
    cases w with
    | nil => simp at y
    | cons x xs => simp at y;subst x;exact ⟨xs,rfl⟩
  have split : up (j+1) w = [k+s+2+(2+r)] ++ up (j+1) u := by
    simp [eq,up,j];omega
  rw [split,← List.append_assoc] at hw ⊢
  rw [front_gap t h _ _ _ ctx hw];exact z

theorem closure (m : Model 0 P) : Scope.Closure (Stable P) := by
  have lim {w : Word} {g : ℕ → Word} (a : Rooted w 1)
      (r : ∀ s p, Sequence.Legal (p ++ up (s+1) w) → ∀ d,
        instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (g d)))
      (h : ∀ d, Stable P (g d)) : Stable P w :=
    local_limit m a (fun s p hw _ => r s p hw) h
  refine ⟨fun a r h => lim a r h,?_⟩
  intro w a h
  refine lim (extend a ?_) (g := copies w) ?_ ?_
  · intro i l;change i < 1 at l;rw [show i = 0 by omega];decide
  · intro s p _ d
    rw [up_copies]
    simpa only [up,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      show 2+(s+1) = 1+(s+1)+1 by omega] using Batch.repeat_eq (root_up a (s+1)) p d
  · intro d p y
    induction d with
    | zero => exact h _ y
    | succ d ih => rw [copies_succ,← List.append_assoc];exact h _ ih

theorem preserve (m : Model 0 P) (a : Scope.Ranked v) :
    Scope.Admits (Stable P) (block 0 v) :=
  (a.choose_spec (Scope.generalTest (closure m))).2 0

end Googology.Y.One.Track
