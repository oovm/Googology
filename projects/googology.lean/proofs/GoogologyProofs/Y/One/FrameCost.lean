import GoogologyProofs.Y.One.FrameRank

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Prime (copies copies_succ)

variable {n : ℕ} {p s : Word} {α : O}

def Adds (n : ℕ) (s : Word) (α : O) : Prop :=
  ∀ p, Above n p → ∀ a : Acc (vm n).Step p,
    ∃ b : Acc (vm n).Step (p ++ s), b.rank = a.rank + α

theorem Adds.finite (f : Adds n s α) (h : Above n s) (d : ℕ) :
    Adds n (copies s d) (α * ↑(d+1 : ℕ)) := by
  induction d with
  | zero => simpa [copies] using f
  | succ d ih =>
    intro p hp a
    obtain ⟨b,e⟩ := ih p hp a
    have high : Above n (p ++ copies s d) := List.forall_mem_append.mpr ⟨hp,many_above h d⟩
    obtain ⟨c,r⟩ := f _ high b
    rw [copies_succ,← List.append_assoc]
    exact ⟨c,by rw [r,e,add_assoc,Nat.cast_succ (d+1),mul_add_one]⟩

theorem cofinal : (⨆ d : ℕ, (↑(d+1 : ℕ) : O)) = ω := by
  rw [← iSup_natCast]
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => (i : O)) (d+1)
  · exact Ordinal.iSup_le fun d => (show (d : O) ≤ ↑(d+1 : ℕ) by
      rw [Nat.cast_succ];exact le_self_add).trans
        (Ordinal.le_iSup (fun i : ℕ => (↑(i+1 : ℕ) : O)) d)

theorem loop (h : Above (n+1) s) (f : Adds n ((n+2) :: s) α) :
    Adds n ((n+2) :: (s ++ [n+1+2])) (α * ω) := by
  intro p hp a
  let y := fun d => p ++ copies ((n+2) :: s) d
  have high : Above n ((n+2) :: s) := Above.join (p := []) (by simp [Above]) h
  have good (d) : Above n (y d) := List.forall_mem_append.mpr ⟨hp,many_above high d⟩
  have source := hp.join (s := s ++ [n+1+2]) (List.forall_mem_append.mpr ⟨h,by simp⟩)
  have big : n+2 < tip (p ++ (n+2) :: (s ++ [n+1+2])) := by
    rw [← List.cons_append,← List.append_assoc,tip_end];omega
  choose child cost using fun d => f.finite high d p hp a
  have inc (d) : (child d).rank < (child (d+1)).rank :=
    rank_lt _ _ (growing source big (repeat_call p h d) (repeat_call p h (d+1)) (good _))
  obtain ⟨b,e⟩ := evaluate big y (repeat_call p h) child inc
  refine ⟨b,?_⟩
  rw [e,← cofinal,Ordinal.mul_iSup,Ordinal.add_iSup]
  exact iSup_congr cost

/-- One suspended frame costs exactly one power of omega, irrespective
of which accessible caller is waiting for it. -/
theorem price (h : Above (n+1) s) (b : Acc (vm (n+1)).Step s) :
    Adds n ((n+2) :: s) (ω ^ b.rank) := by
  induction b with
  | intro s prev ih =>
    have b : Acc (vm (n+1)).Step s := .intro s prev
    cases s using List.reverseRecOn with
    | nil =>
      change Adds n [n+2] (ω ^ b.rank)
      rw [show b.rank = 0 from (stop _).choose_spec,opow_zero]
      intro p _ a
      simpa only [Order.succ_eq_add_one] using returned a
    | append_singleton s v =>
      have lo := h v (by simp)
      rcases (show n+1+2 ≤ v by omega).eq_or_lt with rfl|lt
      · have e : (vm (n+1)).Step s (s ++ [n+1+2]) := ⟨0,.inl ⟨rfl,rfl⟩⟩
        have g : Above (n+1) s := fun _ m => h _ (List.mem_append_left _ m)
        have eq : b.rank = Order.succ (prev _ e).rank := (returned (prev _ e)).choose_spec
        change Adds n _ (ω ^ b.rank)
        rw [eq,Order.succ_eq_add_one,opow_add_one]
        exact loop g (ih _ e g)
      have big : n+1+2 < tip (s ++ [v]) := by rwa [tip_end]
      choose y high run wrap using call h big
      have child (d) := prev (y d) ⟨d,run d⟩
      have inc (d) : (child d).rank < (child (d+1)).rank :=
        rank_lt _ _ (growing h big (run d) (run (d+1)) (high _))
      have sup : b.rank = ⨆ d, (child d).rank := (evaluate big y run child inc).choose_spec
      intro p hp a
      have pos : n+2 < tip (p ++ (n+2) :: (s ++ [v])) := by
        rw [← List.cons_append,← List.append_assoc,tip_end];omega
      choose z cost using fun d => ih (y d) ⟨d,run d⟩ (high d) p hp a
      have rise (d) : (z d).rank < (z (d+1)).rank := by
        rw [cost,cost]
        exact (isNormal_add_right _).strictMono ((isNormal_opow one_lt_omega0).strictMono (inc d))
      obtain ⟨c,e⟩ := evaluate pos (fun d => p ++ (n+2) :: y d) (fun d => wrap d p hp) z rise
      have cont : ω ^ (⨆ d, (child d).rank) = ⨆ d, ω ^ (child d).rank :=
        (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
      refine ⟨c,?_⟩
      change c.rank = a.rank + ω ^ b.rank
      rw [e,sup,cont,Ordinal.add_iSup]
      exact iSup_congr cost

end Googology.Y.One.Level
end
