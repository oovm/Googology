import GoogologyProofs.Y.One.FrameNative

namespace Googology.Y.One.Level
open Spine
open Nest (up)

variable {s t u : Word} {n d : ℕ}

private theorem physical (h : Above (n+1) s) :
    ∃ v, Tail v ∧ pad (n+1) ++ s = 1 :: 2 :: v := by
  induction n generalizing s with
  | zero => exact ⟨s,h,rfl⟩
  | succ n ih =>
    rw [pad,List.append_assoc,List.singleton_append]
    exact ih (List.forall_mem_cons.mpr ⟨by omega,h.down⟩)

private theorem padded (n : ℕ) (s : Word) :
    Period.push [1] (pad n ++ s) = pad (n+1) ++ up 1 s := by
  have e : Period.push [1] (pad n) = pad (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        _ = Period.push [1] (pad n) ++ [n+1+2] := by
          rw [pad.eq_2 n]
          simp [Period.push]
        _ = pad (n+1+1) := by rw [ih];rfl
  rw [← e]
  simp [Period.push,up]

theorem exec_up (h : Above (n+1) s) (e : (vm (n+1)).exec s d t) :
    (vm (n+2)).exec (up 1 s) d (up 1 t) := by
  rcases e with ⟨rfl,rfl⟩|⟨big,e⟩
  · exact .inl ⟨by simp [up],rfl⟩
  have high : n+2+2 < tip (up 1 s) ∧ 2 < tip (pad (n+1) ++ s) := by
    cases s using List.reverseRecOn with
    | nil => simp [tip,initial] at big
    | append_singleton s a =>
      rw [tip_end] at big
      rw [show up 1 (s ++ [a]) = up 1 s ++ [a+1] by simp [up],tip_end,
        ← List.append_assoc,tip_end];omega
  refine .inr ⟨high.1,?_⟩
  rw [← padded (n+1) s,← padded (n+1) t]
  obtain ⟨v,tail,eq⟩ := physical h
  rw [eq] at e ⊢
  exact Rebase.instruction_up tail (by rw [← eq];exact high.2) e

theorem exec_high (h : Above (n+1) s) (e : (vm (n+1)).exec s d t) : Above (n+1) t := by
  rcases e with ⟨rfl,_⟩|⟨big,e⟩
  · exact fun _ m => h _ (List.mem_append_left _ m)
  obtain ⟨u,hu,f,_⟩ := call h big d
  exact unique big f (.inr ⟨big,e⟩) ▸ hu

/-- Every outcome at the higher floor comes from a unique lower
word at exactly the same index, including the return instruction. -/
theorem exec_down (h : Above (n+1) s) (e : (vm (n+2)).exec (up 1 s) d u) :
    ∃ t, (vm (n+1)).exec s d t ∧ u = up 1 t := by
  cases s using List.reverseRecOn with
  | nil =>
    rcases e with ⟨e,_⟩|⟨big,_⟩
    · simp [up] at e
    · simp [up,tip,initial] at big
  | append_singleton s a =>
    have hi := h a (by simp)
    have eq : up 1 (s ++ [a]) = up 1 s ++ [a+1] := by simp [up]
    rcases (show n+1+2 ≤ a by omega).eq_or_lt with rfl|lt
    · rcases e with ⟨id,rfl⟩|⟨big,_⟩
      · rw [eq] at id
        exact ⟨s,.inl ⟨rfl,rfl⟩,(List.append_cancel_right id).symm⟩
      · rw [eq,tip_end] at big;omega
    obtain ⟨v,_,f,_⟩ := call h (by rw [tip_end];exact lt) d
    exact ⟨v,f,unique (by rw [eq,tip_end];omega) e (exec_up h f)⟩

theorem acc_up (h : Above (n+1) s) :
    Acc (vm (n+2)).Step (up 1 s) ↔ Acc (vm (n+1)).Step s := by
  constructor
  · intro a
    suffices ∀ u, Acc (vm (n+2)).Step u → ∀ w, Above (n+1) w → u = up 1 w →
        Acc (vm (n+1)).Step w from this _ a s h rfl
    intro u b
    induction b with
    | intro u _ ih =>
      rintro w hw rfl
      constructor
      rintro t ⟨d,e⟩
      exact ih _ ⟨d,exec_up hw e⟩ t (exec_high hw e) rfl
  · intro a
    induction a with
    | intro s _ ih =>
      constructor
      rintro u ⟨d,e⟩
      obtain ⟨t,f,rfl⟩ := exec_down h e
      exact ih t ⟨d,f⟩ (exec_high h f)

theorem rank_up (h : Above (n+1) s) (a : Acc (vm (n+1)).Step s)
    (b : Acc (vm (n+2)).Step (up 1 s)) : b.rank = a.rank := by
  induction a with
  | intro s f ih =>
    apply le_antisymm
    · rw [Acc.rank_eq b]
      apply Ordinal.iSup_le
      rintro ⟨u,d,e⟩
      obtain ⟨t,g,rfl⟩ := exec_down h e
      exact Order.succ_le_iff.mpr ((ih t ⟨d,g⟩ (exec_high h g) (b.inv ⟨d,e⟩)).trans_lt
        ((Acc.intro s f).rank_lt_of_rel ⟨d,g⟩))
    · rw [Acc.rank_eq (Acc.intro s f)]
      apply Ordinal.iSup_le
      rintro ⟨t,d,g⟩
      have step : (vm (n+2)).Step (up 1 t) (up 1 s) := ⟨d,exec_up h g⟩
      exact Order.succ_le_iff.mpr ((ih t ⟨d,g⟩ (exec_high h g) (b.inv step)).symm.trans_lt
        (b.rank_lt_of_rel step))

/-- The level is a choice of coordinates, including at the first level. -/
theorem uniform (h : Above (n+1) s) (a : Acc (vm (n+1)).Step s) : Uniform n s a.rank := by
  intro i
  induction i with
  | zero =>
    rw [show up 0 s = s by simp [up]]
    exact ⟨a,rfl⟩
  | succ i ih =>
    obtain ⟨b,eq⟩ := ih
    have g : Above (n+i+1) (up i s) := by
      rw [show n+i+1 = n+1+i by omega];exact h.raise i
    rw [show up (i+1) s = up 1 (up i s) by simp [up,Function.comp_def,Nat.add_assoc]]
    exact ⟨(acc_up g).mpr b,(rank_up g b _).trans eq⟩

theorem erase (h : Above (n+2) s) :
    Acc (vm (n+1)).Step (s ++ [n+4]) ↔ Acc (vm (n+1)).Step s :=
  ⟨fun a => ((unfold_iff h).mp a).1,fun a => (((uniform h.down a).limit h).base).choose⟩

theorem cost (h : Above (n+2) s) (a : Acc (vm (n+1)).Step s) :
    ((erase h).mpr a).rank = ⨆ d, nest a.rank d :=
  (((uniform h.down a).limit h).base).choose_spec

end Googology.Y.One.Level
