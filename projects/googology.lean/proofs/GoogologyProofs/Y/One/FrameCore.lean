import GoogologyProofs.Y.One.FrameBisim

noncomputable section
namespace Googology.Y.One.Level.Core
open Spine Ordinal
open Nest (up)

variable {p s t x y : Word}

theorem call_iff (l : Tail p) (r : Tail t) :
    Acc (vm 1).Step (p ++ 3 :: up 1 t) ↔ Acc (vm 1).Step p ∧ Acc (vm 1).Step t := by
  have h : Above 1 t := r
  exact (split (n := 1) l (h.raise 1)).trans (and_congr_right fun _ => acc_up h)

theorem call_rank (l : Tail p) (r : Tail t) (a : Acc (vm 1).Step (p ++ 3 :: up 1 t))
    (b : Acc (vm 1).Step p) (c : Acc (vm 1).Step t) : a.rank = b.rank + ω ^ c.rank := by
  have h : Above 1 t := r
  have z := (acc_up (n := 0) h).mpr c
  rw [height (n := 1) l (h.raise 1) a b z,rank_up h c z]

/-- Select a pending native instruction. Navigation through calls and
returns decreases word length and never consumes a branch index. -/
inductive Focus : Word → Word → Prop
  | here {s : Word} : Above 2 s → 4 < tip s → Focus s s
  | left {p t x : Word} : Tail p → Tail t → Focus p x → Focus (p ++ 3 :: up 1 t) x
  | right {p t x : Word} : Tail p → Tail t → Focus t x → Focus (p ++ 3 :: up 1 t) x
  | pop {s x : Word} : Above 2 s → Focus s x → Focus (s ++ [4]) x

def machine : VM Word ℕ where
  exec s d y := ∃ x, Focus s x ∧ (vm 1).exec x d y

theorem Focus.live (f : Focus s x) : Above 1 x := by
  induction f with
  | here g _ => exact g.down
  | left _ _ _ ih | right _ _ _ ih | pop _ _ ih => exact ih

theorem Focus.rank_le (f : Focus s x) (a : Acc (vm 1).Step s) :
    ∃ b : Acc (vm 1).Step x, b.rank ≤ a.rank := by
  induction f with
  | here => exact ⟨a,le_rfl⟩
  | left l r _ ih =>
    obtain ⟨b,c⟩ := (call_iff l r).mp a
    obtain ⟨u,v⟩ := ih b
    exact ⟨u,v.trans (by rw [call_rank l r a b c];exact le_self_add)⟩
  | right l r _ ih =>
    obtain ⟨b,c⟩ := (call_iff l r).mp a
    obtain ⟨u,v⟩ := ih c
    refine ⟨u,v.trans ?_⟩
    rw [call_rank l r a b c]
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply.trans le_add_self
  | pop g _ ih =>
    obtain ⟨b,v⟩ := ih ((erase (n := 0) g).mp a)
    exact ⟨b,v.trans (a.rank_lt_of_rel (discard (n := 1)
      (List.forall_mem_append.mpr ⟨g.down,by simp⟩))).le⟩

theorem collect {s : Word} (h : Tail s) (ready : ∀ x, Focus s x → Acc (vm 1).Step x) :
    Acc (vm 1).Step s := by
  rcases alternatives (n := 0) h with high|⟨p,u,rfl,hp,hu⟩
  · cases s using List.reverseRecOn with
    | nil => exact (stop _).choose
    | append_singleton s a =>
      have ha := high a (by simp)
      rcases (show 4 ≤ a by omega).eq_or_lt with rfl|gt
      · have g : Above 2 s := fun _ m => high _ (List.mem_append_left _ m)
        apply (erase (n := 0) g).mpr
        exact collect g.down fun x f => ready x (.pop g f)
      exact ready _ (.here high (by rw [tip_end];exact gt))
  · let t := u.map (fun x => x-1)
    have ht : Tail t := by
      intro a m
      obtain ⟨v,b,rfl⟩ := List.mem_map.mp m
      have := hu v b
      omega
    have eq : u = up 1 t := by
      unfold t up
      rw [List.map_map]
      exact (List.map_id u).symm.trans (List.map_congr_left fun v b => by
        have := hu v b
        simp only [id_eq,Function.comp_apply];omega)
    rw [eq] at ready ⊢
    exact (call_iff hp ht).mpr
      ⟨collect hp fun x f => ready x (.left hp ht f),
       collect ht fun x f => ready x (.right hp ht f)⟩
termination_by s.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons,List.length_map]; omega)

theorem equivalent (h : Tail s) : Acc machine.Step s ↔ Acc (vm 1).Step s := by
  constructor
  · intro a
    induction a with
    | intro s _ ih =>
      apply collect h
      intro x f
      constructor
      rintro y ⟨d,e⟩
      exact ih y ⟨d,x,f,e⟩ (exec_high f.live e)
  · intro a
    suffices ∀ α : O, ∀ s, ∀ b : Acc (vm 1).Step s, b.rank = α → Acc machine.Step s from
      this _ s a rfl
    intro α
    induction α using (wellFounded_lt (α := O)).induction with
    | h α ih =>
      rintro s b rfl
      constructor
      rintro y ⟨d,x,f,e⟩
      obtain ⟨c,le⟩ := f.rank_le b
      exact ih _ ((c.rank_lt_of_rel ⟨d,e⟩).trans_le le) y _ rfl

theorem pair : Acc program.Step Cross.top ↔ Acc machine.Step [5,5] :=
  SharedRoot.pair.trans (equivalent (by simp [Tail])).symm

theorem global : program.Terminates ↔ ∀ n : ℕ, Acc machine.Step [n+5] := by
  rw [Cell.termination]
  exact forall_congr' fun _ => (equivalent (by simp [Tail])).symm

theorem limit (h : ∀ n : ℕ, Acc machine.Step [n+5]) :
    One.limit (global.mpr h) = ⨆ n, ((equivalent (by simp [Tail])).mp (h n)).rank :=
  Cell.limit (global.mpr h)

end Googology.Y.One.Level.Core
end
