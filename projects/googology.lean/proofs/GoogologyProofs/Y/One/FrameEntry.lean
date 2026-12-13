import GoogologyProofs.Y.One.FrameEpsilon
import GoogologyProofs.Y.One.ReturnVisits

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal

variable {p s : Word} {n : ℕ}

theorem suffix : vm 1 = Suffix.machine := rfl

theorem entry (h : Tail s) :
    Acc machine.Step (0,s) ↔ Acc Suffix.machine.Step s := equivalence h

theorem pair : Acc program.Step Cross.top ↔ Acc machine.Step (0,[5,5]) :=
  SharedRoot.pair.trans (entry (by simp [Tail])).symm

theorem seed (n : ℕ) : Acc program.Step (One.seed (n+1)) ↔ Acc machine.Step (0,[n+5]) :=
  (SumRow.iff_seed n).symm.trans (entry (by simp [Tail])).symm

theorem global : program.Terminates ↔ ∀ n : ℕ, Acc machine.Step (0,[n+5]) := by
  rw [Cell.termination]
  exact forall_congr' fun _ => (entry (by simp [Tail])).symm

theorem limit (h : ∀ n : ℕ, Acc machine.Step (0,[n+5])) :
    One.limit (global.mpr h) = ⨆ n, (restore (by simp [Above]) (h n)).rank :=
  Cell.limit (global.mpr h)

theorem append_after (hp : Above (n+1) p) (hs : Above (n+2) s)
    (a : Acc (vm (n+1)).Step (p ++ (n+3) :: s)) :
    ∃ b : Acc (vm (n+1)).Step (p ++ (n+3) :: (s ++ [n+4])),
      b.rank = ((split hp hs).mp a).1.rank + ω ^ Order.succ ((split hp hs).mp a).2.rank := by
  obtain ⟨left,right⟩ := (split hp hs).mp a
  obtain ⟨b,r⟩ := returned right
  have g : Above (n+2) (s ++ [n+4]) := List.forall_mem_append.mpr ⟨hs,by simp⟩
  obtain ⟨c,e⟩ := price g b p hp left
  exact ⟨c,by rw [e,r]⟩

/-- The first n+4 can require an unbounded family of children. Once
it is accessible, adding any finite number of copies is free for Acc. -/
theorem repeat_iff (h : Above (n+1) s) (k : ℕ) :
    Acc (vm (n+1)).Step (s ++ List.replicate (k+1) (n+4)) ↔
      Acc (vm (n+1)).Step (s ++ [n+4]) := by
  constructor
  · rw [List.replicate_succ,← List.singleton_append,← List.append_assoc]
    intro b
    apply caller _ b
    intro x e
    rw [List.append_assoc] at e
    rcases List.mem_append.mp e with m|m
    · exact h x m
    rcases List.mem_append.mp m with m|m
    · rw [List.mem_singleton.mp m];omega
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m;omega
  · intro a
    rcases alternatives h with g|⟨p,t,rfl,hp,ht⟩
    · exact repeats g a k
    induction k with
    | zero => exact a
    | succ k ih =>
      have u : Above (n+2) (t ++ List.replicate (k+1) (n+4)) := by
        intro x e
        rcases List.mem_append.mp e with m|m
        · exact ht x m
        · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m;omega
      rw [List.append_assoc,List.cons_append] at ih
      rw [List.replicate_succ',← List.append_assoc,List.append_assoc p,List.cons_append,
        List.append_assoc p,List.cons_append]
      exact (append_after hp u ih).choose

theorem five_four : Acc (vm 1).Step [5,4] :=
  Suffix.accessible (by simp [Tail]) (p := Prime.seed 1) (z := Ladder.top) rfl Tower.accessible

theorem shifted_five (i : ℕ) : Acc (vm (i+1)).Step [i+5] := by
  have a := (promotion (n := 0) (s := [5]) (by simp [Above])).mp five_four i
  simpa [Nest.up,Nat.add_comm] using a

theorem all_fours (i k : ℕ) :
    Acc machine.Step (i,(i+5) :: List.replicate k (i+4)) := by
  apply compile
  cases k with
  | zero => exact shifted_five _
  | succ k =>
    have a := shifted (n := 0) (s := [5]) (by simp [Above]) five_four i
    have c : Acc (vm (i+1)).Step ([i+5] ++ [i+4]) := by
      simpa [Nest.up,Nat.add_comm] using a
    exact (repeat_iff (n := i) (s := [i+5]) (by simp [Above]) k).mpr c

end Googology.Y.One.Level
end
