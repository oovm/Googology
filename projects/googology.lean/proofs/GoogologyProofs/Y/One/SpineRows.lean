import GoogologyProofs.Y.One.SpineTrace

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal BM4

theorem realizes_cost {w : Word} (g : Node w) (a : Acc machine.Step w) :
    Realizes (costs a) :=
  fun _ e _ h => cost_exact (g.child e) (a.inv e) h

theorem three_prefix (n : ℕ) : read [1,3] n = (powerTerm n).val := by
  rw [seed_prefix 0]
  change geometric 2 n = Lift.branch n
  simp only [geometric,Lift.branch,funext Lift.double_eq]

theorem three_index (n : ℕ) :
    Indexed (read [1,3] (n+1+1)) (rowType (n+1)) := by
  rw [three_prefix]
  exact ⟨Prime.peak (n+1),rfl,First.power_acc _,Prime.peak_index _ (Nat.succ_pos _)⟩

theorem three_total (n : ℕ) : total (costs three) (n+1) = rowType (n+1) := by
  have base : Indexed (read [1,3] 1) 1 := by rw [seed_read 0];exact two
  have h := partial_sum (seed_node 0) (realizes_cost (seed_node 0) three) base (n+1)
  have l : (1 : O) < rowType (n+1) := by
    rw [← Prime.epsilon_height]
    exact one_lt_omega0.trans (omega0_lt_epsilon _)
  exact add_left_cancel ((h.unique (three_index n)).trans (Cuts.absorb l).symm)

theorem three_column (n : ℕ) :
    slots (costs three) n (digit [1,3] (n+1)-2) = rowType (n+1) := by
  have h := three_total n
  rw [total] at h
  cases n with
  | zero => simpa only [total,zero_add] using h
  | succ n =>
    rw [three_total] at h
    exact add_left_cancel (h.trans (Cuts.successive _).symm)

/-- The last summand alone realizes the complete row: its left endpoint
has a strictly smaller index, absorbed by the index of the right endpoint. -/
theorem three_peak (n : ℕ) :
    ∃ a : Acc machine.Step (geometric 2 (n+2)), cost a = rowType (n+1) := by
  let v := read [1,3] (n+1+1)
  have g := seed_node 0
  have t : 2 < digit [1,3] (n+1) := by
    rw [seed_digit 0]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < n+1+1 by omega)
  have e : machine.Step v [1,3] :=
    ⟨(n+1,digit [1,3] (n+1)),Nat.succ_pos _,t,le_rfl,next g.std g.active _⟩
  have u := g.child e
  have a := three.inv e
  have p := three_index n
  have b := ready_down p.ready (standard u.std u.active 1) (descends u.std u.active 1)
  let x : Prime.State := ⟨⟨_,b.choose⟩,u.single_read (Nat.succ_pos 0)⟩
  have i : Indexed (read v 1) (Prime.index x b.choose_spec) := ⟨x,rfl,_,rfl⟩
  have l := i.lt p (descends u.std u.active 1)
  have eq := (cost_exact u a i).unique p
  rw [← seed_prefix 0 (n+2)]
  exact ⟨a,add_left_cancel (eq.trans (Cuts.absorb l).symm)⟩

end Googology.Y.One.Spine
