import GoogologyProofs.Y.One.SpineRank

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal Triangle

theorem first : Indexed [1] 0 := by
  let x : Prime.State := ⟨units 0,by
    change Prime.Single [1]
    exact ⟨by decide,fun i l t => by simp at t;omega⟩⟩
  have a : Acc program.Step x.val := through_three (by change [1] ≤ [1,3];decide)
  exact ⟨x,rfl,a,Graft.base rfl a⟩

theorem two : Indexed [1,2] 1 := by
  have t := first.two (One.seed 0).property
  rwa [zero_add] at t

theorem seed_read (n : ℕ) : read [1,n+3] 1 = [1,n+2] :=
  one (w := [1]) (a := n+2) (seed_node n).std (by omega)

theorem increment (n) (a : Acc machine.Step [1,n+3]) {α}
    (h : Indexed [1,n+2] α) : Indexed [1,n+3] (α + cost a) :=
  cost_exact (seed_node n) a (by rw [seed_read];exact h)

theorem three : Acc machine.Step [1,3] := ((seed_equiv 0).mp three_accessible).2

theorem cost_three : cost three = type Zero.Native.Earlier := by
  have k : Indexed [1,3] (type Zero.Native.Earlier) :=
    ⟨Prime.seed 1,rfl,three_accessible,Prime.three_index⟩
  have e := (increment 0 three two).unique k
  have l : ω ≤ cost three := by
    by_contra! h
    obtain ⟨n,f⟩ := lt_omega0.mp h
    rw [f] at e
    have t : 1 + (n : O) < ω := by
      rw [← Nat.cast_one (R := O),← Nat.cast_add]
      exact natCast_lt_omega0 _
    exact t.not_ge ((omega0_lt_epsilon _).le.trans
      (Prime.epsilon_bound.trans_eq e.symm))
  rwa [one_add_of_omega0_le l] at e

def All := ∀ n : ℕ, Acc machine.Step [1,n+3]

def cumulative (a : All) : ℕ → O
  | 0 => 1
  | n+1 => cumulative a n + cost (a n)

theorem seed_index (a : All) (n : ℕ) : Indexed [1,n+2] (cumulative a n) := by
  induction n with
  | zero => exact two
  | succ n ih => exact increment n (a n) ih

theorem seed_rank (a : All) (wf : program.Terminates) (n : ℕ) :
    One.rank wf (One.seed n) = ω ^ cumulative a n := by
  let _ := ordered wf
  rw [One.exact_rank,← type_subrel]
  exact (seed_index a n).power (wf.apply (One.seed n)) rfl

theorem increasing (a : All) : StrictMono (cumulative a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (seed_index a n).lt (seed_index a (n+1))
    (show [1,n+2] < [1,n+3] from List.Lex.cons (.rel (Nat.lt_succ_self _)))

theorem terminates (a : All) : program.Terminates := global.mpr a

theorem limit (a : All) :
    One.limit (terminates a) = ⨆ n, cumulative a n := by
  have wf := terminates a
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ One.limit wf = ω ^ (⨆ n, cumulative a n)
  rw [Prime.fixed wf,One.limit_eq wf]
  have cont : ω ^ (⨆ n, cumulative a n) = ⨆ n, ω ^ cumulative a n :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [cont]
  exact congrArg iSup (funext (seed_rank a wf))

end Googology.Y.One.Spine
