import GoogologyProofs.Y.One.SpineAlternatives

namespace Googology.Y.One.Spine

variable {w v p q : Word} {a b n d : ℕ}

/-- The two ends of a single digit interval lie on opposite sides of
the accessible initial segment. No global well-order is assumed. -/
structure Critical (w : Word) : Prop extends Node w where
  below : Ready (read w 1)
  fails : ¬Ready w

theorem ready_le (h : Ready w) (g : Standard v) (l : v ≤ w) : Ready v := by
  rcases l.eq_or_lt with rfl|lt
  · exact h
  · exact ready_down h g lt

theorem Critical.left (c : Critical (p ++ [a])) : Ready p := by
  have t := c.tip_large
  rw [tip_end] at t
  have g : Standard (p ++ [a-1+1]) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)];exact c.std
  have k := one g (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at k
  have r := c.below
  rw [k] at r
  have sub : p <+: p ++ [a-1] := ⟨_,rfl⟩
  exact ready_le r (prefix_standard r.choose sub) (prefix_le sub)

theorem Critical.gap (c : Critical (p ++ [a])) (s : Prime.Single p) :
    frontier p < a := by
  have h := c.tip_large
  rw [tip_end] at h
  exact lt_of_not_ge fun le => c.fails (((chain_iff s).mpr ⟨h.le,le⟩).ready c.left c.std)

theorem Critical.read_failure (c : Critical w) : ∃ j : ℕ, ¬Ready (read w (j+1)) := by
  by_contra! h
  apply c.fails
  apply (ready_iff c.std).mpr
  constructor
  rintro y ⟨k,_,e⟩
  have r := original c.std c.active e
  have lt := lt_of_eq_of_lt r.symm (rise c.std c.active (Nat.lt_succ_self _))
  exact (ready_iff y.property).mp (ready_down (h _) y.property lt)

theorem Critical.first_column (c : Critical w) :
    ∃ j : ℕ, 0 < j ∧ Ready (read w j) ∧ ¬Ready (read w (j+1)) := by
  classical
  let h := c.read_failure
  let j := Nat.find h
  have bad : ¬Ready (read w (j+1)) := Nat.find_spec h
  have pos : 0 < j := Nat.pos_of_ne_zero fun e => bad (by rw [e];exact c.below)
  refine ⟨j,pos,?_,bad⟩
  have prev : ¬¬Ready (read w (j-1+1)) := Nat.find_min h (show j-1 < j by omega)
  rwa [Nat.sub_add_cancel pos,not_not] at prev

theorem Critical.successor (c : Critical w) :
    ∃ j b : ℕ, machine.exec w (j,b) (read w j ++ [b]) ∧ Critical (read w j ++ [b]) := by
  classical
  obtain ⟨j,lo,old,bad⟩ := c.first_column
  rw [next c.std c.active] at bad
  have small (x : ℕ) (hx : 0 < x) (le : x ≤ digit w j) (fail : ¬Ready (read w j ++ [x])) :
      2 < x := by
    have std := contains c.std c.active hx le
    by_contra! bound
    rcases (show x = 1 ∨ x = 2 by omega) with rfl|rfl
    · exact fail (ready_one old)
    · exact fail (ready_two (c.single_read lo) old std)
  have h : ∃ x : ℕ, 0 < x ∧ ¬Ready (read w j ++ [x]) :=
    ⟨_,positive c.std c.active j,bad⟩
  let x := Nat.find h
  have hx : 0 < x ∧ ¬Ready (read w j ++ [x]) := Nat.find_spec h
  have le : x ≤ digit w j := Nat.find_min' h ⟨positive c.std c.active j,bad⟩
  have gt := small x hx.1 le hx.2
  have edge : machine.exec w (j,x) (read w j ++ [x]) := ⟨lo,gt,le,rfl⟩
  have node := c.child (show machine.Step (read w j ++ [x]) w from ⟨_,edge⟩)
  refine ⟨j,x,edge,node,?_,hx.2⟩
  have prev : Ready (read w j ++ [x-1]) :=
    Classical.byContradiction fun f => Nat.find_min h (show x-1 < x by omega) ⟨by omega,f⟩
  have eq : x-1+1 = x := by omega
  have g : Standard (read w j ++ [x-1+1]) := by rw [eq];exact node.std
  have k := one g (by omega)
  rw [eq] at k
  rwa [k]

theorem Critical.first_seed (fail : ¬program.Terminates) : ∃ n : ℕ, Critical [1,n+3] := by
  classical
  have h : ∃ n : ℕ, ¬Ready [1,n+3] := by
    by_contra! all
    exact fail (global.mpr fun n => of_ready (seed_node n) (all n))
  let n := Nat.find h
  refine ⟨n,seed_node n,?_,Nat.find_spec h⟩
  rw [seed_read]
  cases e : n with
  | zero => exact ⟨(One.seed 0).property,through_three (by change [1,2] ≤ [1,3];decide)⟩
  | succ k =>
    exact Classical.byContradiction fun f => Nat.find_min h (show k < n by omega) f

end Googology.Y.One.Spine
