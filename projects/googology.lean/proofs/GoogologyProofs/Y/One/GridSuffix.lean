import GoogologyProofs.Y.One.Suffix
import GoogologyProofs.Y.One.StackFrame

namespace Googology.Y.One.Grid
open Spine
open Graft (word)

theorem row0 (k : ℕ) : rectangle k 0 = geometric 3 k := by
  simp only [rectangle,flatten,Nat.zero_mul,Nat.add_zero,geometric]
  apply List.map_congr_left
  intro j h
  have l := List.mem_range.mp h
  rw [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,pascal]

theorem next_row (k d : ℕ) : rectangle k (d+1) = rectangle k d ++
    (List.range (k+1)).map (pascal (d+1)) := by
  let n := k+1
  have pos : 0 < n := Nat.succ_pos k
  change flatten n (d+1) pascal = flatten n d pascal ++ _
  unfold flatten
  rw [Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,List.map_map]
  apply congrArg ((List.range (n+d*n)).map (fun t => pascal (t/n) (t%n)) ++ ·)
  apply List.map_congr_left
  intro j h
  have l : j < n := List.mem_range.mp h
  simp only [Function.comp_apply,show n+d*n = n*(d+1) by rw [Nat.mul_succ n d,Nat.mul_comm n d,Nat.add_comm],
    Nat.mul_add_div pos,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

def rest (k : ℕ) : ℕ → Word
  | 0 => (List.range k).map fun j => pascal 1 (j+1)
  | d+1 => rest k d ++ (List.range (k+1)).map (pascal (d+2))

theorem cut (k d : ℕ) : rectangle k (d+1) = geometric 3 k ++ 2 :: rest k d := by
  induction d with
  | zero =>
    rw [next_row,row0,List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [rest,pascal];rfl
  | succ d ih =>
    rw [next_row,ih,rest,List.append_assoc,List.cons_append]

theorem large (i j : ℕ) : 2^i ≤ pascal i j := by
  cases i with
  | zero => rw [pascal,pow_zero];exact Nat.pow_pos (by decide)
  | succ i =>
    induction j with
    | zero => rw [pascal]
    | succ j ih =>
      rw [pascal]
      exact ih.trans (Nat.le_add_left _ _)

theorem tail (k d : ℕ) : Tail (rest k d) := by
  induction d with
  | zero =>
    intro x hx
    rw [rest] at hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    rw [pascal,pascal]
    exact lt_of_le_of_lt (large 1 j) (Nat.lt_add_of_pos_left (Nat.pow_pos (by decide)))
  | succ d ih =>
    rw [rest]
    refine List.forall_mem_append.mpr ⟨ih,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ((show 2 < 2^2 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))).trans_le (large _ _)

theorem base_eq (k : ℕ) : word (point k 0) = geometric 3 k := (point_eq _ _).trans (row0 k)

theorem split_eq (k d : ℕ) :
    word (point k (d+1)) = word (point k 0) ++ 2 :: rest k d := by
  rw [base_eq]
  exact (point_eq _ _).trans (cut k d)

theorem factor_iff (k d : ℕ) : Acc program.Step (point k (d+1)).val ↔
    Acc program.Step (point k 0).val ∧ Acc Suffix.machine.Step (rest k d) :=
  Suffix.split (tail k d) (split_eq k d)

theorem crossed (d : ℕ) : (point 1 d).val = Cross.child d := by
  obtain ⟨y,r,e⟩ := Countdown.four d
  rw [unique (point_run 1 d) r]
  exact Subtype.ext e

theorem one_ready : Acc program.Step (point 1 0).val := by
  rw [crossed]
  exact three_accessible

theorem crossing : Acc program.Step Cross.top ↔ ∀ d, Acc Suffix.machine.Step (rest 1 d) := by
  constructor
  · intro a d
    apply ((factor_iff 1 d).mp _).2
    rw [crossed]
    exact a.inv ⟨_,Cross.step _⟩
  · intro h
    apply Cross.criterion.mpr
    intro d
    rw [← crossed]
    exact (factor_iff 1 (d+1)).mpr ⟨one_ready,h _⟩

noncomputable section
open Ordinal Triangle

theorem index (k d : ℕ) (a : Acc program.Step (point k 0).val)
    (t : Acc Suffix.machine.Step (rest k d)) (b : Acc program.Step (point k (d+1)).val) :
    Prime.index (point k (d+1)) b = Prime.index (point k 0) a + ω ^ t.rank :=
  Suffix.index (tail k d) (split_eq k d) a t b

theorem one_rank : before one_ready = Double.H := by
  have e : (point 1 0).val = One.seed 1 := Subtype.ext (base_eq 1)
  exact (Stack.same (w := word (point 1 0)) (v := [1,3])
    ⟨_,one_ready⟩ ⟨_,three_accessible⟩ (congrArg Subtype.val e)).trans First.initial_type

theorem one_weight (d : ℕ) (t : Acc Suffix.machine.Step (rest 1 d)) :
    ∃ b : Acc program.Step (Cross.child (d+1)), before b = Double.H * Suffix.weight t.rank := by
  rw [← crossed,← one_rank]
  exact Suffix.factor (tail 1 d) t one_ready (split_eq 1 d)

theorem first_rest : rest 1 0 = [5] := by
  rw [rest,show List.range 1 = [0] by rfl,List.map_cons,List.map_nil]
  change [pascal 1 1] = [5]
  rw [pascal,pascal,pascal];decide

theorem second_rest : rest 1 1 = [5,4,9] := by
  rw [rest,first_rest,show List.range 2 = [0,1] by rfl,List.map_cons,List.map_cons,List.map_nil]
  change [5,pascal 2 0,pascal 2 1] = [5,4,9]
  rw [pascal,pascal,pascal,pascal,pascal,pascal];decide

theorem five_ready : Acc Suffix.machine.Step [5] := by
  have x : Acc program.Step (Cross.child 1) := Return.accessible
  rw [← crossed 1] at x
  have e : rest 1 0 = [5] := first_rest
  rw [← e]
  exact ((factor_iff 1 0).mp x).2

theorem five_height : five_ready.rank = Double.H := by
  have e : rest 1 0 = [5] := first_rest
  have a : Acc Suffix.machine.Step (rest 1 0) := e.symm ▸ five_ready
  have z := (one_weight 0 a).choose_spec
  have same : Double.H * Suffix.weight a.rank = Double.H * Double.H :=
    z.symm.trans Return.exact_rank
  have inj : Function.Injective (fun x : Ordinal.{0} => Double.H * x) :=
    (isNormal_mul_right Double.positive).strictMono.injective
  have eq : Suffix.weight a.rank = Double.H := inj same
  have fp : ω ^ Double.H = Double.H := Prime.zero_fixed
  have mono := (isNormal_opow one_lt_omega0).strictMono.injective
  have height : a.rank = Double.H := mono (show ω ^ a.rank = ω ^ Double.H from
    mono (show ω ^ (ω ^ a.rank) = ω ^ (ω ^ Double.H) by rw [fp,fp];exact eq))
  have move : ∀ {s t : Word}, s = t → ∀ u : Acc Suffix.machine.Step s,
      ∀ b : Acc Suffix.machine.Step t, u.rank = b.rank := by rintro s _ rfl _ _;rfl
  exact (move e a five_ready).symm.trans height

theorem second_iff : Acc program.Step (Cross.child 2) ↔ Acc Suffix.machine.Step [5,4,9] := by
  rw [← crossed 2,factor_iff,second_rest,and_iff_right one_ready]

theorem high_rest : Tail [5,4,8,9,7] := by
  rw [Tail];simp

theorem marker_ready : Acc Suffix.machine.Step [5,4,8,9,7] :=
  Suffix.accessible high_rest (z := Stack.seven) (p := Prime.seed 1) rfl Stack.seven_acc

theorem marker_height : marker_ready.rank = before Stack.seven_acc := by
  let M := before Stack.seven_acc
  have fp : ω ^ M = M := by
    have e := omega0_opow_epsilon M
    rw [show epsilon M = M from Stack.seven_fixed] at e
    exact e
  have g : Double.H < M := by
    have e := Offset.rank_lt three_accessible Stack.seven_acc
      (by change [1,3] < [1,3,2,5,4,8,9,7];decide)
    exact First.initial_type.symm.trans_lt e
  have e := Suffix.index high_rest (p := Prime.seed 1) (z := Stack.seven) rfl
    three_accessible marker_ready Stack.seven_acc
  have top : Prime.index Stack.seven Stack.seven_acc = M :=
    (isNormal_opow one_lt_omega0).strictMono.injective
      ((Prime.power Stack.seven Stack.seven_acc).symm.trans fp.symm)
  rw [top,Prime.three_index] at e
  have absorb : Double.H + M = M := by
    conv => lhs;rhs;rw [← fp]
    exact (Ordinal.add_omega0_opow (g.trans_eq fp.symm)).trans fp
  have same : ω ^ marker_ready.rank = M := by
    apply (add_right_injective Double.H)
    exact e.symm.trans absorb.symm
  exact (isNormal_opow one_lt_omega0).strictMono.injective (same.trans fp.symm)

theorem second_bound (a : Acc Suffix.machine.Step [5,4,9]) :
    before Stack.seven_acc < a.rank := by
  have e := Suffix.index (show Tail [5,4,9] by rw [Tail];simp)
    (p := Prime.seed 1) (z := point 1 2) (by rw [split_eq 1 1,second_rest,base_eq];rfl)
    three_accessible a (by rw [crossed];exact second_iff.mpr a)
  have b := Suffix.index high_rest (p := Prime.seed 1) (z := Stack.seven) rfl
    three_accessible marker_ready Stack.seven_acc
  have l : Prime.Earlier Stack.seven (point 1 2) := by
    change word Stack.seven < word (point 1 2)
    rw [split_eq 1 1,second_rest,base_eq];decide
  have lt := Prime.index_lt (x := Stack.seven) (y := point 1 2)
    Stack.seven_acc (by rw [crossed];exact second_iff.mpr a) l
  rw [b,e,marker_height] at lt
  exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp ((add_lt_add_iff_left _).mp lt)

end
end Googology.Y.One.Grid
