import GoogologyProofs.Y.One.SpineTrace

namespace Googology.Y.One.Stack
open Spine

/-- Select a newly pushed cell, retaining its actual left context.
Index zero selects the first new cell. Popping without a push has no call. -/
def calls : VM Word ℕ where
  exec w j v := Active w ∧ v = read w (j+1)

variable {w p v : Word} {b d : ℕ}

/-- Every call can be exposed by one expansion followed by zero or
more pops. In particular this simulation uses a nonempty native path. -/
def expose : calls.Descent program.Steps where
  holds w x := w = x.val
  lower := by
    rintro _ _ x rfl ⟨j,h,rfl⟩
    refine ⟨⟨_,standard x.property h (j+1)⟩,?_,rfl⟩
    rw [paths]
    exact descends x.property h _

/-- Suspended blocks to the left cannot change the active block's reads. -/
theorem read_append (g : Standard (p ++ w)) (s : Standard w) (ne : w ≠ []) (j : ℕ) :
    read (p ++ w) j = p ++ read w j := by
  obtain ⟨z,e⟩ := progress (legal s) ne j
  have eq := (Offset.append_exec (legal g) (legal s) e).2
  have len : (p ++ w).length-1+j = p.length+(w.length-1+j) := by
    have := List.length_pos_iff.mpr ne
    rw [List.length_append];omega
  unfold Spine.read
  rw [len,eq,e.2,Option.getD_some,Option.getD_some,List.take_length_add_append]

private theorem in_copy (ne : v ≠ []) (pre : v <+: Prime.copies w d) :
    ∃ u t : Word, v = u ++ t ∧ t ≠ [] ∧ t <+: w := by
  induction d generalizing v with
  | zero => exact ⟨[],v,rfl,ne,pre⟩
  | succ d ih =>
    change v <+: w ++ Prime.copies w d at pre
    rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append w (Prime.copies w d)) with h|h
    · exact ⟨[],v,rfl,ne,h⟩
    obtain ⟨r,rfl⟩ := h
    by_cases z : r = []
    · subst r
      rw [List.append_nil] at ne ⊢
      exact ⟨[],w,rfl,ne,List.prefix_rfl⟩
    obtain ⟨u,t,e,l,b⟩ := ih z ((List.prefix_append_right_inj w).mp pre)
    exact ⟨w ++ u,t,by rw [e,List.append_assoc],l,b⟩

/-- Project a call to its last single block. A large tip preserves
one block; a tip of two re-enters a prefix of the block it copies. -/
def current : calls.Descent Prime.Earlier where
  holds w x := Standard w ∧ ∃ p, w = p ++ x.val.val
  lower := by
    rintro _ _ x ⟨g,p,rfl⟩ ⟨j,h,rfl⟩
    have s := x.val.property
    have ne := x.property.1
    have len := List.length_pos_iff.mpr ne
    have live : Active x.val.val := by
      unfold Active at h ⊢
      rw [List.length_append,show p.length + x.val.val.length - 1 =
        p.length + (x.val.val.length - 1) by omega] at h
      simpa [initial,List.getElem?_append_right] using h
    have std := standard g h (j+1)
    rw [read_append g s ne] at std ⊢
    by_cases high : High x.val.val
    · have node : Node x.val.val := ⟨s,x.property,high⟩
      exact ⟨⟨⟨_,standard s live (j+1)⟩,node.single_read (Nat.succ_pos j)⟩,
        descends s live _,std,p,rfl⟩
    let n := x.val.val.length-1
    have l : x.val.val.length = n+1 := by unfold n;omega
    have pos : 0 < n := by
      by_contra! z
      have u : (initial x.val.val).value n = 1 := by
        simp [initial,show n = 0 by omega,← List.head?_eq_getElem?,(legal s).2.resolve_left ne]
      exact (lt_irrefl 1) ((show 1 < (initial x.val.val).value n from live).trans_eq u)
    have two : (initial x.val.val).value n = 2 := by
      unfold Active at live
      unfold High at high
      unfold n;omega
    obtain ⟨z,e,pre,sz⟩ := observed s live (j+1)
    rw [Option.some.inj (e.2.symm.trans (Prime.two (legal s) x.property l two (j+1)))] at pre
    obtain ⟨u,t,eq,tn,sub⟩ := in_copy (List.length_pos_iff.mp (by omega)) pre
    have sg := prefix_standard s (sub.trans (List.dropLast_prefix _))
    have one := single_prefix (Prime.single_drop x.property l pos) tn sub
    have lt := step_lt (legal s) (show raw.Step x.val.val.dropLast x.val.val from
      ⟨0,ne,One.zero (legal s) ne⟩)
    exact ⟨⟨⟨_,sg⟩,one⟩,lt_of_le_of_lt (prefix_le sub) lt,std,p ++ u,by rw [eq,List.append_assoc]⟩

/-- Lowering the selected digit is already a sequence of first-cell calls. -/
theorem lower (g : Standard (p ++ [d])) (pos : 0 < b) (lt : b < d) :
    calls.Steps (p ++ [b]) (p ++ [d]) := by
  induction lt with
  | refl =>
    exact .single ⟨0,by simp [Active,initial,pos],(one g pos).symm⟩
  | @step k bk ih =>
    have kp : 0 < k := Nat.lt_trans pos bk
    exact (ih (Fan.lower_to g kp (Nat.le_succ k))).tail
      ⟨0,by simp [Active,initial,kp],(one g kp).symm⟩

private theorem pop (g : Standard w) (ne : w ≠ []) (h : ¬Active w) (d : ℕ) :
    instruction w d = some w.dropLast := by
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr ne;omega
  have pos := (anchored (legal g) len).pos (w.length-1) le_rfl
  unfold Active at h
  have unit : (initial w).value (w.length-1) = 1 := by omega
  unfold instruction
  exact ite_eq_left unit

/-- Induct on the call tree, then on the finite number of cells pushed
by this instruction. The old prefix is the continuation of the caller. -/
theorem returns (g : Standard w) (a : Acc calls.Step w) (base : Ready w.dropLast) :
    Ready w := by
  induction a with
  | intro w _ ih =>
    apply (ready_iff g).mpr
    constructor
    rintro y ⟨d,ne,e⟩
    apply (ready_iff y.property).mp
    change w ≠ [] at ne
    by_cases active : Active w
    · have all (j : ℕ) : Ready (read w j) := by
        induction j with
        | zero => rwa [Spine.zero g active]
        | succ j prev =>
          apply ih _ ⟨j,active,rfl⟩ (standard g active (j+1))
          rwa [next g active,List.dropLast_concat]
      rw [← original g active e]
      exact all _
    rw [Option.some.inj (e.symm.trans (pop g ne active d))]
    exact base

theorem split (g : Standard w) :
    Ready w ↔ Ready w.dropLast ∧ Acc calls.Step w := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => returns g h.2 h.1⟩
  · by_cases ne : w = []
    · simpa [ne] using h
    have step : raw.Step w.dropLast w := ⟨0,ne,One.zero (legal g) ne⟩
    exact ready_down h (.next g step) (step_lt (legal g) step)
  · exact expose.accessible ((ready_iff g).mp h).transGen (s := w) (a := ⟨w,g⟩) rfl

theorem at_seed (n : ℕ) :
    Acc program.Step (One.seed n) ↔ Acc calls.Step [1,n+2] := by
  rw [← ready_iff (One.seed n).property,split (One.seed n).property]
  exact and_iff_right (show Ready [1] from ⟨(Triangle.units 0).property,through_three (by
    change [1] ≤ [1,3];decide)⟩)

theorem termination : program.Terminates ↔ ∀ n, Acc calls.Step [1,n+2] :=
  seed_test.trans (forall_congr' at_seed)

theorem children (k : ℕ) (v : Word) :
    calls.Step v [1,k+3] ↔ ∃ j : ℕ, v = geometric (k+2) (j+1) := by
  simp only [VM.Step,calls,(seed_node k).active,true_and,seed_prefix]

theorem four : Acc program.Step (One.seed 2) ↔
    ∀ j : ℕ, Acc calls.Step (geometric 3 (j+1)) := by
  rw [at_seed]
  constructor
  · exact fun a j => a.inv ((children 1 _).mpr ⟨j,rfl⟩)
  · intro all
    constructor
    intro v e
    obtain ⟨j,rfl⟩ := (children 1 v).mp e
    exact all j

theorem certify {L : Type*} {lt : L → L → Prop} (D : calls.Descent lt)
    (start : ∀ n : ℕ, ∃ a, Acc lt a ∧ D.holds [1,n+2] a) : program.Terminates := by
  apply termination.mpr
  intro n
  obtain ⟨a,h,rep⟩ := start n
  exact D.accessible h rep

noncomputable section
open Ordinal Triangle

/-- Native initial segment at a word already known to terminate. -/
def native (s : Ready w) : O := before ((ready_iff s.choose).mp s)

theorem same (s : Ready w) (t : Ready v) (h : w = v) : native s = native t := by
  subst v
  rfl

theorem height_le (a : Acc calls.Step w) (s : Ready w) : a.rank ≤ native s := by
  induction a with
  | intro w _ ih =>
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨v,j,h,rfl⟩
    have l := descends s.choose h (j+1)
    have t := ready_down s (standard s.choose h (j+1)) l
    exact Order.succ_le_iff.mpr ((ih _ ⟨j,h,rfl⟩ t).trans_lt
      (Offset.rank_lt ((ready_iff t.choose).mp t) ((ready_iff s.choose).mp s) l))

/-- One pending cell of height α costs at most ω^α above its continuation.
All finite pushes fit strictly inside that bound, in their original order. -/
theorem native_le (a : Acc calls.Step w) (s : Ready w) (base : Ready w.dropLast) :
    native s ≤ native base + ω ^ a.rank := by
  induction a with
  | intro w prev ih =>
    have a : Acc calls.Step w := .intro w prev
    apply (Offset.rank_le ((ready_iff s.choose).mp s) _).mpr
    rintro y ⟨d,ne,e⟩
    have out : Ready y.val := ⟨y.property,((ready_iff s.choose).mp s).inv ⟨d,ne,e⟩⟩
    change native out < native base + ω ^ a.rank
    by_cases h : Active w
    · have ok (j) := ready_down s (standard s.choose h j) (descends s.choose h j)
      have bound (j : ℕ) : ∃ β < ω ^ a.rank, native (ok j) ≤ native base + β := by
        induction j with
        | zero =>
          exact ⟨0,opow_pos _ omega0_pos,by rw [add_zero,same (ok 0) base (Spine.zero s.choose h)]⟩
        | succ j hj =>
          obtain ⟨β,lt,le⟩ := hj
          have call : calls.Step (read w (j+1)) w := ⟨j,h,rfl⟩
          have drop : (read w (j+1)).dropLast = read w j := by
            rw [next s.choose h,List.dropLast_concat]
          have pre : Ready (read w (j+1)).dropLast := drop.symm ▸ ok j
          have step := ih _ call (ok (j+1)) pre
          rw [same pre (ok j) drop] at step
          have low := (isNormal_opow one_lt_omega0).strictMono (a.rank_lt_of_rel call)
          refine ⟨β + ω ^ (a.inv call).rank,isPrincipal_add_omega0_opow _ lt low,?_⟩
          rw [← add_assoc]
          exact step.trans (add_le_add_left le _)
      obtain ⟨β,lt,le⟩ := bound (y.val.length - (w.length-1))
      rw [same _ out (original s.choose h e)] at le
      exact le.trans_lt ((add_lt_add_iff_left _).mpr lt)
    · have eq : y.val = w.dropLast := Option.some.inj (e.symm.trans (pop s.choose ne h d))
      rw [same out base eq]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)

/-- If a word has principal rank, the call must reach its exponent. -/
theorem exponent_le (a : Acc calls.Step w) (s : Ready w) (ne : w ≠ [])
    {α : O} (eq : native s = ω ^ α) : α ≤ a.rank := by
  have base := ((split s.choose).mp s).1
  have step : raw.Step w.dropLast w := ⟨0,ne,One.zero (legal s.choose) ne⟩
  have lt : native base < ω ^ α := (Offset.rank_lt ((ready_iff base.choose).mp base)
    ((ready_iff s.choose).mp s) (step_lt (legal s.choose) step)).trans_eq eq
  by_contra! bad
  exact (isPrincipal_add_omega0_opow α lt ((isNormal_opow one_lt_omega0).strictMono bad)).not_ge
    (eq.ge.trans (native_le a s base))

/-- A single block has exactly the exponent of the native rank as
its call height. No well-foundedness beyond this word is used. -/
theorem single_height (x : Prime.State) (a : Acc program.Step x.val)
    (c : Acc calls.Step x.val.val) : c.rank = Prime.index x a := by
  have upper {w : Word} (u : Acc calls.Step w) (y : Prime.State)
      (h : current.holds w y) (b : Acc program.Step y.val) : u.rank ≤ Prime.index y b := by
    induction u generalizing y with
    | intro w _ ih =>
      rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,e⟩
      obtain ⟨z,lt,rep⟩ := current.lower h e
      have g : Acc program.Step z.val := accessible_of_path (by rw [paths];exact lt) b
      exact Order.succ_le_iff.mpr ((ih t e z rep g).trans_lt (Prime.index_lt g b lt))
  exact le_antisymm (upper c x ⟨x.val.property,[],rfl⟩ a)
    (exponent_le c ⟨x.val.property,a⟩ x.property.1 (Prime.power x a))

theorem three_height :
    ((at_seed 1).mp three_accessible).rank = type Zero.Native.Earlier := by
  have s : Ready [1,3] := ⟨(One.seed 1).property,three_accessible⟩
  have eq : native s = type Zero.Native.Earlier := First.initial_type
  exact le_antisymm ((height_le _ s).trans_eq eq)
    (exponent_le _ s (by decide) (eq.trans Prime.zero_fixed.symm))

/-- Appending 2 just repeats a complete block. At 3 even the smallest
crossing already has to dominate the calibrated block below it. -/
theorem jump :
    (∃ a : Acc calls.Step [1,3,2], a.rank = type Zero.Native.Earlier + 1) ∧
    ∀ k : ℕ, 3 ≤ k → Standard [1,3,k] → ∀ a : Acc calls.Step [1,3,k], Fan.height < a.rank := by
  constructor
  · let x : Prime.State := ⟨Repeat.boundary 1,single_append (Prime.seed 1).property
      (show 1 < 2 by decide)⟩
    have b := Repeat.accessible three_accessible
    have c := ((split (Repeat.standard 1)).mp ⟨_,b⟩).2
    refine ⟨c,(single_height x b c).trans ?_⟩
    apply (isNormal_opow one_lt_omega0).strictMono.injective
    change ω ^ Prime.index x b = ω ^ (type Zero.Native.Earlier + 1)
    rw [← Prime.power x b,opow_add_one,Prime.zero_fixed]
    exact Repeat.three
  · intro k pos g a
    let x : Prime.State := ⟨⟨_,g⟩,single_append (Prime.seed 1).property
      (show 1 < k by omega)⟩
    have base : Ready [1,3] := ⟨(One.seed 1).property,three_accessible⟩
    have b := (ready_iff g).mp (returns g a base)
    exact Fan.exact_index.symm.trans_lt ((Prime.index_lt (x := Fan.primeHead) (y := x)
      Fan.accessible b (by
        change [1,3,2,5,4,8,9] < [1,3,k]
        exact List.Lex.cons (List.Lex.cons (List.Lex.rel pos)))).trans_eq
        (single_height x b a).symm)

theorem nine_height (a : Acc calls.Step [1,3,9]) : Fan.height < a.rank :=
  jump.2 9 (by decide) (.next (One.seed 2).property ⟨2,by decide,seed_instruction 2 2⟩) a

/-- Even noncanonical witnesses must pay for the second child of [1,4]. -/
theorem nine_certificate {L : Type} {lt : L → L → Prop} (D : calls.Descent lt)
    {x : L} (a : Acc lt x) (h : D.holds [1,3,9] x) : Fan.height < a.rank :=
  (nine_height (D.accessible a h)).trans_le (D.rank_le a h)

/-- The supremum of the call heights is the full order type, even
though an individual call need not have the rank of the whole stack. -/
theorem limit (wf : program.Terminates) :
    One.limit wf = ⨆ n, ((at_seed n).mp (wf.apply (One.seed n))).rank := by
  let _ := ordered wf
  let f := fun n => ((at_seed n).mp (wf.apply (One.seed n))).rank
  have eq (n) : One.rank wf (One.seed n) = ω ^ f n := by
    rw [One.exact_rank,← type_subrel]
    have h : f n = Prime.index (Prime.seed n) (wf.apply (One.seed n)) :=
      single_height (Prime.seed n) (wf.apply (One.seed n)) _
    rw [h]
    exact Prime.power (Prime.seed n) (wf.apply (One.seed n))
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ One.limit wf = ω ^ (⨆ n, f n)
  rw [Prime.fixed wf,One.limit_eq]
  exact (congrArg iSup (funext eq)).trans
    ((isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup
      (show BddAbove (Set.range f) from bddAbove_of_small)).symm

end

end Googology.Y.One.Stack
