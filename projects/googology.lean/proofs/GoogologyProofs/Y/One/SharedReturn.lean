import GoogologyProofs.Y.One.SharedRows

namespace Googology.Y.One.SharedRoot
open Spine
open Graft (word)

theorem replicate (a d : ℕ) : Prime.copies [a] d = List.replicate (d+1) a := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Prime.copies_succ,ih,List.replicate_succ' (n := d+1)]

theorem standard : Standard [1,3,4] := by
  have h : Standard [1,3,9] := .next (One.seed 2).property ⟨2,by decide,seed_instruction 2 2⟩
  exact Fan.lower_to (w := [1,3]) (c := 9) h (by decide) (by decide)

theorem native (d : ℕ) : instruction [1,3,4] d = some (threes (d+1)) := by
  have h := plain_output (a := 3) (t := []) (by decide) (by simp) [1] d
  rw [replicate] at h
  exact h

theorem target (d : ℕ) : Suffix.machine.exec [5,6] d (fives (d+1)) := by
  have h := SumRow.copies [] 5 d (by decide)
  rw [replicate] at h
  exact h

theorem generated (w : ℕ) : Standard (threes w) := by
  cases w with
  | zero => exact prefix_standard standard ⟨[3,4],rfl⟩
  | succ w => exact .next standard ⟨w,by decide,native w⟩

def block (w : ℕ) : Prime.State := ⟨⟨_,generated w⟩,by
  refine ⟨by simp [threes],?_⟩
  intro i p l
  cases i with
  | zero => omega
  | succ i =>
    have b : i < w := by simpa [threes] using l
    simp [threes,initial,b]⟩

theorem tail (w : ℕ) : Tail (fives w) := by simp [Tail,fives]

theorem step (w d : ℕ) : ∃ t, Tail t ∧
    Suffix.machine.exec (fives (w+1)) d t ∧
    instruction (threes (w+1)) (d+1) = some (threes w ++ 2 :: t) := by
  have big : 3 < tip (fives (w+1)) := by rw [fives,List.replicate_succ',tip_end];decide
  obtain ⟨t,g,r,_⟩ := Suffix.exposed (tail _) big d
  have eq : rows 1 (w+1) d = 2 :: t := (List.cons.inj
    (Option.some.inj ((five w d).symm.trans r))).2
  exact ⟨t,g,.inr ⟨big,r⟩,by rw [three,shift,eq]⟩

noncomputable def part (w d : ℕ) := (step w d).choose
theorem part_tail (w d) : Tail (part w d) := (step w d).choose_spec.1
theorem part_exec (w d) : Suffix.machine.exec (fives (w+1)) d (part w d) :=
  (step w d).choose_spec.2.1

theorem unique {s t : Word} {d : ℕ} (g : 3 < tip s) (e : Suffix.machine.exec s d t)
    {v} (f : Suffix.machine.exec s d v) : t = v := by
  have run {u} (r : Suffix.machine.exec s d u) :
      instruction (1 :: 2 :: s) d = some (1 :: 2 :: u) := by
    rcases r with ⟨eq,_⟩|⟨_,eq⟩
    · rw [eq,tip_end] at g;omega
    · exact eq
  exact (List.cons.inj (List.cons.inj (Option.some.inj ((run e).symm.trans (run f)))).2).2

theorem high (w : ℕ) : 3 < tip (fives (w+1)) := by
  rw [fives,List.replicate_succ',tip_end];decide

theorem pop (w) : Suffix.machine.Step (fives w) (fives (w+1)) := by
  refine ⟨0,.inr ⟨high _,?_⟩⟩
  rw [One.zero (tail _).legal (by simp),fives,List.replicate_succ',
    show 1 :: 2 :: (List.replicate w 5 ++ [5]) = (1 :: 2 :: fives w) ++ [5] from rfl,
    List.dropLast_concat]

noncomputable def child (w d : ℕ) : Prime.State :=
  ⟨⟨_,.next (generated (w+1)) ⟨d+1,by simp [threes],(step w d).choose_spec.2.2⟩⟩,
    (part_tail w d).single (block w).property⟩

theorem positive (w d) : program.exec (block (w+1)).val (d+1) (child w d).val :=
  ⟨by simp [block,threes],(step w d).choose_spec.2.2⟩

theorem zero (w) : program.exec (block (w+1)).val 0 (block w).val := by
  refine ⟨by simp [block,threes],?_⟩
  change instruction (threes (w+1)) 0 = some (threes w)
  rw [One.zero (legal (generated _)) (by simp [threes])]
  rw [show threes (w+1) = threes w ++ [3] by simp [threes,List.replicate_succ'],
    List.dropLast_concat]

theorem split (w d) : Acc program.Step (child w d).val ↔
    Acc program.Step (block w).val ∧ Acc Suffix.machine.Step (part w d) :=
  Suffix.split (part_tail w d) (p := block w) (z := child w d) rfl

theorem returns (w) : Acc program.Step (block w).val ↔ Acc Suffix.machine.Step (fives w) := by
  induction w with
  | zero => exact iff_of_true (through_three (by change [1] ≤ [1,3];decide)) SumRow.empty
  | succ w ih =>
    constructor
    · intro a
      constructor
      rintro t ⟨d,e⟩
      rw [unique (high w) e (part_exec w d)]
      exact ((split w d).mp (a.inv ⟨d+1,positive w d⟩)).2
    · intro b
      have p := ih.mpr (b.inv (pop w))
      constructor
      rintro y ⟨d,e⟩
      cases d with
      | zero => rw [Offset.unique e (zero w)];exact p
      | succ d =>
        rw [Offset.unique e (positive w d)]
        exact (split w d).mpr ⟨p,b.inv ⟨d,part_exec w d⟩⟩

def top : Prime.State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 3 at l
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide⟩

theorem call (d) : program.exec top.val d (block (d+1)).val := ⟨by decide,native d⟩

theorem resume : Acc program.Step top.val ↔ Acc Suffix.machine.Step [5,6] := by
  constructor
  · intro a
    constructor
    rintro t ⟨d,e⟩
    rw [unique (by decide) e (target d)]
    exact (returns _).mp (a.inv ⟨d,call d⟩)
  · intro b
    constructor
    rintro y ⟨d,e⟩
    rw [Offset.unique e (call d)]
    exact (returns _).mpr (b.inv ⟨d,target d⟩)

theorem pair : Acc program.Step Cross.top ↔ Acc Suffix.machine.Step [5,5] := returns 2

end Googology.Y.One.SharedRoot
