import GoogologyProofs.Y.One.FanBand

noncomputable section
namespace Googology.Y.One.Fan
open Nest Ribbon Prime Graft Triangle Double Ordinal

theorem lower_to {w : Word} {b c : ℕ} (g : Standard (w ++ [c])) (p : 0 < b) (l : b ≤ c) :
    Standard (w ++ [b]) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact g
  | succ k ih =>
    apply ih
    have h : b+k-1+2 = b+(k+1) := by omega
    rw [show b+k = b+k-1+1 by omega]
    exact lower_last (w := w) (k := b+k-1) (by rw [h];exact g)

theorem standard : Standard [1,3,2,5,4,8,9] := by
  have g : Standard ([1,3,2,5,4,8] ++ [16]) := (Ray.node 2 2).property
  exact lower_to (b := 9) g (by decide) (by decide)

def top : Term := ⟨_,standard⟩
def primeHead : State := ⟨top,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 7 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

def row (d : ℕ) := body 1 0 (d+1)
def branch (d : ℕ) := [1,3] ++ block 0 (row d)

theorem eights (d) : copies [8] d = List.replicate (d+1) 8 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [copies,ih,List.replicate_succ];rfl

theorem form (d) : branch d = [1,3,2,5,4] ++ copies [8] d := by
  simp [branch,row,body,block,eights]

theorem branch_next (d) : branch (d+1) = branch d ++ [8] := by
  rw [form,form,copies_succ,List.append_assoc]

theorem exec (d) : raw.exec [1,3,2,5,4,8,9] d (branch d) := by
  refine ⟨by decide,?_⟩
  rw [form]
  exact Batch.repeat_eq (v := [8]) (k := 8)
    ⟨by decide,rfl,fun _ l h => by change _ < 1 at h;omega⟩ [1,3,2,5,4] d

def child (d : ℕ) : Term := ⟨_,.next standard ⟨d,exec d⟩⟩

def node (d : ℕ) : State := ⟨child d,large (legal standard) primeHead.property
  (n := 6) rfl (by decide) (exec d)⟩

theorem grow (d) : WordLt (child d) (child (d+1)) := by
  change branch d < branch (d+1)
  rw [branch_next]
  induction branch d with
  | nil => exact List.Lex.nil
  | cons x xs ih => exact List.Lex.cons ih

theorem has_rank (d) : Scope.Ranked (row d) := ranked (d+1)
def mark (d : ℕ) := (has_rank d).choose

theorem holds (d B) : Holds B (row d) (mark d) := (has_rank d).choose_spec B

theorem raw_rank (d) : ∃ a : Acc program.Step (child d),
    before a = H * weight (mark d) := by
  have f : Batch.Factor (block 0 (row d)) (weight (mark d)) := (holds d native).2 0
  obtain ⟨b,g⟩ := f (p := Prime.seed 1) (z := node d) three_accessible rfl
  exact ⟨b,g.trans (congrArg (· * weight (mark d)) First.initial_type)⟩

theorem child_acc (d) : Acc program.Step (child d) := (raw_rank d).choose

theorem accessible : Acc program.Step top := by
  constructor
  rintro y ⟨d,e⟩
  have g : program.exec top d (child d) := exec d
  rw [Offset.unique e g]
  exact child_acc d

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,8,9]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = top from Subtype.ext e];exact accessible

theorem rise (d) : mark d < mark (d+1) := by
  have h := Offset.rank_lt (child_acc d) (child_acc (d+1)) (grow d)
  have a : before (child_acc d) = H * weight (mark d) := (raw_rank d).choose_spec
  have b : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  rw [a,b] at h
  by_contra! bad
  exact (not_lt_of_ge ((isNormal_mul_right Double.positive).monotone (Zeta.mono bad))) h

theorem rank_child (d) : before (child_acc (d+1)) = weight (mark (d+1)) := by
  have h : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  exact h.trans (Band.absorb (lt_add_of_pos_right _ (lt_of_le_of_lt bot_le (rise d))))

def height : Ordinal.{0} := ⨆ d, weight (mark (d+1))

theorem exact_rank : before accessible = height := by
  apply le_antisymm
  · apply (Offset.rank_le accessible _).mpr
    rintro y ⟨d,e⟩
    have g : program.exec top d (child d) := exec d
    obtain rfl := Offset.unique e g
    exact (Offset.rank_lt _ (child_acc (d+1)) (grow d)).trans_le
      ((rank_child d).le.trans (Ordinal.le_iSup (fun i => weight (mark (i+1))) d))
  · exact Ordinal.iSup_le fun d => (rank_child d).ge.trans
      (Offset.rank_lt _ accessible (One.sound (show program.Step (child (d+1)) top from ⟨d+1,exec (d+1)⟩))).le

theorem omega_fixed : ω ^ height = height := by
  unfold height
  have h : ω ^ (⨆ d, weight (mark (d+1))) = ⨆ d, ω ^ weight (mark (d+1)) :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [weight,omega0_opow_epsilon] using h

theorem exact_index : index primeHead accessible = height := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (power primeHead accessible).symm.trans (exact_rank.trans omega_fixed.symm)

end Googology.Y.One.Fan
