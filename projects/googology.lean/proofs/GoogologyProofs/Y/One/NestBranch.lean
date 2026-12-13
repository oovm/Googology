import GoogologyProofs.Y.One.NestDerive

noncomputable section
namespace Googology.Y.One.Nest
open Prime Graft Triangle Ordinal Ribbon

def payload : ℕ → Word
  | 0 => [1]
  | d+1 => [1] ++ block 0 (payload d)

def arg : ℕ → Ordinal.{0}
  | 0 => 1
  | d+1 => weight (arg d)

theorem extend_triple (d) : Ribbon.moved 0 (Stride.triple d) = Stride.triple (d+1) := by
  simp [Ribbon.moved,Stride.triple];omega

theorem append (d) : payload (d+1) = payload d ++ Stride.triple d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    conv => lhs;rw [payload,ih,Ribbon.join,extend_triple]
    rw [← List.append_assoc];rfl

theorem branch (d) : Stride.branch d = [1,3] ++ block 0 (payload d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Stride.branch,ih,append,Ribbon.join,extend_triple,List.append_assoc]

theorem realize (d) (B : Base) : Holds B (payload d) (arg d) := by
  induction d generalizing B with
  | zero => simpa only [payload,arg,List.nil_append,zero_add] using one B (start B)
  | succ d ih =>
    have a : Times B (block 0 (payload d)) (weight (arg d)) := (ih (derived B)).2 0
    have r : Batch.Rooted [1] 1 := ⟨by decide,rfl,by intro i l h;change i < 1 at h;omega⟩
    simpa only [payload,arg,List.nil_append,zero_add,one_mul] using a r (one B) (start B)

theorem pos (d) : 0 < arg d := by
  cases d with
  | zero => exact zero_lt_one
  | succ d => exact zero_lt_one.trans (Band.high _)

def head : State := ⟨Stride.top,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

def node (d : ℕ) : State := ⟨Stride.child d,large (legal Stride.standard) head.property
    (n := 5) rfl (by decide) (Stride.step d)⟩

theorem ranks (d : ℕ) : ∃ a : Acc program.Step (Stride.child d), before a = arg (d+1) := by
  have f : Tower.Acts 0 (block 0 (payload d)) (weight (arg d)) := (realize d native).2 0
  exact Band.apply_factor (z := node d) f (lt_add_of_pos_right _ (pos d)) (branch d)

theorem accessible : Acc program.Step Stride.top :=
  Stride.criterion.mpr fun d => (ranks (d+1)).choose

def ceiling : Ordinal.{0} := ⨆ d, arg (d+1)

theorem exact_rank : before accessible = ceiling := by
  rw [Stride.limit]
  exact congrArg iSup (funext fun d => (ranks d).choose_spec)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,6]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = Stride.top from Subtype.ext e];exact accessible

end Googology.Y.One.Nest
