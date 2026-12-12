import GoogologyProofs.Y.One.Return

noncomputable section
namespace Googology.Y.One.Return
open Triangle Ordinal

def top : Term := ⟨_,Period.five_standard⟩
def child (d : ℕ) : Term := ⟨_,.next Period.five_standard ⟨d,by decide,instruction_eq d⟩⟩

theorem step (d) : program.exec top d (child d) := ⟨by decide,instruction_eq d⟩

theorem increasing (d) : WordLt (child d) (child (d+1)) := by
  change branch d < branch (d+1)
  have h : branch (d+1) = branch d ++ [2^(d+1+1)] := by
    unfold branch
    rw [List.range_succ (n := d+1),List.map_append,List.append_assoc]
    rfl
  rw [h]
  have b : List.Lex (· < ·) ([] : List ℕ) [2^(d+1+1)] := .nil
  change List.Lex (· < ·) (branch d) (branch d ++ [2^(d+1+1)])
  simpa only [List.append_nil] using List.Lex.append_left _ b (branch d)

theorem cofinal {x : Term} (h : WordLt x top) : ∃ d, WordLt x (child d) := by
  obtain ⟨v,⟨d,e⟩,r⟩ := covers h
  obtain rfl := Offset.unique e (step d)
  refine ⟨d+1,?_⟩
  rcases r with rfl | lt
  · exact increasing d
  · exact lt_trans lt (increasing d)

theorem criterion : Acc program.Step top ↔ ∀ d, Acc program.Step (child (d+2)) := by
  refine ⟨fun a d => a.inv ⟨_,step _⟩,fun a => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (step d)]
  match d with
  | 0 => exact Period.through (by change [1,3,2] ≤ [1,3,2,4];decide)
  | 1 => exact Period.top_acc
  | d+2 => exact a d

theorem limit (b : Acc program.Step top) :
    before b = ⨆ d : ℕ, before (b.inv (show program.Step (child (d+2)) top from ⟨_,step _⟩)) := by
  let f (d) := before (b.inv (show program.Step (child (d+2)) top from ⟨_,step _⟩))
  apply le_antisymm
  · apply (Offset.rank_le b _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (step d)
    have lt : WordLt (child d) (child (d+2)) := lt_trans (increasing d) (increasing (d+1))
    exact (Offset.rank_lt _ (b.inv ⟨_,step (d+2)⟩) lt).trans_le (Ordinal.le_iSup f d)
  · exact Ordinal.iSup_le fun d => (Offset.rank_lt _ b (sound ⟨_,step (d+2)⟩)).le

end Googology.Y.One.Return
