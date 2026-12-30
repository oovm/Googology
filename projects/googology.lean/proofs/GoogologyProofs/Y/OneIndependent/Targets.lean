import GoogologyProofs.Y.OneIndependent.Prefix

/-!
Y1 到 Y2/Y3/Y4 的自有归约，以及全部合法词字典序非良序的正式负向定理。
本文件不包含 Y1 的证明；Y1 由 P5 的自有见证收口提供。
-/

namespace GoogologyProofs.Y.OneIndependent

open Googology
open Googology.Sequence
open Googology.Y.One

private theorem wellFounded_no_chain {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) (f : ℕ → α) (step : ∀ n, r (f (n + 1)) (f n)) : False := by
  have aux : ∀ x, Acc r x → ∀ n, f n = x → False := by
    intro x acc
    induction acc with
    | intro x _ ih =>
      intro n hn
      exact ih (f (n + 1)) (hn ▸ step n) (n + 1) rfl
  exact aux (f 0) (wf.apply (f 0)) 0 rfl

private theorem transGen_to_subtype {a b : List ℕ} (hb : Legal b)
    (h : Relation.TransGen raw.Step a b) :
    ∀ (ha : Legal a), Relation.TransGen LegalStep ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h using Relation.TransGen.head_induction_on with
  | @single x e =>
    intro hx
    exact .single e
  | @head x c e rest ih =>
    intro hx
    have hc : Legal c := reach_legal hb rest.to_reflTransGen
    let xw : LegalWord := ⟨x, hx⟩
    let cw : LegalWord := ⟨c, hc⟩
    have e' : LegalStep xw cw := e
    exact Relation.TransGen.head (a := xw) (b := cw) (c := ⟨b, hb⟩) e' (ih hc)

theorem desc_wellFounded_of_y1 (h : Y1) (x : LegalWord) :
    WellFounded (DescLt (x := x)) := by
  have hbase : WellFounded (fun a b : Desc x => Relation.TransGen LegalStep a.val b.val) :=
    InvImage.wf (fun a : Desc x => a.val) h.transGen
  refine Subrelation.wf (r := fun a b : Desc x => Relation.TransGen LegalStep a.val b.val) ?_ hbase
  intro a b hab
  have htr : Relation.TransGen raw.Step a.val.val b.val.val :=
    (desc_lt_iff_transGen (x := x) (a := a) (b := b)).mp hab
  simpa using transGen_to_subtype b.val.property htr a.val.property

theorem desc_trichotomous (x : LegalWord) : ∀ a b : Desc x,
    DescLt a b ∨ a = b ∨ DescLt b a := by
  intro a b
  by_cases h : DescLt a b
  · exact .inl h
  by_cases h' : DescLt b a
  · exact .inr (.inr h')
  have hle : a.val.val ≤ b.val.val := le_of_not_gt h'
  have hle' : b.val.val ≤ a.val.val := le_of_not_gt h
  have eqv : a.val.val = b.val.val := le_antisymm hle hle'
  exact .inr (.inl (Subtype.ext (Subtype.ext eqv)))

theorem y3_of_y1 (h : Y1) : Y3 := fun x =>
  ⟨desc_wellFounded_of_y1 h x, desc_trichotomous x⟩

theorem program_terminates_of_y1 (h : Y1) : program.Terminates := by
  let f : Term → LegalWord := fun t => ⟨t.val, legal t.property⟩
  have hf : WellFounded (fun a b : Term => LegalStep (f a) (f b)) :=
    InvImage.wf f h
  exact Subrelation.wf (fun s => s) hf

theorem generated_trichotomous : ∀ a b : Term,
    GeneratedLt a b ∨ a = b ∨ GeneratedLt b a := by
  intro a b
  change a.val < b.val ∨ a = b ∨ b.val < a.val
  by_cases h : a.val < b.val
  · exact .inl h
  by_cases h' : b.val < a.val
  · exact .inr (.inr h')
  have hle : a.val ≤ b.val := le_of_not_gt h'
  have hle' : b.val ≤ a.val := le_of_not_gt h
  exact .inr (.inl (Subtype.ext (le_antisymm hle hle')))

theorem y4_of_y1 (h : Y1) : Y4 := by
  have hprog : program.Terminates := program_terminates_of_y1 h
  refine ⟨?_, generated_trichotomous⟩
  change WellFounded WordLt
  rw [← Googology.Y.One.paths]
  exact hprog.transGen

/-- Y2：不把空词当成空前提；非空位置必须选择一个真实展开指标。 -/
theorem y2_of_y1 (h : Y1) : ∀ c : ℕ → LegalWord, Chain c →
    ∃ n : ℕ, (c n).val = [] := by
  intro c hc
  by_contra hno
  have hne : ∀ n : ℕ, (c n).val ≠ [] := fun n empty => hno ⟨n, empty⟩
  have step : ∀ n : ℕ, LegalStep (c (n + 1)) (c n) := by
    intro n
    rcases hc n with empty | ⟨d, s⟩
    · exact (hne n empty).elim
    · exact s
  exact wellFounded_no_chain h c step

/-- 负向定理：全部合法词的字典序自身不是良序。 -/
theorem negative : N := Googology.Sequence.legal_lex_not_wellFounded

end GoogologyProofs.Y.OneIndependent