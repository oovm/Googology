import GoogologyProofs.Y.One.DoubleCopies

noncomputable section
namespace Googology.Y.One.Double
open Prime Graft Triangle Ordinal

abbrev H := type Zero.Native.Earlier

theorem positive : 0 < H := by
  have e := zero_fixed
  change ω ^ H = H at e
  exact (opow_pos _ omega0_pos).trans_eq e

theorem takePrefix {u : List ℕ} {z : State} (l : u <+: word z) (ne : u ≠ []) :
    ∃ t : State, word t = u := by
  have s := prefix_standard z.val.property l
  refine ⟨⟨⟨_,s⟩,ne,?_⟩,rfl⟩
  intro i lo hi
  have b := z.property.2 i lo (hi.trans_le l.length_le)
  simp only [initial,List.prefix_iff_getElem?.mp l i hi,List.getElem?_eq_getElem hi] at b ⊢
  exact b

variable {p z : State} (a : Acc program.Step p.val)
include a

theorem finite_rank (d : ℕ) (e : word z = word p ++ copies [2,5] d) :
    ∃ b : Acc program.Step z.val, before b = before a * H ^ (d+1) := by
  induction d generalizing z with
  | zero =>
    rw [pow_one]
    exact rank a e
  | succ d ih =>
    rw [copies_succ,← List.append_assoc] at e
    obtain ⟨u,f⟩ := takePrefix (z := z) (u := word p ++ copies [2,5] d)
      ⟨_,e.symm⟩ (by simp [word,p.property.1])
    obtain ⟨b,g⟩ := ih f
    obtain ⟨c,h⟩ := rank (z := z) b (by rw [f,e])
    exact ⟨c,by rw [h,g,pow_succ H (d+1),← mul_assoc]⟩

theorem limit_rank (e : word z = word p ++ [2,5,3]) :
    ∃ b : Acc program.Step z.val, before b = before a * H ^ ω := by
  have len : (word z).length = (word p).length+2+1 := by simp [e]
  have big : 2 < (initial (word z)).value ((word p).length+2) := by simp [e,initial]
  have sup : (⨆ d : ℕ, H ^ (d+1)) = H ^ ω := by
    rw [← iSup_pow_natCast positive]
    apply le_antisymm
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => H ^ i) (d+1)
    · apply Ordinal.iSup_le
      intro d
      cases d with
      | zero =>
        have l : H^0 ≤ H^(0+1) := by
          rw [pow_zero,pow_one];simpa using Order.succ_le_iff.mpr positive
        exact l.trans (Ordinal.le_iSup (fun i : ℕ => H ^ (i+1)) 0)
      | succ d => exact Ordinal.le_iSup (fun i : ℕ => H ^ (i+1)) d
  rw [← sup,Ordinal.mul_iSup]
  apply evaluate len big
  intro d
  have b : raw.exec (word z) d (word p ++ copies [2,5] d) :=
    ⟨z.property.1,by rw [e];exact repeat_eq _ _⟩
  let y : State := ⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property len big b⟩
  exact ⟨y,b,finite_rank a d (z := y) rfl⟩

end Googology.Y.One.Double
