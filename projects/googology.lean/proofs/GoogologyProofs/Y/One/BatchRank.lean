import GoogologyProofs.Y.One.Batch

noncomputable section
namespace Googology.Y.One.Batch
open Prime Graft Triangle Ordinal Double

/-- A block acts on every accessible single prefix for which the
concatenation is itself a standard single word. -/
def Factor (v : List ℕ) (α : Ordinal.{0}) : Prop :=
  ∀ {p z : State}, ∀ a : Acc program.Step p.val, word z = word p ++ v →
    ∃ b : Acc program.Step z.val, before b = before a * α

theorem initial_factor : Factor [2,5] H := fun a e => Double.rank a e

variable {v : List ℕ} {α : Ordinal.{0}} {k : ℕ}

theorem Factor.finite (f : Factor v α) (d : ℕ) : Factor (copies v d) (α ^ (d+1)) := by
  induction d with
  | zero => rw [pow_one];exact f
  | succ d ih =>
    intro p z a e
    rw [copies_succ,← List.append_assoc] at e
    obtain ⟨u,g⟩ := takePrefix (z := z) (u := word p ++ copies v d)
      ⟨_,e.symm⟩ (by simp [word,p.property.1])
    obtain ⟨b,r⟩ := ih a g
    obtain ⟨c,t⟩ := f (z := z) b (by rw [g,e])
    exact ⟨c,by rw [t,r,pow_succ α (d+1),← mul_assoc]⟩

theorem omega_sup (h : 0 < α) : (⨆ d : ℕ, α ^ (d+1)) = α ^ ω := by
  rw [← iSup_pow_natCast h]
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => α ^ i) (d+1)
  · apply Ordinal.iSup_le
    intro d
    cases d with
    | zero =>
      have l : α^0 ≤ α^(0+1) := by
        rw [pow_zero,pow_one];simpa using Order.succ_le_iff.mpr h
      exact l.trans (Ordinal.le_iSup (fun i : ℕ => α ^ (i+1)) 0)
    | succ d => exact Ordinal.le_iSup (fun i : ℕ => α ^ (i+1)) d

theorem Factor.iterate (f : Factor v α) (h : 0 < α) (r : Rooted v k) (big : 1 < k) :
    Factor (v ++ [k+1]) (α ^ ω) := by
  intro p z a e
  rw [← List.append_assoc] at e
  let n := (word p ++ v).length
  have len : (word z).length = n+1 := by rw [e,List.length_append];rfl
  have last : (initial (word z)).value n = k+1 := by
    rw [e]
    change ((word p ++ v) ++ [k+1])[n]?.getD 1 = _
    unfold n
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl
  have high : 2 < (initial (word z)).value n := by omega
  rw [← omega_sup h,Ordinal.mul_iSup]
  apply evaluate len high
  intro d
  have b : raw.exec (word z) d (word p ++ copies v d) :=
    ⟨z.property.1,by rw [e];exact repeat_eq r _ _⟩
  let y : State := ⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property len high b⟩
  exact ⟨y,b,f.finite d a (z := y) rfl⟩

end Googology.Y.One.Batch
