module
public import GoogologyProofs.PFR.Seven

@[expose] public section

namespace Googology.PFR

/-! ## A complete comparison after stopping the reverse scan -/

theorem seedMin (i : ℕ) : 5 ≤ seed i := by
  cases i with
  | zero => decide
  | succ j =>
    have h := (logRange (show 130 < graham (j+2) from (grahamLarge (j+1)).2)).1
    rw [seed];omega

theorem roundPivot {i a p b : ℕ}
    (hv : Pivot (after 52969 i) a p b (seed i) (graham (i+1))) :
    graham (i+2) < after 52969 (i+1) ↔ D (seed i+1) < finish a 1 := by
  have hm := seedMin i
  have hd : 2 ≤ graham (i+1) := le_trans (by decide) (grahamLarge (i+1)).1
  let j := seed i-3
  have he : seed i = j+3 := by unfold j;omega
  have hr := seedFourth i
  rw [he] at hv hr
  rw [afterNext,← dGraham i,he]
  exact pivotStrict hv hd hr

theorem middlePivot (i : ℕ) (h : Ambiguous i) :
    ∃ a p b : ℕ, Pivot (after 52969 i) a p b (seed i) (graham (i+1)) ∧
      need (word a) (seed i+2) = required i ∧ topCount (seed i) a = 1 ∧
      ¬ Tall (seed i+3) a ∧ (graham (i+2) < after 52969 (i+1) ↔ D (seed i+1) < finish a 1) := by
  have hs := seedMin i
  have hd := (seedSpace i).2.1
  obtain ⟨hl,hu⟩ := h
  unfold required at hl hu
  obtain ⟨a,p,b,hv⟩ := readPivot (k:=seed i) (afterPos i) (by omega) hl (by omega)
  have he := readPrefix hv
  refine ⟨a,p,b,hv,he.symm,?_,?_,roundPivot hv⟩ <;> rw [he] at hl hu
  all_goals
    obtain ⟨x,q,y,hq⟩ := readPivot (k:=seed i-1) hv.2.1 (by omega) hl (by omega)
    let j := seed i-3
    have hj : seed i = j+3 := by unfold j;omega
    rw [hj] at hl hq ⊢
    have hc := oneTop (k:=j) hq hl
    first | exact hc.1 | exact hc.2

def Reduced (i : ℕ) : Prop := required i ≤ 1 ∨ (Ambiguous i ∧ ∃ a p b : ℕ,
  Pivot (after 52969 i) a p b (seed i) (graham (i+1)) ∧ topCount (seed i) a = 1 ∧
    ¬ Tall (seed i+3) a ∧ D (seed i+1) < finish a 1)

theorem reducedIff (i : ℕ) : graham (i+2) < after 52969 (i+1) ↔ Reduced i := by
  constructor
  · intro h
    by_cases hh : required i ≤ 1
    · exact Or.inl hh
    have hu : Ambiguous i := ⟨by omega,le_of_not_gt (fun e => not_lt_of_ge h.le (missAt i e))⟩
    obtain ⟨a,p,b,hv,_,hm,ht,he⟩ := middlePivot i hu
    exact Or.inr ⟨hu,a,p,b,hv,hm,ht,he.mp h⟩
  · rintro (hl|⟨_,a,p,b,hv,_,_,hh⟩)
    · have := pass i hl; have := (grahamLarge (i+2)).1;omega
    · exact (roundPivot hv).mpr hh

theorem reducedAll : Question ↔ ∀ i < 63, Reduced i := by
  constructor
  · intro h i hi;exact (reducedIff i).mp (allMilestones h (i+1) hi)
  · intro h;exact (reducedIff 62).mpr (h 62 (by decide))

theorem reducedFinal : Question ↔ Reduced 62 := reducedIff 62

theorem finalPrefix (h : Ambiguous 62) :
    let l := Nat.log 2 (graham 63)
    ∃ a p b : ℕ, Pivot (after 52969 62) a p b (l+1) (graham 63) ∧
      topCount (l+1) a = 1 ∧ ¬ Tall (l+4) a ∧ (Question ↔ D (l+2) < finish a 1) := by
  obtain ⟨a,p,b,hv,_,hm,ht,he⟩ := middlePivot 62 h
  exact ⟨a,p,b,hv,hm,ht,he⟩

end Googology.PFR
