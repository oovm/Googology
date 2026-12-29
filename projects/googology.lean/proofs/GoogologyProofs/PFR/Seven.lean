module
public import GoogologyProofs.PFR.Trigger
public import GoogologyProofs.PFR.SecondCut

@[expose] public section

namespace Googology.PFR

/-! ## A fixed-height decision for the second round starting at 130 -/

theorem restore204 {a p b k d : ℕ} (hv : Pivot rest a p b k d) :
    Pivot (finish 52969 0) (204*a) p b k d ∧ finish (204*a) 1 = finish a 130 := by
  obtain ⟨he,ha,hp,hb,hl,hr,hi,ht⟩ := hv
  have h0 := restPrimes hp (by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  refine ⟨⟨by rw [restProduct,he,Nat.mul_assoc 204 a],Nat.mul_pos (by decide) ha,hp,hb,?_,hr,hi,ht⟩,
    run204 ha (fun q hq hd => restPrimes hq (by rw [he]; exact dvd_mul_of_dvd_left hd _))⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h|h
  · rw [show 204 = 12*17 by decide] at h
    rcases hq.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · exact hl q hq h

theorem secondAtEight {a p b : ℕ} (hv : Pivot rest a p b 5 (graham 1)) :
    graham 2 < after 52969 1 ↔ D 6 < finish a 130 := by
  obtain ⟨hv',h⟩ := restore204 hv
  have hg : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  have hr : let w := 20*finish 52969 0+20; (w*w)*(w*w) < D 4 := seedFourth 0
  have hu := pivotStrict (j:=2) hv' hg hr
  rw [h,show D (graham 1-1) = graham 2 from dGraham 0] at hu
  exact hu

theorem secondWindow {a p b : ℕ} (hv : Pivot rest a p b 3 (graham 1)) :
    let y := weight 2 p b (finish a 130)
    (D 4 ≤ y+2 → graham 2 < after 52969 1) ∧
    (y+4 < D 4 → after 52969 1 < graham 2) := by
  have h0 : rest ≤ finish 52969 0 := by rw [restProduct];omega
  have hr : let w := 20*rest+20; (w*w)*(w*w) < D 4 := smallerFourth (j:=4) h0 (seedFourth 0)
  have hg : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  have hu := twoSides (k:=2) hv hg hr 130
  change (finish rest 130 < 2*D (graham 1-1) → weight 2 p b (finish a 130)+2 < D 4) ∧
    (D (graham 1-1) ≤ finish rest 130 → D 4 ≤ weight 2 p b (finish a 130)+4) at hu
  rw [show D (graham 1-1) = graham 2 from dGraham 0,← show after 52969 1 = finish rest 130 from second130] at hu
  have := (grahamLarge 2).1
  dsimp only;omega

theorem secondMiddle (hl : 1 < need (word rest) (graham 1)) (hu : need (word rest) (graham 1) ≤ 5) :
    ∃ a p b : ℕ, Pivot rest a p b 5 (graham 1) ∧ need (word a) 7 = need (word rest) (graham 1) ∧
      topCount 5 a = 1 ∧ ¬ Tall 8 a ∧ (∃ x q y : ℕ, Pivot a x q y 4 7) ∧
      (graham 2 < after 52969 1 ↔ D 6 < finish a 130) := by
  have hg : 5+3 ≤ graham 1 := by have : 130 < graham 1 := (grahamLarge 0).2;omega
  obtain ⟨a,p,b,hv⟩ := readPivot restPos hg hl (by omega)
  have ht : need (word rest) (graham 1) = need (word a) 7 := readPrefix hv
  rw [ht] at hl hu
  obtain ⟨x,q,y,hq⟩ := readPivot hv.2.1 (by decide : 4+3 ≤ 7) hl (by omega)
  obtain ⟨hm,hn⟩ := oneTop (k:=2) hq hl
  exact ⟨a,p,b,hv,ht.symm,hm,hn,⟨x,q,y,hq⟩,secondAtEight hv⟩

/-- The two possible outcomes of the middle branch meet only at offsets three and four. -/
theorem secondOffsets (hl : 1 < need (word rest) (graham 1)) (hu : need (word rest) (graham 1) ≤ 5) :
    ∃ a p b : ℕ, Pivot rest a p b 3 (graham 1) ∧
      let y := weight 2 p b (finish a 130)
      (D 4 ≤ y+2 ∧ graham 2 < after 52969 1) ∨
      (y+4 < D 4 ∧ F 52969 < graham 64) ∨
      (D 4 = y+3 ∧ y%144 = 24) ∨ (D 4 = y+4 ∧ y%144 = 23) := by
  have hg : 3+3 ≤ graham 1 := by have : 130 < graham 1 := (grahamLarge 0).2;omega
  obtain ⟨a,p,b,hv⟩ := readPivot restPos hg hl (by omega)
  refine ⟨a,p,b,hv,?_⟩
  let y := weight 2 p b (finish a 130)
  by_cases hh : D 4 ≤ y+2
  · exact Or.inl ⟨hh,(secondWindow hv).1 hh⟩
  by_cases hc : y+4 < D 4
  · have h := (secondWindow hv).2 hc
    have hf : F 52969 < graham 64 := by
      rcases finalGap with h'|h'
      · exact h'
      · have hw := doubleIff.mpr h'
        exact False.elim (not_lt_of_ge h.le (allMilestones hw 1 (by decide)))
    exact Or.inr (Or.inl ⟨hc,hf⟩)
  have := D144 4
  exact Or.inr (Or.inr (by change D 4 = y+3 ∧ y%144 = 24 ∨ D 4 = y+4 ∧ y%144 = 23;omega))

theorem secondCriterion : graham 2 < after 52969 1 ↔
    need (word rest) (graham 1) ≤ 1 ∨ (1 < need (word rest) (graham 1) ∧
      need (word rest) (graham 1) ≤ 5 ∧ ∃ a p b : ℕ, Pivot rest a p b 5 (graham 1) ∧
      topCount 5 a = 1 ∧ ¬ Tall 8 a ∧ D 6 < finish a 130) := by
  have hg : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  constructor
  · intro hw
    by_cases hl : need (word rest) (graham 1) ≤ 1
    · exact Or.inl hl
    have hu : need (word rest) (graham 1) ≤ 5 := by
      by_contra! hf
      have h := cold _ _ _ 5 restPos (by decide) restSpace hf
      rw [show D (graham 1-1) = graham 2 from dGraham 0,← show after 52969 1 = finish rest 130 from second130] at h
      exact not_lt_of_ge hw.le h
    obtain ⟨a,p,b,hv,_,ht,hn,_,he⟩ := secondMiddle (by omega) hu
    exact Or.inr ⟨by omega,hu,a,p,b,hv,ht,hn,he.mp hw⟩
  · rintro (hh|⟨_,_,a,p,b,hv,_,_,h⟩)
    · have h := hot rest 130 _ restPos hg hh
      rw [show D (graham 1-1) = graham 2 from dGraham 0,← show after 52969 1 = finish rest 130 from second130] at h
      have := (grahamLarge 2).1;omega
    · exact (secondAtEight hv).mpr h

end Googology.PFR
