module
public import GoogologyProofs.PFR.Floor

@[expose] public section

namespace Googology.PFR

/-! ## Defeat at demand two forces a specific least prime -/

theorem pivotCold {a p b : ℕ} (hv : Pivot rest a p b 0 (graham 1))
    (hf : after 52969 1 < 2*graham 2) :
    finish a 130+(p-1) < D 1 ∧ a = 1 := by
  have hg : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  rw [show after 52969 1 = finish rest 130 from second130,← dGraham 0,pivotRun hv] at hf
  have h : finish a 130+(p-1) < D 1 := by
    by_contra! h
    have ht := trigger hv.2.2.1 0 (finish a 130) hv.2.2.2.2.2.2.1.ge h
    exact not_le_of_gt hf (suffixLower b _ _ 3 hv.2.2.2.1 hg (by decide) hv.2.2.2.2.2.2.2.le ht)
  refine ⟨h,?_⟩
  have ha := hv.2.1
  have hu := noDecrease a 130 ha
  by_contra! he
  have ht := prefixNonlinear hv (by omega) (by omega)
  have hh := warmRise 0 a 130 ha ht (by rw [A,hyperoperation_three]; decide)
  change 2*D 1 < finish a 130 at hh
  omega

theorem pivotMinimum {n p b k d : ℕ} (hv : Pivot n 1 p b k d) : n.minFac = p := by
  obtain ⟨he,_,hp,hb,_,hr,_⟩ := hv
  rw [one_mul] at he
  have hd : p ∣ n := by rw [he];exact dvd_mul_right _ _
  have hn : 1 < n := hp.one_lt.trans_le (by rw [he];exact Nat.le_mul_of_pos_right _ hb)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd) ?_
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hx : n.minFac ∣ p*b := (Nat.minFac_dvd n).trans (dvd_of_eq he)
  rcases hq.dvd_mul.mp hx with h|h
  · exact ((hp.dvd_iff_eq hq.ne_one).mp h).le
  · exact hr _ hq h

theorem demandTwoCold (hm : need (word rest) (graham 1) = 2)
    (hf : after 52969 1 < 2*graham 2) :
    let p := rest.minFac
    SimpleRecord rest 3 p ∧ 47 ≤ p ∧ p+129 < 7625597484987 ∧
      topCount 0 (p-1)*(p+129) < 7625597484987 ∧
      ∃ b : ℕ, Pivot rest 1 p b 0 (graham 1) := by
  have hg : 130 < graham 1 := (grahamLarge 0).2
  obtain ⟨a,p,b,hv⟩ := readPivot (k:=0) restPos (by omega) (by omega) (by omega : need (word rest) (graham 1) < 0+3)
  obtain ⟨ht,rfl⟩ := pivotCold hv hf
  have hc := pivotRecord hv (by omega)
  have hp := hc.1.two_le
  have he : finish 1 130 = 130 := by rw [finish,dite_eq_right (by decide)]
  have hz : finish 1 130+(p-1) = p+129 := by omega
  rw [hz, firstFixed] at ht
  rw [show after 52969 1 = finish rest 130 from second130,← dGraham 0] at hf
  have hq := topCeiling hv (by omega) (by decide : 1 ≤ 130) hf
  rw [hz,show 0+1 = 1 by rfl,firstFixed] at hq
  dsimp only
  rw [pivotMinimum hv]
  exact ⟨hc,restPrime47 hc.1 hc.2.1,ht,hq,b,hv⟩

theorem demandTwoPass (hm : need (word rest) (graham 1) = 2)
    (h : let p := rest.minFac
         height p ≠ 3 ∨ rest.factorization p ≠ 1 ∨ 7625597484987 ≤ p+129 ∨
           7625597484987 ≤ topCount 0 (p-1)*(p+129)) :
    2*graham 2 ≤ after 52969 1 := by
  by_contra! hf
  obtain ⟨hc,_,ht,hq,_⟩ := demandTwoCold hm hf
  exact h.elim (fun e => e hc.2.2.1) (fun h' => h'.elim (fun e => e hc.2.2.2.1)
    (fun h'' => h''.elim (not_le_of_gt ht) (not_le_of_gt hq)))

end Googology.PFR
