module
public import GoogologyProofs.PFR.Adjacent

@[expose] public section

namespace Googology.PFR

/-! ## Simultaneous bounds on the actual second round -/

/-- A single initial unit always works. A second is automatic after the first
crossed height or at the special level three. -/
def allowance (m k : ℕ) : ℕ := if k = 0 ∨ m < k+2 then 2 else 1

theorem actualStart {a x p v k : ℕ} (hi : Pivot a x p v k (k+3))
    (hl : 1 < need (word a) (k+3)) :
    2*A (k+1) (allowance (need (word a) (k+3)) k) ≤ finish x 130+(p-1) := by
  have hx := noDecrease x 130 hi.2.1
  unfold allowance
  split_ifs with h
  · rcases h with rfl|h
    · rw [show A (0+1) 2 = A 0 3 from hyperTwo 0,A,hyperoperation_three];omega
    · exact laterStart hi hl h 130
  · rw [show A (k+1) 1 = 3 from hyperOne (k+1)];omega

theorem secondChain {k : ℕ} (hd : k+4 ≤ graham 1)
    (hl : 1 < need (word rest) (graham 1)) (hu : need (word rest) (graham 1) < k+3)
    (hf : after 52969 1 < 2*graham 2) :
    ∃ a q b x p v : ℕ, Pivot rest a q b (k+1) (graham 1) ∧ Pivot a x p v k (k+3) ∧
      SimpleRecord rest (k+3) p ∧ SimpleRecord rest (k+4) q ∧ p < q ∧
      let t := finish x 130+(p-1)
      allowance (need (word rest) (graham 1)) k + topCount k (p-1)*t + topCount k v < D (k+1) ∧
      (∀ i : ℕ, 2*A (k+1) i ≤ t → i+topCount k (p-1)*t+topCount k v < D (k+1)) := by
  obtain ⟨a,q,b,hv⟩ := readPivot (k:=k+1) restPos hd hl (by omega)
  obtain ⟨x,p,v,hi,_,hp,hq,he⟩ := consecutive hv hl hu
  have hs : need (word rest) (graham 1) = need (word a) (k+3) := readPrefix hv
  rw [show after 52969 1 = finish rest 130 from second130,← dGraham 0] at hf
  refine ⟨a,q,b,x,p,v,hv,hi,hp,hq,he,?_,fun _ h => jointBudget hv hi (by omega) hf h⟩
  rw [hs]
  exact jointBudget hv hi (by omega) hf (actualStart hi (hs ▸ hl))

theorem noCheapSecondLoss (hm : need (word rest) (graham 1) = 2)
    (hf : after 52969 1 < 2*graham 2) :
    let p := rest.minFac
    47 ≤ p ∧ p+131 < 7625597484987 ∧ height p = 3 ∧ rest.factorization p = 1 := by
  obtain ⟨hr,h47,_,_,_⟩ := demandTwoCold hm hf
  obtain ⟨a,q,b,v,_,_,_,_,_,ht⟩ := demandTwoBudget hm hf
  have h3 : height rest.minFac = 3 := hr.2.2.1
  have hp := hr.1
  have h2 : 0 < topCount 0 (rest.minFac-1) := by
    obtain ⟨r,hp',h',hh⟩ := tallBelow hp 3 h3.ge
    rw [← (hp.dvd_iff_eq hp'.ne_one).mp h'] at hh
    obtain ⟨y,hy,hd,hu⟩ := hh
    have hi : 2 ≤ height y := by
      by_contra! h
      exact heightCeil hy (show height y ≤ 1 by omega) hu
    obtain ⟨u,he⟩ := hd
    have hj : 0 < u := Nat.pos_of_ne_zero (by intro he';rw [he',Nat.mul_zero] at he;omega)
    rw [he,topHead hy hj hi];omega
  have := Nat.le_mul_of_pos_left (rest.minFac+129) h2
  exact ⟨h47,by omega,h3,hr.2.2.2.1⟩

end Googology.PFR
