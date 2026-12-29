module
public import GoogologyProofs.PFR.Least

@[expose] public section

namespace Googology.PFR

/-! ## The generated copies and the whole gap before height four -/

theorem pivotTail {n a p b k d : ℕ} (hv : Pivot n a p b k d) :
    need (word (p*b)) d = k+2 := by
  obtain ⟨_,_,hp,hb,_,hr,hh,ht⟩ := hv
  have hw : word p = [height p] := by rw [word,Nat.primeFactorsList_prime hp]; rfl
  rw [orderedWord hp.pos hb (fun _ _ hd => Nat.le_of_dvd hp.pos hd) hr,needJoin,ht,hw,hh,
    need,need,max_eq_right (by omega : 1 ≤ k+3),back]
  split_ifs <;> omega

theorem beforeFour {a q b : ℕ} (hv : Pivot rest a q b 1 (graham 1))
    (hm : need (word rest) (graham 1) = 2) (hf : after 52969 1 < 2*graham 2) :
    ∃ v : ℕ, Pivot a 1 rest.minFac v 0 3 ∧
      Pivot rest 1 rest.minFac (v*(q*b)) 0 (graham 1) := by
  have hn : need (word a) 3 = 2 := (readPrefix hv).symm.trans hm
  obtain ⟨u,p,v,hi⟩ := readPivot (k:=0) hv.2.1 (by decide : 0+3 ≤ 3) (by omega) (by omega)
  have hl := pivotTail hv
  obtain ⟨he,_,hq,hb,h1,h2,_⟩ := hv
  have hr : ∀ x : ℕ, x.Prime → x ∣ q*b → q ≤ x := by
    intro x hx hd
    rcases hx.dvd_mul.mp hd with h|h
    · exact ((hq.dvd_iff_eq hx.ne_one).mp h).le
    · exact h2 _ hx h
  have h := extendPivot hi (Nat.mul_pos hq.pos hb) h1 hr hl
  rw [← he] at h
  obtain rfl := (pivotCold h hf).2
  rw [pivotMinimum h]
  exact ⟨v,hi,h⟩

theorem copiesStart {p : ℕ} (hp : p.Prime) :
    2*A 1 (2+topCount 0 (p-1)*(p+129)) ≤ finish p 130 := by
  have hh : 130+(p-1) = p+129 := by have := hp.two_le; omega
  have hb : 2*A (0+1) 2 ≤ p+129 := by
    rw [show A (0+1) 2 = A 0 3 from hyperTwo 0,A,hyperoperation_three];omega
  have hq := Nat.sub_pos_of_lt hp.one_lt
  have ht := topCopies 0 ((p-1)^(p+129)) 2 (p+129) (Nat.pow_pos hq) hb
  rw [topPower hq,Nat.mul_comm (p+129)] at ht
  rw [prime hp,hh]; exact ht

theorem twoBudget {a q b p v : ℕ} (hv : Pivot rest a q b 1 (graham 1))
    (hi : Pivot a 1 p v 0 3) (hf : after 52969 1 < 2*graham 2) :
    2+topCount 0 (p-1)*(p+129)+topCount 0 v < 7625597484987 := by
  have hc := topCopies 0 v _ _ hi.2.2.2.1 (copiesStart hi.2.2.1)
  have hx : finish a 130 = finish v (finish p 130) := by
    rw [pivotRun hi,show finish 1 130 = 130 by rw [finish,dite_eq_right (by decide)]]
  rw [← hx] at hc
  have hd : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  have hg := pivotTail hv
  obtain ⟨he,ha,hq,hb,hl,hr,_⟩ := hv
  have ht : ∀ x : ℕ, x.Prime → x ∣ q*b → q ≤ x := by
    intro x h1 h2
    rcases h1.dvd_mul.mp h2 with h|h
    · exact ((hq.dvd_iff_eq h1.ne_one).mp h).le
    · exact hr _ h1 h
  rw [show after 52969 1 = finish rest 130 from second130,← dGraham 0,he,joined ha (Nat.mul_pos hq.pos hb) hl ht] at hf
  by_contra! h
  rw [← firstFixed] at h
  apply not_le_of_gt hf
  refine suffixLower _ _ _ 3 (Nat.mul_pos hq.pos hb) hd (by decide) hg.le ?_
  change 2*D (1+1) ≤ _
  rw [dStep]
  exact (Nat.mul_le_mul_left 2 ((aMono 1).monotone h)).trans hc

theorem demandTwoBudget (hm : need (word rest) (graham 1) = 2)
    (hf : after 52969 1 < 2*graham 2) :
    let p := rest.minFac
    ∃ a q b v : ℕ, Pivot rest a q b 1 (graham 1) ∧ SimpleRecord rest 4 q ∧
      Pivot a 1 p v 0 3 ∧ SimpleRecord rest 3 p ∧ p < q ∧
      2+topCount 0 (p-1)*(p+129)+topCount 0 v < 7625597484987 := by
  have hg : 130 < graham 1 := (grahamLarge 0).2
  obtain ⟨a,q,b,hv⟩ := readPivot (k:=1) restPos (by omega) (by omega)
    (by omega : need (word rest) (graham 1) < 1+3)
  obtain ⟨v,hi,hh⟩ := beforeFour hv hm hf
  have hq := pivotRecord hv (by omega)
  have hp := pivotRecord hh (by omega)
  exact ⟨a,q,b,v,hv,hq,hi,hp,recordStrict hp hq (by decide),twoBudget hv hi hf⟩

end Googology.PFR
