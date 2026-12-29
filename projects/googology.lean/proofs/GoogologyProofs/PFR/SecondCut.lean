module
public import GoogologyProofs.PFR.Start
public import GoogologyProofs.PFR.Tail
public import GoogologyProofs.PFR.Crossing

@[expose] public section

namespace Googology.PFR

/-! ## The last nonlinear action of the actual second round -/

theorem smallTail {b : ℕ} (hs : LinearTail b) : ¬ Tall 2 b := by
  rintro ⟨p,hp,hd,q,hq,hq',ht⟩
  obtain ⟨e,_,he⟩ := hs _ hp hd
  rw [he] at hq'
  have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hq')
  change 1 < q-1 at ht; omega

theorem run204 {x : ℕ} (hx : 0 < x) (hs : ∀ q : ℕ, q.Prime → q ∣ x → 23 ≤ q) :
    finish (204*x) 1 = finish x 130 := by
  have hl : ∀ q : ℕ, q.Prime → q ∣ 204 → q ≤ 17 := by
    intro q hq hd
    rw [show 204 = 12*17 by decide] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact (Nat.le_of_dvd (by decide) hd).trans (by decide)
    · exact Nat.le_of_dvd (by decide) hd
  rw [joined (by decide) hx hl (fun q hq hd => le_trans (by decide : 17 ≤ 23) (hs q hq hd))]
  have hh : finish 204 1 = 130 := by
    have ht : finish 3 3 = 10 := (low 3).1
    have hv (k : ℕ) : finish 2 k = k+1 := two 1 k
    rw [show 204 = 2*(2*(3*17)) by decide,
      unrollHead Nat.prime_two (by decide) (fun _ h _ => h.two_le),hv,
      unrollHead Nat.prime_two (by decide) (fun _ h _ => h.two_le),hv,
      unrollHead Nat.prime_three (by decide) (fun _ h d => by
        rw [← (p17.dvd_iff_eq h.ne_one).mp d];decide),ht,action17]
  rw [hh]

theorem tailPressure {x b : ℕ} (hx : 0 < x)
    (h : 9^countFactors b*(33280*x^30) ≤ 204*(x*b)) :
    163*9^countFactors b*x^29 < b := by
  have ht : 0 < 9^countFactors b*x^30 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hx)
  rw [Nat.mul_left_comm _ 33280] at h
  apply Nat.lt_of_mul_lt_mul_left (a:=204*x)
  rw [Nat.mul_assoc 204 x, Nat.mul_left_comm x, ← Nat.pow_succ',
    Nat.mul_assoc 163, Nat.mul_assoc 204 x b]
  change 204*(163*(9^countFactors b*x^30)) < _
  omega

theorem secondCut : ∃ x b : ℕ, 0 < x ∧ 0 < b ∧ rest = x*b ∧ x%256 = 149 ∧ LinearTail b ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ x ∧ Tall 1 (p-1) ∧
      (∀ q : ℕ, q.Prime → q ∣ x → q ≤ p) ∧ (∀ q : ℕ, q.Prime → q ∣ b → p ≤ q)) ∧
    after 52969 1 = finish b (finish x 130) ∧
    33280*x^30 ≤ finish x 130 ∧ 9^countFactors b*(33280*x^30) ≤ after 52969 1 ∧
    (after 52969 1 ≤ finish 52969 0 → 163*9^countFactors b*x^29 < b) ∧
    (graham 2 < after 52969 1 ↔ graham 2 < finish x 130) := by
  have hn : ¬ LinearTail rest := by
    intro h; have := (linearBound restPos h 0).1; have := restResidues.2; omega
  obtain ⟨a,p,b,he,ha,hp,hb,hl,hr,ht,hs⟩ := tailCut restPos hn (fun _ => restPrimes)
  let x := a*p
  have hx : 0 < x := Nat.mul_pos ha hp.pos
  have eq : rest = x*b := by unfold x; rw [Nat.mul_assoc,← he]
  have hp' : p ∣ x := dvd_mul_left _ _
  have hpr (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : 23 ≤ q :=
    restPrimes hq (by rw [eq];exact dvd_mul_of_dvd_left hd _)
  have hl' (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : q ≤ p := by
    rcases hq.dvd_mul.mp hd with h|h
    · exact hl q hq h
    · exact Nat.le_of_dvd hp.pos h
  have hrun : after 52969 1 = finish b (finish x 130) := by
    rw [second130,← show rest = M/17 from rfl,eq,joined hx hb hl' hr]
  have ho : a%2 = 1 := by
    by_contra! h
    have := hpr 2 Nat.prime_two (dvd_mul_of_dvd_left (by omega : 2 ∣ a) p);omega
  have hgain : 33280*x^30 ≤ finish x 130 := by
    unfold x
    rw [joined ha hp.pos hl (fun _ hq hd => (hp.dvd_iff_eq hq.ne_one).mp hd |>.le)]
    exact gainAtPrime ho hp ht
  obtain ⟨hm,hu⟩ := linearBound hb hs (finish x 130)
  have hm' : x%256 = 149 := by
    have := restResidues.2
    rw [eq,Nat.mul_mod,hm,Nat.mul_one,Nat.mod_mod] at this; exact this
  have hh := ((Nat.mul_le_mul_left _ hgain).trans hu).trans_eq hrun.symm
  refine ⟨x,b,hx,hb,eq,hm',hs,⟨p,hp,hp',ht,hl',hr⟩,hrun,hgain,hh,?_,?_⟩
  · intro h; apply tailPressure hx; rw [← eq,← restProduct];exact hh.trans h
  have he' : after 52969 0 = 204*x*b := by
    change finish 52969 0 = _;rw [restProduct,eq,Nat.mul_assoc 204 x b]
  have h0 := hpr _ hp hp'
  have hleft (q : ℕ) (hq : q.Prime) (hd : q ∣ 204*x) : q ≤ p := by
    rcases hq.dvd_mul.mp hd with h|h
    · rw [show 204 = 12*17 by decide] at h
      rcases hq.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · exact hl' q hq h
  have hlo (q : ℕ) (hq : q.Prime) (hd : q ∣ b) : height q < graham (0+1)-1 := by
    have hv : height q < 1+1 := belowPrime (smallTail hs) hq hd
    have := (grahamLarge 0).2; omega
  have hg := roundCut (Nat.mul_pos (by decide) hx) hb he' hleft hr hlo
  rw [run204 hx hpr] at hg
  exact hg

end Googology.PFR
