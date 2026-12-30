module
public import GoogologyProofs.PFR.SharedFive

@[expose] public section

namespace Googology.PFR

/-! ## Keep the parent, the shared counter and the entire multiplicity of its largest prime -/

def ParentBlock (t0 y : ℕ) : Prop :=
  ∃ p q e t j m : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q-1 = 2^e ∧
    t0 ≤ t ∧ t%2 = 0 ∧ p-1 ≤ t ∧ 1 ≤ j ∧ 0 < m ∧ p-1 = m*q^j ∧
    (∀ r : ℕ, r.Prime → r ∣ m → r < q) ∧ y = (finish q)^[j*t] (finish (m^t) t)

theorem collectParent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : 2 < q)
    (hd : q ∣ p-1) (ht : ∀ r : ℕ, r.Prime → r ∣ p-1 → r ≤ q)
    {e : ℕ} (he : q-1 = 2^e) (c : ℕ) (hc : c%2 = 0) : ParentBlock (c+(p-1)) (finish p c) := by
  have hn := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨j,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' q hq.ne_one
  have hj : 1 ≤ j := by by_contra! h0;rw [show j = 0 by omega,pow_zero,Nat.one_mul] at h;exact hm (h ▸ hd)
  have h0 : 0 < m := by by_contra! h0;rw [show m = 0 by omega,Nat.mul_zero] at h;omega
  rw [Nat.mul_comm] at h
  have hu (r : ℕ) (hr : r.Prime) (h' : r ∣ m) : r < q := by
    have := ht r hr (by rw [h];exact dvd_mul_of_dvd_left h' _)
    have : r ≠ q := by intro h;subst r;exact hm h'
    omega
  have hodd := hp.eq_two_or_odd
  have := Nat.le_of_dvd hn hd
  refine ⟨p,q,e,c+(p-1),j,m,hp,hq,hl,he,le_rfl,by omega,by omega,hj,h0,h,hu,?_⟩
  rw [prime hp,h,Nat.mul_pow,← pow_mul,joined (Nat.pow_pos h0) (Nat.pow_pos hq.pos)
    (q:=q) (fun r hr hd => (hu r hr (hr.dvd_of_dvd_pow hd)).le)
    (fun _ hr hd => ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)).le),power hq]

theorem parentWeaken {a b y : ℕ} (h : ParentBlock a y) (hl : b ≤ a) : ParentBlock b y := by
  obtain ⟨p,q,e,t,j,m,hp,hq,hu,he,ht,hr⟩ := h
  exact ⟨p,q,e,t,j,m,hp,hq,hu,he,hl.trans ht,hr⟩

theorem descendParent {p : ℕ} (hp : p.Prime) (ht : Tall 1 (p-1)) (c : ℕ) (hc : c%2 = 0) :
    ParentBlock (c+(p-1)) (finish p c) := by
  induction p using Nat.strong_induction_on generalizing c with
  | ind p ih =>
    obtain ⟨r,hr,hd,hr'⟩ := ht
    change 1 < r-1 at hr'
    have hn := Nat.sub_pos_of_lt hp.one_lt
    have hrp := Nat.le_of_dvd hn hd
    obtain ⟨a,q,ha,hq,he,hl⟩ := largestSplit (show 1 < p-1 by omega)
    have hlo := hl _ hr hd
    have hd' : q ∣ p-1 := by rw [he];exact dvd_mul_left _ _
    have hi := Nat.le_of_dvd hn hd'
    by_cases hu : Tall 1 (q-1)
    · let t := c+(p-1)
      let z := finish (a^t) t
      let u := (finish q)^[t-1] z
      have hy : finish p c = (finish q)^[t] z := by rw [prime hp,lastPower ha hq he hl]
      have heq : finish p c = finish q u := by
        rw [hy,← Nat.succ_pred_eq_of_pos (show 0 < t by unfold t;omega),Function.iterate_succ_apply',Nat.pred_eq_sub_one]
      have hz : t ≤ z := noDecrease _ _ (Nat.pow_pos ha)
      have hz' : z ≤ u := by
        rw [show u = finish (q^(t-1)) z from (power hq _ _).symm]
        exact noDecrease _ _ (Nat.pow_pos hq.pos)
      have hodd := hp.eq_two_or_odd
      have hte : t%2 = 0 := by unfold t;omega
      have hze : z%2 = 0 := by
        apply evenRun _ _ (Nat.pow_pos ha)
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.add_mod,Nat.mul_mod,hte];simp
      have hue : u%2 = 0 := by
        rw [show u = finish (q^(t-1)) z from (power hq _ _).symm]
        exact evenOddInput (Nat.odd_iff.mp ((Nat.odd_iff.mpr (by have := hq.eq_two_or_odd;omega : q%2 = 1)).pow)) hze
      rw [heq];exact parentWeaken (ih q (by omega) hq hu u hue) ((hz.trans hz').trans (Nat.le_add_right _ _))
    · obtain ⟨e,he'⟩ := binaryOnly (q-1) (Nat.sub_pos_of_lt hq.one_lt) hu
      exact collectParent hp hq (by omega) hd' hl he' c hc

set_option exponentiation.threshold 1024 in
theorem actualParent (hs : SmallSupport (after 52969 1)) :
    ParentBlock (2^528+1) (after 52969 1) := by
  obtain ⟨x,b,hx,hb,he,hx1,ht,⟨p,hp,hd,hu,hl,_⟩,hy,_⟩ := secondCut
  rw [hy] at hs ⊢
  have hb1 := emptyLinearEnd hb (by rw [he];exact dvd_mul_left _ _) ht hs
  let a := x/p
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos
  have hax : a*p = x := Nat.div_mul_cancel hd
  have hla (q : ℕ) (hq : q.Prime) (h : q ∣ a) : q ≤ p := hl q hq (h.trans (Nat.div_dvd_of_dvd hd))
  have hv := lastEntry ha hb (show rest = a*p*b by rw [hax,he]) ht hla
  rw [hb1,finish.eq_1 1,dite_eq_right (by decide),topAct ha hp hax.symm hl]
  have hao : a%2 = 1 := oddQuotient (by omega : x%2 = 1) hd
  exact parentWeaken (descendParent hp hu _ (evenOddInput hao (by decide))) hv

end Googology.PFR
