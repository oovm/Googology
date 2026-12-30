module
public import GoogologyProofs.PFR.LastReplacement

@[expose] public section

namespace Googology.PFR

/-! ## The last restored predecessor in a nonlinear collision -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Collision (B t y : ℕ) : Prop :=
  ∃ u m x r : ℕ, t ≤ u ∧ 0 < m ∧ ShortSlopes u m ∧ m ≤ 2^(u*u) ∧
    u ≤ x ∧ x ≤ u*u+2*t ∧ m*x < y ∧ 2^u*(y-m*x) ≤ 2*t*m ∧
    (∃ a : ℕ, a%2 = 1 ∧ a ∣ m ∧ ¬ a ∣ y) ∧ Peel B y (m*x) ∧
    r.Prime ∧ B < r ∧ r-1 ∣ m*x ∧ 2^(u-1) < r ∧ r ∈ hitAbove B y 1

theorem peelTailHit {B y w : ℕ} (h : Peel B y w) (hw : w < y) :
    ∃ r a : ℕ, r.Prime ∧ B < r ∧ a*(r-1) = w ∧ w+a ≤ y ∧ r ∈ hitAbove B y 1 := by
  suffices ∀ s : Finset ℕ, Covers B y s →
      ∃ r a : ℕ, r.Prime ∧ B < r ∧ a*(r-1) = w ∧ w+a ≤ y ∧ r ∈ s from
    this _ (hitsCover _ _ _ (by omega))
  induction h with
  | stop => omega
  | @next p f k w hp hB hf hk hl h ih =>
    intro s hs
    have hmem := hs.1 p hp (dvd_mul_of_dvd_right (dvd_pow_self p hk.ne') _) hB
    have hle := peelLe h
    have hdec := peelDecrease (f:=f) hp hk
    by_cases hv : w < f*(p-1)^k
    · have hs' : Covers B (f*(p-1)^k) s := by
        refine ⟨?_,hs.2⟩
        intro q hq hd hqB
        rcases hq.dvd_mul.mp hd with h1 | h1
        · exact hs.1 q hq (dvd_mul_of_dvd_left h1 _) hqB
        · exact hs.2 p hmem q hq (hq.dvd_of_dvd_pow h1) hqB
      obtain ⟨q,a,hq,hqB,he,hg,hm⟩ := ih hv s hs'
      exact ⟨q,a,hq,hqB,he,by omega,hm⟩
    · exact ⟨p,f*(p-1)^(k-1),hp,hB,by rw [Nat.mul_assoc,← pow_succ,Nat.sub_add_cancel hk];omega,
        by omega,hmem⟩

theorem collisionSize {t u m x r a y : ℕ} (ht : 0 < t) (hu : t ≤ u) (hm : 0 < m) (hx : u ≤ x)
    (he : a*(r-1) = m*x) (hl : m*x+a ≤ y) (hw : 2^u*(y-m*x) ≤ 2*t*m) : 2^(u-1) < r := by
  have hc : 2^u*(m*t) ≤ (2*t*m)*(r-1) := by
    calc
      _ ≤ 2^u*(m*x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (2^u*a)*(r-1) := by rw [← he,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (by omega : a ≤ y-m*x)).trans hw)
  rw [show 2^u = 2*2^(u-1) by rw [← Nat.pow_succ',show (u-1).succ = u by omega],
    show 2*2^(u-1)*(m*t) = 2*t*m*2^(u-1) by ring] at hc
  have h1 := Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (Nat.mul_pos (by decide) ht) hm)
  have := Nat.two_pow_pos (u-1);omega

theorem sparseNonlinear (gap : ClosureSeparation) {B n t : ℕ} (hb : 257 ≤ B)
    (ht : sixCap B ≤ t) (hn : n ≤ t) (hp : 0 < n) (hh : Tall 1 n)
    (hs : ¬ Rich B (finish (n^t) t)) : Collision B t (finish (n^t) t) := by
  obtain ⟨u,m,x,hu,hm,hsl,hM,hx,hx',hmiss,_,hw⟩ := sparseDescent (Q:=t) le_rfl hn hp hh
    (fun _ _ hd => (Nat.le_of_dvd hp hd).trans hn)
  have hpos := (hp.trans_le hn).trans_le (noDecrease _ t (Nat.pow_pos (n:=t) hp))
  have hbnd := hM.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left u (hn.trans hu)))
  have hd := movingScale hw
  have hpeel : Peel B (finish (n^t) t) (m*x) := by
    by_contra h
    have h1 := gap B u m x _ hb (ht.trans hu) hm hsl hbnd (by omega) (by omega) hpos hs h
    exact (not_lt.mpr (hd.trans (Nat.mul_le_mul_right _ (by omega)))) h1
  have hle := peelLe hpeel
  have hlt : m*x < finish (n^t) t := by
    by_contra! h
    exact missAfterRemoval (v:=0) hmiss le_rfl (by rw [pow_zero,Nat.one_mul]) (by omega)
  rw [Nat.dist_eq_sub_of_le_right hle] at hd
  obtain ⟨r,a,hr,hB,he,hl,hhit⟩ := peelTailHit hpeel hlt
  exact ⟨u,m,x,r,hu,hm,hsl,hbnd,hx,hx',hlt,hd,hmiss.resolve_left (by omega),hpeel,hr,hB,
    ⟨a,by rw [Nat.mul_comm (r-1),he]⟩,collisionSize (by omega) hu hm hx he hl hd,hhit⟩

end Googology.PFR
