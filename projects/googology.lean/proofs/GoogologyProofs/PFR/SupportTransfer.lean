module
public import GoogologyProofs.PFR.VariableDescent

@[expose] public section

namespace Googology.PFR

/-! ## Pull a smoothness bound through one complete round -/

set_option maxRecDepth 4096

def fourCap (B : ℕ) := E (E (E (E B)))

def sixCap (B : ℕ) := E (E (fourCap B))

theorem capOrder (B : ℕ) : B ≤ fourCap B ∧ fourCap B ≤ sixCap B := by
  have := doubleExp B;have := doubleExp (E B);have := doubleExp (E (E B))
  have := doubleExp (E (E (E B)));have := doubleExp (fourCap B);have := doubleExp (E (fourCap B))
  constructor
  · unfold fourCap;omega
  · unfold sixCap;omega

theorem nonlinearCap (sep : VariableSeparation) {B p c : ℕ} (hb : 257 ≤ B)
    (hp : p.Prime) (hh : Tall 1 (p-1)) (hs : Supported B (finish p c)) :
    c+(p-1) < sixCap B := by
  induction p using Nat.strong_induction_on generalizing c with
  | ind p ih =>
    by_contra! ht
    let t := c+(p-1)
    have hpos := Nat.sub_pos_of_lt hp.one_lt
    obtain ⟨r,hr,hd,hr'⟩ := hh
    change 1 < r-1 at hr'
    have h0 := Nat.le_of_dvd hpos hd
    obtain ⟨a,q,ha,hq,he,hl⟩ := largestSplit (show 1 < p-1 by omega)
    have hq' : q ∣ p-1 := by rw [he];exact dvd_mul_left _ _
    have hlo := hl r hr hd
    have hi := Nat.le_of_dvd hpos hq'
    have hQ : q ≤ fourCap B := by
      let z := finish (a^t) t
      let u := (finish q)^[t-1] z
      have hz : t ≤ z := noDecrease _ _ (Nat.pow_pos ha)
      have hu : z ≤ u := by
        unfold u
        rw [← power hq];exact noDecrease _ _ (Nat.pow_pos hq.pos)
      have hy : finish p c = (finish q)^[t] z := by rw [prime hp,lastPower ha hq he hl]
      have heq : finish p c = finish q u := by
        rw [hy,← Nat.succ_pred_eq_of_pos (show 0 < t by unfold t;omega),
          Function.iterate_succ_apply',Nat.pred_eq_sub_one]
      have hs' : Supported B (finish q u) := heq ▸ hs
      by_cases h : Tall 1 (q-1)
      · have := ih q (by omega) hq h hs'
        change sixCap B ≤ t at ht
        omega
      · obtain ⟨e,he'⟩ := binaryOnly (q-1) (by omega) h
        exact lastLinearCap sep hb hq (by omega) he' hs'
    have hBQ := (capOrder B).1
    have hx : Supported (fourCap B) (p-1) := fun v hv hv' => (hl v hv hv').trans hQ
    rw [prime hp] at hs
    exact generatedEscape sep (hb.trans hBQ) ht (by omega) hpos ⟨r,hr,hd,hr'⟩ hx (supportUp hs hBQ)

theorem supportTransfer (sep : VariableSeparation) {B n c : ℕ} (hb : 257 ≤ B)
    (hn : 0 < n) (hs : Supported B (finish n c)) : Supported (sixCap B) n := by
  obtain ⟨hb',hb''⟩ := capOrder B
  intro r hr hd
  have := Nat.le_of_dvd hn hd
  have := hr.one_lt
  obtain ⟨a,p,ha,hp,he,hl⟩ := largestSplit (show 1 < n by omega)
  refine (hl r hr hd).trans ?_
  rw [topAct ha hp he hl] at hs
  by_cases h : Tall 1 (p-1)
  · have := nonlinearCap sep hb hp h hs;omega
  · by_cases h2 : 2 < p
    · obtain ⟨e,he'⟩ := binaryOnly (p-1) (by omega) h
      exact Nat.le_trans (lastLinearCap sep hb hp h2 he' hs) hb''
    · omega

theorem sixTower (h : ℕ) : sixCap (T h) = T (h+6) := by
  change _ = T ((((((h+1)+1)+1)+1)+1)+1)
  rw [Tstep,Tstep,Tstep,Tstep,Tstep,Tstep]
  rfl

theorem towerPullback (sep : VariableSeparation) (i h : ℕ) (hb : 257 ≤ T h)
    (hs : Supported (T h) (after 52969 i)) : Supported (T (h+6*i)) (after 52969 0) := by
  induction i generalizing h with
  | zero => simpa using hs
  | succ i ih =>
    rw [afterNext] at hs
    have hv := supportTransfer sep hb (afterPos i) hs
    rw [sixTower] at hv
    rw [show h+6*(i+1) = h+6+6*i by omega]
    exact ih (h+6) (hb.trans (tm.monotone (by omega))) hv

end Googology.PFR
