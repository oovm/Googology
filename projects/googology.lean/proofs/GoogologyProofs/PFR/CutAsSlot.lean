module
public import GoogologyProofs.PFR.SlotMargin
public import GoogologyProofs.PFR.RootReadout

@[expose] public section

namespace Googology.PFR

/-! ## Realising a single stopped branch as an actual path intercept -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem cutAsSlot {n w g b r c f : ℕ} (hc : PathCut r c) (hs : RootSlot n w g b)
    (hf : 0 < f) (he : w = f*r) :
    ∃ w' g' : ℕ, 0 < w' ∧ RootSlot n w' g' (g*f*c+b) := by
  induction hc generalizing w g b f with
  | @here r hr =>
    rw [Nat.mul_one]
    exact ⟨r-1,g*f,Nat.sub_pos_of_lt hr.one_lt,.descend hs hr hf he⟩
  | @above r p a c hr ha hh _ ih =>
    have h1 := RootSlot.descend hs hr hf he
    have h2 : r-1 = a*p := by omega
    obtain ⟨w',g',hw,hg⟩ := ih h1 ha h2
    rw [show g*f*(a*c+1)+b = g*f*a*c+(g*f+b) by ring]
    exact ⟨w',g',hw,hg⟩

theorem singletonProduct (v : Finset ℕ) (r c : ℕ → ℕ) {i : ℕ} (hi : i ∈ v) :
    mixedProduct v r c {i} = c i*(∏ j ∈ v.erase i, r j) := by
  unfold mixedProduct
  rw [← Finset.mul_prod_erase v _ hi]
  have h1 : swapAt r c {i} i = c i := by simp [swapAt]
  rw [h1]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [swapAt,(Finset.mem_erase.mp hj).1]

theorem singletonSlot {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ}
    (h : RootFamily n q B v a b r c) {i : ℕ} (hi : i ∈ v) :
    ∃ w g : ℕ, 0 < w ∧ RootSlot n w g (atRoot a b v r c {i}) := by
  obtain ⟨w,g,f,hs,hf,hgf,hw⟩ := h.1
  have hc := h.2.2.2.1
  let z := ∏ j ∈ v.erase i, r j
  have he : w = f*z*r i := by
    rw [hw,← Finset.mul_prod_erase v _ hi];unfold z;ring
  have hz : 0 < z := by
    have hh : ∀ j ∈ v.erase i, r j ≠ 0 := fun j hj =>
      (cutRange (hc j (Finset.mem_erase.mp hj).2).2.1).1.ne_zero
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hh)
  rw [atRoot,singletonProduct _ _ _ hi,hgf,show g*f*(c i*z)+b = g*(f*z)*c i+b by ring]
  exact cutAsSlot (hc i hi).2.1 hs (Nat.mul_pos hf hz) he

end Googology.PFR
