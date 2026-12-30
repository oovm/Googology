module
public import GoogologyProofs.PFR.MixedDistance

@[expose] public section

namespace Googology.PFR

/-! ## An affine context built from an actual predecessor path back to the input -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- A root slot, or descent from an existing slot through one prime occurrence. -/
inductive RootSlot (n : ℕ) : ℕ → ℕ → ℕ → Prop where
  | root : RootSlot n n 1 0
  | descend {w a b p c : ℕ} : RootSlot n w a b → p.Prime → 0 < c → w = c*p →
      RootSlot n (p-1) (a*c) (a*c+b)

theorem slotIdentity {n w a b : ℕ} (h : RootSlot n w a b) : 0 < a ∧ n = a*w+b := by
  induction h with
  | root => exact ⟨by decide,by simp⟩
  | @descend w a b p c h hp hc he ih =>
    refine ⟨Nat.mul_pos ih.1 hc,?_⟩
    calc
      n = a*(c*p)+b := by rw [← he];exact ih.2
      _ = a*c*(p-1+1)+b := by rw [Nat.sub_add_cancel hp.pos,Nat.mul_assoc]
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]

theorem slotPrime {n w a b : ℕ} (hw : 0 < w) (hs : RootSlot n w a b) :
    ∀ p ∈ Reach w, ∃ u v, RootSlot n (p-1) u v := by
  classical
  let s := (Reach w).filter (fun p => ∃ u v, RootSlot n (p-1) u v)
  have hc := reachSpec hw
  have step {x i j r : ℕ} (h : RootSlot n x i j) (hx : 0 < x) (hr : r.Prime) (hd : r ∣ x) :
      ∃ u v, RootSlot n (r-1) u v := by
    have he : x = (x/r)*r := (Nat.div_mul_cancel hd).symm
    exact ⟨_,_,.descend h hr (Nat.div_pos (Nat.le_of_dvd hx hd) hr.pos) he⟩
  have hcov : Covers 1 w s := by
    constructor
    · intro p hp hd h1
      exact Finset.mem_filter.mpr ⟨hc.1 p hp hd h1,step hs hw hp hd⟩
    · intro p hp q hq hd h1
      obtain ⟨hm,i,j,hslot⟩ := Finset.mem_filter.mp hp
      have hpos := Nat.sub_pos_of_lt (reachPrime hw hm).one_lt
      exact Finset.mem_filter.mpr ⟨hc.2 p hm q hq hd h1,step hslot hpos hq hd⟩
  intro p hp
  exact (Finset.mem_filter.mp (hitsMinimal (c:=1) hw hcov hp)).2

theorem slotOfSite {n w : ℕ} (hn : 0 < n) (hw : w = n ∨ ∃ p ∈ Reach n, w = p-1) :
    0 < w ∧ ∃ a b, RootSlot n w a b := by
  rcases hw with rfl | ⟨p,hp,rfl⟩
  · exact ⟨hn,1,0,.root⟩
  · exact ⟨Nat.sub_pos_of_lt (reachPrime hn hp).one_lt,slotPrime hn .root p hp⟩

theorem branchProduct {w : ℕ} {v : Finset ℕ} {r : ℕ → ℕ} (hw : 0 < w)
    (hr : Set.InjOn r ↑v) (hd : ∀ i ∈ v, r i ∈ w.primeFactors) :
    ∃ c : ℕ, 0 < c ∧ w = c*(∏ i ∈ v, r i) := by
  have hs : v.image r ⊆ w.primeFactors := by
    intro a ha;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha;exact hd _ hi
  have h1 := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans (Nat.prod_primeFactors_dvd w)
  rw [Finset.prod_image hr] at h1
  obtain ⟨c,hc⟩ := h1
  refine ⟨c,?_,by rw [Nat.mul_comm];exact hc⟩
  by_contra! h;rw [show c = 0 by omega,Nat.mul_zero] at hc;omega

end Googology.PFR
