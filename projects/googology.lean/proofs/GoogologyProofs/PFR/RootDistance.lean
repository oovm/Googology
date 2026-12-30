module
public import GoogologyProofs.PFR.RootSlot

@[expose] public section

namespace Googology.PFR

/-! ## The full cube of auxiliary integers at the actual input -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def atRoot (a b : ℕ) (v : Finset ℕ) (r c : ℕ → ℕ) (s : Finset ℕ) :=
  a*mixedProduct v r c s+b

theorem atRootEmpty (a b : ℕ) (v : Finset ℕ) (r c : ℕ → ℕ) :
    atRoot a b v r c ∅ = a*(∏ i ∈ v, r i)+b := by
  simp [atRoot,mixedProduct,swapAt]

theorem rootRange {a b q : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (ha : 0 < a)
    (hc : ValidCuts q v r c) (s : Finset ℕ) :
    0 < atRoot a b v r c s ∧ atRoot a b v r c s ≤ atRoot a b v r c ∅ := by
  have hm (i : ℕ) (hi : i ∈ v) : 0 < swapAt r c s i ∧ swapAt r c s i ≤ r i := by
    obtain ⟨hp,h1,h2⟩ := cutRange (hc i hi).2.1
    unfold swapAt;split
    · exact ⟨h1,h2.le⟩
    · exact ⟨hp.pos,le_rfl⟩
  have h1 : 0 < mixedProduct v r c s := by
    induction v using Finset.induction_on with
    | empty => simp [mixedProduct]
    | @insert i v hi ih =>
      unfold mixedProduct;rw [Finset.prod_insert hi]
      exact Nat.mul_pos (hm i (Finset.mem_insert_self _ _)).1
        (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj)) (fun j hj => hm j (Finset.mem_insert_of_mem hj)))
  rw [atRootEmpty]
  exact ⟨Nat.add_pos_left (Nat.mul_pos ha h1) _,Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i hi => (hm i hi).2))) _⟩

theorem rootDistance {q i a b : ℕ} {v s t : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (ha : 0 < a) (hc : ValidCuts q v r c) (hi : i ∈ v) (he : i ∈ symmDiff s t)
    (hm : ∀ j ∈ symmDiff s t, i ≤ j) :
    let z := Nat.dist (atRoot a b v r c s) (atRoot a b v r c t)
    0 < z ∧ z.factorization q = a.factorization q+i := by
  obtain ⟨h1,h2⟩ := mixedDistance hq hc hi he hm
  simp only [atRoot,Nat.dist_add_add_right,Nat.dist_mul_left]
  exact ⟨Nat.mul_pos ha h1,by rw [Nat.factorization_mul ha.ne' h1.ne',Finsupp.add_apply,h2]⟩

theorem rootCount {q a : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (ha : 0 < a) (hc : ValidCuts q v r c) (b : ℕ) :
    (v.powerset.image (atRoot a b v r c)).card = 2^v.card := by
  have hi : Set.InjOn (atRoot a b v r c) ↑v.powerset := by
    intro s hs t ht heq
    by_contra h
    have hn := Finset.symmDiff_nonempty.mpr h
    let i := (symmDiff s t).min' hn
    have he := Finset.min'_mem (symmDiff s t) hn
    have him : i ∈ v := by
      rcases Finset.mem_symmDiff.mp he with h1|h1
      · exact Finset.mem_powerset.mp hs h1.1
      · exact Finset.mem_powerset.mp ht h1.1
    have hm (k) (hk : k ∈ symmDiff s t) : i ≤ k := Finset.min'_le _ _ hk
    have hh := (rootDistance (b:=b) hq ha hc him he hm).1
    rw [heq] at hh;unfold Nat.dist at hh;omega
  rw [Finset.card_image_of_injOn hi,Finset.card_powerset]

end Googology.PFR
