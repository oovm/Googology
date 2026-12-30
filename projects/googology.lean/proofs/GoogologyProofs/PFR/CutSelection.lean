module
public import GoogologyProofs.PFR.AdjacentCuts

@[expose] public section

namespace Googology.PFR

/-! ## A large injective collection of cuts, one per branch -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def CutTable (q : ℕ) (s : Finset ℕ) (v : Finset ℕ) : Prop :=
  ∃ r b : ℕ → ℕ, Set.InjOn r ↑v ∧
    ∀ e ∈ v, r e ∈ s ∧ PathCut (r e) (b e) ∧ cutOrder q (r e) (b e) = e

theorem tableOfImage {q : ℕ} {s v : Finset ℕ} {f : ℕ → ℕ} (hv : v ⊆ s.image f)
    (hh : ∀ p ∈ s, 0 < f p → ∃ b, PathCut p b ∧ cutOrder q p b = f p)
    (hp : ∀ e ∈ v, 0 < e) : CutTable q s v := by
  have hex (e : ℕ) : ∃ p b : ℕ, e ∈ v → p ∈ s ∧ PathCut p b ∧ cutOrder q p b = e ∧ f p = e := by
    by_cases he : e ∈ v
    · obtain ⟨p,hm,hf⟩ := Finset.mem_image.mp (hv he)
      obtain ⟨b,hb,hd⟩ := hh p hm (hf.symm ▸ hp e he)
      exact ⟨p,b,fun _ => ⟨hm,hb,hd.trans hf,hf⟩⟩
    · exact ⟨0,0,fun h => (he h).elim⟩
  choose r b hr using hex
  refine ⟨r,b,?_,fun e he => ⟨(hr e he).1,(hr e he).2.1,(hr e he).2.2.1⟩⟩
  intro e he g hg heq
  exact (hr e he).2.2.2.symm.trans ((congrArg f heq).trans (hr g hg).2.2.2)

theorem cutImage {q K : ℕ} {s : Finset ℕ} {e : ℕ → ℕ} (hc : K*K < s.card)
    (hi : Set.InjOn e ↑s) (hp : ∀ p ∈ s, CutPair q p (e p)) :
    ∃ f : ℕ → ℕ, K < (s.image f).card ∧
      ∀ p ∈ s, 0 < f p → ∃ b, PathCut p b ∧ cutOrder q p b = f p := by
  have hex (p : ℕ) : ∃ d : ℕ, p ∈ s →
      (∃ b, PathCut p b ∧ cutOrder q p b = d+e p) ∧
      (0 < d → ∃ b, PathCut p b ∧ cutOrder q p b = d) := by
    by_cases hm : p ∈ s
    · obtain ⟨b,d,hb,hv,hh⟩ := hp p hm
      exact ⟨d,fun _ => ⟨⟨b,hb,hv⟩,hh⟩⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose g hg using hex
  let f := fun p => g p+e p
  by_cases h : K < (s.image f).card
  · exact ⟨f,h,fun p hm _ => (hg p hm).1⟩
  refine ⟨g,?_,fun p hm => (hg p hm).2⟩
  by_contra! hn
  have hcard : s.card ≤ ((s.image f) ×ˢ (s.image g)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (f p,g p))
    · exact fun p hm => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hm,Finset.mem_image_of_mem g hm⟩
    · intro p hm r hr he
      have h1 : f p = f r := congrArg Prod.fst he
      have h2 : g p = g r := congrArg Prod.snd he
      unfold f at h1;exact hi hm hr (by omega)
  rw [Finset.card_product] at hcard
  exact not_lt.mpr (hcard.trans (Nat.mul_le_mul (le_of_not_gt h) hn)) hc

theorem cutSelection {q B : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hc : (B*B+(B+1))*(B*B+(B+1)) < s.card) (hi : Set.InjOn e ↑s)
    (hp : ∀ p ∈ s, CutPair q p (e p)) (hb : 0 < B) :
    ∃ v : Finset ℕ, B < v.card ∧ CutTable q s v ∧ ∀ i ∈ v, B < i ∧ ∀ j ∈ v, i < j → i+B ≤ j := by
  obtain ⟨f,hf,hh⟩ := cutImage hc hi hp
  obtain ⟨a,_,v,hv,hm⟩ := commonResidue hf hb le_rfl
  refine ⟨v,hv,tableOfImage (f:=f) (fun i hi => (hm i hi).1) hh
    (fun i hi => hb.trans (hm i hi).2.1),?_⟩
  intro i hi
  refine ⟨(hm i hi).2.1,?_⟩
  intro j hj h
  exact orderSpacing h ((hm i hi).2.2.trans (hm j hj).2.2.symm)

end Googology.PFR
