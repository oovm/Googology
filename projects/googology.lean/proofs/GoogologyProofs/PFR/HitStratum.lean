module
public import GoogologyProofs.PFR.OddBaseCount

@[expose] public section

namespace Googology.PFR

/-! ## An exact depth stratum in the remaining graph -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

open Classical in
noncomputable def shallowSet (s : Finset ℕ) (d : ℕ) := s.filter (fun p => ¬ HitPath s d p)

noncomputable def stratum (s : Finset ℕ) (d : ℕ) := shallowSet s (d+1) \ shallowSet s d

theorem memShallow {s : Finset ℕ} {d p : ℕ} :
    p ∈ shallowSet s d ↔ p ∈ s ∧ ¬ HitPath s d p := by
  classical
  exact Finset.mem_filter

theorem memStratum {s : Finset ℕ} {d p : ℕ} :
    p ∈ stratum s d ↔ HitPath s d p ∧ ¬ HitPath s (d+1) p := by
  rw [stratum,Finset.mem_sdiff,memShallow,memShallow]
  exact ⟨fun h => ⟨by by_contra hn;exact h.2 ⟨h.1.1,hn⟩,h.1.2⟩,
    fun h => ⟨⟨pathMem h.1,h.2⟩,fun hv => hv.2 h.1⟩⟩

theorem stratumSub (s : Finset ℕ) (d : ℕ) : stratum s d ⊆ s :=
  fun _ hp => pathMem (memStratum.mp hp).1

theorem stratumSupport {s x : Finset ℕ} {d : ℕ}
    (hc : ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ s ∪ x) :
    ∀ p ∈ stratum s d, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ shallowSet s d ∪ x := by
  intro p hp q hq hd
  have hm := stratumSub s d hp
  rcases Finset.mem_union.mp (hc p hm q hq hd) with h | h
  · exact Finset.mem_union_left _ (memShallow.mpr ⟨h,fun hh =>
      (memStratum.mp hp).2 ⟨hm,q,hd,hh⟩⟩)
  · exact Finset.mem_union_right _ h

def family (s : Finset ℕ) (a : ℕ) := s.filter (fun p => oddBase p = a)

def Variation (s : Finset ℕ) (K : ℕ) : Prop :=
  (∃ q : ℕ, q.Prime ∧ 2 < q ∧ K < (orders s q).card) ∨
  ∃ a : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ K < (family s a).card

theorem layerBound {s t : Finset ℕ} {K : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ t) (hv : ¬ Variation s K) :
    s.card ≤ K*(K+1)^t.card := by
  have ho (q : ℕ) (_ : q ∈ t) (hne : q ≠ 2) : (orders s q).card ≤ K := by
    by_contra! h
    obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.zero_le K |>.trans_lt h)
    obtain ⟨he',p,_,rfl⟩ := memOrders.mp he
    have hp : q.Prime := by
      by_contra hn;exact he' (Nat.factorization_eq_zero_of_not_prime _ hn)
    have := hp.two_le
    exact hv (.inl ⟨q,hp,by omega,h⟩)
  have hf (a : ℕ) (ha : a ∈ s.image oddBase) : (family s a).card ≤ K := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,h2,_⟩ := oddBaseSplit (hs p hp)
    exact le_of_not_gt (fun h => hv (.inr ⟨_,h1,h2,h⟩))
  exact (Finset.card_le_mul_card_image (f:=oddBase) s K hf).trans
    (Nat.mul_le_mul_left _ (oddBaseCount hs ht ho))

end Googology.PFR
