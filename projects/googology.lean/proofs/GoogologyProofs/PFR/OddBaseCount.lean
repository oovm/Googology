module
public import GoogologyProofs.PFR.SurvivingPath
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Googology.PFR

/-! ## Count odd parts by the positive valuations occurring in each coordinate -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def orderAt (q p : ℕ) := (p-1).factorization q

def oddBase (p : ℕ) := (p-1) / 2^(orderAt 2 p)

def orders (s : Finset ℕ) (q : ℕ) := (s.image (orderAt q)).erase 0

theorem memOrders {s : Finset ℕ} {q e : ℕ} : e ∈ orders s q ↔
    e ≠ 0 ∧ ∃ p ∈ s, orderAt q p = e := by
  rw [orders,Finset.mem_erase,Finset.mem_image]

theorem oddBaseSplit {p : ℕ} (hp : p.Prime) :
    0 < oddBase p ∧ ¬ 2 ∣ oddBase p ∧ p-1 = oddBase p * 2^(orderAt 2 p) := by
  have hd := Nat.ordProj_dvd (p-1) 2
  have he : oddBase p * 2^(orderAt 2 p) = p-1 := Nat.div_mul_cancel hd
  have hpos : 0 < oddBase p := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.zero_mul] at he;have := hp.one_lt;omega)
  refine ⟨hpos,?_,he.symm⟩
  intro h
  have h1 := Nat.prime_two.factorization_pos_of_dvd hpos.ne' h
  unfold oddBase orderAt at h1
  rw [Nat.factorization_ordCompl] at h1
  simp at h1

theorem oddBaseVal {p q : ℕ} (hq : q ≠ 2) : (oddBase p).factorization q = orderAt q p := by
  unfold oddBase orderAt
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne hq]

theorem oddBaseCount {s t : Finset ℕ} {K : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ t)
    (hk : ∀ q ∈ t, q ≠ 2 → (orders s q).card ≤ K) :
    (s.image oddBase).card ≤ (K+1)^t.card := by
  let u := t.erase 2
  let V (q : ↥u) := insert 0 (orders s q)
  have hm (a : ↥(s.image oddBase)) (q : ↥u) : a.val.factorization q.val ∈ V q := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp a.property
    rw [← he,oddBaseVal (Finset.mem_erase.mp q.property).1]
    by_cases h : orderAt q p = 0
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (memOrders.mpr ⟨h,p,hp,rfl⟩)
  let f : ↥(s.image oddBase) → ((q : ↥u) → ↥(V q)) := fun a q => ⟨_,hm a q⟩
  have hzero (a : ↥(s.image oddBase)) (q : ℕ) (h : q ∉ u) : a.val.factorization q = 0 := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp a.property
    rw [← he]
    by_cases hq : q = 2
    · subst q;exact Nat.factorization_eq_zero_of_not_dvd (oddBaseSplit (hs p hp)).2.1
    rw [oddBaseVal hq,orderAt]
    by_cases hpr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h (Finset.mem_erase.mpr ⟨hq,ht p hp q hpr hd⟩))
    exact Nat.factorization_eq_zero_of_not_prime _ hpr
  have hpos (a : ↥(s.image oddBase)) : a.val ≠ 0 := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp a.property
    rw [← he];exact (oddBaseSplit (hs p hp)).1.ne'
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Nat.factorization_inj (hpos a) (hpos b)
    ext q
    by_cases hq : q ∈ u
    · exact congrArg Subtype.val (congrFun he ⟨q,hq⟩)
    · rw [hzero a q hq,hzero b q hq]
  have h1 := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_pi] at h1
  have h2 (q : ↥u) (_ : q ∈ Finset.univ) : Fintype.card ↥(V q) ≤ K+1 := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp q.property
    rw [Fintype.card_coe]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hk q hmem hne))
  have h3 := h1.trans (Finset.prod_le_pow_card _ _ _ h2)
  rw [Finset.card_univ,Fintype.card_coe] at h3
  exact h3.trans (Nat.pow_le_pow_right (Nat.succ_pos _) Finset.card_erase_le)

end Googology.PFR
