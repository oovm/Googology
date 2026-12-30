module
public import GoogologyProofs.PFR.ShiftedRoot

@[expose] public section

namespace Googology.PFR

/-! ## A charged family at one actual slot and its consequences for the initial integer -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def RootFamily (n q B : ℕ) (v : Finset ℕ) (a b : ℕ) (r c : ℕ → ℕ) : Prop :=
  (∃ w u f : ℕ, RootSlot n w u b ∧ 0 < f ∧ a = u*f ∧ w = f*(∏ i ∈ v, r i)) ∧
  B+1 < v.card ∧ Set.InjOn r ↑v ∧ ValidCuts q v r c ∧
  ∀ i ∈ v, B+1 < i ∧ ∀ j ∈ v, i < j → i+(B+1) ≤ j

theorem familyBase {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (h : RootFamily n q B v a b r c) :
    0 < a ∧ atRoot a b v r c ∅ = n := by
  obtain ⟨w,u,f,hs,hf,ha,hw⟩ := h.1
  obtain ⟨hu,he⟩ := slotIdentity hs
  exact ⟨ha.symm ▸ Nat.mul_pos hu hf,by rw [atRootEmpty,ha,Nat.mul_assoc,← hw,← he]⟩

theorem lossMass {q : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hv : ValidCuts q v r c) :
    q^(∑ i ∈ v, i) ≤ ∏ i ∈ v, r i := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    obtain ⟨_,hc,he,_⟩ := hv i (Finset.mem_insert_self _ _)
    have hd : q^i ∣ r i-c i := Nat.pow_dvd_of_le_of_pow_dvd he.ge (Nat.ordProj_dvd _ _)
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt (cutRange hc).2.2) hd
    rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
    exact Nat.mul_le_mul (by omega) (ih (fun k hk => hv k (Finset.mem_insert_of_mem hk)))

theorem rootMass {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (h : RootFamily n q B v a b r c) :
    q^(a.factorization q + ∑ i ∈ v, i) ≤ n := by
  obtain ⟨ha,he⟩ := familyBase h
  rw [atRootEmpty] at he
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.le_of_dvd ha (Nat.ordProj_dvd a q)) (lossMass h.2.2.2.1)).trans (by omega)

theorem familyShift {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (h : RootFamily n q B v a b r c) (t : ℕ) :
    ∃ w ⊆ v, B < w.card ∧ ∀ s ⊆ w, ∀ i ∈ s, (∀ j ∈ s, i ≤ j) →
      let y := atRoot a b v r c s
      0 < y ∧ y < n ∧ (n-y).factorization q = a.factorization q+i ∧
      (y+t).factorization q = min ((n+t).factorization q) (a.factorization q+i) := by
  obtain ⟨ha,he⟩ := familyBase h
  have hc := h.2.2.2.1
  obtain ⟨w,hw,hl,hs⟩ := avoidTie (t:=t) hq ha hc he
  refine ⟨w,hw,by have := h.2.1;omega,?_⟩
  intro s hv i hi hm
  obtain ⟨h1,h2,h3⟩ := rootLoss hq ha hc he (hv.trans hw) hi hm
  exact ⟨h1,h2,h3,hs s hv i hi hm⟩

end Googology.PFR
