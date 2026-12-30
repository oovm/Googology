module
public import GoogologyProofs.PFR.RootFamily

@[expose] public section

namespace Googology.PFR

/-! ## Transport distinct orders at private targets through a single split -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def cutBudget (B : ℕ) := ((B+1)*(B+1)+(B+1+1))*((B+1)*(B+1)+(B+1+1))

theorem privateOrders {w q : ℕ} {s v : Finset ℕ} (hq : q.Prime) (hs : s ⊆ w.primeFactors)
    (hpriv : PrivateCover s v) (hgt : ∀ p ∈ v, q < p) (hi : Set.InjOn (orderAt q) ↑v) :
    ∃ e : ℕ → ℕ, Set.InjOn e ↑s ∧ ∀ r ∈ s, q < r ∧ CutPair q r (e r) := by
  have hpr : ∀ p ∈ s, Nat.Prime p := fun _ hp => (Nat.mem_primeFactors.mp (hs hp)).1
  obtain ⟨f,hf,hd⟩ := privateDisjoint hpr hpriv
  refine ⟨fun r => orderAt q (f r),?_,?_⟩
  · intro r hr p hp he
    have heq := hi (hf r hr).1 (hf p hp).1 he
    by_contra hn
    exact hd r hr p hp (Ne.symm hn) p (Finset.mem_insert_self _ _) (heq.symm ▸ (hf p hp).2)
  · intro r hr
    obtain ⟨hm,hc⟩ := hf r hr
    obtain ⟨hle,hcut⟩ := conePair (hpr r hr) hq (hgt _ hm) hc
    exact ⟨(hgt _ hm).trans_le hle,hcut⟩

theorem familyFromSplit {n q B : ℕ} {v : Finset ℕ} (hn : 0 < n) (hq : q.Prime)
    (hgt : ∀ p ∈ v, q < p) (hi : Set.InjOn (orderAt q) ↑v) (h : SplitSite n (cutBudget B) v) :
    ∃ u : Finset ℕ, ∃ a b : ℕ, ∃ r c : ℕ → ℕ, RootFamily n q B u a b r c := by
  obtain ⟨w,hw,s,hs,hcard,hpriv⟩ := h
  obtain ⟨hw0,g,b,hslot⟩ := slotOfSite hn hw
  obtain ⟨e,hinj,he⟩ := privateOrders hq hs hpriv hgt hi
  unfold cutBudget at hcard
  obtain ⟨u,hu,⟨r,c,hr,hcut⟩,hsep⟩ := cutSelection (B:=B+1) hcard hinj
    (fun p hp => (he p hp).2) (Nat.succ_pos _)
  obtain ⟨f,hf,hprod⟩ := branchProduct hw0 hr (fun i hi => hs (hcut i hi).1)
  refine ⟨u,g*f,b,r,c,⟨w,g,f,hslot,hf,rfl,hprod⟩,hu,hr,?_,hsep⟩
  intro i him
  obtain ⟨hm,h1,h2⟩ := hcut i him
  exact ⟨(he _ hm).1,h1,h2,(Nat.zero_le _).trans_lt (hsep i him).1⟩

theorem familyFromTargets {n q B d : ℕ} {v : Finset ℕ} (hn : 0 < n) (hq : q.Prime)
    (hgt : ∀ p ∈ v, q < p) (hi : Set.InjOn (orderAt q) ↑v) (hv : v ⊆ Reach n)
    (ht : ¬ Tall d n) (hc : (cutBudget B+1)^d ≤ v.card) :
    ∃ u : Finset ℕ, ∃ a b : ℕ, ∃ r c : ℕ → ℕ, RootFamily n q B u a b r c := by
  apply familyFromSplit hn hq hgt hi
  by_contra h
  have := (splitOrSmall hn ht hv h).trans hc;omega

end Googology.PFR
