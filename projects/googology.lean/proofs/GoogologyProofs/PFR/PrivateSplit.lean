module
public import GoogologyProofs.PFR.PrivateCones

@[expose] public section

namespace Googology.PFR

/-! ## A split with private targets reachable from the original input -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def SplitSite (n K : ℕ) (v : Finset ℕ) : Prop :=
  ∃ w : ℕ, (w = n ∨ ∃ p ∈ Reach n, w = p-1) ∧
    ∃ u ⊆ w.primeFactors, K < u.card ∧ PrivateCover u v

theorem splitUp {n K p : ℕ} {v t : Finset ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (ht : t ⊆ v) (h : SplitSite (p-1) K t) : SplitSite n K v := by
  obtain ⟨w,hw,u,hu,hc,hv⟩ := h
  have hc' := reachSpec hn
  have hm := hc'.1 p hp hd hp.one_lt
  refine ⟨w,Or.inr ?_,u,hu,hc,?_⟩
  · rcases hw with he | ⟨r,hr,he⟩
    · exact ⟨p,hm,he⟩
    have hs : Covers 1 (p-1) (Reach n) := ⟨hc'.2 _ hm,hc'.2⟩
    exact ⟨r,hitsMinimal (Nat.sub_pos_of_lt hp.one_lt) hs hr,he⟩
  · intro a ha
    obtain ⟨r,hr,hh⟩ := hv a ha
    exact ⟨r,ht hr,hh⟩

theorem coneCover {n : ℕ} (hn : 0 < n) : Reach n ⊆ n.primeFactors.biUnion cone := by
  apply hitsMinimal hn
  constructor
  · intro p hp hd _
    exact Finset.mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,Finset.mem_insert_self _ _⟩
  · intro p hp q hq hd hb
    obtain ⟨r,hr,hp'⟩ := Finset.mem_biUnion.mp hp
    have hrp := (Nat.mem_primeFactors.mp hr).1
    have hc := reachSpec (Nat.sub_pos_of_lt hrp.one_lt)
    refine Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_insert_of_mem ?_⟩
    rcases Finset.mem_insert.mp hp' with rfl|hm
    · exact hc.1 q hq hd hb
    · exact hc.2 p hm q hq hd hb

theorem splitOrSmall {n d K : ℕ} {v : Finset ℕ} (hn : 0 < n) (ht : ¬ Tall d n)
    (hv : v ⊆ Reach n) (hf : ¬ SplitSite n K v) : v.card+1 ≤ (K+1)^d := by
  induction d generalizing n v with
  | zero =>
    change ¬ 1 < n at ht
    have he : n = 1 := by omega
    subst n
    have he' : Reach 1 = ∅ := by simp [Reach,hitAbove,hitPrimes.eq_1]
    rw [he'] at hv;rw [Finset.subset_empty.mp hv];simp
  | succ d ih =>
    obtain ⟨u,hu,hcover,hpriv⟩ := minimalCones (hv.trans (coneCover hn))
    have hle : u.card ≤ K := le_of_not_gt (fun h => hf ⟨n,Or.inl rfl,u,hu,h,hpriv⟩)
    let g := fun p : ℕ => insert p (v ∩ Reach (p-1))
    have hg (p : ℕ) (hm : p ∈ u) : (g p).card ≤ (K+1)^d := by
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hu hm)
      have ht' : ¬ Tall d (p-1) := fun h => ht ⟨p,hp,hd,h⟩
      have hf' : ¬ SplitSite (p-1) K (v ∩ Reach (p-1)) :=
        fun h => hf (splitUp hn hp hd Finset.inter_subset_left h)
      exact (Finset.card_insert_le _ _).trans
        (ih (Nat.sub_pos_of_lt hp.one_lt) ht' Finset.inter_subset_right hf')
    have hsub : v ⊆ u.biUnion g := by
      intro a ha
      obtain ⟨p,hp,hmem⟩ := Finset.mem_biUnion.mp (hcover ha)
      refine Finset.mem_biUnion.mpr ⟨p,hp,?_⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact Finset.mem_insert.mpr (.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨ha,h⟩)
    have h1 := Finset.sum_le_card_nsmul u (fun p => (g p).card) _ hg
    rw [smul_eq_mul] at h1
    have h2 := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (h1.trans (Nat.mul_le_mul_right _ hle)))
    rw [Nat.pow_succ',Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h2 (Nat.pow_pos (Nat.succ_pos _))

end Googology.PFR
