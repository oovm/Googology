module
public import GoogologyProofs.PFR.OrderSpread

@[expose] public section

namespace Googology.PFR

/-! ## Minimal covers of targets by the children of one node -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def cone (p : ℕ) := insert p (Reach (p-1))

def PrivateCover (s v : Finset ℕ) : Prop :=
  ∀ p ∈ s, ∃ r ∈ v, r ∈ cone p ∧ ∀ q ∈ s, q ≠ p → r ∉ cone q

theorem minimalCones {s v : Finset ℕ} (h : v ⊆ s.biUnion cone) :
    ∃ u ⊆ s, v ⊆ u.biUnion cone ∧ PrivateCover u v := by
  classical
  let good := s.powerset.filter (fun w => v ⊆ w.biUnion cone)
  have hg : s ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image good Finset.card ⟨s,hg⟩
  obtain ⟨hsub,hcover⟩ := Finset.mem_filter.mp hu
  have hle := Finset.mem_powerset.mp hsub
  refine ⟨u,hle,hcover,?_⟩
  intro p hp
  have hbad : ¬ v ⊆ (u.erase p).biUnion cone := by
    intro he
    have hm : u.erase p ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hle),he⟩
    exact (not_le.mpr (Finset.card_erase_lt_of_mem hp)) (hmin _ hm)
  rw [Finset.subset_iff] at hbad
  push Not at hbad
  obtain ⟨r,hr,hnot⟩ := hbad
  have he (q : ℕ) (hq : q ∈ u) (hne : q ≠ p) : r ∉ cone q := fun hv =>
    hnot (Finset.mem_biUnion.mpr ⟨q,Finset.mem_erase.mpr ⟨hne,hq⟩,hv⟩)
  obtain ⟨q,hq,hqr⟩ := Finset.mem_biUnion.mp (hcover hr)
  have hqp : q = p := by by_contra hn;exact he q hq hn hqr
  exact ⟨r,hr,hqp ▸ hqr,he⟩

theorem coneNested {p r : ℕ} (hp : p.Prime) (hr : r ∈ cone p) : cone r ⊆ cone p := by
  rcases Finset.mem_insert.mp hr with h | hm
  · rw [h]
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have hc := reachSpec hn
  have hrp := reachPrime hn hm
  have hs : Covers 1 (r-1) (Reach (p-1)) := ⟨hc.2 _ hm,hc.2⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with h | h
  · exact Finset.mem_insert_of_mem (h.symm ▸ hm)
  · exact Finset.mem_insert_of_mem (hitsMinimal (Nat.sub_pos_of_lt hrp.one_lt) hs h)

theorem privateDisjoint {s v : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (h : PrivateCover s v) :
    ∃ f : ℕ → ℕ, (∀ p ∈ s, f p ∈ v ∧ f p ∈ cone p) ∧
      ∀ p ∈ s, ∀ q ∈ s, q ≠ p → ∀ a ∈ cone q, f p ∉ cone a := by
  have hex (p : ℕ) : ∃ r : ℕ, p ∈ s → r ∈ v ∧ r ∈ cone p ∧ ∀ q ∈ s, q ≠ p → r ∉ cone q := by
    by_cases hp : p ∈ s
    · obtain ⟨r,hr,he⟩ := h p hp;exact ⟨r,fun _ => ⟨hr,he⟩⟩
    · exact ⟨0,fun h1 => (hp h1).elim⟩
  choose f hf using hex
  refine ⟨f,fun p hp => ⟨(hf p hp).1,(hf p hp).2.1⟩,?_⟩
  intro p hp q hq hne a ha hhit
  exact (hf p hp).2.2 q hq hne (coneNested (hs q hq) ha hhit)

end Googology.PFR
