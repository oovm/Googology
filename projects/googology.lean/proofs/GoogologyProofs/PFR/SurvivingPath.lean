module
public import GoogologyProofs.PFR.HitClosure
public import GoogologyProofs.PFR.Feedback

@[expose] public section

namespace Googology.PFR

/-! ## Chains surviving an arbitrary deletion from the full set of hits -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Reach (n : ℕ) := hitAbove 1 n 1

theorem reachSpec {n : ℕ} (hn : 0 < n) : Covers 1 n (Reach n) := hitsCover 1 n 1 hn

theorem reachPrime {n p : ℕ} (hn : 0 < n) (hp : p ∈ Reach n) : p.Prime := by
  let s := (Reach n).filter Nat.Prime
  have hc := reachSpec hn
  have hs : Covers 1 n s := by
    refine ⟨fun q hq hd h => Finset.mem_filter.mpr ⟨hc.1 q hq hd h,hq⟩,?_⟩
    intro r hr q hq hd h
    exact Finset.mem_filter.mpr ⟨hc.2 r (Finset.mem_filter.mp hr).1 q hq hd h,hq⟩
  exact (Finset.mem_filter.mp (hitsMinimal (c:=1) hn hs hp)).2

theorem reachMono {b n : ℕ} (hb : 1 ≤ b) (hn : 0 < n) : hitAbove b n 1 ⊆ Reach n := by
  have hc := reachSpec hn
  exact hitsMinimal hn ⟨fun p hp hd h => hc.1 _ hp hd (hb.trans_lt h),
    fun p hm q hq hd h => hc.2 p hm _ hq hd (hb.trans_lt h)⟩

theorem reachShort {d n : ℕ} (hn : 0 < n) (ht : ¬ Tall d n) :
    ∀ p ∈ Reach n, ¬ Tall d p := by
  classical
  let s := (Reach n).filter (fun p => ¬ Tall d p)
  have hc := reachSpec hn
  have hs : Covers 1 n s := by
    refine ⟨fun p hp hd h => Finset.mem_filter.mpr ⟨hc.1 p hp hd h,shallowDiv d n p hd hn ht⟩,?_⟩
    intro p hmem q hq hd h
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hmem
    refine Finset.mem_filter.mpr ⟨hc.2 p hp q hq hd h,?_⟩
    intro hq'
    have hpr := reachPrime hn hp
    have hpred : Tall d (p-1) := by
      by_contra hh
      exact shallowDiv d _ q hd (Nat.sub_pos_of_lt hpr.one_lt) hh hq'
    exact hp' (tallPred d p hpr.pos ⟨p,hpr,dvd_refl _,hpred⟩)
  intro p hp
  exact (Finset.mem_filter.mp (hitsMinimal (c:=1) hn hs hp)).2

def HitPath (s : Finset ℕ) : ℕ → ℕ → Prop
  | 0, p => p ∈ s
  | d+1, p => p ∈ s ∧ ∃ q : ℕ, q ∣ p-1 ∧ HitPath s d q

theorem pathMem {s : Finset ℕ} {d p : ℕ} (h : HitPath s d p) : p ∈ s := by
  cases d with
  | zero => exact h
  | succ => exact h.1

theorem pathTall {s : Finset ℕ} {d p : ℕ} (hs : ∀ q ∈ s, Nat.Prime q) (h : HitPath s d p) :
    Tall d p := by
  induction d generalizing p with
  | zero => exact (hs p (pathMem h)).one_lt
  | succ d ih =>
    obtain ⟨hp,q,hd,hq⟩ := h
    have hpr := hs p hp
    have hq' := ih hq
    have ht : Tall d (p-1) := by
      by_contra hh
      exact shallowDiv d _ q hd (Nat.sub_pos_of_lt hpr.one_lt) hh hq'
    exact ⟨p,hpr,dvd_refl _,ht⟩

theorem pathForcesTall {s : Finset ℕ} {d p n : ℕ} (hn : 0 < n) (hs : s ⊆ Reach n)
    (h : HitPath s d p) : Tall d n := by
  by_contra hh
  exact reachShort hn hh _ (hs (pathMem h)) (pathTall (fun _ hm => reachPrime hn (hs hm)) h)

end Googology.PFR
