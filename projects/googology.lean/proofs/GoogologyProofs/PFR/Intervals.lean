module
public import GoogologyProofs.PFR.Records

@[expose] public section

namespace Googology.PFR

/-! ## Interval certificates in the original order, including multiplicities -/

/-- One rise per level, separated by entries strictly below the current level.
Only the floor 2 permits further copies of its own height. -/
inductive Bands (d : ℕ) : ℕ → List ℕ → Prop
  | stop : Bands d d []
  | low {s h w} : (h < s ∨ (s = 2 ∧ h = 2)) → Bands d s w → Bands d s (h::w)
  | rise {s w} : Bands d (s+1) w → Bands d s ((s+1)::w)

theorem bandsExact (d s : ℕ) (w : List ℕ) (hd : 2 ≤ d) (hs : 2 ≤ s) :
    Bands d s w ↔ need w d = s := by
  induction w generalizing s with
  | nil =>
    rw [need,max_eq_right (by omega : 1 ≤ d)]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .stop
  | cons h w ih =>
    rw [need]
    constructor
    · intro hv
      cases hv with
      | low he ht => rw [(ih _ hs).mp ht]; unfold back; split_ifs <;> omega
      | rise ht => rw [(ih _ (by omega)).mp ht]; unfold back; split_ifs <;> omega
    · intro hv
      have he : (need w d = s ∧ (h < s ∨ (s = 2 ∧ h = 2))) ∨
          (need w d = s+1 ∧ h = s+1) := by
        unfold back at hv; split_ifs at hv <;> omega
      rcases he with ⟨hw,hj⟩|⟨hw,rfl⟩
      · exact .low hj ((ih s hs).mpr hw)
      · exact .rise ((ih (s+1) (by omega)).mpr hw)

/-- A suffix in intervals 6 through d and a prefix below 6, tested only at 5. -/
def Intervals (s d : ℕ) (w : List ℕ) : Prop :=
  ∃ u v : List ℕ, w = u ++ (s+1)::v ∧ (∀ h ∈ u, h ≤ s) ∧ 1 < need u s ∧
    Bands d (s+1) v

theorem splitBands {d s : ℕ} (hs : 2 ≤ s) (hd : s < d) (w : List ℕ)
    (hl : 1 < need w d) (hu : need w d ≤ s) :
    ∃ u v : List ℕ, w = u ++ (s+1)::v ∧ (∀ h ∈ u, h ≤ s) ∧
      need w d = need u s ∧ Bands d (s+1) v := by
  induction w with
  | nil => rw [need] at hu; omega
  | cons h w ih =>
    rw [need] at hl hu
    have ht : 1 < need w d ∧ h ≤ need w d := by
      unfold back at hl; split_ifs at hl <;> omega
    by_cases hh : need w d ≤ s
    · obtain ⟨u,v,he,ha,hb,hc⟩ := ih ht.1 hh
      refine ⟨h::u,v,by rw [he,List.cons_append],?_,?_,hc⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · omega
        · exact ha k hk
      · rw [need,need,hb]
    · have hq : need w d = s+1 ∧ h = s+1 := by
        unfold back at hl hu; split_ifs at hl hu <;> omega
      refine ⟨[],w,by simp [hq.2],by simp,?_,(bandsExact _ _ _ (by omega) (by omega)).mpr hq.1⟩
      rw [need,need,hq.1,hq.2,back];split_ifs <;> omega

theorem intervalIff {d s : ℕ} (hs : 2 ≤ s) (hd : s < d) (w : List ℕ) :
    (1 < need w d ∧ need w d ≤ s) ↔ Intervals s d w := by
  constructor
  · rintro ⟨hl,hu⟩
    obtain ⟨u,v,he,ha,hb,hc⟩ := splitBands hs hd w hl hu
    exact ⟨u,v,he,ha,by omega,hc⟩
  · rintro ⟨u,v,rfl,_,hb,hc⟩
    have hv := (bandsExact _ _ _ (by omega : 2 ≤ d) (by omega : 2 ≤ s)).mp (Bands.rise hc)
    rw [needJoin,hv]
    exact ⟨hb,needFloor _ _ (by omega)⟩

theorem secondIntervals :
    (1 < need (word rest) (graham 1) ∧ need (word rest) (graham 1) ≤ 5) ↔
      Intervals 5 (graham 1) (word rest) :=
  intervalIff (by decide) (by have : 130 < graham 1 := (grahamLarge 0).2; omega) _

theorem intervalRecords {n s d : ℕ} (hn : 0 < n) (hs : 2 ≤ s) (hd : s < d)
    (hv : Intervals s d (word n)) (r : ℕ) (hr : s < r) (ht : r ≤ d) :
    ∃ p : ℕ, SimpleRecord n r p := by
  obtain ⟨hl,hu⟩ := (intervalIff hs hd _).mpr hv
  exact scannedRecord hn (by omega) ht hl (by omega)

end Googology.PFR
