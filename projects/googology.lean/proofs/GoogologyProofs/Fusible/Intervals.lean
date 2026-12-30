module

public import GoogologyProofs.Fusible.Separation
import Mathlib.Tactic.Linarith

/-! Simultaneous open-interval exclusions. Only the endpoints are on a grid:
the possible points in between range over all reals. -/

@[expose] public section
namespace Googology.Fusible
namespace Exclusion

abbrev Table := List (ℕ × ℕ)

def Avoids (s : Table) (x : ℝ) : Prop := ∀ p ∈ s, x ≤ p.1 ∨ (p.2 : ℝ) ≤ x

/-- If a + b + 4096 > 2l and b ≤ B, every (u,v) with u+B+4096 ≤ 2l
forces a ≥ v. No sortedness assumption is needed for soundness. -/
def floorBound (l B : ℕ) : Table → ℕ
  | [] => 0
  | (u,v) :: t => if u+B+4096 ≤ 2*l then v else floorBound l B t

private theorem floor_sound {l B : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ B)
    (lo : 2*l < a+b+4096) {s : Table} (h : Avoids s a) : (floorBound l B s : ℝ) ≤ a := by
  induction s with
  | nil => simpa [floorBound]
  | cons p t ih =>
    obtain ⟨u,v⟩ := p
    rw [floorBound]
    split
    next le =>
      have bound : (u:ℝ)+B+4096 ≤ 2*l := by exact_mod_cast le
      rcases h (u,v) (by simp) with h' | h'
      · change a ≤ u at h'; linarith
      exact h'
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Descend through bounds for the larger input b. If b ≥ v would already
overshoot the right endpoint, exclusion of (u,v) lets us replace B by u. -/
def scan (s : Table) (l r B : ℕ) : Table → Bool
  | [] => decide (B+2048 ≤ l)
  | (u,v) :: t => if B+2048 ≤ l then true else
      if u < B ∧ 2*r ≤ floorBound l B s + v + 4096 then scan s l r u t
      else scan s l r B t

private theorem scan_sound {a b : ℝ} {l r : ℕ} {s t : Table} (ha : 0 ≤ a) (ab : a ≤ b)
    (left : Avoids s a) (right : Avoids t b) (lo : 2*l < a+b+4096)
    (hi : a+b+4096 < 2*r) {B : ℕ} (hb : b ≤ B) (ok : scan s l r B t) : False := by
  have stop : ∀ C : ℕ, b ≤ C → C+2048 ≤ l → False := by
    intro C hC le
    have h : (C:ℝ)+2048 ≤ l := by exact_mod_cast le
    linarith
  induction t generalizing B with
  | nil => exact stop B hb (by simpa [scan] using ok)
  | cons p t ih =>
    obtain ⟨u,v⟩ := p
    have tail : Avoids t b := fun p hp => right p (List.mem_cons_of_mem _ hp)
    rw [scan] at ok
    split at ok
    next le => exact stop B hb le
    split at ok
    next test =>
      have h : 2*(r:ℝ) ≤ (floorBound l B s : ℝ)+v+4096 := by exact_mod_cast test.2
      rcases right (u,v) (by simp) with hu | hv
      · exact ih tail (B := u) hu ok
      change (v:ℝ) ≤ b at hv
      linarith [floor_sound ha hb lo left]
    exact ih tail hb ok

def check (s : Table) := s.all fun p => decide (2*p.2 ≤ 4096) || scan s p.1 p.2 p.1 s

/-- The two inputs lie strictly below the output. If the output were in (l,r),
then both inputs would already be at most l by induction on the legal tree. -/
theorem sound {s : Table} (ok : check s) {x : ℝ} (hx : x ∈ numbers) : Avoids s (4096*x) := by
  obtain ⟨_, e⟩ := hx
  induction e with
  | leaf => intro p _; exact Or.inl (by simp)
  | @node x y h k l r leg il ir =>
    intro p hp
    rcases p with ⟨u,v⟩
    change 4096 * fuse x y ≤ u ∨ (v:ℝ) ≤ 4096 * fuse x y
    by_contra! bad
    have hl := nonneg (show x ∈ numbers from ⟨_,l⟩)
    have hr := nonneg (show y ∈ numbers from ⟨_,r⟩)
    have test := List.all_eq_true.mp ok (u,v) hp
    change (decide (2*v ≤ 4096) || scan s u v u s) = true at test
    unfold fuse at bad
    obtain ⟨a,b⟩ := abs_lt.mp leg
    simp only [Bool.or_eq_true, decide_eq_true_eq] at test
    rcases test with small | good
    · have h : 2*(v:ℝ) ≤ 4096 := by exact_mod_cast small
      linarith
    have top : ∀ z : ℝ, z < (x+y+1)/2 → Avoids s (4096*z) → 4096*z ≤ u := by
      intro z lt avoid
      exact (avoid (u,v) hp).resolve_right (show ¬(v:ℝ) ≤ 4096*z by linarith)
    rcases le_total x y with le | le
    · exact scan_sound (by linarith) (by linarith) il ir (by linarith) (by linarith)
        (top y (by linarith) ir) good
    exact scan_sound (by linarith) (by linarith) ir il (by linarith) (by linarith)
      (top x (by linarith) il) good

/-- Auxiliary intervals for the last two queries. Their endpoints are merely
certificate data; the kernel checks closure, not how they were discovered. -/
def table : Table := [
  (8448, 8449), (8192, 8196), (7936, 7938), (7808, 7812), (7744, 7748), (7712, 7716),
  (7696, 7700), (7688, 7692), (7680, 7688), (7552, 7560), (7488, 7496), (7456, 7464),
  (7440, 7448), (7424, 7440), (7360, 7368), (7328, 7336), (7312, 7320), (7296, 7312),
  (7264, 7272), (7248, 7256), (7232, 7248), (7216, 7224), (7200, 7216), (7168, 7200),
  (7040, 7056), (6976, 6992), (6944, 6960), (6912, 6944), (6848, 6864), (6816, 6832),
  (6784, 6816), (6752, 6768), (6720, 6752), (6656, 6720), (6592, 6608), (6560, 6576),
  (6528, 6560), (6496, 6512), (6464, 6496), (6400, 6464), (6368, 6384), (6336, 6368),
  (6272, 6336), (6144, 6272), (6080, 6096), (6048, 6064), (6016, 6048), (5984, 6000),
  (5952, 5984), (5888, 5952), (5856, 5872), (5824, 5856), (5760, 5824), (5632, 5760),
  (5600, 5616), (5568, 5600), (5504, 5568), (5376, 5504), (5120, 5376), (5112, 5116),
  (5104, 5112), (5088, 5104), (5056, 5088), (4992, 5056), (4864, 4992), (4608, 4864),
  (4096, 4608), (4088, 4092), (4080, 4088), (4064, 4080), (4032, 4064), (3968, 4032),
  (3840, 3968), (3584, 3840), (3072, 3584), (2048, 3072), (0, 2048)]

set_option maxHeartbeats 1600000 in
theorem checked : check table := by decide +kernel

end Exclusion

theorem gap_counterexample : gap (33/16) = 1/4096 := by
  have spec := (successor_spec (33/16)).1
  have lo := Exclusion.sound Exclusion.checked spec.1 (8448,8449) (List.mem_cons_self ..)
  norm_num only [Nat.cast_ofNat] at lo
  have lt : (33/16 : ℝ) < successor (33/16) := spec.2
  apply le_antisymm separation.1
  unfold gap
  rcases lo with h | h <;> linarith

end Googology.Fusible
