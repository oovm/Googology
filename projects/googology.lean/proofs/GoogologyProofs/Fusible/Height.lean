module

public import GoogologyProofs.Fusible.Numbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dyadic grids and the two legal changes along a longest branch (ENX, §2). -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {x y : ℝ} {h k n : ℕ}

def tick (n : ℕ) : ℝ := (1/2)^n

theorem tick_step (n : ℕ) : tick (n+1) = tick n / 2 := by
  unfold tick; rw [pow_succ]; ring

theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity

def Grid (x : ℝ) (n : ℕ) := ∃ a : ℤ, x = a * tick n

theorem Grid.lift (g : Grid x h) (le : h ≤ n) : Grid x n := by
  induction le with
  | refl => exact g
  | @step n _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨2*a, ?_⟩
    rw [ha, tick_step]; push_cast; ring

theorem one_grid (n : ℕ) : Grid 1 n := by
  apply Grid.lift (h := 0) _ (Nat.zero_le n)
  exact ⟨1, by simp [tick]⟩

theorem Grid.add (a : Grid x n) (b : Grid y n) : Grid (x+y) n := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact ⟨i+j, by push_cast; ring⟩

theorem grid_sep (a : Grid x n) (b : Grid y n) (lt : x < y) : x + tick n ≤ y := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  have ij : i < j := by exact_mod_cast (mul_lt_mul_iff_left₀ (tick_pos n)).mp lt
  have h : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right h (tick_pos n).le]

theorem grid (e : Rep x h) : Grid x h := by
  induction e with
  | leaf => exact ⟨0, by simp⟩
  | @node x y h k _ _ _ l r =>
    obtain ⟨a, ha⟩ := ((l.lift (le_max_left h k)).add (r.lift (le_max_right h k))).add
      (one_grid _)
    exact ⟨a, by rw [fuse, ha, tick_step]; ring⟩

theorem slack (l : Rep x h) (r : Rep y k) (le : k ≤ h) (leg : |x-y| < 1) :
    y + tick h ≤ x+1 ∧ x + tick h ≤ y+1 := by
  have a := grid l
  have b := (grid r).lift le
  obtain ⟨p,q⟩ := abs_lt.mp leg
  exact ⟨grid_sep b (a.add (one_grid _)) (by linarith),
    grid_sep a (b.add (one_grid _)) (by linarith)⟩

private theorem higher (l : Rep x h) (r : Rep y k) (le : k ≤ h) (leg : |x-y| < 1)
    (ih : Rep (x + tick (h+1)) (h+1)) :
    Rep (fuse x y + tick (h+1+1)) (h+1+1) := by
  obtain ⟨a,b⟩ := slack l r le leg
  have m := Rep.node ih r (abs_lt.mpr (by rw [tick_step]; constructor <;> linarith [tick_pos h]))
  rw [max_eq_left (show k ≤ h+1 by omega)] at m
  rwa [show fuse x y + tick (h+1+1) = fuse (x + tick (h+1)) y by
    rw [tick_step (h+1)]; unfold fuse; ring]

theorem Rep.up (e : Rep x h) : Rep (x + tick (h+1)) (h+1) := by
  induction e with
  | leaf => convert Rep.node Rep.leaf Rep.leaf (by norm_num) using 1 <;> norm_num [tick, fuse]
  | @node x y h k l r leg il ir =>
    rcases le_total k h with le | le
    · rw [max_eq_left le]; exact higher l r le leg il
    · rw [max_eq_right le, show fuse x y = fuse y x by unfold fuse; ring]
      exact higher r l le (by rwa [abs_sub_comm]) ir

private def Lower (x : ℝ) (h : ℕ) := 0 < h → ∃ k, Rep (x-tick h) k ∧ h ≤ k+1

private theorem lower_node (l : Rep x h) (r : Rep y k) (le : k ≤ h) (leg : |x-y| < 1)
    (ih : Lower x h) : Lower (fuse x y) (h+1) := by
  intro _
  by_cases hh : h = 0
  · have hk : k = 0 := by omega
    subst h k
    cases l; cases r
    exact ⟨0, by norm_num [fuse, tick]; exact Rep.leaf, by decide⟩
  obtain ⟨i, m, hi⟩ := ih (by omega)
  obtain ⟨a,b⟩ := slack l r le leg
  by_cases ok : |x-tick h-y| < 1
  · rw [show fuse x y - tick (h+1) = fuse (x-tick h) y by rw [tick_step]; unfold fuse; ring]
    exact ⟨_, .node m r ok, by omega⟩
  -- At the forbidden boundary the desired value is y = (x - tick h) + 1.
  have eq : y = x-tick h+1 := by
    rw [abs_lt] at ok
    have t := tick_pos h
    by_contra neq
    exact ok ⟨by linarith [lt_of_le_of_ne (by linarith : y ≤ x-tick h+1) neq], by linarith⟩
  have t := Rep.node m m (by simp)
  rw [show fuse x y - tick (h+1) = fuse (fuse (x-tick h) (x-tick h)) (fuse (x-tick h) (x-tick h)) by
    rw [eq, tick_step]; unfold fuse; ring]
  exact ⟨_, .node t t (by simp), by omega⟩

theorem Rep.down (e : Rep x h) : 0 < h → ∃ k, Rep (x-tick h) k ∧ h ≤ k+1 := by
  change Lower x h
  induction e with
  | leaf => exact fun t => (Nat.lt_irrefl _ t).elim
  | @node x y h k l r leg il ir =>
    rcases le_total k h with le | le
    · rw [max_eq_left le]; exact lower_node l r le leg il
    · rw [max_eq_right le, show fuse x y = fuse y x by unfold fuse; ring]
      exact lower_node r l le (by rwa [abs_sub_comm]) ir

/-- Every representation of the successor is taller than every representation of x. -/
theorem taller (l : Rep x h) (r : Rep (successor x) k) : h < k := by
  by_contra! le
  have lo := grid_sep (grid l) ((grid r).lift le) (successor_spec x).1.2
  have hi := (successor_spec x).2 (show x + tick (h+1) ∈ {z | z ∈ numbers ∧ x < z} from
    ⟨⟨_, l.up⟩, lt_add_of_pos_right _ (tick_pos _)⟩)
  rw [tick_step] at hi
  linarith [tick_pos h]

/-- Maximum height and the true gap, obtained together from *any* representation
of the strict successor. No a priori bound on the set of heights is needed. -/
theorem height_gap (hx : x ∈ numbers) :
    ∃ h, IsGreatest {n | Rep x n} h ∧ gap x = tick (h+1) := by
  obtain ⟨i, l⟩ := hx
  obtain ⟨k, r⟩ := (successor_spec x).1.1
  have lt := taller l r
  obtain ⟨h, m, le⟩ := r.down (by omega)
  have sep := grid_sep ((grid l).lift lt.le) (grid r) (successor_spec x).1.2
  have eq : successor x - tick k = x := by
    by_contra ne
    have between : x < successor x - tick k := lt_of_le_of_ne (by linarith) (Ne.symm ne)
    have bad := (successor_spec x).2
      (show successor x - tick k ∈ {z | z ∈ numbers ∧ x < z} from ⟨⟨h,m⟩, between⟩)
    linarith [tick_pos k]
  rw [eq] at m
  have hk := taller m r
  refine ⟨h, ⟨m, ?_⟩, ?_⟩
  · intro j hj
    exact Nat.le_of_lt_succ (lt_of_lt_of_le (taller hj r) le)
  · rw [gap, show h+1 = k by omega]; linarith

theorem gap_of_max (hm : IsGreatest {n | Rep x n} h) : gap x = (1/2 : ℝ)^(h+1) := by
  obtain ⟨k, hk, eq⟩ := height_gap (show x ∈ numbers from ⟨h,hm.1⟩)
  rw [hm.unique hk]
  exact eq

end Googology.Fusible
