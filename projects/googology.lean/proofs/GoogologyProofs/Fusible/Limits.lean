module

public import GoogologyProofs.Fusible.Successors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Recognising limit points from the dyadic exponent (ENX, Corollary 2.17). -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {x y z : ℝ} {h i j n : ℕ}

/-- The reduced denominator is 2^n. This avoids choosing a representation of x. -/
abbrev Exponent (x : ℝ) (n : ℕ) := IsLeast {m | Grid x m} n

theorem exponent_exists (hx : x ∈ numbers) : ∃ n, Exponent x n := by
  obtain ⟨k,hk⟩ := hx
  have g : ∃ m, Grid x m := ⟨k,grid hk⟩
  classical
  exact ⟨Nat.find g, Nat.find_spec g, fun _ hm => Nat.find_min' g hm⟩

theorem Highest.succ_exponent (hm : Highest x h) : Exponent (successor x) (h+1) :=
  ⟨hm.succ.grid, fun _ hg => hm.succ_not_grid hg⟩

theorem predecessor (hx : x ∈ numbers) (pos : 0 < x) (hl : ¬Limit x) (e : Exponent x n) :
    IsGreatest (numbers ∩ Set.Iio x) (x-tick n) ∧ Highest x n := by
  obtain ⟨y,hy,rfl⟩ := predecessor_of_not_limit hx pos hl
  obtain ⟨k,hm,_⟩ := height_gap hy
  change Highest y k at hm
  rw [e.unique hm.succ_exponent]
  refine ⟨?_,hm.succ⟩
  rw [show successor y - tick (k+1) = y by rw [hm.succ_eq]; ring]
  refine ⟨⟨hy,(successor_spec y).1.2⟩, fun u hu => ?_⟩
  exact le_of_not_gt fun lt => (not_lt_of_ge ((successor_spec y).2 ⟨hu.1,lt⟩)) hu.2

private theorem grid_fuse (a : Grid x n) (b : Grid y n) : Grid (fuse x y) (n+1) := by
  obtain ⟨m,hm⟩ := (a.add b).add (one_grid n)
  exact ⟨m,by rw [fuse,hm,tick_step]; ring⟩

/-- If the non-limit side controls the grid, raise it one step and lower the
limit side by half that step. This beats the candidate gap at height i+1. -/
private theorem improve (a : Highest x i) (b : Grid y i) (l : Limit y) (leg : |x-y| < 1) :
    fuse x y + tick (i+3) ∈ numbers := by
  obtain ⟨u,v⟩ := abs_lt.mp leg
  have lo := grid_sep b (a.grid.add (one_grid _)) (by linarith)
  have hi := grid_sep a.grid (b.add (one_grid _)) (by linarith)
  have ok : |(x + tick (i+1)) - (y - tick (i+2))| < 1 := by
    rw [tick_step (i+1), tick_step i]
    exact abs_lt.mpr ⟨by linarith [tick_pos i],by linarith [tick_pos i]⟩
  have m := fuse_mem (show x+tick (i+1) ∈ numbers by rw [← a.succ_eq]; exact a.succ.mem)
    (l.left (b.lift (show i ≤ i+2 by omega))) ok
  convert m using 1
  rw [tick_step (i+2), tick_step (i+1)]; unfold fuse; ring

private theorem coarse (l : Limit z) (hm : Highest z h) : ∃ k < h, Grid z k := by
  apply (show numbers.WellFoundedOn (· < ·) from wellFounded).induction hm.mem
    (P := fun w => ∀ {m}, Limit w → Highest w m → ∃ k < m, Grid w k) _ l hm
  · intro z _ ih h l hm
    rcases l.decompose with edge | ⟨a,b,ha,hb,lim,leg,rfl⟩
    · obtain ⟨i,e⟩ := edge
      have r := Rep.node e e (by simp)
      have t := Rep.node r r (by simp)
      simp only [max_self, show fuse (fuse (z-1) (z-1)) (fuse (z-1) (z-1)) = z by
        unfold fuse; ring] at t
      have le : i+1+1 ≤ h := hm.2 t
      exact ⟨i, by omega, by simpa using (grid e).add (one_grid i)⟩
    obtain ⟨i,u,_⟩ := height_gap ha
    obtain ⟨j,v,_⟩ := height_gap hb
    change Highest a i at u
    change Highest b j at v
    have bz : b < fuse a b := by unfold fuse; linarith [(abs_lt.mp leg).1]
    obtain ⟨k,lt,bg⟩ := ih b hb bz lim v
    have le : max i j + 1 ≤ h := hm.2 (Rep.node u.1 v.1 leg)
    rcases le_total i k with ik | ki
    · exact ⟨k+1,by omega,grid_fuse (u.grid.lift ik) bg⟩
    have g := bg.lift ki
    refine ⟨i+1,?_,grid_fuse u.grid g⟩
    by_contra! small
    have bd := gap_le (improve u g lim leg) (lt_add_of_pos_right _ (tick_pos _))
    rw [gap_of_max hm, show h = i+1 by omega] at bd
    change tick (i+2) ≤ _ at bd
    rw [tick_step (i+2)] at bd
    linarith [tick_pos (i+2)]

theorem limit_iff (hm : Highest z h) (e : Exponent z n) : Limit z ↔ n < h := by
  constructor
  · intro l
    obtain ⟨k,lt,g⟩ := coarse l hm
    exact lt_of_le_of_lt (e.2 g) lt
  intro lt
  have pos : 0 < z := by
    obtain ⟨k,hk,_⟩ := (show Rep z h from hm.1).down (by omega)
    have m := nonneg (show z-tick h ∈ numbers from ⟨k,hk⟩)
    linarith [tick_pos h]
  by_contra miss
  exact lt.ne ((predecessor hm.mem pos miss e).2.unique hm)

end Googology.Fusible
