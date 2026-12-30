module

public import GoogologyProofs.Fusible.Closure
public import GoogologyProofs.Fusible.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Successive gaps, direct predecessors and dyadic left approximations. -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {x y z : ℝ} {h k n : ℕ}

abbrev Highest (x : ℝ) (h : ℕ) := IsGreatest {n | Rep x n} h

theorem Highest.mem (hm : Highest x h) : x ∈ numbers := ⟨h, hm.1⟩

theorem Highest.grid (hm : Highest x h) : Grid x h := Fusible.grid hm.1

theorem Highest.succ_eq (hm : Highest x h) : successor x = x + tick (h+1) := by
  have e : successor x - x = tick (h+1) := gap_of_max hm
  linarith

/-- Any representation of the next point must have this same height. -/
theorem Highest.succ_height (hm : Highest x h) (r : Rep (successor x) k) : k = h+1 := by
  have lt := taller hm.1 r
  obtain ⟨j, e, le⟩ := r.down (by omega)
  have lo := grid_sep (hm.grid.lift lt.le) (Fusible.grid r) (successor_spec x).1.2
  have eq : successor x - tick k = x := by
    by_contra ne
    have bad : successor x ≤ successor x - tick k :=
      (successor_spec x).2 ⟨⟨j,e⟩,lt_of_le_of_ne (by linarith) (Ne.symm ne)⟩
    linarith [tick_pos k]
  rw [eq] at e
  have jh := hm.2 (show j ∈ {m | Rep x m} from e)
  change j ≤ h at jh
  omega

theorem Highest.succ (hm : Highest x h) : Highest (successor x) (h+1) := by
  refine ⟨?_, fun j r => (hm.succ_height r).le⟩
  rw [hm.succ_eq]; exact (show Rep x h from hm.1).up

theorem Highest.iterate (hm : Highest x h) (n : ℕ) :
    Highest (successor^[n] x) (h+n) ∧ successor^[n] x = x + tick h - tick (h+n) := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact ⟨ih.1.succ, by rw [ih.1.succ_eq, ih.2, tick_step]; ring⟩

theorem grid_tick (n : ℕ) : Grid (tick n) n := ⟨1, by simp⟩

theorem Grid.sub (a : Grid x n) (b : Grid y n) : Grid (x-y) n := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i-j, by push_cast; ring⟩

/-- A successor cannot lie on any coarser binary grid. -/
theorem Highest.succ_not_grid (hm : Highest x h) (g : Grid (successor x) n) : h < n := by
  by_contra! le
  have sep := grid_sep hm.grid (g.lift le) (successor_spec x).1.2
  rw [hm.succ_eq, tick_step] at sep
  linarith [tick_pos h]

theorem floor_interval (p : IsGreatest (numbers ∩ Set.Iic x) y) : x < successor y := by
  by_contra! le
  have a : successor y ≤ y := p.2 ⟨(successor_spec y).1.1,le⟩
  exact (successor_spec y).1.2.not_ge a

theorem predecessor_of_not_limit (hx : x ∈ numbers) (pos : 0 < x) (hl : ¬Limit x) :
    ∃ y ∈ numbers, successor y = x := by
  unfold Limit at hl
  push Not at hl
  obtain ⟨t,lt,skip⟩ := hl
  have ht : 0 ≤ t := le_of_not_gt fun h => pos.not_ge (skip 0 zero_mem h)
  obtain ⟨y,hy⟩ := floor_exists ht
  have yt : y ≤ t := hy.1.2
  exact ⟨y,hy.1.1,le_antisymm ((successor_spec y).2 ⟨hx,yt.trans_lt lt⟩)
    (skip _ (successor_spec y).1.1 (floor_interval hy))⟩

theorem successor_not_limit (x : ℝ) : ¬Limit (successor x) := by
  intro l
  obtain ⟨_,hm,lt,gt⟩ := l x (successor_spec x).1.2
  exact gt.not_ge ((successor_spec x).2 ⟨hm,lt⟩)

/-- A limit on the n-grid contains its left grid neighbour, even when n is
strictly finer than the reduced denominator of the limit. -/
theorem Limit.left (l : Limit z) (g : Grid z n) : z-tick n ∈ numbers := by
  have lo := grid_sep (show Grid 0 n from ⟨0,by simp⟩) g l.pos
  obtain ⟨x,hx⟩ := floor_exists (show 0 ≤ z-tick n by linarith)
  have ax : x ≤ z-tick n := hx.1.2
  have up := floor_interval hx
  have sz : successor x < z := by
    obtain ⟨u,hu,xu,uz⟩ := l x (by linarith [tick_pos n])
    exact lt_of_le_of_lt ((successor_spec x).2 ⟨hu,xu⟩) uz
  obtain ⟨h,hm,_⟩ := height_gap hx.1.1
  change Highest x h at hm
  have nh : n < h+1 := by
    by_contra! le
    have b := grid_sep (hm.succ.grid.lift le) g sz
    linarith
  have eq : x = z-tick n := by
    by_contra ne
    have a := grid_sep hm.grid ((g.sub (grid_tick n)).lift (by omega : n ≤ h))
      (lt_of_le_of_ne ax ne)
    rw [hm.succ_eq, tick_step] at up
    linarith [tick_pos h]
  exact eq ▸ hx.1.1

end Googology.Fusible
