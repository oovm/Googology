module

public import GoogologyProofs.Fusible.Induction
public import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Genuine fusible numbers. The order argument uses both the strict legality
condition and closure under a monotone two-input operation (ENX, §2). -/

@[expose] public noncomputable section
namespace Googology.Fusible

def fuse (x y : ℝ) := (x + y + 1) / 2

/-- A legal representation, indexed by its value and height. -/
inductive Rep : ℝ → ℕ → Prop
  | leaf : Rep 0 0
  | node {x y h k} (left : Rep x h) (right : Rep y k) (legal : |x-y| < 1) :
      Rep (fuse x y) (max h k + 1)

def numbers : Set ℝ := {x | ∃ h, Rep x h}

variable {x y : ℝ}

theorem zero_mem : (0 : ℝ) ∈ numbers := ⟨0, .leaf⟩

theorem fuse_mem (hx : x ∈ numbers) (hy : y ∈ numbers) (h : |x-y| < 1) :
    fuse x y ∈ numbers := by
  obtain ⟨_, l⟩ := hx
  obtain ⟨_, r⟩ := hy
  exact ⟨_, .node l r h⟩

theorem nonneg (hx : x ∈ numbers) : 0 ≤ x := by
  obtain ⟨_, e⟩ := hx
  induction e with
  | leaf => exact le_rfl
  | node _ _ _ il ir => unfold fuse; linarith

theorem nat_mem (n : ℕ) : (n : ℝ) ∈ numbers := by
  induction n with
  | zero => simpa using zero_mem
  | succ n ih =>
    have m := fuse_mem ih ih (by simp)
    convert fuse_mem m m (by simp) using 1
    simp only [Nat.cast_succ, fuse]
    ring

private def below (x : ℝ) : Set ℝ := {z | z ∈ numbers ∧ z < x}

private theorem open_cut (x : ℝ) (ih : ∀ y < x, (below y).IsWF) : (below x).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro s hs h
  have lt := (h 0).2
  obtain ⟨b, hb, bx⟩ := exists_between lt
  apply Set.isWF_iff_no_descending_seq.mp (ih b bx) s hs
  exact fun n => ⟨(h n).1, lt_of_le_of_lt (hs.antitone (Nat.zero_le n)) hb⟩

/-- A uniform right margin at x−1 inside the already well-founded initial segment. -/
private theorem margin (h : (below x).IsWF) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧ ∀ a ∈ below x, x-1 < a → x-1+2*d ≤ a := by
  let s := {a | a ∈ below x ∧ x-1 < a}
  have w : s.IsWF := h.mono (fun _ ha => ha.1)
  by_cases hn : s.Nonempty
  · have lt := (w.min_mem hn).2
    refine ⟨min (1/2) ((w.min hn - (x-1))/2), lt_min (by norm_num) (by linarith),
      min_le_left _ _, fun a ha hl => ?_⟩
    apply le_trans _ (w.min_le hn (show a ∈ s from ⟨ha, hl⟩))
    linarith [min_le_right (1/2 : ℝ) ((w.min hn - (x-1))/2)]
  exact ⟨1/2, by norm_num, le_rfl, fun a ha hl => (hn ⟨a, ha, hl⟩).elim⟩

private theorem extend_cut (h : (below x).IsWF) :
    ∃ b > x, (below b).IsWF := by
  obtain ⟨d, hd, half, gap⟩ := margin h
  have smaller {a b : ℝ} (ha : a ∈ numbers) (leg : |a-b| < 1)
      (lt : fuse a b < x+d) : b < x := by
    by_contra! hb
    unfold fuse at lt
    have hh := abs_lt.mp leg
    have ha' : a < x := by linarith
    linarith [gap a ⟨ha, ha'⟩ (by linarith)]
  have pw := Set.isPWO_iff_isWF.mpr h
  have image := (pw.prod pw).image_of_monotone (f := fun q : ℝ × ℝ => fuse q.1 q.2)
    (by intro p q le; unfold fuse; linarith [le.1, le.2])
  refine ⟨x+d, by linarith, (image.isWF.insert 0).mono ?_⟩
  rintro z ⟨⟨k, e⟩, hz⟩
  cases e with
  | leaf => exact Set.mem_insert _ _
  | @node a b i j l r leg =>
    have ha : a ∈ numbers := ⟨i, l⟩
    have hb : b ∈ numbers := ⟨j, r⟩
    have lt : a < x := smaller hb (by rwa [abs_sub_comm]) (by unfold fuse at *; linarith)
    exact Set.mem_insert_of_mem _ ⟨(a,b), ⟨⟨ha, lt⟩, ⟨hb, smaller ha leg hz⟩⟩, rfl⟩

theorem wellFounded : numbers.IsWF := by
  have all : ∀ x, (below x).IsWF := by
    apply rightInduction
    · intro x hx
      apply Set.isWF_empty.mono
      exact fun z hz => ((nonneg hz.1).not_gt (hz.2.trans hx)).elim
    intro x _ ih
    obtain ⟨b, hb, w⟩ := extend_cut (open_cut x ih)
    exact ⟨b, hb, fun _ _ lt => w.mono fun _ hz => ⟨hz.1, hz.2.trans lt⟩⟩
  rw [Set.isWF_iff_no_descending_seq]
  intro s hs h
  apply Set.isWF_iff_no_descending_seq.mp (all (s 0 + 1)) s hs
  exact fun n => ⟨h n, lt_of_le_of_lt (hs.antitone (Nat.zero_le n)) (by linarith)⟩

theorem exists_successor (x : ℝ) : ∃ y, IsLeast {z | z ∈ numbers ∧ x < z} y := by
  let s := {z | z ∈ numbers ∧ x < z}
  have wf : s.IsWF := wellFounded.mono (fun _ hz => hz.1)
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have ne : s.Nonempty := ⟨n, nat_mem n, hn⟩
  exact ⟨wf.min ne, wf.min_mem ne, fun _ hz => wf.min_le ne hz⟩

def successor (x : ℝ) := (exists_successor x).choose

def gap (x : ℝ) := successor x - x

theorem successor_spec (x : ℝ) : IsLeast {z | z ∈ numbers ∧ x < z} (successor x) :=
  (exists_successor x).choose_spec

theorem gap_pos (x : ℝ) : 0 < gap x := sub_pos.mpr (successor_spec x).1.2

theorem gap_le (hy : y ∈ numbers) (h : x < y) : gap x ≤ y-x :=
  sub_le_sub ((successor_spec x).2 (show y ∈ {z | z ∈ numbers ∧ x < z} from ⟨hy,h⟩)) le_rfl

end Googology.Fusible
