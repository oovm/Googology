import GoogologyProofs.Y.OneIndependent.Structure.Diagram
import GoogologyProofs.Y.One.Mask

/-!
P3 重建（终态）：带 `Chart` 的数值带，经 `Googology.Y.Zero.word` 编码后，其自有根索引图
恰好由第 0 层的带原子组成，所有更高提取层高度为零。
-/

namespace GoogologyProofs.Y.OneIndependent.Structure

open Googology
open Googology.Y.One
open BM4

/-- 直接从一段数值带读出第 0 层原子。 -/
def tapeAtoms (s : Tape) : List Atom :=
  (List.range s.length).flatMap fun c =>
    (List.range (cell s c).height).map fun r =>
      { layer := 0
        root := ancestor (fun i => cell s i) r c
        parent := (cell s c).parent r
        child := c }

private theorem climb_eq_none {m : Layer} {i : ℕ} (hp : m.parent i = none) :
    m.climb i = ⟨blank, m.value i⟩ := by
  rw [Layer.climb]
  split
  · rfl
  next p e =>
      simp [hp] at e

private theorem climb_height_pos {m : Layer} {i p : ℕ}
    (e : m.parent i = some p) : 0 < (m.climb i).tower.height := by
  rw [Layer.climb]
  split
  next h => simp [e] at h
  next q eq => simp

private theorem extract_col_height_zero {m : Layer} {i : ℕ}
    (h : m.roof i = 1) : ((m.extract).col i).height = 0 := by
  have hv : m.extract.value i ≤ 1 := by
    change m.roof i ≤ 1
    rw [h]
  have hp : m.extract.parent i = none := Layer.stop hv
  unfold Layer.col
  rw [climb_eq_none hp]
  rfl

private theorem layer_pos_one_height (s : Tape) (chart : Chart s) :
    ∀ k i, 1 ≤ k → i < s.length →
      (layer ((Googology.Y.Zero.word s)) k).value i = 1 ∧
        ((layer ((Googology.Y.Zero.word s)) k).col i).height = 0 := by
  intro k
  induction k with
  | zero =>
      intro i hk _; omega
  | succ k ih =>
      intro i hk hi
      cases k with
      | zero =>
          have h := (chart.column hi).2
          constructor
          · change ((initial ((Googology.Y.Zero.word s))).climb i).top = 1
            exact h
          · exact extract_col_height_zero (m := initial ((Googology.Y.Zero.word s))) h
      | succ k =>
          have prev := ih i (by omega) hi
          let m := layer ((Googology.Y.Zero.word s)) (k+1)
          have hcol : (m.col i).height = 0 := prev.2
          have hparent : m.parent i = none := by
            by_contra ne
            cases e : m.parent i with
            | none => exact ne e
            | some p =>
                have pos := climb_height_pos e
                change (m.climb i).tower.height = 0 at hcol
                omega
          have roof : m.roof i = 1 := by
            unfold Layer.roof
            rw [climb_eq_none hparent]
            exact prev.1
          constructor
          · change ((m.extract).value i) = 1
            exact roof
          · exact extract_col_height_zero (m := m) roof

private theorem flatMap_range_zero_succ {α : Type} {f : ℕ → List α}
    (h : ∀ k, k ≠ 0 → f k = []) : ∀ B,
      (List.range (B + 1)).flatMap f = f 0 := by
  intro B
  induction B with
  | zero =>
      simp
  | succ B ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp [h (B+1) (by omega)]

private theorem ancestor_congr {c d : ℕ → Column} {n r i : ℕ} (hi : i < n)
    (h : ∀ j, j < n → (c j).height = (d j).height ∧
      ∀ l, l < (c j).height → (c j).parent l = (d j).parent l) :
    ancestor c r i = ancestor d r i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      unfold ancestor
      have hc := h i hi
      have link_eq : link c r i = link d r i := by
        unfold link
        rw [hc.1]
        split
        next hl => exact hc.2 r (by rw [← hc.1] at hl; exact hl)
        next => rfl
      rw [link_eq]
      split
      next lt => exact ih _ lt (lt.trans hi)
      next => rfl

private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.flatMap_cons, h x (by simp)]
      rw [flatMap_congr' xs (fun y hy => h y (by simp [hy]))]

private theorem bound_pos' (l : List ℕ) : 1 ≤ bound l := by
  induction l with
  | nil => simp [bound]
  | cons x xs ih =>
      simp only [bound]
      exact le_trans ih (le_max_right _ _)

/-- 终态重建：带 `Chart` 的数值带，其 `Googology.Y.Zero.word` 的根索引图就是第 0 层带原子。 -/
theorem diagram_zero_word (s : Tape) (chart : Chart s) :
    (diagram ((Googology.Y.Zero.word s))).atoms = tapeAtoms s := by
  let f : ℕ → List Atom := fun k => layerAtoms k (layer ((Googology.Y.Zero.word s)) k)
    ((Googology.Y.Zero.word s)).length
  have high : ∀ k, k ≠ 0 → f k = [] := by
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨j, rfl⟩
    unfold f layerAtoms
    rw [List.flatMap_eq_nil_iff]
    intro c hc
    rw [List.mem_range] at hc
    rw [Googology.Y.Zero.word_length] at hc
    have colh := (layer_pos_one_height s chart (j+1) c (by omega) hc).2
    simp [colh]
  change (List.range (bound ((Googology.Y.Zero.word s)))).flatMap f = tapeAtoms s
  have hb : bound ((Googology.Y.Zero.word s)) = (bound ((Googology.Y.Zero.word s)) - 1) + 1 := by
    have := bound_pos' ((Googology.Y.Zero.word s)); omega
  rw [hb, flatMap_range_zero_succ high]
  unfold f tapeAtoms layerAtoms
  rw [Googology.Y.Zero.word_length]
  apply flatMap_congr'
  intro c hc
  rw [List.mem_range] at hc
  have col_data := (chart.column hc).1
  have hheight : ((initial ((Googology.Y.Zero.word s))).col c).height = (cell s c).height :=
    col_data.height
  dsimp only [layer, atomAt]
  rw [hheight]
  apply List.map_congr_left
  intro r hr
  have hcol := (chart.column hc).1
  have hparent := hcol.parent r (by simpa [hheight] using hr)
  have hroot' : ancestor (fun i => ((initial ((Googology.Y.Zero.word s))).col i)) r c =
      ancestor (fun i => cell s i) r c :=
    ancestor_congr (n := s.length) hc
      (fun j hj => by
        have hcolj := (chart.column hj).1
        refine ⟨hcolj.height, ?_⟩
        intro l hl
        exact hcolj.parent l (by simpa [hcolj.height] using hl))
  rw [hroot', hparent]

end GoogologyProofs.Y.OneIndependent.Structure