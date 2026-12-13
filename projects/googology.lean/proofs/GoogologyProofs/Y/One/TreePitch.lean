import GoogologyProofs.Y.One.TreeHeight
import GoogologyProofs.Y.One.PitchStep

namespace Googology.Y.One.Pitch
open Spine

/-- Read the caller's arguments, omitting the implicit left sentinel. -/
def decode (w : Word) : Word :=
  (List.range (w.length-1)).map fun i => (initial w).next.value (1+i)

variable {x y : Word} {j l q δ d n i : ℕ}

/-- The parent is determined by its value and the cells that the
backwards search must skip. -/
private theorem locate (lt : j < i) (pos : 0 < (initial y).value j)
    (small : (initial y).value j < (initial y).value i)
    (skip : ∀ k, j < k → k < i → (initial y).value i ≤ (initial y).value k) :
    (initial y).parent i = some j := by
  suffices ∀ a, j < a → a ≤ i → (initial y).seek a ((initial y).value i) = some j from
    this i lt le_rfl
  intro a
  induction a with
  | zero => omega
  | succ a ih =>
    intro left right
    rw [Layer.seek,show (initial y).prior (a+1) = a from rfl,dite_eq_left (by omega)]
    rcases (show j ≤ a by omega).eq_or_lt with rfl|h
    · rw [ite_eq_left ⟨pos,small⟩]
    · rw [ite_eq_right (fun t => (skip a h right).not_gt t.2)]
      exact ih h (by omega)

/-- Translate a parent and all skipped cells together. The child can
lose one on a return, provided the parent is still strictly smaller. -/
private theorem transfer {p offset shift loss : ℕ}
    (anc : Anchored (initial x) n) (endAt : i ≤ n)
    (e : (initial x).parent i = some p)
    (live : loss < (initial x).next.value i)
    (part : ∀ k, p ≤ k → k < i →
      (initial y).value (k+offset) = (initial x).value k + shift)
    (tip : (initial y).value (i+offset) + loss = (initial x).value i + shift) :
    (initial y).next.value (i+offset) + loss = (initial x).next.value i := by
  obtain ⟨lt,pos,small⟩ := Layer.hit e
  have root := part p le_rfl lt
  have diff : (initial x).next.value i = (initial x).value i - (initial x).value p := by
    simp [Layer.next,e]
  have a : (initial y).parent (i+offset) = some (p+offset) := by
    apply locate (by omega) (by omega) (by omega)
    intro t left right
    have m : (initial x).value i ≤ (initial x).value (t-offset) := by
      by_contra! l
      have := seek_floor (by omega : t-offset < i) (anc.pos _ (by omega)) l e
      omega
    have b := part (t-offset) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at b
    omega
  simp only [Layer.next,a,e]
  omega

namespace Frame
variable (h : Frame (initial x) j l q δ) (ok : Sequence.Legal x)
  (len : x.length = j+l+1) (run : instruction x d = some y)
include h ok len run

theorem translated :
    y.length = j+l+d*l ∧
    ∀ b, b ≤ d → ∀ k, j ≤ k → k < j+l →
      (initial y).value (k+b*l) = (initial x).value k + b*δ := by
  let m := initial x
  have ht : (m.col (j+l)).height = 2 := h.ht
  have hi : (m.col (j+l)).parent 1 = j := h.hi
  have live : 0 < (m.col (j+l)).height := by omega
  have cap : m.roof (j+l) = 1 := h.top
  have rt : (terminal m (j+l) d).root = j := by simp [terminal,ht,hi]
  have big := m.height_bound (j+l) ((anchored ok len).pos _ le_rfl)
  change (m.col (j+l)).height < m.value (j+l) at big
  simp only [instruction,len,Nat.add_sub_cancel] at run
  change (if m.value (j+l) = 1 then _ else (resolve m (j+l) d).map _) = _ at run
  rw [ite_eq_right (by omega),resolve,dite_eq_left live,ite_eq_left cap,Option.map_some] at run
  obtain rfl := Option.some.inj run
  rw [emit,rt,Nat.add_sub_cancel_left]
  refine ⟨by simp,?_⟩
  intro b bd k left right
  have le := Nat.mul_le_mul_right l bd
  simp only [initial,List.getElem?_map,List.getElem?_range (show k+b*l < j+l+d*l by omega),
    Option.map_some,Option.getD_some]
  change integrate (Ribbon.tape m j l d)
    (fun t => m.roof (origin (j+l) (terminal m (j+l) d).root t)) (k+b*l) 0 = _
  rw [rt]
  exact Pitch.value h d b bd k left right

theorem arguments (b : ℕ) (bd : b ≤ d) (k : ℕ) (left : j ≤ k) (right : k < j+l) :
    (initial y).next.value (k+b*l) = (initial x).next.value k := by
  have read := (translated h ok len run).2
  have anc := anchored ok len
  rcases left.eq_or_lt with rfl|inside
  · cases b with
    | zero =>
      have pre := unchanged ok (show raw.Step y x from
        ⟨d,List.length_pos_iff.mp (by rw [len];omega),run⟩)
      have u : j < x.dropLast.length := by rw [List.length_dropLast,len];omega
      rw [Nat.zero_mul,Nat.add_zero,prefix_difference pre u,
        prefix_difference (List.dropLast_prefix x) u]
    | succ b =>
      have e : (initial x).parent (j+l) = some (j+q) := by
        have a := (initial x).edge (j+l) 0 (by rw [h.ht];decide)
        rwa [h.lo] at a
      have upper : (initial x).next.value (j+l) = 1 + (initial x).next.value j := by
        have a := (initial x).split_value (j+l) 1 (by rw [h.ht];decide)
        rw [show 1+1 = ((initial x).col (j+l)).height from h.ht.symm,(initial x).cap,h.top,h.hi] at a
        exact a
      have pos : 0 < (initial x).next.value j := (Layer.decreases ((initial x).edge _ 0 h.base)).1
      have eq : (initial x).value (j+l) = 1 + ((initial x).value j + δ) := by
        have a := (initial x).split_value (j+l) 0 (by rw [h.ht];decide)
        rw [h.lo] at a
        change (initial x).value (j+l) =
          (initial x).next.value (j+l) + (initial x).value (j+q) at a
        have := h.delta
        omega
      have g := transfer (y := y) (offset := b*l) (shift := b*δ) (loss := 1) anc le_rfl e
        (by omega) (fun t lo hi => read b (by omega) t (by omega) hi) (by
          rw [show j+l+b*l = j+(b+1)*l by rw [Nat.succ_mul];omega,read _ bd j le_rfl right,
            Nat.succ_mul];omega)
      rw [show j+l+b*l = j+(b+1)*l by rw [Nat.succ_mul];omega] at g
      omega
  · obtain ⟨a,c⟩ := h.inside k inside right
    have e : (initial x).parent k = some _ := (initial x).edge _ 0 a
    exact transfer (offset := b*l) (shift := b*δ) (loss := 0) anc right.le e
      (Layer.decreases e).1 (fun t lo hi => read b bd t (c.trans lo) (hi.trans right))
      (read b bd k left right)

end Frame
end Googology.Y.One.Pitch
