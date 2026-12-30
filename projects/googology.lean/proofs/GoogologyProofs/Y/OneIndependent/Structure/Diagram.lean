import GoogologyProofs.Y.OneIndependent.Definition
import GoogologyProofs.Y.One.ContourVM
import GoogologyProofs.Y.One.SpineSourcePrefix

/-!
P3：自有的有限根索引结构。

这里的 `Atom`、`Diagram` 与重建接口全部定义在本命名空间，只以自有
`Googology.Y.One` 的提取层和列爬升数据构造，不引用 `OneY.RootIndexed`。
-/

namespace GoogologyProofs.Y.OneIndependent.Structure

open Googology
open Googology.Y.One

/-- 根索引图中的一条父边；其 `root` 为同一行父链的端点。 -/
structure Atom where
  layer : Nat
  root : Nat
  parent : Nat
  child : Nat
  deriving DecidableEq

def Atom.Valid (e : Atom) (n : Nat) : Prop :=
  e.root ≤ e.parent ∧ e.parent < e.child ∧ e.child < n

/-- 一个有限根索引图：`size` 为词长，`atoms` 为各提取层的父边。 -/
structure Diagram where
  size : Nat
  atoms : List Atom
  valid : ∀ e ∈ atoms, e.Valid size

def Diagram.IsPrefix (H G : Diagram) : Prop :=
  H.size ≤ G.size ∧ ∀ e ∈ H.atoms, e ∈ G.atoms

variable {α : Type}

/-- 模型无关的标签表示：每个列下标获得一个标签，且全部边关系成立。 -/
structure Representation (lt : α → α → Prop) (D : α → Prop)
    (R : Nat → α → α → α → Prop) (G : Diagram) (f : Nat → α) : Prop where
  domain : ∀ i, i < G.size → D (f i)
  ordered : ∀ i j, i < j → j < G.size → lt (f i) (f j)
  relations : ∀ e ∈ G.atoms, R e.layer (f e.root) (f e.parent) (f e.child)

def Bounded (lt : α → α → Prop) (n : Nat) (f : Nat → α) (bound : α) : Prop :=
  ∀ i, i < n → lt (f i) bound

def LastRepresentation (lt : α → α → Prop) (D : α → Prop)
    (R : Nat → α → α → α → Prop) (G : Diagram) (a : α) : Prop :=
  0 < G.size ∧ ∃ f : Nat → α,
    Representation lt D R G f ∧ f (G.size - 1) = a

theorem representation_prefix
    (lt : α → α → Prop) (D : α → Prop) (R : Nat → α → α → α → Prop)
    {G H : Diagram} (hPrefix : H.IsPrefix G) (f : Nat → α)
    (hF : Representation lt D R G f) : Representation lt D R H f := by
  constructor
  · intro i hi
    exact hF.domain i (Nat.lt_of_lt_of_le hi hPrefix.1)
  · intro i j hij hj
    exact hF.ordered i j hij (Nat.lt_of_lt_of_le hj hPrefix.1)
  · intro e he
    exact hF.relations e (hPrefix.2 e he)

theorem proper_prefix_lowers_last_label
    (lt : α → α → Prop) (D : α → Prop) (R : Nat → α → α → α → Prop)
    {G H : Diagram} (hPrefix : H.IsPrefix G)
    (hStrict : H.size < G.size) (hNonempty : 0 < H.size)
    (beta : α) (hRep : LastRepresentation lt D R G beta) :
    ∃ a, lt a beta ∧ LastRepresentation lt D R H a := by
  obtain ⟨_, f, hF, hLast⟩ := hRep
  refine ⟨f (H.size - 1), ?_, hNonempty, f,
    representation_prefix lt D R hPrefix f hF, rfl⟩
  rw [← hLast]
  exact hF.ordered _ _ (by omega) (by omega)

/-! ### 从自有提取层构造图 -/

/-- 第 `k` 次提取后的层。 -/
def layer (w : List ℕ) : ℕ → Layer
  | 0 => initial w
  | k + 1 => (layer w k).extract

/-- 覆盖一条词全部列的层数上界。 -/
def bound (w : List ℕ) : ℕ := w.foldr max 1

/-- 第 `k` 层、第 `r` 行、第 `c` 列的根索引原子。 -/
def atomAt (k : ℕ) (m : Layer) (r c : ℕ) : Atom :=
  { layer := k
    root := ancestor m.col r c
    parent := (m.col c).parent r
    child := c }

def layerAtoms (k : ℕ) (m : Layer) (n : ℕ) : List Atom :=
  (List.range n).flatMap fun c =>
    (List.range (m.col c).height).map fun r => atomAt k m r c

def atoms (w : List ℕ) : List Atom :=
  (List.range (bound w)).flatMap fun k => layerAtoms k (layer w k) w.length

private theorem atomAt_valid {m : Layer} {k r c n : ℕ}
    (hc : c < n) (hr : r < (m.col c).height) :
    (atomAt k m r c).Valid n := by
  have hp : (m.col c).parent r < c := m.backward c r hr
  have hlink : link m.col r c = (m.col c).parent r := by
    simp [link, hr]
  have hroot : ancestor m.col r c = ancestor m.col r ((m.col c).parent r) := by
    conv_lhs => rw [ancestor]
    rw [dite_eq_left (by simpa [hlink] using hp), hlink]
  have hle : ancestor m.col r ((m.col c).parent r) ≤ (m.col c).parent r :=
    ancestor_le m.col r _
  rw [Atom.Valid, atomAt, hroot]
  exact ⟨hle, hp, hc⟩

/-- 自有词的完整根索引图。 -/
def diagram (w : List ℕ) : Diagram where
  size := w.length
  atoms := atoms w
  valid := by
    intro e he
    unfold atoms at he
    rw [List.mem_flatMap] at he
    obtain ⟨k, _, he⟩ := he
    unfold layerAtoms at he
    rw [List.mem_flatMap] at he
    obtain ⟨c, hc, he⟩ := he
    rw [List.mem_map] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact atomAt_valid (List.mem_range.mp hc) (List.mem_range.mp hr)

private theorem bound_pos (l : List ℕ) : 1 ≤ bound l := by
  induction l with
  | nil => simp [bound]
  | cons x xs ih =>
      simp only [bound]
      exact le_trans ih (le_max_right _ _)

private theorem bound_append_le (a b : List ℕ) :
    bound a ≤ bound (a ++ b) := by
  induction a with
  | nil =>
      simpa [bound] using bound_pos b
  | cons x xs ih =>
      simp only [List.cons_append, bound] at ih ⊢
      exact max_le (le_max_left _ _) (le_trans ih (le_max_right _ _))

private theorem bound_dropLast_le (w : List ℕ) :
    bound w.dropLast ≤ bound w := by
  induction w using List.reverseRecOn with
  | nil => simp [bound]
  | append_singleton xs x =>
      simpa using bound_append_le xs [x]

private theorem layer_dropLast_agree (w : List ℕ) (k : ℕ) :
    Fan.Agree (layer w k) (layer w.dropLast k) w.dropLast.length := by
  induction k with
  | zero =>
      change Fan.Agree (initial w) (initial w.dropLast) w.dropLast.length
      exact Spine.Insert.same_initial (List.dropLast_prefix w) (List.prefix_refl _)
  | succ k ih =>
      change Fan.Agree (layer w k).extract (layer w.dropLast k).extract w.dropLast.length
      exact Spine.Insert.same_extract ih

private theorem atom_eq_of_agree {m t : Layer} {b k r c : ℕ}
    (a : Fan.Agree m t b) (hc : c < b) :
    atomAt k m r c = atomAt k t r c := by
  have col := Spine.Insert.same_col a hc
  have par : (m.col c).parent r = (t.col c).parent r :=
    congrArg (fun (col : BM4.Column) => col.parent r) col
  have root := Spine.Insert.same_ancestor a hc r
  simp only [atomAt, root, par]

/-- 删去末列不会改变左侧任意提取层的图，故新图是旧图的前缀。 -/
theorem diagram_dropLast_isPrefix (w : List ℕ) :
    (diagram w.dropLast).IsPrefix (diagram w) := by
  have hbound : bound w.dropLast ≤ bound w := bound_dropLast_le w
  constructor
  · simp [diagram]
  · intro e he
    unfold diagram at he ⊢
    change e ∈ atoms w.dropLast at he
    change e ∈ atoms w at ⊢
    unfold atoms at he ⊢
    rw [List.mem_flatMap] at he
    obtain ⟨k, hk, he⟩ := he
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_range.mpr ?_, ?_⟩
    · exact lt_of_lt_of_le (List.mem_range.mp hk) hbound
    · unfold layerAtoms at he ⊢
      rw [List.mem_flatMap] at he
      obtain ⟨c, hc, he⟩ := he
      rw [List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      rw [List.mem_flatMap]
      refine ⟨c, ?_, ?_⟩
      · exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hc) (by simp))
      · rw [List.mem_map]
        have hc' : c < w.dropLast.length := List.mem_range.mp hc
        have agr := layer_dropLast_agree w k
        have col := Spine.Insert.same_col agr hc'
        have hr' : r < ((layer w k).col c).height := by
          rw [col]
          exact List.mem_range.mp hr
        refine ⟨r, List.mem_range.mpr hr', ?_⟩
        exact atom_eq_of_agree agr hc'

end GoogologyProofs.Y.OneIndependent.Structure