import GoogologyProofs.Y.OneIndependent.Structure.Diagram
import GoogologyProofs.Y.One.Native

/-!
P4 前缀保持（自有证明）。

任意一次 `instruction` 展开保留前 `w.length - 1` 个词项；由于自有提取层只
依赖该列及其左侧前缀，所有提取层在这些列上一致，因而对应的根索引原子也一致。
本文件不引入外部 1-Y 证明树。
-/

namespace GoogologyProofs.Y.OneIndependent.Structure

open Googology
open Googology.Y.One

private theorem climb_none {m : Layer} {a : ℕ} (hp : m.parent a = none) :
    (m.climb a).tower.height = 0 ∧ (m.climb a).top = m.value a := by
  unfold Layer.climb
  split
  · simp [BM4.blank]
  · rename_i p h
    rw [hp] at h
    cases h

private theorem climb_some {m : Layer} {a p : ℕ} (hp : m.parent a = some p) :
    (m.climb a).tower.height = (m.next.climb a).tower.height + 1 := by
  conv_lhs => rw [Layer.climb]
  split
  · rename_i h
    rw [hp] at h
    cases h
  · rfl

private theorem climb_height_zero {m : Layer} {a : ℕ}
    (h : (m.col a).height = 0) :
    (m.climb a).top = m.value a ∧ m.parent a = none := by
  unfold Layer.col at h
  by_cases hp : m.parent a = none
  · exact ⟨(climb_none hp).2, hp⟩
  · cases hpar : m.parent a with
    | none => exact absurd hpar hp
    | some p =>
        have hc := climb_some hpar
        omega

private theorem extract_zero_stable {m : Layer} {a : ℕ}
    (h : (m.col a).height = 0) :
    (m.extract.col a).height = 0 ∧ m.extract.value a = m.value a ∧
      m.extract.prior a = a := by
  obtain ⟨top, _⟩ := climb_height_zero h
  have hnext : m.extract.value a = m.value a := by
    simp [Layer.extract, top]
  have hprior : m.extract.prior a = a := by
    unfold Layer.col at h
    show (match (m.climb a).tower.height with
      | 0 => a
      | _ + 1 => ancestor (fun j => (m.climb j).tower) _ a) = a
    rw [h]
  have hcol : (m.extract.col a).height = 0 := by
    unfold Layer.col
    have hpar : m.extract.parent a = none := by
      unfold Layer.parent
      rw [Layer.seek]
      simp [hprior]
    exact (climb_none hpar).1
  exact ⟨hcol, hnext, hprior⟩

private theorem height_zero_stays (w : List ℕ) {j k : ℕ} {c : ℕ} (hj : j ≤ k)
    (h : ((layer w j).col c).height = 0) :
    ((layer w k).col c).height = 0 := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this
      exact h
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact h
      · exact (extract_zero_stable (ih (by omega))).1

private theorem layer_height_pos_lt_initial (w : List ℕ) (k c : ℕ)
    (h : 0 < ((layer w k).col c).height) :
    k < (initial w).value c := by
  have allpos : ∀ j, j < k → 0 < ((layer w j).col c).height := by
    intro j hj
    by_contra hn
    have hz : ((layer w j).col c).height = 0 := Nat.eq_zero_of_not_pos hn
    have := height_zero_stays w (Nat.le_of_lt hj) hz
    omega
  have chain : ∀ j, j < k →
      (layer w (j + 1)).value c < (layer w j).value c := by
    intro j hj
    have hp := allpos j hj
    change 0 < ((layer w j).col c).height at hp
    exact Layer.extract_lt hp
  have lower : ∀ j, j ≤ k → (layer w j).value c + j ≤ (initial w).value c := by
    intro j hj
    induction j with
    | zero => simp [layer]
    | succ j ih =>
        have hj' : j < k := by omega
        have hlt := chain j hj'
        have hrec := ih (by omega)
        have hlayer : layer w (j + 1) = (layer w j).extract := by simp [layer]
        rw [hlayer] at hlt
        change (layer w j).extract.value c + (j + 1) ≤ (initial w).value c
        omega
  have hv : ((layer w k).col c).height ≤ (layer w k).value c := by
    unfold Layer.col
    by_cases hh : 0 < ((layer w k).climb c).tower.height
    · have hposval : 0 < (layer w k).value c := by
        cases hp : (layer w k).parent c with
        | none =>
            have h0 := (climb_none hp).1
            omega
        | some p =>
            exact (Layer.hit hp).2.1.trans_le (Layer.hit hp).2.2.le
      exact Nat.le_of_lt (Layer.height_bound (layer w k) c hposval)
    · have : ((layer w k).climb c).tower.height = 0 := by omega
      rw [this]
      exact Nat.zero_le _
  have hle := lower k (le_refl k)
  omega

private theorem bound_pos' (l : List ℕ) : 1 ≤ bound l := by
  induction l with
  | nil => simp [bound]
  | cons x xs ih =>
      simp only [bound]
      exact le_trans ih (le_max_right _ _)

private theorem le_bound_of_mem {x : ℕ} {w : List ℕ} (h : x ∈ w) :
    x ≤ bound w := by
  induction w with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · simp [bound]
      · simp only [bound]
        exact le_trans (ih hmem) (le_max_right _ _)

private theorem initial_value_le_bound (w : List ℕ) {c : ℕ} (hc : c < w.length) :
    (initial w).value c ≤ bound w := by
  have hget : (initial w).value c = w[c] := by
    simp [initial, List.getElem?_eq_getElem hc]
  rw [hget]
  exact le_bound_of_mem (List.getElem_mem hc)

private theorem bound_append_le' (a b : List ℕ) :
    bound a ≤ bound (a ++ b) := by
  induction a with
  | nil => simpa [bound] using bound_pos' b
  | cons x xs ih =>
      simp only [List.cons_append, bound] at ih ⊢
      exact max_le (le_max_left _ _) (le_trans ih (le_max_right _ _))

private theorem bound_take_le (w : List ℕ) (n : ℕ) :
    bound (w.take n) ≤ bound w := by
  conv_rhs => rw [← List.take_append_drop n w]
  exact bound_append_le' (w.take n) (w.drop n)

private theorem take_eq_of_prefix_agree {w v : List ℕ} {n : ℕ}
    (hw : n ≤ w.length) (hv : n ≤ v.length)
    (h : ∀ i, i < n → v[i]? = w[i]?) :
    v.take n = w.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw, Nat.min_eq_left hv]
  · intro i hi hi'
    have hiN : i < n := by
      simpa [Nat.min_eq_left hv] using hi
    have hvlt : i < v.length := by omega
    have hwlt : i < w.length := by omega
    have e := h i hiN
    rw [List.getElem?_eq_getElem hvlt, List.getElem?_eq_getElem hwlt] at e
    simp [List.getElem_take, Option.some.inj e]

private theorem initial_agree_of_take_eq {w v : List ℕ} {n : ℕ}
    (h : v.take n = w.take n) (hn : n ≤ v.length) (hw : n ≤ w.length) :
    Fan.Agree (initial v) (initial w) n := by
  intro i hi
  have hvlt : i < v.length := lt_of_lt_of_le hi hn
  have hwlt : i < w.length := lt_of_lt_of_le hi hw
  have hget : v[i] = w[i] := by
    have := congrArg (fun xs => xs[i]?) h
    simpa [List.getElem?_take, hi, hvlt, hwlt] using this
  constructor
  · simp [initial, List.getElem?_eq_getElem hvlt, List.getElem?_eq_getElem hwlt, hget]
  · rfl

/-- 展开一步后，任意提取层在前 `n` 列上一致。 -/
theorem layer_prefix_agree_of_shape {w v : List ℕ} {n : ℕ}
    (hvlen : n ≤ v.length) (hwlen : n ≤ w.length)
    (hval : ∀ i, i < n → v[i]? = w[i]?) (k : ℕ) :
    Fan.Agree (layer v k) (layer w k) n := by
  have ht := take_eq_of_prefix_agree hwlen hvlen hval
  induction k with
  | zero =>
      exact initial_agree_of_take_eq ht hvlen hwlen
  | succ k ih =>
      exact Spine.Insert.same_extract ih

/-- 末项大于 1 的复制分支同样保留前 `w.length - 1` 列的提取层与父边数据。 -/
theorem copy_prefix_layers {w v : List ℕ} {d : ℕ}
    (hlegal : Googology.Sequence.Legal w) (hw : w ≠ [])
    (hins : instruction w d = some v)
    (k : ℕ) :
    Fan.Agree (layer v k) (layer w k) (w.length - 1) := by
  have len : w.length = (w.length - 1) + 1 := by
    have := List.length_pos_iff.mpr hw
    omega
  obtain ⟨vlen, _, before, _⟩ := Googology.Y.One.shape hlegal len hins
  have hwlen : w.length - 1 ≤ w.length := by omega
  exact layer_prefix_agree_of_shape (by omega) hwlen (fun i hi => before i hi) k

/-- 相同列数据导出相同的最低位原子。 -/
theorem atomAt_eq_of_agree {m t : Layer} {k b r c : ℕ}
    (a : Fan.Agree m t b) (hc : c < b) :
    atomAt k m r c = atomAt k t r c := by
  have col := Spine.Insert.same_col a hc
  have par : (m.col c).parent r = (t.col c).parent r :=
    congrArg (fun (col : BM4.Column) => col.parent r) col
  have root := Spine.Insert.same_ancestor a hc r
  simp only [atomAt, root, par]

/-- 对任意提取层和列，复制步保留前缀内每一条原子。 -/
theorem copy_prefix_atomAgree {w v : List ℕ} {d : ℕ}
    (hlegal : Googology.Sequence.Legal w) (hw : w ≠ [])
    (hins : instruction w d = some v)
    (k r c : ℕ) (hc : c < w.length - 1) :
    atomAt k (layer v k) r c = atomAt k (layer w k) r c :=
  atomAt_eq_of_agree (copy_prefix_layers hlegal hw hins k) hc

/-- 复制步后，旧图中子列位于旧末列之前的原子仍出现在新图中。 -/
theorem copy_diagram_atoms_prefix {w v : List ℕ} {d : ℕ}
    (hlegal : Googology.Sequence.Legal w) (hw : w ≠ [])
    (hins : instruction w d = some v) :
    ∀ e ∈ (diagram w).atoms, e.child < w.length - 1 → e ∈ (diagram v).atoms := by
  have len : w.length = (w.length - 1) + 1 := by
    have := List.length_pos_iff.mpr hw
    omega
  obtain ⟨vlen, _, before, _⟩ := Googology.Y.One.shape hlegal len hins
  have ht := take_eq_of_prefix_agree (by omega) (by omega) (fun i hi => before i hi)
  intro e he hc
  unfold diagram at he ⊢
  change e ∈ atoms w at he
  change e ∈ atoms v at ⊢
  unfold atoms at he ⊢
  rw [List.mem_flatMap] at he
  obtain ⟨k, hk, he⟩ := he
  rw [List.mem_range] at hk
  unfold layerAtoms at he
  rw [List.mem_flatMap] at he
  obtain ⟨c, hcmem, he⟩ := he
  rw [List.mem_map] at he
  obtain ⟨r, hr, rfl⟩ := he
  have hclt : c < w.length := List.mem_range.mp hcmem
  have hctake : c < w.length - 1 := by simpa [atomAt] using hc
  have hrpos : 0 < ((layer w k).col c).height := by
    have : r < ((layer w k).col c).height := List.mem_range.mp hr
    omega
  have hkinit : k < (initial w).value c :=
    layer_height_pos_lt_initial w k c hrpos
  have hwval : (initial w).value c = w[c] := by
    simp [initial, List.getElem?_eq_getElem hclt]
  have htakeval : (initial (w.take (w.length - 1))).value c = w[c] := by
    have hcl : c < (w.take (w.length - 1)).length := by simp [hctake]
    simp [initial, List.getElem?_eq_getElem hcl, List.getElem_take]
  have hagree := initial_agree_of_take_eq ht (by omega) (by omega)
  have hpv : (initial v).value c = (initial (w.take (w.length - 1))).value c := by
    rw [(hagree c hctake).1]
    exact hwval.trans htakeval.symm
  have hkbound_w : k < bound (w.take (w.length - 1)) := by
    have hle := initial_value_le_bound (w.take (w.length - 1))
      (c := c) (by simp [hctake])
    rw [htakeval] at hle
    have hinit : (initial w).value c ≤ bound (w.take (w.length - 1)) := by
      rwa [hwval]
    exact lt_of_lt_of_le hkinit hinit
  have hkbound_v : k < bound v := by
    have htake_le : bound (w.take (w.length - 1)) ≤ bound v := by
      rw [← ht]
      exact bound_take_le v (w.length - 1)
    exact lt_of_lt_of_le hkbound_w htake_le
  rw [List.mem_flatMap]
  refine ⟨k, List.mem_range.mpr hkbound_v, ?_⟩
  unfold layerAtoms
  rw [List.mem_flatMap]
  refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  have agr := copy_prefix_layers hlegal hw hins k
  have hcol := Spine.Insert.same_col agr hctake
  have hr' : r < ((layer v k).col c).height := by
    rw [hcol]
    exact List.mem_range.mp hr
  refine ⟨r, List.mem_range.mpr hr', ?_⟩
  exact atomAt_eq_of_agree agr hctake

end GoogologyProofs.Y.OneIndependent.Structure