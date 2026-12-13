import GoogologyProofs.Y.One.SpineWall

namespace Googology.Y.One.Spine

variable {w v p t : Word} {a b d i j n : ℕ}

/-- A boundary is tested on a finite prefix. Entries to its right are
strictly larger, including the pending entry. -/
structure Boundary (w : Word) (j : ℕ) : Prop where
  inside : j < w.length
  unit : (initial w).next.value j = 1
  above : ∀ k, j < k → k < w.length → (initial w).value j < (initial w).value k

theorem Boundary.wall (h : Boundary w j) (legal : Sequence.Legal w)
    (len : w.length = n+1) : Wall (initial w) j n := by
  have anc := anchored legal len
  refine ⟨h.unit,?_⟩
  intro k lo hi
  have u := h.above k lo (by omega)
  have pos := anc.pos j (by omega)
  have z := anc.active hi (by omega : 1 < (initial w).value k)
  exact ⟨z,seek_floor lo pos u ((initial w).edge k 0 z)⟩

theorem Boundary.output (h : Boundary w j) (legal : Sequence.Legal w)
    (len : w.length = n+1) (lt : j < n)
    (big : (initial w).value j + 1 < (initial w).value n)
    (e : instruction w d = some v) (lo : j < i) (hi : i < v.length) :
    (initial w).value j < (initial v).value i := by
  simp only [instruction,len,Nat.add_sub_cancel] at e
  change (if (initial w).value n = 1 then _ else (resolve (initial w) n d).map _) = _ at e
  rw [ite_eq_right (by omega)] at e
  obtain ⟨o,b,rfl⟩ := Option.map_eq_some_iff.mp e
  simp only [emit,List.length_map,List.length_range] at hi
  simp only [initial,emit,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
  exact (h.wall legal len).output (anchored legal len) lt big b lo hi

theorem prefix_value_eq (h : w <+: v) (l : i < w.length) :
    (initial v).value i = (initial w).value i := by
  simp only [initial,List.prefix_iff_getElem?.mp h i l,List.getElem?_eq_getElem l]

theorem prefix_seek_eq (h : w <+: v) (l : i < w.length) (b : ℕ) :
    (initial v).seek i b = (initial w).seek i b := by
  induction i with
  | zero => simp [Layer.seek,initial]
  | succ i ih =>
    have p (x : Word) : (initial x).prior (i+1) = i := rfl
    rw [Layer.seek,Layer.seek.eq_1 (initial w) (i+1) b,p,p,
      prefix_value_eq h (by omega : i < w.length),ih (by omega)]

theorem prefix_difference (h : w <+: v) (l : i < w.length) :
    (initial v).next.value i = (initial w).next.value i := by
  have e : (initial v).parent i = (initial w).parent i := by
    rw [Layer.parent,Layer.parent,prefix_seek_eq h l,prefix_value_eq h l]
  simp only [Layer.next,e,prefix_value_eq h l]
  cases z : (initial w).parent i with
  | none => rfl
  | some a =>
    simp only
    rw [prefix_value_eq h ((Layer.hit z).1.trans l)]

theorem Boundary.read_above (h : Boundary w j) (g : Node w) (lt : j < w.length-1)
    (big : (initial w).value j + 1 < (initial w).value (w.length-1))
    (d : ℕ) (lo : j < i) (hi : i < (read w d).length) :
    (initial w).value j < (initial (read w d)).value i := by
  obtain ⟨y,e,sub,_⟩ := observed g.std g.active d
  rw [← prefix_value_eq sub hi]
  exact h.output (legal g.std) (by omega) lt big e.2 lo (hi.trans_le sub.length_le)

theorem Boundary.step (h : Boundary w j) (g : Node w) (lt : j < w.length-1)
    (big : (initial w).value j + 1 < (initial w).value (w.length-1))
    (e : machine.Step v w) (last : (initial w).value j < (initial v).value (v.length-1)) :
    Boundary v j := by
  have pre := (g.keeps e).trans (List.dropLast_prefix v)
  have bound : j < w.dropLast.length := by rwa [List.length_dropLast]
  have eq : (initial v).value j = (initial w).value j :=
    (prefix_value_eq pre bound).trans (prefix_value_eq (List.dropLast_prefix _) bound).symm
  refine ⟨bound.trans_le pre.length_le,?_,?_⟩
  · rw [prefix_difference pre bound,← prefix_difference (List.dropLast_prefix w) bound]
    exact h.unit
  · intro k l b
    rw [eq]
    by_cases tip : k = v.length-1
    · rwa [tip]
    obtain ⟨⟨d,a⟩,_,_,_,rfl⟩ := e
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at b tip
    have u : k < (read w d).length := by omega
    rw [prefix_value_eq (show read w d <+: read w d ++ [a] from ⟨_,rfl⟩) u]
    exact h.read_above g lt big d l u

theorem boundary_of_two (g : Node w) (l : j < w.length)
    (h : (initial w).value j = 2) (u : ∀ k, j < k → k < w.length → 2 < (initial w).value k) :
    Boundary w j := by
  let n := w.length-1
  have len : w.length = n+1 := by omega
  have anc := anchored (legal g.std) len
  obtain ⟨q,b⟩ := seek_hit anc (by omega : j ≤ n) (by decide : 1 < 2) h.ge
  have e : (initial w).parent j = some q := by rw [Layer.parent,h];exact b
  obtain ⟨_,pos,lt⟩ := Layer.hit e
  refine ⟨l,?_,by rw [h];exact u⟩
  simp only [Layer.next,e,h]
  omega

end Googology.Y.One.Spine
