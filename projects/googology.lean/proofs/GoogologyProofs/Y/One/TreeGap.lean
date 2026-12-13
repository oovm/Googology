import GoogologyProofs.Y.One.TreeSeed

namespace Googology.Y.One.TreeSum
open Spine

variable {x y z : Word} {i n m p q d : ℕ}

theorem write (g : Sequence.Legal x) (l : x.length = n+1) (hi : 1 < (initial x).value n)
    (a : 0 < d) (e : instruction x d = some y) :
    n < y.length ∧ (initial y).value n + 1 = (initial x).value n := by
  obtain ⟨o,r,u⟩ := resolve_ok d (anchored g l) hi
  have nz : x[n]?.getD 1 ≠ 1 := hi.ne'
  rw [instruction,l,Nat.add_sub_cancel,ite_eq_right nz,r,Option.map_some] at e
  obtain rfl := Option.some.inj e
  have lt : n < n+d*(n-o.root) := Nat.lt_add_of_pos_right (Nat.mul_pos a (by omega))
  refine ⟨by simpa [emit] using lt,?_⟩
  simpa only [initial,emit,List.getElem?_map,List.getElem?_range lt,Option.map_some,
    Option.getD_some] using (correct (anchored g l) hi r).down a

namespace Input
variable (h : Input x n)
include h

theorem code_legal : Sequence.Legal (code x) := by
  refine ⟨?_,.inr rfl⟩
  intro u mem
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp mem
  have g : 0 < (initial (code x)).value i := by
    rcases Nat.eq_zero_or_pos i with rfl|a
    · exact Nat.zero_lt_one
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    exact lt_of_lt_of_le (by decide : 0 < 2) (h.above (by simp [code,row,h.len] at l;omega))
  simpa [initial,List.getElem?_eq_getElem l] using g

theorem kept (k : Input y m) (pre : x.dropLast <+: y) (b : i < n) :
    (initial (code y)).value (1+i) = (initial (code x)).value (1+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have l : i < x.dropLast.length := by rw [List.length_dropLast,h.len];omega
    have r : i ≤ m := by have := l.trans_le pre.length_le;rw [k.len] at this;omega
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · rw [k.base,h.base]
    obtain ⟨p,e⟩ := h.edge pos b.le
    have f : (initial y).parent i = some p := by
      rw [Layer.parent,prefix_value_eq pre l,prefix_seek_eq pre l,
        ← prefix_value_eq (List.dropLast_prefix x) l,← prefix_seek_eq (List.dropLast_prefix x) l]
      exact e
    rw [k.add r f,h.add b.le e,prefix_value_eq pre l,prefix_value_eq (List.dropLast_prefix x) l,
      ih _ (Layer.hit e).1 ((Layer.hit e).1.trans b)]

/-- A unit gap changes the parent of the newly written cell. For larger
gaps this says only that the first cell agrees, not that all copies do. -/
theorem gap (hi : 2 < (initial x).value n) (old : (initial x).parent n = some p)
    (a : 0 < d) (e : instruction x d = some y) (f : instruction (code x) d = some z) :
    (initial z).value (1+n) = (initial (code y)).value (1+n) +
      (if (initial x).value n = (initial x).value p + 1 then (initial x).value p else 0) := by
  have ne := List.length_pos_iff.mp (show 0 < x.length by rw [h.len];omega)
  have pre := unchanged h.legal (show raw.Step y x from ⟨d,ne,e⟩)
  have first : ∀ i, i < n → (initial y).value i = (initial x).value i := by
    intro j l
    have u : j < x.dropLast.length := by rw [List.length_dropLast,h.len];omega
    rw [prefix_value_eq pre u,prefix_value_eq (List.dropLast_prefix x) u]
  obtain ⟨l,dec⟩ := write h.legal h.len (by omega) a e
  have hn : 0 < n := by have := (Layer.hit old).1;omega
  have s : Prime.Single x := ⟨ne,fun j b u => h.high j b (by rw [h.len] at u;omega)⟩
  have sy := Prime.large h.legal s h.len hi (show raw.exec x d y from ⟨ne,e⟩)
  have k : Input y (y.length-1) :=
    ⟨by omega,(first 0 hn).trans h.one,fun i p u => sy.2 i p (by omega)⟩
  obtain ⟨q,new⟩ := k.edge hn (show n ≤ y.length-1 by omega)
  have u := (Layer.hit old).1
  have v := (Layer.hit new).1
  have qpos := (Layer.hit new).2.1
  have qlt := (Layer.hit new).2.2
  have ppos := (Layer.hit old).2.1
  have plt := (Layer.hit old).2.2
  have bound : q ≤ p := seek_floor v (by rw [← first q v];exact qpos)
    (by rw [← first q v];omega) old
  have zlen : (code x).length = 1+n+1 := by simp [code,row,h.len];omega
  have endAt := (write h.code_legal zlen (lt_of_lt_of_le (by decide : 1 < 2) (h.above le_rfl)) a f).2
  rw [h.add le_rfl old] at endAt
  rw [k.add (by omega) new,h.kept k pre v]
  split
  next unit =>
    have less : q < p := by
      apply lt_of_le_of_ne bound
      rintro rfl
      rw [first _ v] at qlt
      omega
    have pp : 0 < p := by omega
    obtain ⟨r,above⟩ := h.edge pp u.le
    obtain ⟨back,rpos,rlt⟩ := Layer.hit above
    have qr : q ≤ r := seek_floor less (by rw [← first _ v];exact qpos)
      (by rw [← first _ v];omega) above
    have rq : r ≤ q := seek_floor (back.trans u) (by rw [first _ (back.trans u)];exact rpos)
      (by rw [first _ (back.trans u)];omega) new
    obtain rfl := le_antisymm qr rq
    rw [h.add u.le above] at endAt
    omega
  next nonunit =>
    have pq : p ≤ q := seek_floor u (by rw [first _ u];exact ppos) (by rw [first _ u];omega) new
    obtain rfl := le_antisymm bound pq
    omega

theorem gap_iff (hi : 2 < (initial x).value n) (old : (initial x).parent n = some p)
    (a : 0 < d) (e : instruction x d = some y) (f : instruction (code x) d = some z) :
    (initial z).value (1+n) = (initial (code y)).value (1+n) ↔
      (initial x).value p + 1 < (initial x).value n := by
  obtain ⟨_,pos,lower⟩ := Layer.hit old
  rw [h.gap hi old a e f]
  split <;> omega

end Input

set_option maxRecDepth 4096 in
theorem mismatch (d : ℕ) : ∀ y z, instruction [1,3,9,4] (d+1) = some y →
    instruction (code [1,3,9,4]) (d+1) = some z →
    (initial z).value 4 = (initial (code y)).value 4 + 3 ∧ z ≠ code y := by
  intro y z e f
  have h : Input [1,3,9,4] 3 := by
    refine ⟨rfl,rfl,fun i a b => ?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> decide
  have edge : (initial [1,3,9,4]).parent 3 = some 1 := by decide +kernel
  have r : (initial z).value 4 = (initial (code y)).value 4 + 3 :=
    h.gap (by decide) edge (Nat.succ_pos d) e f
  exact ⟨r,by rintro rfl;omega⟩

end Googology.Y.One.TreeSum
