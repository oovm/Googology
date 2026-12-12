import GoogologyProofs.Y.One.ShiftFlat

namespace Googology.Y.One.Period
open Prime Triangle

theorem push_single (p : Prime.State) (v : List ℕ) (g : Flat.Standard v) :
    Single (push p.val.val v) := by
  refine ⟨by simp [push,p.property.1],fun i lo hi => ?_⟩
  by_cases b : i < p.val.val.length
  · simpa only [push,initial,List.getElem?_append_left b] using p.property.2 i lo b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
  simp only [push,List.length_append,List.length_map,Nat.add_lt_add_iff_left] at hi
  rw [value _ _ hi]
  obtain ⟨u,rfl⟩ := (Flat.generated_iff _).mp g
  simp only [initial,List.getElem?_eq_getElem hi,Zero.word_get,Option.getD_some]
  exact Nat.succ_lt_succ (Zero.positive _ _ _)

variable {p z : Prime.State} {v : List ℕ}

theorem last_one (g : Flat.Standard v) (ne : v ≠ []) (h : (initial v).value (v.length-1) = 1)
    (d : ℕ) : Flat.instruction v d = v.dropLast := by
  obtain ⟨u,rfl⟩ := (Flat.generated_iff _).mp g
  have e := flat_instruction u ((Zero.Native.nonempty _).mp ne) d
  exact Option.some.inj (e.symm.trans (ite_eq_left h))

theorem push_drop (p v : List ℕ) (h : v ≠ []) :
    (push p v).dropLast = push p v.dropLast := by
  rw [push,push,List.dropLast_append_of_ne_nil (by simpa)]
  apply congrArg (p ++ ·)
  apply List.ext_getElem
  · simp
  · intro i a b
    rw [List.getElem_dropLast,List.getElem_map,List.getElem_map,List.getElem_dropLast]

theorem push_branch (g : Flat.Standard v) (ne : v ≠ [])
    (eq : z.val.val = push p.val.val v) (d : ℕ) :
    ∃ y : Prime.State, machine.Step y z ∧ y.val.val = push p.val.val (Flat.instruction v d) := by
  let n := v.length-1
  have hv := List.length_pos_iff.mpr ne
  have len : v.length = n+1 := by omega
  have gen : Flat.Standard (Flat.instruction v d) := .next g ⟨d,ne,rfl⟩
  by_cases b : 1 < (initial v).value n
  · have out : raw.exec z.val.val d (push p.val.val (Flat.instruction v d)) :=
      ⟨z.property.1,by rw [eq];exact flat g len b _ _⟩
    exact ⟨⟨⟨_,.next z.val.property ⟨d,out⟩⟩,push_single p _ gen⟩,⟨d,out⟩,rfl⟩
  · have l : (initial v).value n = 1 := by
      have h := z.property.2 (p.val.val.length+n) (by
        have := List.length_pos_iff.mpr p.property.1;omega) (by simp [eq,push,len])
      rw [eq,value _ _ (by omega : n < v.length)] at h
      omega
    have u := push_single p _ gen
    have e : z.val.val.dropLast = push p.val.val (Flat.instruction v d) := by
      rw [eq,push_drop _ _ ne,last_one g ne l]
    exact ⟨⟨⟨_,prefix_standard z.val.property (List.dropLast_prefix _)⟩,by change Single z.val.val.dropLast;rw [e];exact u⟩,
      drop_step z.val z.property.1,e⟩

theorem pull_branch (g : Flat.Standard v) (ne : v ≠ [])
    (eq : z.val.val = push p.val.val v) {y : Prime.State} (step : machine.Step y z) :
    ∃ d, y.val.val = push p.val.val (Flat.instruction v d) := by
  obtain ⟨d,e⟩ := step
  refine ⟨d,?_⟩
  let n := v.length-1
  have hv := List.length_pos_iff.mpr ne
  have len : v.length = n+1 := by omega
  by_cases b : 1 < (initial v).value n
  · exact Option.some.inj (e.2.symm.trans (by rw [eq];exact flat g len b _ _))
  · let k := p.val.val.length+n
    have size : z.val.val.length = k+1 := by simp [eq,k,push,len,Nat.add_assoc]
    have pos : 0 < k := by have := List.length_pos_iff.mpr p.property.1;omega
    have high := z.property.2 k pos (by omega)
    have last : (initial z.val.val).value k = (initial v).value n + 1 := by
      rw [eq];exact value _ _ (by omega)
    let x : Term := ⟨_,prefix_standard z.val.property (List.dropLast_prefix _)⟩
    have r : y.val.val = copies x.val d := Option.some.inj
      (e.2.symm.trans (two (legal z.val.property) z.property size (by omega) d))
    have u := cap (x := y) (u := x) (d := d) y.val r (single_drop z.property size pos) le_rfl
    have pre : x.val <+: y.val.val := by
      rw [r];cases d with
      | zero => exact List.prefix_rfl
      | succ d => exact ⟨_,rfl⟩
    have l : x.val ≤ y.val.val := (below_iff (x := x) (y := y.val)).mpr
      (reach_prefix (legal y.val.property) pre)
    rw [le_antisymm u l,last_one g ne (by change (initial v).value n = 1;omega)]
    change z.val.val.dropLast = _
    rw [eq,push_drop _ _ ne]

end Googology.Y.One.Period
