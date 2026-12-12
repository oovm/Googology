import GoogologyProofs.Y.One.ShiftRead

namespace Googology.Y.One.ShiftRows
open Prime Triangle Period

variable {p z : Prime.State} {s : BM4.Tape} {n : ℕ}

theorem single (p : Prime.State) (s : BM4.Tape) : Single (push (head p) (Zero.word s)) := by
  refine ⟨by simp [push,head,p.property.1],fun i lo hi => ?_⟩
  by_cases b : i < off p
  · simpa only [push,initial,List.getElem?_append_left b] using p.property.2 i lo b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
  simp only [push,List.length_append,List.length_map,Zero.word_length] at hi
  change off p+i < off p+_ at hi
  rw [at_dst p (by omega : i < s.length)]
  exact Nat.succ_lt_succ (Zero.positive _ _ _)

theorem drop (p : Prime.State) (len : s.length = n+1) (h : (BM4.cell s n).height = 0) (d) :
    (push (head p) (Zero.word s)).dropLast = push (head p) (Zero.word (BM4.expand s d)) := by
  have g : BM4.grow s = s := by simp [BM4.grow,len,h]
  rw [push_drop _ _ ((Zero.Native.nonempty _).mpr (List.length_pos_iff.mp (by omega))),
    BM4.expand,Function.iterate_fixed g,Flat.word_drop]

theorem transport (c : Chart s) (ne : s ≠ []) (eq : z.val.val = push (head p) (Zero.word s)) (d) :
    ∃ y : Prime.State, machine.Step y z ∧ y.val.val = push (head p) (Zero.word (BM4.expand s d)) := by
  let n := s.length-1
  have len : s.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
  by_cases b : 0 < (BM4.cell s n).height
  · have out : raw.exec z.val.val d (push (head p) (Zero.word (BM4.expand s d))) :=
      ⟨z.property.1,by rw [eq];exact instruction_eq p c len b d⟩
    exact ⟨⟨⟨_,.next z.val.property ⟨d,out⟩⟩,single p _⟩,⟨d,out⟩,rfl⟩
  · have e := (congrArg List.dropLast eq).trans (drop p len (by omega) d)
    exact ⟨⟨⟨_,prefix_standard z.val.property (List.dropLast_prefix _)⟩,
      by change Single z.val.val.dropLast;rw [e];exact single _ _⟩,drop_step z.val z.property.1,e⟩

theorem recover (c : Chart s) (ne : s ≠ []) (eq : z.val.val = push (head p) (Zero.word s))
    {y : Prime.State} (step : machine.Step y z) :
    ∃ d, y.val.val = push (head p) (Zero.word (BM4.expand s d)) := by
  obtain ⟨d,e⟩ := step
  refine ⟨d,?_⟩
  let n := s.length-1
  have len : s.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
  by_cases b : 0 < (BM4.cell s n).height
  · exact Option.some.inj (e.2.symm.trans (by rw [eq];exact instruction_eq p c len b d))
  · let k := off p+n
    have size : z.val.val.length = k+1 := by simp [eq,k,push,len,off,Nat.add_assoc]
    have u : 0 < k := by have := pos p;omega
    have last : (initial z.val.val).value k = 2 := by
      rw [eq,at_dst p (by omega : n < s.length),Zero.past (le_of_not_gt b)]
    let x : Term := ⟨_,prefix_standard z.val.property (List.dropLast_prefix _)⟩
    have r : y.val.val = copies x.val d := Option.some.inj
      (e.2.symm.trans (two (legal z.val.property) z.property size last d))
    have t := cap (x := y) (u := x) (d := d) y.val r (single_drop z.property size u) le_rfl
    have pre : x.val <+: y.val.val := by
      rw [r];cases d with
      | zero => exact List.prefix_rfl
      | succ d => exact ⟨_,rfl⟩
    have l : x.val ≤ y.val.val := (below_iff (x := x) (y := y.val)).mpr
      (reach_prefix (legal y.val.property) pre)
    exact (le_antisymm t l).trans ((congrArg List.dropLast eq).trans (drop p len (by omega) d))

end Googology.Y.One.ShiftRows
