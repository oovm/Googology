import GoogologyProofs.Y.One.SpineSynchronized

import GoogologyProofs.Y.One.SpineBatchRun

namespace Googology.Y.One.Spine.Batch

theorem power_seed (e : ℕ) :
    ∃ z : Word, ∃ y : ℕ, z.length = e ∧ (∀ x ∈ z, 9 ≤ x) ∧ 9 ≤ y ∧
      machine.Step ([1] ++ visit z y) [1,4] := by
  let z := (List.range e).map fun i => 3^(2+i)
  have high : ∀ x ∈ z, 9 ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact le_trans (by decide : 9 ≤ (3:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have pow (j : ℕ) : 9 ≤ 3^(j+2) :=
    le_trans (by decide : 9 ≤ (3:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have eq : geometric 3 (e+2) = [1] ++ block z (3^(e+2)) := by
    unfold geometric
    rw [List.range_succ,List.map_append,Nat.add_comm e 2,List.range_add,List.map_append,
      List.map_map]
    simp [z,block,List.range_succ,Function.comp_def,Nat.add_comm 2 e]
  refine ⟨z,3^(e+2),by simp [z],high,pow e,?_⟩
  apply (seed_children 1 _).mpr
  refine ⟨e+2,4,by omega,by decide,?_,?_⟩
  · change 4 ≤ 3^(e+2+1)
    exact (by decide : 4 ≤ 9).trans (by rw [show e+2+1 = e+1+2 by omega];exact pow _)
  rw [eq,visit,List.append_assoc]

theorem sharp_seed (e : ℕ) :
    ∃ z : Word, ∃ y : ℕ, z.length = e ∧ (∀ x ∈ z, 5 ≤ x) ∧ 5 ≤ y ∧
      machine.Step ([1] ++ visit z y) [1,4] := by
  obtain ⟨z,y,len,hi,le,step⟩ := power_seed e
  exact ⟨z,y,len,fun x hx => by have := hi x hx;omega,by omega,step⟩

variable {z : Word} {y : ℕ}

theorem sharp_inputs (g : Node ([1] ++ visit z y)) (hi : ∀ a ∈ z, 5 ≤ a) (le : 5 ≤ y) :
    Node ([1] ++ block z 5) ∧
    machine.exec ([1] ++ visit z y) (z.length+1,5) ([1] ++ block z y ++ block z 5) := by
  have h : Node ([1] ++ (3 :: (z ++ [y])) ++ [3+1]) := by
    simpa only [visit,block,List.append_assoc] using g
  have high : ∀ a ∈ z ++ [y], 3 < a :=
    List.forall_mem_append.mpr ⟨fun a ha => by have := hi _ ha;omega,by simp;omega⟩
  obtain ⟨r,d⟩ := floor_digit h (by decide) high (u := z) (b := y) (List.prefix_refl _)
  have old : Node ([1] ++ (3 :: z) ++ [y]) := by
    have pre : [1] ++ (3 :: z) ++ [y] <+: [1] ++ visit z y := ⟨[4],by simp [visit,block]⟩
    exact ⟨prefix_standard g.std pre,single_prefix g.single (by simp) pre,high_append (by omega)⟩
  have small : Node ([1] ++ (3 :: z) ++ [5]) :=
    ⟨Fan.lower_to old.std (by decide) le,single_append (single_prefix old.single (by simp)
      ⟨[y],rfl⟩) (by decide),high_append (by decide)⟩
  refine ⟨by simpa [block] using small,Nat.succ_pos _,show 2 < 5 by decide,?_,?_⟩
  · change 5 ≤ digit ([1] ++ visit z y) (z.length+1)
    rw [visit,← List.append_assoc]
    exact le.trans_eq d.symm
  change _ = read ([1] ++ visit z y) (z.length+1) ++ [5]
  rw [visit,← List.append_assoc [1] (block z y) [4]]
  unfold block
  rw [r]
  simp

theorem lift_gap {b : ℕ} (g : Node ([1] ++ block z (b+1)))
    (l : Node ([1] ++ block z y ++ block z (b+1))) (hi : ∀ a ∈ z, 5 ≤ a) (le : b < y)
    (big : 3 ≤ b) (short : Profile ([1] ++ block z (b+1)) 0 1 0)
    (long : Profile ([1] ++ block z y ++ block z (b+1)) 0 1 0) :
    let j := 1+(z.length+1)
    Matched [1] (block z y) 3 (z ++ [b+1]) j ∧
    digit ([1] ++ block z (b+1)) j + y ≤ digit ([1] ++ block z y ++ block z (b+1)) j + b := by
  have ins : ∀ a ∈ block z y, 3 ≤ a := List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩⟩
  have high : ∀ a ∈ z ++ [b+1], 3 ≤ a :=
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩
  have prior : (3 :: z) ++ [y] <+: block z y := List.prefix_refl _
  obtain ⟨common,gap⟩ := Node.lift_bounds (p := [1]) (v := z ++ [b+1]) (u := block z y)
    (a := 3) g l short long (by decide) ins high (b := b) (s := z) rfl prior
    (d := b) (List.prefix_refl _) le (by simp)
  exact ⟨Matched.run g l (by simp) common,gap⟩

theorem sharp_digits (g : Node ([1] ++ block z 5))
    (l : Node ([1] ++ block z y ++ block z 5)) (hi : ∀ a ∈ z, 5 ≤ a) (le : 5 ≤ y) :
    let j := 1+(z.length+1)
    Matched [1] (block z y) 3 (z ++ [5]) j ∧
    digit ([1] ++ block z 5) j + y ≤ digit ([1] ++ block z y ++ block z 5) j + 4 := by
  have ins : ∀ a ∈ block z y, 3 ≤ a := List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩⟩
  have short := five (p := []) (s := z) g (by simp) hi
  have long := five (p := block z y) (s := z) l ins hi
  exact lift_gap (b := 4) g l hi le (by decide) short long

/-- The first extra digit can already separate the two standard
languages, with any prescribed common prefix length, from [1,4]. -/
theorem sharp_window (e : ℕ) :
    ∃ z : Word, ∃ y : ℕ, ∃ v : Word, z.length = e ∧ 5 ≤ y ∧
      machine.Step ([1] ++ visit z y) [1,4] ∧
      machine.exec ([1] ++ visit z y) (e+1,5) ([1] ++ block z y ++ block z 5) ∧
      Runway [1] (block z y) 3 0 ∧
      Standard ([1] ++ block z y) ∧ Standard ([1] ++ block z y ++ block z y) ∧
      z ++ [4] <+: v ∧ v < z ++ [y] ∧ (∀ a ∈ v, 3 < a) ∧ v.length = 2*(e+1)+1 ∧
      Standard ([1] ++ block z y ++ 3 :: v) ∧ ¬Standard ([1] ++ 3 :: v) := by
  obtain ⟨z,y,rfl,hi,le,step⟩ := sharp_seed e
  have seed := (seed_node 1).child step
  obtain ⟨g,op⟩ := sharp_inputs seed hi le
  have l := seed.child ⟨_,op⟩
  let j := 1+(z.length+1)
  let u := block z y
  let w := [1] ++ block z 5
  let W := [1] ++ u ++ block z 5
  let c := digit W j
  obtain ⟨⟨s,left,right⟩,gap⟩ := sharp_digits g l hi le
  change read w j = [1] ++ 3 :: s at left
  change read W j = [1] ++ u ++ 3 :: s at right
  change digit w j + y ≤ c + 4 at gap
  have jp : 0 < j := Nat.succ_pos _
  have last : tip w = 5 := by
    rw [show w = ([1] ++ 3 :: z) ++ [5] by simp [w,block],tip_end]
  have bound := g.digit_floor j
  change tip w - 1 ≤ digit w j at bound
  have hard : ¬Plain w := by
    intro plain
    have plan := five (p := []) (s := z) g (by simp) hi
    have eq := plain.root_value g (plan.hit (legal g.std))
    change 1+1 = tip w at eq
    omega
  obtain ⟨t,out,len,high⟩ := g.read_high hard jp
  change read w j = w.dropLast ++ ((tip w - 1) :: t) at out
  have shape : s = z ++ 4 :: t := by
    rw [left,last,show w = ([1] ++ 3 :: z) ++ [5] by simp [w,block],
      List.dropLast_concat] at out
    simpa using out
  have ins : ∀ a ∈ u, 3 ≤ a := List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩⟩
  have pre : [1] ++ u <+: [1] ++ visit z y := ⟨[4],by simp [u,visit]⟩
  have base : Node ([1] ++ (3 :: (z ++ [y])) ++ [3+1]) := by
    simpa only [visit,block,List.append_assoc] using seed
  have tall : ∀ a ∈ z ++ [y], 3 < a :=
    List.forall_mem_append.mpr ⟨fun _ h => by have := hi _ h;omega,by simp;omega⟩
  have full : Standard ([1] ++ u ++ u) := by
    have twice : Standard ([1] ++ Prime.copies (3 :: (z ++ [y])) 1) :=
      .next base.std ⟨_,base.single.1,plain_output (by decide) tall [1] 1⟩
    rw [List.append_assoc]
    exact twice
  have runway : Runway [1] u 3 0 :=
    ⟨by decide,single_prefix seed.single (by simp) ⟨_,rfl⟩,single_prefix seed.single
      (by simp) pre,ins,[1],[],rfl,by simp,le_rfl,by simp⟩
  refine ⟨z,y,s ++ [c],rfl,le,step,op,runway,prefix_standard seed.std pre,full,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨t ++ [c],by simp [shape]⟩
  · rw [shape,List.append_assoc,List.cons_append]
    exact at_digit (show 4 < y by omega)
  · change ∀ a ∈ t, tip w ≤ a at high
    rw [shape,List.forall_mem_append,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨fun _ h => by have := hi _ h;omega,by decide,fun _ h => by have := high _ h;omega⟩,
      by simp;omega⟩
  · rw [shape,List.length_append,List.length_append,List.length_cons,List.length_singleton]
    unfold j at len;omega
  · have ok := contains l.std l.active (show 0 < c by omega) (le_refl (digit W j))
    change Standard (read W j ++ [c]) at ok
    rw [right,List.append_assoc ([1] ++ u),List.cons_append] at ok
    exact ok
  intro bad
  have le' : c ≤ digit w j := maximal g.std g.active jp (by
    rw [left,List.append_assoc,List.cons_append];exact bad)
  omega

end Googology.Y.One.Spine.Batch
