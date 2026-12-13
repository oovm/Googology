import GoogologyProofs.Y.One.SpineSeven

namespace Googology.Y.One.Spine.Batch

variable {z : Word} {y : ℕ}

/-- Take the first distinct upper bound on the longer input. The
very next choice returns to the same marker, with no low tail digits. -/
theorem seven_return (g : Node ([1] ++ block z 7)) (l : Node ([1] ++ block z y ++ block z 7))
    (hi : ∀ a ∈ z, 9 ≤ a) (le : 9 ≤ y) :
    ∃ t : Word, ∃ c : ℕ, t.length = z.length+1 ∧ (∀ a ∈ t, 12 ≤ a) ∧ 9 ≤ c ∧
      let s := z ++ 6 :: t
      let j := 1+(z.length+1)
      let p := [1] ++ block z y
      Standard ([1] ++ 3 :: s) ∧ ¬Standard ([1] ++ 3 :: (s ++ [c])) ∧
      digit ([1] ++ block z 7) j + y ≤ c + 6 ∧
      machine.exec (p ++ block z 7) (j+1,4) (p ++ (3 :: (s ++ [c])) ++ [4]) := by
  have ins : ∀ a ∈ block z y, 3 ≤ a := List.forall_mem_cons.mpr ⟨by decide,
    List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩⟩
  have short := seven (p := []) (s := z) g (by simp) (fun _ h => by have := hi _ h;omega)
  have long := seven (p := block z y) (s := z) l ins (fun _ h => by have := hi _ h;omega)
  let j := 1+(z.length+1)
  let p := [1] ++ block z y
  let w := [1] ++ block z 7
  let W := p ++ block z 7
  let c := digit W j
  obtain ⟨⟨s,left,right⟩,gap⟩ :=
    lift_gap (b := 6) g l (fun _ h => by have := hi _ h;omega) (by omega) (by decide) short long
  change read w j = [1] ++ 3 :: s at left
  change read W j = p ++ 3 :: s at right
  change digit w j + y ≤ c + 6 at gap
  obtain ⟨t,out,len,high⟩ := seven_high g hi short
  change read w j = _ at out
  have eq : s = z ++ 6 :: t := by simpa using left.symm.trans out
  subst s
  have low (q : Word) (node : Node (q ++ block z 7)) (i : ℕ) :
      6 ≤ digit (q ++ block z 7) i := by
    have b := node.digit_floor i
    rw [show q ++ block z 7 = q ++ (3 :: z) ++ [7] by simp [block],tip_end] at b
    simpa [block] using b
  have bound : 6 ≤ digit w j := low _ g j
  refine ⟨t,c,len,high,by omega,?_,?_,gap,?_,show 2 < 4 by decide,?_,?_⟩
  · rw [← left];exact standard g.std g.active j
  · intro bad
    have small : c ≤ digit w j := maximal g.std g.active (show 0 < j by unfold j;omega) (by
      rw [left,List.append_assoc,List.cons_append];exact bad)
    omega
  · exact Nat.succ_pos _
  · exact (by decide : 4 ≤ 6).trans (low p l _)
  change _ = read W (j+1) ++ [4]
  rw [next l.std l.active,right]
  simp [c,W,p]

/-- Arbitrary common length e. The first return has offset e+1.
The new tail has length 2(e+1)+1 and already fails in the old context. -/
theorem high_sharp_window (e : ℕ) :
    ∃ z : Word, ∃ y : ℕ, ∃ t : Word, ∃ c : ℕ, z.length = e ∧ (∀ a ∈ z, 9 ≤ a) ∧ 9 ≤ y ∧
      t.length = e+1 ∧ (∀ a ∈ t, 12 ≤ a) ∧ 9 ≤ c ∧
      let s := z ++ 6 :: t
      let p := [1] ++ block z y
      let v := s ++ [c]
      machine.Step ([1] ++ visit z y) [1,4] ∧
      machine.exec ([1] ++ visit z y) (e+1,7) (p ++ block z 7) ∧
      machine.exec (p ++ block z 7) (e+3,4) (p ++ (3 :: v) ++ [4]) ∧
      v.length = 2*(e+1)+1 ∧ v < z ++ [y] ∧ (∀ a ∈ v, 6 ≤ a) ∧
      Standard (p ++ 3 :: v) ∧ Standard ([1] ++ 3 :: s) ∧ ¬Standard ([1] ++ 3 :: v) := by
  obtain ⟨z,y,rfl,hi,le,step⟩ := power_seed e
  have seed := (seed_node 1).child step
  obtain ⟨op,g⟩ := copy seed (fun _ h => by have := hi _ h;omega) (c := 7) le_rfl (by omega)
  have l := seed.child ⟨_,op⟩
  obtain ⟨t,c,len,high,cap,old,bad,_,ret⟩ := seven_return g l hi le
  have ok := (l.child ⟨_,ret⟩).std
  refine ⟨z,y,t,c,rfl,hi,le,len,high,cap,step,op,?_,?_,?_,?_,prefix_standard ok ⟨[4],rfl⟩,old,bad⟩
  · rw [show z.length+3 = 1+(z.length+1)+1 by omega];exact ret
  · simp;omega
  · rw [List.append_assoc,List.cons_append]
    exact at_digit (show 6 < y by omega)
  rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨⟨fun _ h => by have := hi _ h;omega,by decide,fun _ h => by have := high _ h;omega⟩,
    by simp;omega⟩

end Googology.Y.One.Spine.Batch
