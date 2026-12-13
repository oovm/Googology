import GoogologyProofs.Y.One.ReturnAddress

namespace Googology.Y.One.Address
open Spine

variable {i k d : ℕ}

theorem length (d i) : (1 :: 2 :: slot d i).length = d*2+2+1 := by
  simp [slot,base]

theorem read (d i k) (le : k ≤ d*2) :
    (initial (1 :: 2 :: slot d i)).value (1+k) = SharedRoot.digit 1 2 k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : k < (base d).length := by simp [base];omega
    rw [show 1+(k+1) = k+2 by omega]
    simp only [initial,slot,List.getElem?_cons_succ,List.getElem?_append_left h]
    simp only [base,List.getElem?_map,List.getElem?_range (show k < d*2 by omega),Option.map_some,
      Option.getD_some]

theorem last (d i) : (initial (1 :: 2 :: slot d i)).value (d*2+2) = 2^(1+i)+1 := by
  have z : (base d).length = d*2 := by simp [base]
  simp only [initial,slot,List.getElem?_cons_succ,← z,List.getElem?_append_right le_rfl,
    Nat.sub_self];rfl

theorem parent (le : i ≤ d) :
    (initial (1 :: 2 :: slot d i)).parent (d*2+2) = some (1+i*2) := by
  rw [Layer.parent,last]
  apply seek_at (by omega) _ (by exact Nat.pow_pos (by decide))
  · intro k l u
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [read _ _ _ (by omega),SharedRoot.digit]
    split
    next even => exact Nat.pow_lt_pow_right (by decide) (by omega)
    next => exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [read _ _ _ (by omega),SharedRoot.digit,ite_eq_left (by omega),show i*2/2 = i by omega]

/-- Distinct addresses on one strict path yield the same entire argument
list, including the last position. -/
theorem same (le : i ≤ d) : args (slot d i) = args (base d) ++ [1] := by
  let w := 1 :: 2 :: slot d i
  let v := 1 :: 2 :: base d
  have len : v.length = d*2+2 := by simp [v,base]
  have p : v <+: w := ⟨_,rfl⟩
  have eq : (initial w).next.value (d*2+2) = 1 := by
    have lower : (initial w).value (1+i*2) = 2^(1+i) := by
      rw [show w = 1 :: 2 :: slot d i from rfl,read _ _ _ (by omega),SharedRoot.digit,
        ite_eq_left (by omega),show i*2/2 = i by omega]
    have a : (initial w).parent (d*2+2) = some (1+i*2) := parent le
    have b : (initial w).value (d*2+2) = 2^(1+i)+1 := last d i
    simp [Layer.next,a,b,lower]
  change Pitch.decode w = Pitch.decode v ++ [1]
  have wl : w.length = d*2+2+1 := length _ _
  rw [Pitch.decode,Pitch.decode,wl,len,Nat.add_sub_cancel,show d*2+2-1 = d*2+1 by omega,
    List.range_succ,List.map_append,List.map_singleton,show 1+(d*2+1) = d*2+2 by omega,eq]
  refine congrArg (· ++ [1]) (List.map_congr_left ?_)
  intro t ht
  exact prefix_difference p (by rw [len];have := List.mem_range.mp ht;omega)

/-- Any fixed finite control added to the arguments still identifies
two strictly ordered states below the very same seed. -/
theorem collision {T : Type} [Fintype T] (tag : Word → T) :
    ∃ s t, Suffix.machine.Steps s [5,5] ∧ Suffix.machine.Steps t s ∧
      args s = args t ∧ tag s = tag t := by
  let d := Fintype.card T
  let f := fun i : Fin (d+1) => tag (slot d i.val)
  have bad : ¬Function.Injective f := by
    intro e
    have c := Fintype.card_le_of_injective f e
    rw [Fintype.card_fin] at c
    exact (Nat.not_succ_le_self d) c
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,k,eq,ne⟩ := bad
  have a : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have b : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  rcases lt_or_gt_of_ne (show i.val ≠ k.val from fun h => ne (Fin.ext h)) with lt|gt
  · exact ⟨_,_,reachable b,ordered d lt,(same b).trans (same a).symm,eq.symm⟩
  · exact ⟨_,_,reachable a,ordered d gt,(same a).trans (same b).symm,eq⟩

end Googology.Y.One.Address
