import GoogologyProofs.Y.One.TreeFrame

namespace Googology.Y.One.TreeSum.Call
open Spine BM4 SharedRoot

variable {v : Word} {n i k d : ℕ} (h : Call v n)
include h

theorem read (a : i ≤ d) (b : k < n) (r : ℕ) :
    val (initial (code v)) 1 n d (1+i*n+k) r =
      Grid.readAt (initial v) n (d+1) (i+1) k r := by
  have pos := h.frame.positive
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · by_cases l : r ≤ i+1
      · rw [Nat.add_zero,h.head.first h.anchor (by rw [h.pending];decide) a (show r ≤ 1+i by omega),
          Grid.first h.frame (Nat.succ_le_succ a) l,Nat.add_comm 1 i]
      have ht := (Grid.head h.frame (Nat.succ_le_succ a)).1
      have ht' : (cell (tape (initial (code v)) 1 n d) (1+i*n)).height = 1+i := by
        cases i with
        | zero =>
          unfold tape
          rw [Nat.zero_mul,Nat.add_zero,read_tab (by omega),lifted,ite_eq_left (by omega)]
          exact h.head.base
        | succ i => rw [(h.head.head a).1,Nat.add_assoc]
      have x := h.head.ceiling a b
      have y := Grid.ceiling h.frame (Nat.succ_le_succ a) b
      simp only [Nat.add_zero] at x y
      unfold val Grid.readAt
      simp only [Nat.add_zero,Nat.succ_eq_add_one] at ht ht' x y ⊢
      rw [integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega),
        x,y,show (initial (code v)).roof 1 = (initial v).roof 0 from h.toInput.roof (Nat.zero_le _)]
    have eq := h.height a p b
    let ht := (cell (Grid.tape (initial v) n (d+1)) ((i+1)*n+k)).height
    have last (t) (l : ht ≤ t) :
        val (initial (code v)) 1 n d (1+i*n+k) t =
        Grid.readAt (initial v) n (d+1) (i+1) k t := by
      unfold ht at l
      unfold val Grid.readAt
      rw [integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega),
        h.head.ceiling a b,Grid.ceiling h.frame (Nat.succ_le_succ a) b,h.toInput.roof b.le]
    rcases le_total ht r with l|l
    · exact last _ l
    induction l using Nat.decreasingInduction with
    | self => exact last _ le_rfl
    | of_succ r lr next =>
      obtain ⟨u,back,e,f⟩ := h.parent a p b lr
      have prev := ih u back (back.trans b) r
      unfold ht at lr
      unfold val Grid.readAt at next prev ⊢
      rw [integrate,dite_eq_left ⟨by omega,by rw [f];omega⟩,f,next,prev,
        integrate.eq_1 (Grid.tape (initial v) n (d+1)) _ ((i+1)*n+k) r,
        dite_eq_left ⟨lr,by rw [e];omega⟩,e]

omit h in
def rest (v : Word) (n d : ℕ) :=
  (List.range (n+d*n)).map fun t => Grid.entry (initial v) (t/n+1) (t%n)

theorem encoded (d) : instruction (code v) d = some (1 :: rest v n d) := by
  have pos := h.frame.positive
  have len : (code v).length = 1+n+1 := by simp [code,row,h.len];omega
  have nz : (code v)[1+n]?.getD 1 ≠ 1 := h.pending.trans_ne (by decide)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right nz,h.head.run,Option.map_some]
  apply congrArg some
  have hdr := (correct h.anchor (by rw [h.pending];decide) (h.head.run d)).before 0 (by omega)
  change _ = 1 at hdr
  simp only [emit,rebuild,h.head.root,Nat.add_sub_cancel_left,Nat.add_assoc] at hdr ⊢
  rw [show List.range (1+(n+d*n)) = 0 :: (List.range (n+d*n)).map Nat.succ by
    rw [Nat.add_comm 1 (n+d*n),List.range_succ_eq_map],List.map_cons,hdr,List.map_map]
  apply congrArg (List.cons 1)
  apply List.map_congr_left
  intro t ht
  have l : t/n < d+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.succ_mul,Nat.add_comm];exact List.mem_range.mp ht)
  have a := h.read (Nat.le_of_lt_succ l) (Nat.mod_lt t pos) 0
  rw [Grid.values h.frame (Nat.succ_le_succ (Nat.le_of_lt_succ l)) (Nat.mod_lt t pos)
    (Nat.zero_le _),Nat.sub_zero,Nat.add_assoc,Nat.div_add_mod',Nat.add_comm 1 t] at a
  unfold val tape at a
  simpa only [Function.comp_apply,Nat.add_assoc,Nat.succ_eq_add_one] using a

theorem native (d) : instruction v (d+1) = some (v.dropLast ++ rest v n d) := by
  have pos := h.frame.positive
  rw [Grid.expand h.frame h.len rfl,Grid.flatten,Nat.succ_mul,Nat.add_comm (d*n),
    List.range_add,List.map_append,List.map_map]
  apply congrArg some
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply List.ext_getElem
    · simp [h.len]
    intro j a b
    have l : j < n := by simpa using a
    rw [List.getElem_map,List.getElem_range,List.getElem_dropLast,Nat.div_eq_of_lt l,
      Nat.mod_eq_of_lt l,Grid.entry]
    simp [initial,List.getElem?_eq_getElem (by rw [h.len];omega : j < v.length)]
  · apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,Nat.add_comm n t,Nat.add_div_right _ pos,Nat.add_mod_right]

end Googology.Y.One.TreeSum.Call
