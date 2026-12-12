import GoogologyProofs.Y.One.BatchFlat

noncomputable section
namespace Googology.Y.One.Batch
open Ordinal Double

theorem one_lt : 1 < H := by
  have le : (1 : Ordinal) ≤ H := by simpa using Order.succ_le_iff.mpr Double.positive
  have h := (isNormal_opow one_lt_omega0).strictMono.monotone le
  rw [opow_one,show ω ^ H = H from Prime.zero_fixed] at h
  exact one_lt_omega0.trans_le h

def weight (a : Ordinal.{0}) := H ^ (ω ^ a)

theorem sup_weight (f : ℕ → Ordinal.{0}) : weight (⨆ d, f d) = ⨆ d, weight (f d) := by
  have w : ω ^ (⨆ d, f d) = ⨆ d, ω ^ f d :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  unfold weight
  rw [w]
  exact (isNormal_opow one_lt).leftOrdContinuous.map_ciSup bddAbove_of_small

theorem weight_next (a : Ordinal.{0}) : weight (Order.succ a) = weight a ^ ω := by
  rw [weight,weight,Order.succ_eq_add_one,opow_add_one,opow_mul]

open BM4

theorem child_sup {x : State} {n r : ℕ} (ne : x.val ≠ []) (len : x.val.length = n+1)
    (ht : (cell x.val n).height = r+1) :
    BM4.rank x = ⨆ d, BM4.rank (next x d ne) := by
  let j := (cell x.val n).parent r
  have lt : j < n := ((marked x).choose_spec.back _ (by omega) _ (by omega : r < (cell x.val n).height)).1
  have len' (d) : (next x d ne).val.length = n+d*(n-j) := copy_length len ht rfl lt d
  have inc (d) : BM4.rank (next x d ne) < BM4.rank (next x (d+1) ne) := by
    apply BM4.rank_lt.mpr
    rcases lift_reach (t := next x (d+1) ne) (BM4.branches x.val (Nat.le_succ d))
        (next x d ne) rfl with q | h
    · have eq := congrArg (fun a : State => a.val.length) q
      simp only [len',Nat.succ_mul] at eq
      omega
    · exact h
  apply le_antisymm
  · rw [BM4.rank_eq x ne]
    exact Ordinal.iSup_le fun i => (Order.succ_le_iff.mpr (inc i)).trans
      (Ordinal.le_iSup (fun d => BM4.rank (next x d ne)) (i+1))
  · exact Ordinal.iSup_le fun d => (BM4.rank_lt.mpr (show vm.Steps (next x d ne) x from
      .single ⟨d,ne,rfl⟩)).le

theorem child_zero {x : State} {n : ℕ} (ne : x.val ≠ []) (len : x.val.length = n+1)
    (ht : (cell x.val n).height = 0) : BM4.rank x = Order.succ (BM4.rank (next x 0 ne)) := by
  have fixed : grow x.val = x.val := by simp [grow,len,ht]
  have same (d) : next x d ne = next x 0 ne := by
    apply Subtype.ext
    change BM4.expand _ _ = BM4.expand _ _
    rw [BM4.expand,Function.iterate_fixed fixed];rfl
  rw [BM4.rank_eq x ne]
  exact le_antisymm (Ordinal.iSup_le fun d => by rw [same d])
    (Ordinal.le_iSup (fun d => Order.succ (BM4.rank (next x d ne))) 0)

theorem unit_tile {x : State} {n : ℕ} (ne : x.val ≠ []) (len : x.val.length = n+1)
    (ht : (cell x.val n).height = 0) :
    tile (Zero.word x.val) = tile (Zero.word (next x 0 ne).val) ++ [3] := by
  have last : Zero.word x.val = Zero.word (next x 0 ne).val ++ [1] := by
    have l := Zero.word_length x.val
    have k : n < (Zero.word x.val).length := by omega
    have f : (Zero.word x.val)[n] = 1 := by
      rw [Zero.word_get,Zero.past ht.le]
    change _ = Zero.word x.val.dropLast ++ [1]
    rw [Flat.word_drop,← f]
    apply List.ext_getElem
    · simp [len]
    intro i hi _
    rcases (show i < n ∨ i = n by omega) with u | rfl
    · rw [List.getElem_append_left (by simp [len];omega),List.getElem_dropLast]
    · rw [List.getElem_append_right (by simp [len])]
      simp [len]
  rw [last]
  simp [tile]

end Googology.Y.One.Batch
