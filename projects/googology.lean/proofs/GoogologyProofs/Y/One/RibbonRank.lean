import GoogologyProofs.Y.One.RibbonFlat

noncomputable section
namespace Googology.Y.One.Ribbon
open Tower Prime Ordinal

def weight (α : Ordinal.{0}) := epsilon (zeroIndex+α)

theorem continuous (f : ℕ → Ordinal.{0}) : weight (⨆ d, f d) = ⨆ d, weight (f d) := by
  unfold weight
  rw [Ordinal.add_iSup]
  exact normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small

theorem action {v : List ℕ} (a : Positive v) (α : Ordinal.{0})
    (g : ∀ k, Acts k (block k v) (weight α)) (k d) :
    Acts k (chain k v d) (Band.height (zeroIndex+α) d) := by
  induction d generalizing k with
  | zero => exact g k
  | succ d ih =>
    rw [chain,Band.height]
    exact ih (k+1) (rooted k a) (Band.high _) (g k)

theorem successor {v : List ℕ} (a : Positive v) (α : Ordinal.{0})
    (g : ∀ k, Acts k (block k v) (weight α)) (k) :
    Acts k (block k (v ++ [1])) (weight (Order.succ α)) := by
  have e : block k (v ++ [1]) = block k v ++ [k+4] := by
    simp [block,show 1+(k+3) = k+4 by omega]
  rw [e,weight,Order.succ_eq_add_one,← add_assoc,← Band.epsilon_eq]
  refine Acts.limit (j := (block k v).length) (by simp) (by simp [initial])
    (chain k v) (Band.height (zeroIndex+α)) ?_ (action a α g k)
  exact fun _ ctx hw d => instruction_eq a ctx hw d

open BM4 in
theorem drop_one {x : BM4.State} {n : ℕ} (ne : x.val ≠ []) (len : x.val.length = n+1)
    (ht : (cell x.val n).height = 0) :
    Zero.word x.val = Zero.word (BM4.next x 0 ne).val ++ [1] := by
  have last : Zero.word x.val = Zero.word (BM4.next x 0 ne).val ++ [1] := by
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
  exact last

theorem factor (x : BM4.Rows 1) (k) :
    Acts k (block k (Zero.word x.val.val)) (weight (BM4.rank x.val)) := by
  obtain ⟨x,l⟩ := x
  change Acts k (block k (Zero.word x.val)) (weight (BM4.rank x))
  induction x using BM4.terminates.induction generalizing k with
  | h x ih =>
    by_cases ne : x.val = []
    · have zero : BM4.rank x = 0 := by
        rw [BM4.rank,BM4.vm.rank_eq]
        exact le_bot_iff.mp (Ordinal.iSup_le fun t => (t.property.choose_spec.1 ne).elim)
      rw [zero,ne,weight,add_zero,epsilon_zero_type]
      exact Tower.pair k
    let n := x.val.length-1
    have len : x.val.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
    have sub (d k) : Acts k (block k (Zero.word (BM4.next x d ne).val))
        (weight (BM4.rank (BM4.next x d ne))) := by
      have e : BM4.vm.Step (BM4.next x d ne) x := ⟨d,ne,rfl⟩
      exact ih _ e k (l.head e)
    cases ht : (BM4.cell x.val n).height with
    | zero =>
      rw [drop_one ne len ht,Batch.child_zero ne len ht]
      apply successor _ _ (sub 0)
      intro i b
      simp only [initial,List.getElem?_eq_getElem b,Zero.word_get,Option.getD_some]
      exact Zero.positive _ _ _
    | succ r =>
      have h : n < (Zero.word x.val).length := by rw [Zero.word_length];omega
      have last : 1 < (initial (Zero.word x.val)).value n := by
        simp only [initial,List.getElem?_eq_getElem h,Zero.word_get,Option.getD_some]
        rw [Zero.active (BM4.marked x).choose_spec (by omega) (by omega)]
        exact Nat.add_le_add (Zero.positive _ _ _) (Zero.positive _ _ _)
      have sz : (block k (Zero.word x.val)).length = 2+n+1 := by rw [size,Zero.word_length,len];omega
      have high : 2 < (initial (block k (Zero.word x.val))).value (2+n) := by
        have g : Flat.Standard (Zero.word x.val) := (Flat.generated_iff _).mpr ⟨⟨x,l⟩,rfl⟩
        exact lt_of_lt_of_le (by omega : 2 < k+4) (tall k (positive g) _ (by omega) (by omega))
      rw [Batch.child_sup ne len ht,continuous]
      refine Acts.limit sz high (fun d => block k (Zero.word (BM4.next x d ne).val)) _
        ?_ (fun d => sub d k)
      intro p _ _ d
      let t : BM4.Rows 1 := ⟨x,l⟩
      have g := (Flat.generated_iff _).mpr ⟨t,rfl⟩
      have eq := commute g ((Zero.word_length _).trans len) last k p d
      have q : Flat.instruction (Zero.word x.val) d = Zero.word (BM4.next x d ne).val :=
        Flat.commute t ne d
      rw [q] at eq
      exact eq

end Googology.Y.One.Ribbon
