import GoogologyProofs.Y.One.TreeReturn

namespace Googology.Y.One.TreeSum
open Spine Triangle Ordinal
open Graft (word)

def gate (n k : ℕ) : Prime.State :=
  ⟨⟨_,Cell.standard n k⟩,single_append (Cell.top n k).property (show 1 < 3 by decide)⟩

def stack (n k : ℕ) := Cell.branch (n+1) k ++ [5]

theorem call (n k : ℕ) : Call (Cell.source n k) (k+1) := by
  have endAt : (initial (Cell.source n k)).value (k+1) = 3 := by
    rw [show k+1 = (geometric (n+3) k).length by simp [geometric]]
    simp [initial,Cell.source]
  have large (i) (p : 0 < i) (l : i < k+1) : 2 < (initial (Cell.source n k)).value i := by
    rw [Cell.old (Nat.le_of_lt_succ l)]
    exact (show 2 < (n+3)^1 by simp).trans_le (Nat.pow_le_pow_right (by omega) p)
  refine ⟨⟨by simp [Cell.source,geometric],by rw [Cell.old (Nat.zero_le k),pow_zero],?_⟩,endAt,large⟩
  intro i p b
  rcases b.eq_or_lt with eq|l
  · rw [eq,endAt];decide
  · exact lt_trans (by decide : 1 < 2) (large i p l)

theorem stacked (n k : ℕ) : code (Cell.source n k) = 1 :: 2 :: stack n k := by
  have len := (call n k).len
  have last : Grid.entry (initial (Cell.source n k)) 1 (k+1) = 5 :=
    (get (by rw [len];omega)).symm.trans (call n k).pending
  have eq : (List.range (k+1)).map (Grid.entry (initial (Cell.source n k)) 1) =
      (Cell.row (n+1) k).drop 1 := by
    apply List.ext_getElem
    · simp [Cell.row,geometric]
    intro j u _
    have l : j < k+1 := by simpa using u
    rw [List.getElem_map,List.getElem_range,List.getElem_drop]
    simp only [Nat.add_comm 1 j]
    have t : j+1 < (Cell.row (n+1) k).length := by simp [Cell.row,geometric];omega
    have e := Cell.values (n := n) (Nat.le_of_lt_succ l)
    simpa only [initial,List.getElem?_eq_getElem t,Option.getD_some] using e
  rw [code,row,len,List.range_succ,List.map_append,List.map_singleton,last,eq,Cell.row_eq]
  rfl

theorem gate_return (n k : ℕ) : Return (gate n k) (Cell.top n k) (stack n k) := by
  refine ⟨rfl,?_,stacked n k⟩
  change Call (Cell.source n k) (geometric (n+3) k).length
  simpa only [geometric,List.length_map,List.length_range] using call n k

theorem pop (n k : ℕ) : Suffix.machine.Step (Cell.branch (n+1) k) (stack n k) := by
  have t : Tail (stack n k) := List.forall_mem_append.mpr ⟨Cell.tail _ _,by simp⟩
  refine ⟨0,.inr ⟨(gate_return n k).high,?_⟩⟩
  rw [One.zero t.legal (by simp),show 1 :: 2 :: stack n k = (1 :: 2 :: Cell.branch (n+1) k) ++ [5] from rfl,
    List.dropLast_concat]

theorem recover {n k} (b : Acc Suffix.machine.Step (stack n k)) :
    ∃ p : Acc program.Step (Cell.top n k).val, p.rank ≤ 1 + (b.inv (pop n k)).rank :=
  SumRow.recover (b.inv (pop n k)) (SumRow.tracked_branch n k)

theorem gate_iff (n k : ℕ) :
    Acc program.Step (gate n k).val ↔ Acc Suffix.machine.Step (stack n k) := by
  rw [(gate_return n k).split]
  exact ⟨And.right,fun b => ⟨(recover b).choose,b⟩⟩

theorem prefix_price {n k} (b : Acc Suffix.machine.Step (stack n k))
    (p : Acc program.Step (Cell.top n k).val) : p.rank < ω ^ b.rank := by
  let t := b.inv (pop n k)
  have l : t.rank < b.rank := b.rank_lt_of_rel (pop n k)
  have bound : p.rank ≤ 1 + t.rank := (recover b).choose_spec
  have norm := (isNormal_opow (a := (ω : Ordinal.{0})) one_lt_omega0).strictMono
  apply bound.trans_lt
  rcases eq_or_ne t.rank 0 with z|nz
  · rw [z,add_zero]
    exact one_lt_opow.mpr ⟨one_lt_omega0,(z.symm.trans_lt l).ne'⟩
  have lt := one_lt_opow.mpr ⟨one_lt_omega0,nz⟩
  exact (add_le_add_right (norm.le_apply (x := t.rank)) 1).trans_lt
    ((add_omega0_opow lt).trans_lt (norm l))

theorem price {n k} (a : Acc program.Step (gate n k).val)
    (b : Acc Suffix.machine.Step (stack n k)) : before a = Suffix.weight b.rank := by
  let p := (recover b).choose
  have ix : Prime.index (Cell.top n k) p ≤ p.rank := by
    rw [SumRow.native,Prime.power]
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply
  rw [(gate_return n k).cost a p b,Prime.power,Suffix.weight,← opow_add,
    add_omega0_opow (ix.trans_lt (prefix_price b p))]

theorem earlier (n k) : (gate n k).val.val ≤ (Cell.top n (k+1)).val.val := by
  change geometric (n+3) k ++ [3] ≤ geometric (n+3) (k+1)
  rw [geometric,geometric,List.range_succ (n := k+1),List.map_append,List.map_singleton]
  have lt : 3 ≤ (n+3)^(k+1) := (show 3 ≤ (n+3)^1 by simp).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  rcases lt.eq_or_lt with h|h
  · rw [← h]
  · apply le_of_lt
    apply List.Lex.append_left
    exact .rel h

theorem previous (b : Acc Suffix.machine.Step (stack n (k+1))) :
    Acc Suffix.machine.Step (stack n k) := by
  apply (gate_iff n k).mp
  have p := (recover b).choose
  rcases (earlier n k).lt_or_eq with l|e
  · exact accessible_of_path (by rw [paths];exact l) p
  · rwa [show (gate n k).val = (Cell.top n (k+1)).val from Subtype.ext e]

theorem lower (n k) : WordLt (gate n k).val (One.seed (n+2)) :=
  lt_of_le_of_lt (earlier n k) (sound (a := (Cell.top n (k+1)).val) (b := One.seed (n+2))
    ⟨k+1,by simp [One.seed],seed_instruction (n+2) (k+1)⟩)

theorem seed (n : ℕ) : Acc program.Step (One.seed (n+2)) ↔
    ∀ k, Acc Suffix.machine.Step (stack n k) := by
  constructor
  · intro a k
    exact (gate_iff n k).mp (accessible_of_path (by rw [paths];exact lower n k) a)
  · intro check
    constructor
    rintro y ⟨k,e⟩
    have id : y = (Cell.top n k).val := Subtype.ext
      (Option.some.inj (e.2.symm.trans (seed_instruction (n+2) k)))
    rw [id]
    exact (recover (check k)).choose

theorem height (n : ℕ) (a : Acc program.Step (One.seed (n+2))) :
    a.rank = ⨆ k, ((seed n).mp a k).rank := by
  let f := fun k => ((seed n).mp a k).rank
  have norm := (isNormal_opow (a := (ω : Ordinal.{0})) one_lt_omega0).strictMono
  have cap (k) : Suffix.weight (f k) < a.rank :=
    (price ((gate_iff n k).mpr ((seed n).mp a k)) ((seed n).mp a k)).symm.trans_lt
      ((Offset.rank_lt _ a (lower n k)).trans_eq (SumRow.native a).symm)
  have large : ω ^ (⨆ k, f k) ≤ a.rank := by
    rw [(isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small]
    exact Ordinal.iSup_le fun k => norm.le_apply.trans (cap k).le
  have rev : a.rank ≤ ω ^ (⨆ k, f k) := by
    rw [SumRow.native]
    apply (Offset.rank_le a _).mpr
    rintro y ⟨k,e⟩
    have id : y = (Cell.top n k).val := Subtype.ext
      (Option.some.inj (e.2.symm.trans (seed_instruction (n+2) k)))
    subst y
    rw [← SumRow.native]
    exact (prefix_price ((seed n).mp a k) _).trans_le (norm.monotone (Ordinal.le_iSup f k))
  exact norm.injective ((SumRow.fixed (n+1) a).trans (le_antisymm rev large))

theorem global : program.Terminates ↔ ∀ n k, Acc Suffix.machine.Step (stack n k) := by
  refine ⟨fun wf n => (seed n).mp (wf.apply _),fun all => seed_test.mpr ?_⟩
  intro n
  match n with
  | 0 => exact through_three (by change [1,2] ≤ [1,3];decide)
  | 1 => exact three_accessible
  | n+2 => exact (seed n).mpr (all n)

end Googology.Y.One.TreeSum
