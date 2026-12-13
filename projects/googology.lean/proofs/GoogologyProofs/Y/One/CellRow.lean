import GoogologyProofs.Y.One.Cell

namespace Googology.Y.One.Cell
open Spine Ordinal

/-- Reading one row higher forgets the new leading unit. -/
theorem shift (w : Word) (j r : ℕ) :
    Triangle.read (initial (1 :: w)).value (j+1) (r+1) =
      Triangle.read (initial w).value j r := by
  rw [Triangle.read,Triangle.read.eq_1 (initial w).value j r]
  by_cases l : r < j
  · rw [ite_eq_left (Nat.succ_lt_succ l),ite_eq_left l,shift w j (r+1)]
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,shift w j r]
  · rw [ite_eq_right (by omega),ite_eq_right l]
    rfl
termination_by (j,j-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

def row (n d : ℕ) := Triangle.encode (1 :: geometric (n+1) d)
def branch (n d : ℕ) := (row n d).drop 2

theorem row_eq (n d : ℕ) : row n d = 1 :: 2 :: branch n d := by
  let x : Term := ⟨_,.next (One.seed n).property ⟨d,by simp [One.seed],seed_instruction n d⟩⟩
  exact header (x := x) (List.length_pos_iff.mp (by change 0 < (geometric (n+1) d).length;simp [geometric]))

theorem run (n d : ℕ) :
    instruction [1,2,n+5] d = some (1 :: 2 :: branch n d) := by
  have e := Triangle.commute (w := [1,1,n+2]) (n := 2)
    (by simp [Sequence.Legal]) rfl (by change 1 < n+2;omega) d
  have a : raw.exec [1,1,n+2] d (1 :: geometric (n+1) d) :=
    Offset.append_exec (u := [1]) (w := [1,n+2]) (by simp [Sequence.Legal])
      (by simp [Sequence.Legal]) ⟨by simp,seed_instruction n d⟩
  have hdr := header (x := One.seed n) (by simp [One.seed])
  rw [encode_seed] at hdr
  change Triangle.encode [1,1,n+2] = _ at hdr
  rw [hdr,a.2,Option.map_some] at e
  rw [← row_eq]
  exact e

theorem branches (n d : ℕ) (s : Word) :
    Suffix.machine.exec [n+5] d s ↔ s = branch n d := by
  have hi : 3 < tip [n+5] := by change 3 < n+5;omega
  change (([n+5] = s ++ [3] ∧ d = 0) ∨ (3 < tip [n+5] ∧ _)) ↔ _
  have ne : [n+5] ≠ s ++ [3] := by intro e;rw [e,tip_end] at hi;omega
  simp [ne,hi,run,eq_comm]

variable {n d j : ℕ}

theorem delta (l : j ≤ d) : (initial (row n d)).value (j+1) =
    (n+2)^j + (initial (row n d)).value j := by
  have sz : j < (geometric (n+1) d).length := by simp [geometric];omega
  have e := Triangle.at_index sz
  rw [Triangle.geometric_succ] at e
  have k : j < (geometric (n+2) d).length := by simp [geometric];omega
  have f : (initial (geometric (n+2) d)).value j = (n+2)^j := by
    simp only [initial,List.getElem?_eq_getElem k,Option.getD_some]
    simp [geometric]
  unfold row
  rw [Triangle.at_index (by simp;omega),Triangle.read,ite_eq_left (Nat.succ_pos _),
    shift _ j 0,← e,f,Nat.add_sub_cancel,Triangle.at_index (by simp;omega)]

def source (n d : ℕ) := geometric (n+3) d ++ [3]

theorem old (l : j ≤ d) : (initial (source n d)).value j = (n+3)^j := by
  have lt : j < (geometric (n+3) d).length := by simp [geometric];omega
  simp only [initial,source,List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some]
  simp [geometric]

theorem frame (n d : ℕ) : Grid.Frame (initial (source n d)) (d+1) := by
  apply Grid.frame (by rw [old (Nat.zero_le d),pow_zero])
  · have eq : d+1 = (geometric (n+3) d).length := by simp [geometric]
    rw [eq];simp [initial,source]
  intro j pos b
  rw [old (Nat.le_of_lt_succ b)]
  exact (show 2 < (n+3)^1 by simp).trans_le (Nat.pow_le_pow_right (by omega) pos)

theorem values (l : j ≤ d) : Grid.entry (initial (source n d)) 1 j =
    (initial (row (n+1) d)).value (j+1) := by
  induction j with
  | zero => rw [Grid.entry,row_eq];rfl
  | succ j ih =>
    let m := initial (source n d)
    have ht := ((frame n d).bottom (Nat.succ_pos j) (by omega)).1
    have e : m.parent (j+1) = some j := by
      have p : m.prior (j+1) = j := rfl
      have lt : (n+3)^j < (n+3)^(j+1) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Layer.parent,Layer.seek,p,dite_eq_left (Nat.lt_succ_self _)]
      unfold m
      rw [old (by omega : j ≤ d),old l,ite_eq_left ⟨Nat.pow_pos (by omega),lt⟩]
    have prev : (m.col (j+1)).parent 0 = j := Option.some.inj ((m.edge (j+1) 0 ht).symm.trans e)
    rw [Grid.entry_step (frame n d) (Nat.succ_pos j) (by omega) 0,prev,Grid.entry,old l,
      ih (by omega),delta l]

/-- A native expansion whose second row is the complete child of [n+6],
including its initial 2 separator. -/
theorem rectangle (n d : ℕ) : instruction (source n d) 1 =
    some (geometric (n+3) d ++ 2 :: branch (n+1) d) := by
  rw [Grid.expand (frame n d) (by simp [source,geometric]) rfl 1]
  apply congrArg some
  let m := initial (source n d)
  let k := d+1
  have pos : 0 < k := Nat.succ_pos _
  have a : (List.range k).map (fun t => Grid.entry m (t/k) (t%k)) = geometric (n+3) d := by
    apply List.map_congr_left
    intro j u
    have l := List.mem_range.mp u
    rw [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,Grid.entry]
    exact old (Nat.le_of_lt_succ l)
  have b : (List.range k).map (fun j => Grid.entry m ((k+j)/k) ((k+j)%k)) =
      (row (n+1) d).drop 1 := by
    apply List.ext_getElem
    · simp [row,geometric,k]
    intro j u v
    have l : j < k := by simpa using u
    rw [List.getElem_map,List.getElem_range,Nat.add_comm k j,Nat.add_div_right _ pos,
      Nat.div_eq_of_lt l,Nat.add_mod_right,Nat.mod_eq_of_lt l,List.getElem_drop]
    have h : j+1 < (row (n+1) d).length := by simp [row,geometric];unfold k at l;omega
    simp only [Nat.add_comm 1 j]
    have eq := values (n := n) (Nat.le_of_lt_succ l)
    simp only [initial,List.getElem?_eq_getElem h,Option.getD_some] at eq
    exact eq
  rw [row_eq] at b
  rw [Grid.flatten,one_mul,List.range_add,List.map_append,List.map_map]
  exact congrArg₂ (· ++ ·) a b

theorem tail (n d : ℕ) : Tail (branch n d) := by
  obtain ⟨v,t,e,_⟩ := Suffix.exposed (s := [n+5]) (by simp [Tail])
    (by change 3 < n+5;omega) d
  rw [run] at e
  have eq : branch n d = v := (List.cons.inj (List.cons.inj (Option.some.inj e)).2).2
  rwa [eq]

def top (n d : ℕ) : Prime.State :=
  let w := geometric (n+3) d
  let e : raw.exec (One.seed (n+2)).val d w := ⟨by simp [One.seed],seed_instruction (n+2) d⟩
  ⟨⟨w,.next (One.seed (n+2)).property ⟨d,e⟩⟩,
    Prime.large (One.legal (One.seed (n+2)).property) (Prime.seed (n+2)).property
      (n := 1) rfl (by change 2 < n+4;omega) e⟩

theorem standard (n d : ℕ) : Standard (source n d) := by
  have g := (top n (d+1)).val.property
  change Standard (geometric (n+3) (d+1)) at g
  rw [geometric,List.range_succ,List.map_append,List.map_singleton] at g
  refine Fan.lower_to (c := (n+3)^(d+1)) g (by decide) ?_
  exact (show 3 ≤ (n+3)^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))

def host (n d : ℕ) : Term := ⟨_,.next (standard n d) ⟨1,by simp [source],rectangle n d⟩⟩

theorem below (n d : ℕ) : WordLt (host n d) (One.seed (n+2)) := by
  apply lt_trans (sound (a := host n d) (b := ⟨_,standard n d⟩)
    ⟨1,by simp [source],rectangle n d⟩)
  apply lt_of_le_of_lt _ (sound (a := (top n (d+1)).val) (b := One.seed (n+2))
    ⟨d+1,by simp [One.seed],seed_instruction (n+2) (d+1)⟩)
  change geometric (n+3) d ++ [3] ≤ geometric (n+3) (d+1)
  rw [geometric,geometric,List.range_succ (n := d+1),List.map_append,List.map_singleton]
  have lt : 3 ≤ (n+3)^(d+1) := (show 3 ≤ (n+3)^1 by simp).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  rcases lt.eq_or_lt with h|h
  · rw [← h]
  · apply le_of_lt
    apply List.Lex.append_left
    exact .rel h

theorem simulate (n d : ℕ) : Suffix.forget.holds (branch (n+1) d) (host n d) :=
  ⟨tail _ _,top n d,rfl⟩

theorem embed (n : ℕ) (a : Acc program.Step (One.seed (n+1))) :
    Acc Suffix.machine.Step [n+5] := by
  cases n with
  | zero => exact Grid.five_ready
  | succ n =>
    constructor
    rintro s ⟨d,e⟩
    rw [(branches _ _ _).mp e]
    exact Suffix.forget.accessible (accessible_of_path (by rw [paths];exact below n d) a)
      (simulate n d)

theorem termination : program.Terminates ↔ ∀ n : ℕ, Acc Suffix.machine.Step [n+5] :=
  seed_test.trans ⟨fun h n => embed n (h _),fun h n => (decode n (h n)).choose⟩

noncomputable section

def height (wf : program.Terminates) (n : ℕ) : Ordinal.{0} :=
  (termination.mp wf n).rank

theorem upper (wf : program.Terminates) (n : ℕ) :
    height wf n ≤ One.rank wf (One.seed (n+1)) := by
  cases n with
  | zero =>
    let _ := ordered wf
    rw [One.exact_rank,← type_subrel]
    exact (Grid.five_height.trans First.initial_type.symm).le
  | succ n =>
    unfold height
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨s,d,e⟩
    apply Order.succ_le_iff.mpr
    obtain rfl := (branches _ _ _).mp e
    exact (Suffix.forget.rank_le (wf.apply _) (simulate n d)).trans_lt
      ((One.rank_lt wf).mpr (below n d))

theorem increasing (wf : program.Terminates) : StrictMono (height wf) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have e : branch (n+1) 1 = [n+5] := by
    have eq : geometric (n+2) 1 = [1,n+2] := by
      simp [geometric,show List.range 2 = [0,1] by rfl]
    unfold branch row
    rw [eq]
    exact encode_seed n
  exact (termination.mp wf (n+1)).rank_lt_of_rel ⟨1,(branches _ _ _).mpr e.symm⟩

theorem lower (wf : program.Terminates) (n : ℕ) :
    One.rank wf (One.seed n) ≤ height wf n := by
  have h : One.rank wf (One.seed n) ≤ 1 + height wf n :=
    (decode n (termination.mp wf n)).choose_spec
  have big : ω ≤ One.rank wf (One.seed n) := by
    apply le_trans _ ((seeds_strict wf).monotone (Nat.zero_le n))
    let _ := ordered wf
    rw [One.exact_rank,← type_subrel]
    have e := Spine.two.power (wf.apply (One.seed 0)) rfl
    rw [opow_one] at e
    exact e.ge
  have t : ω ≤ height wf n := by
    by_contra! lt
    obtain ⟨m,eq⟩ := lt_omega0.mp lt
    rw [eq,← Nat.cast_one (R := Ordinal),← Nat.cast_add] at h
    exact (natCast_lt_omega0 _).not_ge (big.trans h)
  rwa [one_add_of_omega0_le t] at h

theorem limit (wf : program.Terminates) :
    One.limit wf = ⨆ n, height wf n := by
  rw [One.limit_eq]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (lower wf n).trans (Ordinal.le_iSup (height wf) n)
  · exact Ordinal.iSup_le fun n => (upper wf n).trans
      (Ordinal.le_iSup (fun k => One.rank wf (One.seed k)) (n+1))

end

end Googology.Y.One.Cell
