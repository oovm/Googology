import GoogologyProofs.Y.One.NestLimit

namespace Googology.Y.One.Even
open BM4

def start := [1,3,2,5,4,7]
def row (d : ℕ) := [2,5] ++ (List.range (d+1)).map (fun i => 4+2*i)
def branch (d : ℕ) := [1,3] ++ row d

theorem standard : Standard start := by
  have a : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have b : Standard [1,3,2,5,4,8] := lower_last (w := [1,3,2,5,4]) a
  exact lower_last (w := [1,3,2,5,4]) b

theorem next (d) : row (d+1) = row d ++ [4+2*(d+1)] := by
  simp [row,List.range_succ]

theorem cols {s : Tape} {j : ℕ} (l : s.length = j+2)
    (base : (cell s j).height = 2) (back : (cell s j).parent 1 = 2)
    (tip : (cell s (j+1)).height = 2)
    (lo : (cell s (j+1)).parent 0 = j) (hi : (cell s (j+1)).parent 1 = j)
    (d b) (le : b < d) :
    let c := cell (BM4.expand s d) (j+1+b)
    c.height = 2 ∧ c.parent 0 = j+b ∧ c.parent 1 = 2 := by
  induction d generalizing s j b with
  | zero => omega
  | succ d ih =>
    have g : grow s = BM4.insert s (j+1) j 1 := by simp [grow,l,tip,hi]
    have len : (grow s).length = j+1+2 := by simp [g,BM4.insert]
    have last : cell (grow s) (j+1+1) = shift j 1 (cell s (j+1)) := by
      rw [g];unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have first : cell (grow s) (j+1) = splice 1 (cell s j) (cell s (j+1)) := by
      rw [g];unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_left rfl]
    rw [BM4.expand,Function.iterate_succ_apply]
    cases b with
    | zero =>
      have pre : (grow s).dropLast <+: BM4.expand (grow s) d := by
        clear ih le
        induction d with
        | zero => exact List.prefix_rfl
        | succ d step =>
          unfold BM4.expand
          rw [Function.iterate_succ_apply']
          exact step.trans (grow_prefix _)
      have old : cell (BM4.expand (grow s) d) (j+1) = cell (grow s) (j+1) := by
        unfold cell
        rw [List.prefix_iff_getElem?.mp pre _ (by simp [len]),List.getElem_dropLast,
          List.getElem?_eq_getElem (by omega)]
      change (cell (BM4.expand (grow s) d) (j+1)).height = 2 ∧ _
      simp only [Nat.add_zero,BM4.expand] at old ⊢
      rw [old,first];simp [splice,base,lo,back]
    | succ b =>
      have v := ih (s := grow s) (j := j+1) len (by rw [first];simp [splice,base])
        (by rw [first];exact back) (by rw [last];exact tip)
        (by rw [last];simp [shift,bump,lo]) (by rw [last];simp [shift,bump,hi]) b (by omega)
      rw [show j+1+(b+1) = j+1+1+b by omega,show j+(b+1) = j+1+b by omega]
      exact v

abbrev m := initial start
abbrev out (d) := terminal m 5 d

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem shape : (m.col 5).height = 2 ∧ (m.col 5).parent 0 = 4 ∧
    (m.col 5).parent 1 = 4 ∧ m.roof 5 = 1 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem root (d) : (out d).root = 4 := by simp [out,terminal,shape.1,shape.2.2.1]

theorem correct (d) : Correct m 5 d (out d) :=
  terminal_correct (anchored (w := start) (legal standard) rfl)
    (by rw [shape.1];decide) shape.2.2.2

theorem values (d i) (h : i ≤ d) : (out d).value (4+i) = 4+2*i := by
  induction i with
  | zero => exact (correct d).before 4 (by decide)
  | succ i ih =>
    let u := BM4.expand (m.diagram 5) d
    let f := fun a => m.roof (origin 5 4 a)
    have col (i) (l : i < 6) : cell (m.diagram 5) i = m.col i := read_tab l
    obtain ⟨ht,lo,hi⟩ := cols (s := m.diagram 5) (j := 4) (tab_length _ _)
      (by rw [col 4 (by decide)];decide +kernel) (by rw [col 4 (by decide)];decide +kernel)
      (by rw [col 5 (by decide)];exact shape.1) (by rw [col 5 (by decide)];exact shape.2.1)
      (by rw [col 5 (by decide)];exact shape.2.2.1) d i h
    have read (j) : (out d).value j = integrate u f j 0 := by
      change integrate u (fun a => m.roof (origin 5 (out d).root a)) j 0 = _
      rw [root]
    have high : (cell u 2).height = 1 := by
      unfold u;rw [Panel.old (by decide : 2 < 5)];decide +kernel
    have top : f (4+1+i) = 1 := by
      have e : origin 5 4 (4+1+i) = 4 := by simp [origin,Nat.mod_one]
      unfold f;rw [e];decide +kernel
    have cap : f 2 = 1 := by decide +kernel
    rw [read,show 4+(i+1) = 4+1+i by omega,integrate,
      dite_eq_left ⟨by rw [ht];decide,by rw [lo];omega⟩,lo,← read,ih (by omega),
      show 0+1 = (1 : ℕ) from rfl,integrate,dite_eq_left ⟨by rw [ht];decide,by rw [hi];omega⟩,
      hi,integrate,dite_eq_right (by rw [ht];omega),integrate,dite_eq_right (by omega),top,cap]
    omega

theorem instruction_eq (d : ℕ) : instruction start d = some (branch d) := by
  change (resolve m 5 d).map (emit 5 d) = _
  rw [resolve,dite_eq_left (by rw [shape.1];decide),ite_eq_left shape.2.2.2,Option.map_some]
  apply congrArg some
  change emit 5 d (out d) = _
  rw [emit,root,show 5-4 = (1 : ℕ) from rfl,Nat.mul_one,show 5+d = 4+(d+1) by omega,
    List.range_add,List.map_append,List.map_map,branch,row,← List.append_assoc]
  congr 1
  · change [(out d).value 0,(out d).value 1,(out d).value 2,(out d).value 3] = _
    rw [(correct d).before 0 (by decide),(correct d).before 1 (by decide),
      (correct d).before 2 (by decide),(correct d).before 3 (by decide)]
    rfl
  · apply List.map_congr_left
    intro i l
    rw [List.mem_range] at l
    exact values d i (by omega)

def top : Term := ⟨_,standard⟩
theorem step (d) : raw.exec start d (branch d) := ⟨by decide,instruction_eq d⟩
def child (d : ℕ) : Term := ⟨_,.next standard ⟨d,step d⟩⟩

theorem run (d) : program.exec top d (child d) := step d

theorem growing (d) : WordLt (child d) (child (d+1)) := by
  change [1,3] ++ row d < [1,3] ++ row (d+1)
  rw [next,← List.append_assoc]
  induction [1,3] ++ row d with
  | nil => exact List.Lex.nil
  | cons i w ih => exact List.Lex.cons ih

theorem criterion : Acc program.Step top ↔ ∀ d, Acc program.Step (child (d+2)) := by
  refine ⟨fun a d => a.inv ⟨d+2,step _⟩,?_⟩
  intro h
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (run d)]
  match d with
  | 0 => exact Nest.through (by change branch 0 ≤ _;decide)
  | 1 => exact Nest.accessible
  | n+2 => exact h n

open Triangle Ordinal in
theorem limit (a : Acc program.Step top) :
    before a = ⨆ d, before ((criterion.mp a) d) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (run d)
    exact (Offset.rank_lt _ (criterion.mp a d) (lt_trans (growing d) (growing (d+1)))).trans_le
      (Ordinal.le_iSup (fun i => before (criterion.mp a i)) d)
  · exact Ordinal.iSup_le fun d => (Offset.rank_lt _ a (One.sound ⟨d+2,run (d+2)⟩)).le

end Googology.Y.One.Even
