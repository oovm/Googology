import GoogologyProofs.Y.One.Span

namespace Googology.Y.One.Stride
open BM4 Ribbon

def start := [1,3,2,5,4,6]
abbrev m := initial start
abbrev out (d : ℕ) := terminal m 5 d

def triple (b : ℕ) := [2+b*3,5+b*3,4+b*3]
def branch : ℕ → List ℕ
  | 0 => [1,3] ++ triple 0
  | b+1 => branch b ++ triple (b+1)

theorem standard : Standard start := by
  have top : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have down (k) (a : Standard [1,3,2,5,4,k+2]) : Standard [1,3,2,5,4,k+1] :=
    lower_last (w := [1,3,2,5,4]) a
  exact down 5 (down 6 (down 7 top))

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem shape : (m.col 5).height = 2 ∧ (m.col 5).parent 0 = 4 ∧
    (m.col 5).parent 1 = 2 ∧ m.roof 5 = 1 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem root (d) : (out d).root = 2 := by simp [out,terminal,shape.1,shape.2.2.1]

theorem correct (d) : Correct m 5 d (out d) :=
  terminal_correct (anchored (w := start) (legal standard) rfl)
    (by rw [shape.1];decide) shape.2.2.2

theorem columns (d b) (le : b ≤ d) :
    let z := 2+b*3
    let u := tape m 2 3 d
    (cell u z).height = 1 ∧ (0 < b → (cell u z).parent 0 = z-3+2) ∧
    ∀ i, 0 < i → i < 3 → (cell u (z+i)).height = 2 ∧
      (cell u (z+i)).parent 0 = z ∧ (cell u (z+i)).parent 1 = z := by
  have c (i) (l : i < 6) : cell (m.diagram 5) i = m.col i := read_tab l
  obtain ⟨h,p,f⟩ := copied_offset (s := m.diagram 5) (j := 2) (w := 3) (q := 2)
    (tab_length _ _) (by decide) (by rw [c 2 (by decide)];decide +kernel)
    (by rw [c 5 (by decide)];exact shape.1) (by rw [c 5 (by decide)];exact shape.2.1)
    (by rw [c 5 (by decide)];exact shape.2.2.1) d b le
  refine ⟨h,p,fun i a g => ?_⟩
  have e : (m.col (2+i)).height = 2 ∧ (m.col (2+i)).parent 0 = 2 ∧
      (m.col (2+i)).parent 1 = 2 := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  rw [tape,f i a g,c _ (by omega)]
  simp [shift,bump,e.1,e.2.1,e.2.2]

theorem read_eq (d i) : (out d).value i = integrate (tape m 2 3 d) (Ribbon.roof m 2 3) i 0 := by
  change integrate _ (fun k => m.roof (origin 5 (out d).root k)) i 0 = _
  rw [root];rfl

theorem inner (d b) (le : b ≤ d) (i) (l : 0 < i) (g : i < 3) :
    (out d).value (2+b*3+i) = m.roof (2+i) + 1 + (out d).value (2+b*3) := by
  obtain ⟨ht,_,f⟩ := columns d b le
  obtain ⟨a,p,q⟩ := f i l g
  have h : m.roof 2 = 1 := by decide +kernel
  rw [read_eq,integrate,dite_eq_left ⟨by omega,by rw [p];omega⟩,p,show 0+1 = (1 : ℕ) from rfl,
    integrate,dite_eq_left ⟨by omega,by rw [q];omega⟩,q,
    integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega),
    show 2+b*3+i = 2+i+b*3 by omega,roof_at _ (2+i) (by omega) (by omega),
    roof_at _ 2 le_rfl (by decide),h,read_eq]

theorem base (d b) (le : b ≤ d) : (out d).value (2+b*3) = 2+b*3 := by
  induction b with
  | zero => exact (correct d).before 2 (by decide)
  | succ b ih =>
    obtain ⟨ht,par,_⟩ := columns d (b+1) le
    have e := par (Nat.succ_pos _)
    have cap : m.roof 2 = 1 := by decide +kernel
    have tail : m.roof (2+2) = 1 := by decide +kernel
    rw [read_eq,integrate,dite_eq_left ⟨by omega,by rw [e];omega⟩,e,
      integrate,dite_eq_right (by omega),roof_at _ 2 le_rfl (by decide),cap,
      show 2+(b+1)*3-3+2 = 2+b*3+2 by omega,← read_eq,inner d b (by omega) 2 (by decide) (by decide),
      tail,ih (by omega)]
    omega

theorem group (d b) (le : b ≤ d) :
    let z := 2+b*3
    [(out d).value z,(out d).value (z+1),(out d).value (z+2)] = triple b := by
  have v : m.roof (2+1) = 2 := by decide +kernel
  have w : m.roof (2+2) = 1 := by decide +kernel
  simp only [triple,inner d b le 1 (by decide) (by decide),inner d b le 2 (by decide) (by decide),
    v,w,base d b le,List.cons.injEq]
  exact ⟨trivial,by omega,by omega,trivial⟩

theorem instruction_eq (d : ℕ) : instruction start d = some (branch d) := by
  change (resolve m 5 d).map (emit 5 d) = _
  rw [resolve,dite_eq_left (by rw [shape.1];decide),ite_eq_left shape.2.2.2,Option.map_some]
  apply congrArg some
  change emit 5 d (out d) = _
  rw [emit,root]
  have seg (b : ℕ) (le : b ≤ d) :
      (List.range (5+b*3)).map (out d).value = branch b := by
    induction b with
    | zero =>
      change [(out d).value 0,(out d).value 1,(out d).value 2,(out d).value 3,(out d).value 4] = _
      rw [(correct d).before 0 (by decide),(correct d).before 1 (by decide),
        (correct d).before 2 (by decide),(correct d).before 3 (by decide),(correct d).before 4 (by decide)]
      rfl
    | succ b ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,ih (by omega),branch]
      apply congrArg (branch b ++ ·)
      rw [show 5+b*3 = 2+(b+1)*3 by omega]
      exact group d (b+1) le
  exact seg d le_rfl

def top : Term := ⟨_,standard⟩
theorem step (d) : raw.exec start d (branch d) := ⟨by decide,instruction_eq d⟩
def child (d : ℕ) : Term := ⟨_,.next standard ⟨d,step d⟩⟩

theorem first : (child 1).val = [1,3,2,5,4,5,8,7] := rfl

theorem criterion : Acc program.Step top ↔ ∀ d, Acc program.Step (child (d+1)) := by
  refine ⟨fun a d => a.inv ⟨d+1,step _⟩,?_⟩
  intro h
  constructor
  rintro y ⟨d,e⟩
  have id : y = child d := Offset.unique e (step d)
  subst y
  cases d with
  | zero => exact Span.through (by change branch 0 ≤ _;decide)
  | succ d => exact h d

end Googology.Y.One.Stride
