import GoogologyProofs.Y.One.SpineBatch

namespace Googology.Y.One.Spine.Batch

abbrev Tape := List ((ℕ × ℕ) × Word)

/-- The same suffix at every intermediate state, with an arbitrary fixed context. -/
def Run (p : Word) : Word → Tape → Word → Prop
  | s, [], t => s = t
  | s, (op,v) :: rest, t => machine.exec (p ++ s) op (p ++ v) ∧ Run p v rest t

def prepend (u : Word) (log : Tape) : Tape := log.map fun (op,v) => (op,u ++ v)

variable {p u z s t v : Word} {n y c : ℕ} {log : Tape}

theorem Run.prepend_context (h : Run (p ++ u) s log t) :
    Run p (u ++ s) (prepend u log) (u ++ t) := by
  induction log generalizing s with
  | nil => exact congrArg (u ++ ·) (show s = t from h)
  | cons frame log ih =>
    obtain ⟨op,w⟩ := frame
    rw [Run] at h
    simp only [prepend,List.map_cons,Run]
    exact ⟨by simpa only [List.append_assoc] using h.1,ih h.2⟩

def block (z : Word) (y : ℕ) : Word := 3 :: (z ++ [y])
def visit (z : Word) (y : ℕ) : Word := block z y ++ [4]

theorem copy (g : Node (p ++ visit z y)) (hi : ∀ a ∈ z, 5 ≤ a)
    (big : 7 ≤ c) (le : c ≤ y) :
    machine.exec (p ++ visit z y) (z.length+1,c) (p ++ block z y ++ block z c) ∧
    Node (p ++ block z c) := by
  have h : Node (p ++ (3 :: (z ++ [y])) ++ [3+1]) := by
    simpa only [visit,block,List.append_assoc] using g
  have high : ∀ a ∈ z ++ [y], 3 < a :=
    List.forall_mem_append.mpr ⟨fun a ha => by have := hi _ ha;omega,by simp;omega⟩
  obtain ⟨r,d⟩ := floor_digit h (by decide) high (u := z) (b := y) (List.prefix_refl _)
  have step : machine.exec (p ++ visit z y) (z.length+1,c) (p ++ block z y ++ block z c) := by
    refine ⟨Nat.succ_pos _,show 2 < c by omega,?_,?_⟩
    · change c ≤ digit (p ++ visit z y) (z.length+1)
      rw [visit,← List.append_assoc]
      exact le.trans_eq d.symm
    change _ = read (p ++ visit z y) (z.length+1) ++ [c]
    rw [visit,← List.append_assoc p (block z y) [4]]
    unfold block
    rw [r]
    simp
  have old : Node (p ++ (3 :: z) ++ [y]) := by
    have pre : p ++ (3 :: z) ++ [y] <+: p ++ visit z y := ⟨[4],by simp [visit,block]⟩
    exact ⟨prefix_standard g.std pre,single_prefix g.single (by simp) pre,high_append (by omega)⟩
  have small : Node (p ++ (3 :: z) ++ [c]) :=
    ⟨Fan.lower_to old.std (by omega) le,single_append (single_prefix old.single (by simp)
      ⟨[y],rfl⟩) (by omega),high_append (by omega)⟩
  exact ⟨step,by simpa [block] using small⟩

/-- Start just after a copying visit. Each extra round spends two units
of the chosen digit, and appends one more retained digit to z. -/
def script : ℕ → Word → Tape
  | 0,z => [((1,5),block (z ++ [6]) 5)]
  | n+1,z =>
    let d := 2*n+7
    let a := z ++ [d+1]
    ((1,d+1),block a (d+1)) :: ((1,4),visit a d) ::
      ((a.length+1,d),block a d ++ block a d) :: prepend (block a d) (script n a)

def finish : ℕ → Word → Word
  | 0,z => block (z ++ [6]) 5
  | n+1,z =>
    let d := 2*n+7
    let a := z ++ [d+1]
    block a d ++ finish n a

theorem play (n : ℕ) (hi : ∀ a ∈ z, 5 ≤ a) (g : Node (p ++ block z (2*n+7))) :
    Run p (block z (2*n+7)) (script n z) (finish n z) ∧ Node (p ++ finish n z) := by
  induction n generalizing z p with
  | zero =>
    have g' : Node (p ++ (3 :: z) ++ [6+1]) := by simpa [block] using g
    have step : machine.exec (p ++ block z (2*0+7)) (1,5) (p ++ block (z ++ [6]) 5) := by
      simpa [block] using (g'.one_choice (b := 5) (by decide) (by decide))
    exact ⟨⟨step,rfl⟩,g.child ⟨_,step⟩⟩
  | succ n ih =>
    let d := 2*n+7
    let a := z ++ [d+1]
    have val : 2*(n+1)+7 = d+1+1 := by unfold d;omega
    have big : 7 ≤ d := by unfold d;omega
    have high : ∀ x ∈ a, 5 ≤ x := List.forall_mem_append.mpr ⟨hi,by simp;omega⟩
    have one : machine.exec (p ++ block z (2*(n+1)+7)) (1,d+1) (p ++ block a (d+1)) := by
      have g' : Node (p ++ (3 :: z) ++ [d+1+1]) := by simpa [block,val] using g
      simpa [a,block,val] using (g'.one_choice (b := d+1) (by omega) le_rfl)
    have mid := g.child ⟨_,one⟩
    have two : machine.exec (p ++ block a (d+1)) (1,4) (p ++ visit a d) := by
      have g' : Node (p ++ (3 :: a) ++ [d+1]) := by simpa [block] using mid
      simpa [visit,block] using (g'.one_choice (b := 4) (by decide) (by omega))
    have floor := mid.child ⟨_,two⟩
    have three := (copy floor high big le_rfl).1
    obtain ⟨rest,last⟩ := ih high (floor.child ⟨_,three⟩)
    rw [script,finish]
    refine ⟨⟨one,two,?_,rest.prepend_context⟩,?_⟩
    · simpa only [List.append_assoc] using three
    · simpa only [List.append_assoc] using last

end Googology.Y.One.Spine.Batch
