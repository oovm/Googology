import GoogologyProofs.Y.One.RibbonLimit

noncomputable section
namespace Googology.Y.One.Ribbon
open Prime Graft Triangle Tower Ordinal

variable {v w : List ℕ} {α β : Ordinal.{0}} {x : State} {k n : ℕ}

/-- The index must work uniformly, including under further exponentiation. -/
def Carries (v : List ℕ) (α : Ordinal.{0}) :=
  Positive v ∧ ∀ k, Acts k (block k v) (weight α)

def Adds (w : List ℕ) (β : Ordinal.{0}) :=
  ∀ {v α}, Carries v α → Carries (v ++ w) (α+β)

theorem empty : Carries [] 0 := by
  refine ⟨by intro i h;simp at h,fun k => ?_⟩
  rw [weight,add_zero,epsilon_zero_type];exact Tower.pair k

theorem append_positive (a : Positive v) (b : Positive w) : Positive (v ++ w) := by
  intro i h
  rw [List.length_append] at h
  by_cases l : i < v.length
  · simp only [initial,List.getElem?_append_left l];exact a _ l
  · simp only [initial,List.getElem?_append_right (le_of_not_gt l)];exact b _ (by omega)

theorem word_positive (x : State) : Positive (word x) := by
  intro i h
  cases i with
  | zero => rw [first x];decide
  | succ i => exact lt_trans Nat.zero_lt_one (x.property.2 _ (by omega) h)

theorem Adds.finite (a : Adds w β) (d : ℕ) : Adds (copies w d) (β * ↑(d+1 : ℕ)) := by
  intro v α c
  induction d with
  | zero => simpa only [copies,Nat.zero_add,Nat.cast_one,mul_one] using a c
  | succ d ih =>
    rw [copies_succ,← List.append_assoc,Nat.cast_succ,mul_add,mul_one,← add_assoc]
    exact a ih

def moved (k : ℕ) (w : List ℕ) := w.map (· + (k+3))

theorem join (k v w) : block k (v ++ w) = block k v ++ moved k w := by
  simp only [block,moved,List.map_append,List.append_assoc]

theorem move_eq (k) (x : State) : moved k (word x) = pack (k+2) [k+4] (word x) := by
  have g := first x
  have p := x.property.1
  change word x ≠ [] at p
  generalize word x = w at g p ⊢
  cases w with
  | nil => contradiction
  | cons a w =>
    change a = 1 at g
    simp [g,moved,pack,show 1+(k+3) = k+4 by omega]

theorem root (k) : Batch.Rooted [k+4] (k+2+2) :=
  ⟨by omega,rfl,fun _ l h => by change _ < 1 at h;omega⟩

theorem repeat_move (k d) (w : List ℕ) : moved k (copies w d) = copies (moved k w) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [copies,copies];exact (List.map_append).trans (by rw [← ih];rfl)

theorem repeat_index (r : ∀ k, Batch.Rooted (moved k w) (k+4)) (a : Adds w β) :
    Adds (w ++ [2]) (β * ω) := by
  intro v α c
  refine ⟨append_positive c.1 (append_positive (by simpa using (a empty).1) ?_),fun k => ?_⟩
  · intro i l;change i < 1 at l;rw [show i = 0 by omega];decide
  have cofinal : (⨆ d : ℕ, (↑(d+1 : ℕ) : Ordinal)) = ω := by
    rw [← iSup_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => (i : Ordinal)) (d+1)
    · exact Ordinal.iSup_le fun d => (show (d : Ordinal) ≤ ↑(d+1 : ℕ) by
        rw [Nat.cast_succ];exact le_self_add).trans
          (Ordinal.le_iSup (fun i : ℕ => (↑(i+1 : ℕ) : Ordinal)) d)
  rw [← cofinal,Ordinal.mul_iSup,Ordinal.add_iSup,continuous]
  have e : block k (v ++ (w ++ [2])) = block k v ++ moved k w ++ [k+4+1] := by
    rw [join];simp [moved,show 2+(k+3) = k+4+1 by omega]
  rw [e]
  refine Acts.limit (j := (block k v ++ moved k w).length) (by simp [Nat.add_assoc])
    (by simp [initial]) (fun d => block k (v ++ copies w d)) _ ?_ (fun d => (a.finite d c).2 k)
  intro p _ _ d
  rw [join,repeat_move,← List.append_assoc,← List.append_assoc,← List.append_assoc]
  exact Batch.repeat_eq (r k) _ _

theorem transport (v : List ℕ) (k) (p : List ℕ)
    (hw : Sequence.Legal (p ++ block k (v ++ word x))) (l : word x < [1,3])
    (len : (word x).length = n+1) (big : 2 < (src x).value n) {y : State} {d}
    (run : program.exec x.val d y.val) :
    instruction (p ++ block k (v ++ word x)) d = some (p ++ block k (v ++ word y)) := by
  rw [join,move_eq,← List.append_assoc] at hw ⊢
  rw [join,move_eq,← List.append_assoc]
  have h := Tower.commute (x := x) ⟨k+2,p ++ block k v,[k+4],root k⟩ hw l len big d
  rw [show instruction (word x) d = some (word y) from run.2] at h
  exact h

end Googology.Y.One.Ribbon
