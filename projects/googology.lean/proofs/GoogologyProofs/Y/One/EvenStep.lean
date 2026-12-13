import GoogologyProofs.Y.One.EvenShape

namespace Googology.Y.One.Even
open Nest Tower Pitch

theorem body_next (k n) : body k (n+1) = body k n ++ [k+6+2*n] := by
  simp only [body,next,up,List.map_append,List.map_cons,List.map_nil]
  rw [show 4+2*(n+1)+k = k+6+2*n by omega]

theorem shifted (a b : ℕ) (v : Word) : up a (up b v) = up (a+b) v := by
  simp only [up,List.map_map,Function.comp_def]
  congr 1
  funext i;omega

theorem shift_chunks (v : Word) (δ d k) :
    up k (chunks v δ d) = chunks (up k v) δ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [chunks,chunks,show up k (chunks v δ d ++ up ((d+1)*δ) v) =
      up k (chunks v δ d) ++ up k (up ((d+1)*δ) v) from List.map_append,ih,shifted,shifted,Nat.add_comm k]

def group (n d : ℕ) := chunks (row n) (3+2*n) d

theorem expanded (n : ℕ) : Runs 0 (row (n+1)) (group n) := by
  intro k p ctx hw d
  rw [Nat.zero_add] at ctx
  change Sequence.Legal (p ++ body k (n+1)) at hw
  change instruction (p ++ body k (n+1)) d = some (p ++ up k (chunks (row n) (3+2*n) d))
  rw [body_next,← List.append_assoc] at hw ⊢
  rw [shift_chunks]
  exact Pitch.instruction_eq (frame ctx hw) (by omega) hw d

theorem expand (n d : ℕ) :
    instruction (branch (n+1)) d = some ([1,3] ++ group n d) := by
  have l : Sequence.Legal ([1,3] ++ row (n+1)) := legal (child (n+1)).property
  simpa [branch,up] using expanded n 0 [1,3] trivial (by simpa [up] using l) d

theorem live (n) : branch n ≠ [] := by simp [branch]
def piece (n d : ℕ) : Term :=
  ⟨_,.next (child (n+1)).property ⟨d,live _,expand n d⟩⟩

theorem piece_step (n d) : program.exec (child (n+1)) d (piece n d) := ⟨live _,expand n d⟩

theorem first_piece (n) : (piece n 0).val = (child n).val := rfl

theorem rise (n d) : WordLt (piece n d) (piece n (d+1)) := by
  change [1,3] ++ group n d < [1,3] ++ (group n d ++ up ((d+1)*(3+2*n)) (row n))
  rw [← List.append_assoc]
  induction [1,3] ++ group n d with
  | nil => exact List.Lex.nil
  | cons i w ih => exact List.Lex.cons ih

theorem all_iff : Acc program.Step top ↔ ∀ n d, Acc program.Step (piece (n+1) (d+1)) := by
  rw [criterion]
  refine ⟨fun a n d => (a n).inv ⟨_,piece_step _ _⟩,fun h n => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (piece_step (n+1) d)]
  cases d with
  | zero => exact accessible_of_path (by rw [paths];exact rise (n+1) 0) (h n 0)
  | succ d => exact h n d

theorem cofinal (f : ℕ → ℕ) :
    Acc program.Step top ↔ ∀ n, Acc program.Step (piece (n+1) (f n)) := by
  rw [criterion]
  refine ⟨fun a n => (a n).inv ⟨_,piece_step _ _⟩,fun a n => ?_⟩
  have l (i) : (child (n+2)).val ≤ (piece (n+2) i).val := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (rise _ _).le
  rcases (l (f (n+1))).lt_or_eq with u | u
  · exact accessible_of_path (by rw [paths];exact u) (a (n+1))
  · rw [show child (n+2) = piece (n+2) (f (n+1)) from Subtype.ext u]
    exact a (n+1)

end Googology.Y.One.Even
