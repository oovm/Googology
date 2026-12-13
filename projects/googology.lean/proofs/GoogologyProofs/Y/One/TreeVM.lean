import GoogologyProofs.Y.One.TreeDecode

noncomputable section
namespace Googology.Y.One.Pitch
open Spine

/-- A physical two-row return whose copy root is also the nearest
smaller argument. Only the input is inspected. -/
def Visible (x : Word) : Prop :=
  ∃ j l q δ, x.length = 1+j+l+1 ∧ Frame (initial x) (1+j) l q δ ∧
    ∀ i, 1+j < i → i < 1+j+l → (initial x).next.value (1+j) < (initial x).next.value i

/-- The original instructions, restricted to pops and visible returns. -/
def returns : VM Word ℕ where
  exec x d y := Sequence.Legal x ∧ raw.exec x d y ∧ (y = x.dropLast ∨ Visible x)

variable {x y : Word} {k d : ℕ}

theorem project (h : Visible x) (ok : Sequence.Legal x) (run : instruction x d = some y) :
    Plain (decode x) ∧ instruction (decode x) d = some (decode y) := by
  obtain ⟨_,_,_,_,len,f,seen⟩ := h
  exact f.project ok len seen run

theorem pop (long : 1 < x.length) :
    ∃ a, decode x = decode x.dropLast ++ [a] := by
  let f := fun i => (initial x).next.value (1+i)
  have eq : decode x.dropLast = (List.range (x.length-2)).map f := by
    rw [decode,List.length_dropLast,Nat.sub_sub]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact (prefix_difference (List.dropLast_prefix x) (by rw [List.length_dropLast];omega :
      1+i < x.dropLast.length)).symm
  refine ⟨f (x.length-2),?_⟩
  rw [eq,decode,show x.length-1 = (x.length-2)+1 by omega,List.range_succ,List.map_append]
  rfl

theorem decreases (b : Bounded k (decode x)) (step : returns.Step y x) (ne : y ≠ []) :
    Bounded k (decode y) ∧ score k 0 (decode y) < score k 0 (decode x) := by
  obtain ⟨d,ok,⟨_,run⟩,rfl|h⟩ := step
  · have l := List.length_pos_iff.mpr ne
    rw [List.length_dropLast] at l
    obtain ⟨a,e⟩ := pop (by omega : 1 < x.length)
    rw [e] at b ⊢
    have lt := b a (by simp)
    exact ⟨b.prefix ⟨_,rfl⟩,score_append _ (Nat.zero_le _) (by omega)⟩
  · obtain ⟨p,e⟩ := project h ok run
    exact p.original_step b e

/-- The bound is on the arguments, not on the physical stack. Every
witness works for every branch without increasing its bound. -/
def descent : returns.Descent (· < · : O → O → Prop) where
  holds x r := (x = [] ∧ r = 0) ∨
    ∃ k, x ≠ [] ∧ Bounded k (decode x) ∧ r = Order.succ (score k 0 (decode x))
  lower := by
    rintro x y r (⟨rfl,_⟩|⟨k,_,bd,rfl⟩) step
    · obtain ⟨_,_,⟨bad,_⟩,_⟩ := step
      exact (bad rfl).elim
    by_cases e : y = []
    · exact ⟨0,Order.lt_succ_of_le bot_le,.inl ⟨e,rfl⟩⟩
    obtain ⟨b,lt⟩ := decreases bd step e
    exact ⟨_,Order.succ_lt_succ_iff.mpr lt,.inr ⟨k,e,b,rfl⟩⟩

theorem terminates : returns.Terminates := by
  apply descent.terminates wellFounded_lt
  intro x
  by_cases e : x = []
  · exact ⟨0,.inl ⟨e,rfl⟩⟩
  have bound (w : Word) : ∃ k, Bounded k w := by
    induction w with
    | nil => exact ⟨0,by simp [Bounded]⟩
    | cons a w ih =>
      obtain ⟨k,b⟩ := ih
      refine ⟨max k (a+1),fun t h => ?_⟩
      rcases List.mem_cons.mp h with rfl|p
      · omega
      · exact (b t p).trans_le (le_max_left _ _)
  obtain ⟨k,b⟩ := bound (decode x)
  exact ⟨_,.inr ⟨k,e,b,rfl⟩⟩

end Googology.Y.One.Pitch
end
