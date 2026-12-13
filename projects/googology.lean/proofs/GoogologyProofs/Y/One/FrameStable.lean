import GoogologyProofs.Y.One.FrameRecursion

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Nest (up)

variable {s : Word} {n i : ℕ} {α : O}

theorem shifted (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) (i : ℕ) :
    Acc (vm (n+i+1)).Step (up i s ++ [n+i+4]) := by
  induction i with
  | zero => simpa [up] using a
  | succ i ih =>
    have g : Above (n+i+2) (up i s) := by
      rw [show n+i+2 = n+2+i by omega];exact h.raise i
    rw [show up (i+1) s = up 1 (up i s) by simp [up,Function.comp_def,Nat.add_assoc]]
    exact ((unfold_iff g).mp ih).2

theorem again (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) :
    Acc (vm (n+1)).Step (s ++ [n+4] ++ [n+4]) := by
  have g : Above (n+2) (s ++ [n+4]) := List.forall_mem_append.mpr ⟨h,by simp⟩
  apply (promotion g).mpr
  intro i
  rw [show n+1+i = n+i+1 by omega,show up i (s ++ [n+4]) = up i s ++ [n+i+4] by
    simp [up,show n+4+i = n+i+4 by omega]]
  exact shifted h a i

theorem repeats (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) (k : ℕ) :
    Acc (vm (n+1)).Step (s ++ List.replicate (k+1) (n+4)) := by
  induction k generalizing s with
  | zero => exact a
  | succ k ih =>
    rw [List.replicate_succ,← List.singleton_append,← List.append_assoc]
    exact ih (List.forall_mem_append.mpr ⟨h,by simp⟩) (again h a)

def Uniform (n : ℕ) (s : Word) (α : O) := ∀ i : ℕ,
  ∃ b : Acc (vm (n+i+1)).Step (up i s), b.rank = α

theorem Uniform.base (f : Uniform n s α) : ∃ b : Acc (vm (n+1)).Step s, b.rank = α := by
  have g := f 0
  rw [show up 0 s = s by simp [up]] at g
  exact g

theorem Uniform.move (f : Uniform n s α) (k) : Uniform (n+k) (up k s) α := by
  intro i
  rw [show up i (up k s) = up (k+i) s by simp [up,Function.comp_def,Nat.add_assoc],
    Nat.add_assoc n k i]
  exact f (k+i)

theorem stable_tail (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) :
    ∃ i : ℕ, ∃ ξ : O, Uniform (n+i) (up i (s ++ [n+4])) (epsilon ξ) := by
  obtain ⟨r,fp,i,p⟩ := stabilized h a
  obtain ⟨ξ,e⟩ := mem_range_epsilon.mpr fp
  refine ⟨i,ξ,fun k => ?_⟩
  rw [show up k (up i (s ++ [n+4])) = up (i+k) s ++ [n+(i+k)+4] by
    simp [up,Function.comp_def,Nat.add_assoc,
      show 4+(i+k) = i+(k+4) by omega],Nat.add_assoc n i k,e]
  exact p (i+k) (Nat.le_add_right _ _)

def nest (α : O) : ℕ → O
  | 0 => α
  | d+1 => α + ω ^ nest α d

theorem Uniform.column (f : Uniform n s α) (h : Above (n+2) s) (d : ℕ) :
    ∃ b : Acc (vm (n+1)).Step (tower n s d), b.rank = nest α d := by
  induction d generalizing n s with
  | zero => exact f.base
  | succ d ih =>
    have g : Above (n+1+2) (up 1 s) := h.raise 1
    obtain ⟨a,e⟩ := f.base
    obtain ⟨b,r⟩ := ih (f.move 1) g
    rw [tower,nest,← r,← e]
    exact price (tower_high g d) b s h.down a

theorem Uniform.limit (f : Uniform n s α) (h : Above (n+2) s) :
    Uniform n (s ++ [n+4]) (⨆ d, nest α d) := by
  intro i
  have g : Above (n+i+2) (up i s) := by
    rw [show n+i+2 = n+2+i by omega];exact h.raise i
  rw [show up i (s ++ [n+4]) = up i s ++ [n+i+4] by simp [up,show n+4+i = n+i+4 by omega]]
  have b := (promotion g).mpr (fun j => by
    rw [show n+i+1+j = n+i+j+1 by omega];exact ((f.move i) j).choose)
  refine ⟨b,?_⟩
  rw [tower_rank g b]
  exact iSup_congr fun d => ((f.move i).column g d).choose_spec

end Googology.Y.One.Level
end
