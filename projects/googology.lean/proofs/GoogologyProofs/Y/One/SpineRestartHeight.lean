import GoogologyProofs.Y.One.SpineRestartDescent

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b q d row : ℕ} {f : Word}

def RestartAt (f : Word) (a : ℕ) (tail : ℕ → Word) (q d row c b : ℕ) : Prop :=
  ∃ z t : Word, c ≤ z.length ∧ c ≤ t.length ∧ StablePrefix tail (z ++ b :: t) ∧
    (∀ y ∈ t, b < y) ∧ Sequence.Legal (f ++ (a :: z) ++ [b+1]) ∧
    Profile (f ++ (a :: z) ++ [b+1]) q d row

/-- Repeated restarts at b force a single smaller digit in arbitrarily
late gaps between them. The lower digit need not be a restart itself. -/
theorem Cut.lower_recurrence (cut : Cut x i r) (chain : TailChain x a time tail)
    (left : q < f.length) (many : Often (fun c => RestartAt f a tail q d row c b)) :
    ∃ y, a+1 < y ∧ y < b ∧
      Often (fun c => ∃ u : Word, c ≤ u.length ∧ StablePrefix tail (u ++ [y])) := by
  have hits : Often (fun c => ∃ y < b, a+1 < y ∧
      ∃ u : Word, c ≤ u.length ∧ StablePrefix tail (u ++ [y])) := by
    intro n
    obtain ⟨c,nc,u,t,cu,_,first,_⟩ := many n
    obtain ⟨k,uk,z,t',kz,_,second,_,leg,plan⟩ := many (u.length+1)
    have early := first.sub (show u ++ [b] <+: u ++ b :: t from ⟨t,by simp⟩)
    have late := second.sub (show z ++ [b] <+: z ++ b :: t' from ⟨t',by simp⟩)
    obtain ⟨v,eq,y,mem,above,below⟩ :=
      cut.restart_between chain early late (by omega) left leg plan
    obtain ⟨v₁,v₂,form⟩ := List.append_of_mem mem
    refine ⟨c,nc,y,below,above,u ++ b :: v₁,by simp;omega,late.sub ?_⟩
    exact ⟨v₂ ++ [b],by simp [eq,form]⟩
  obtain ⟨y,below,rep⟩ := Often.finite_choice (P := fun c y => a+1 < y ∧
    ∃ u : Word, c ≤ u.length ∧ StablePrefix tail (u ++ [y])) hits
  obtain ⟨_,_,above,_⟩ := rep 0
  refine ⟨y,above,below,fun n => ?_⟩
  obtain ⟨c,nc,_,atY⟩ := rep n
  exact ⟨c,nc,atY⟩

theorem Cut.restart_heights (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) :
    ∃ q < f.length, ∃ d row, 0 < d+row ∧ (initial f).value q + d + row + 1 ≤ a ∧
      ((∀ c, ∃ b ≥ c, RestartAt f a tail q d row c b) ∨
        ∃ b y, a+1 < y ∧ y < b ∧ Often (fun c => RestartAt f a tail q d row c b) ∧
          Often (fun c => ∃ u : Word, c ≤ u.length ∧ StablePrefix tail (u ++ [y]))) := by
  obtain ⟨q,left,d,row,live,cost,rep⟩ := cut.fixed_restart chain first
  refine ⟨q,left,d,row,live,cost,?_⟩
  by_cases tall : ∀ c, ∃ b ≥ c, RestartAt f a tail q d row c b
  · exact .inl tall
  push Not at tall
  obtain ⟨m,cap⟩ := tall
  have small : Often (fun c => ∃ b < m, RestartAt f a tail q d row c b) := by
    intro n
    obtain ⟨c,late,z,b,t,cz,ct,st,high,leg,plan⟩ := rep (max n m)
    have lt : b < m := lt_of_not_ge fun ge =>
      cap b ge ⟨z,t,by omega,by omega,st,high,leg,plan⟩
    exact ⟨c,by omega,b,lt,z,t,cz,ct,st,high,leg,plan⟩
  obtain ⟨b,_,many⟩ := Often.finite_choice (P := RestartAt f a tail q d row) small
  obtain ⟨y,above,below,hy⟩ := cut.lower_recurrence chain left many
  exact .inr ⟨b,y,above,below,many,hy⟩

end Googology.Y.One.Spine
