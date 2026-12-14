import GoogologyProofs.Z.Axioms

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2
open scoped Ordinal

/-- Inverting the step premise at j reduces the goal at j+1 to the goal
    at j. A branch uses at most two additional inferences per successor. -/
theorem induction_branch {k : Nat} {f : Nat → Expr} (h : ∀ i, Small k (f i))
    {Γ : Set Expr} (z : (f 0).dual ∈ Γ)
    (s : (conj fun i => arrow (f i) (f (i+1))).dual ∈ Γ) (j : Nat) :
    Der 0 (Der.allowance (k+j)) (insert (f j) Γ) := by
  induction j with
  | zero => exact Der.identity (h 0) (by simp) (Set.mem_insert_of_mem _ z)
  | succ j ih =>
    rw [Nat.add_succ,Der.allowance]
    apply Der.useAt (f := fun i => arrow (f i) (f (i+1))) j (Set.mem_insert_of_mem _ s)
    apply Der.useImp (a := f j) (b := f (j+1)) (by simp)
    · exact ih.weaken (Set.insert_subset_insert
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    · exact Der.identity ((h (j+1)).raise (Nat.le_add_right k j)) (by simp) (by simp)

theorem induction_tree {k : Nat} {f : Nat → Expr} (h : ∀ i, Small k (f i)) :
    Der 0 (ω+1+1+1+1)
      {arrow (f 0) (arrow (conj fun i => arrow (f i) (f (i+1))) (conj f))} := by
  apply Der.introImp (Set.mem_singleton _)
  apply Der.introImp (a := conj fun i => arrow (f i) (f (i+1))) (b := conj f) (by simp)
  exact .all (f := f) (b := fun j => Der.allowance (k+j)) (by simp)
    (fun _ => Der.allowance_lt _) (induction_branch h (by simp) (by simp))

def Embedded (p : Formula) :=
  ∃ n α, α < (ε₀ : Height) ∧ ∀ v, Der n α {read v p}

theorem numeral {p : Formula} (g : ground p) (d : Proof p) : Embedded p :=
  ⟨0,ω,omega0_lt_epsilon _,fun v =>
    ((ground_truth g v).1 (d.forget.sound _ _) (Set.mem_singleton _)).raise
      (Der.allowance_lt _).le⟩

theorem next_small {α : Height} (h : α < ε₀) : α + 1 < ε₀ := by
  have p := isPrincipal_add_omega0_opow (ε₀ : Height)
  rw [omega0_opow_epsilon] at p
  exact p h (one_lt_omega0.trans (omega0_lt_epsilon _))

theorem embedded_mp {p q : Formula} (d : Embedded (.imp p q)) (e : Embedded p) :
    Embedded q := by
  obtain ⟨n,α,h,l⟩ := d
  obtain ⟨m,β,j,r⟩ := e
  let t := max (max α β) (ω : Height)
  have u : t < ε₀ := max_lt (max_lt h j) (omega0_lt_epsilon _)
  let N := max (max n m) (depth (.imp p q) + 1)
  refine ⟨N,t+1+1,next_small (next_small u),fun v => ?_⟩
  have L : α ≤ t := (le_max_left ..).trans (le_max_left ..)
  have R : β ≤ t := (le_max_right ..).trans (le_max_left ..)
  have A : n ≤ N := (le_max_left ..).trans (le_max_left ..)
  have B : m ≤ N := (le_max_right ..).trans (le_max_left ..)
  apply Der.cut (Nat.lt_of_succ_le (le_max_right (max n m) _)) (read_small (.imp p q) v)
    (L.trans_lt ((lt_add_one _).trans (lt_add_one _))) (lt_add_one (t+1))
  · exact (l v).lift (by simp) le_rfl A
  · rw [read]
    apply Der.useImp (a := read v p) (b := read v q) (by simp)
    · exact (r v).lift (by simp) R B
    · exact (Der.ident (read_small q v) (by simp) (by simp)).raise (le_max_right ..)

/-- The bound is independent of the numerical environment. -/
theorem embed {p : Formula} (d : Proof p) : Embedded p := by
  induction d with
  | k p q =>
    refine ⟨0,_,?_,fun v => Der.konst (read_small p v) (read v q)⟩
    repeat' apply next_small
    exact omega0_lt_epsilon _
  | s p q r =>
    refine ⟨0,_,?_,fun v => Der.subst (read_small p v) (read_small q v) (read_small r v)⟩
    repeat' apply next_small
    exact omega0_lt_epsilon _
  | dne p =>
    refine ⟨0,_,?_,fun v => Der.double (read_small p v)⟩
    repeat' apply next_small
    exact omega0_lt_epsilon _
  | mp _ _ l r => exact embedded_mp l r
  | @gen p _ ih =>
    obtain ⟨n,α,h,l⟩ := ih
    refine ⟨n,α+1,next_small h,fun v => ?_⟩
    rw [read]
    apply Der.every (Set.mem_singleton _)
    exact fun i => (l (push i v)).weaken (by simp)
  | spec p t =>
    refine ⟨0,ω+1+1+1,?_,fun v => ?_⟩
    · repeat' apply next_small
      exact omega0_lt_epsilon _
    rw [read,read_inst,read]
    exact Der.spec (f := fun i => read (push i v) p) (t.eval v) (read_small p _)
  | dist p q =>
    refine ⟨0,ω+1+1+1+1+1+1+1,?_,fun v => ?_⟩
    · repeat' apply next_small
      exact omega0_lt_epsilon _
    simp only [read,read_shift]
    exact Der.distribute (f := fun i => read (push i v) q)
      (read_small p v) (fun _ => read_small q _)
  | replace p a b =>
    refine ⟨0,ω+1+1+1+1,?_,fun v => ?_⟩
    · repeat' apply next_small
      exact omega0_lt_epsilon _
    simp only [read,read_inst]
    exact Der.replace v p _ _
  | induction p =>
    refine ⟨0,ω+1+1+1+1,?_,fun v => ?_⟩
    · repeat' apply next_small
      exact omega0_lt_epsilon _
    simp only [inductionF, read,read_inst,Term.eval,read_succ]
    exact induction_tree (f := fun i => read (push i v) p) (fun _ => read_small p _)
  | refl => exact numeral trivial (.refl _)
  | nonzero => exact numeral ⟨trivial,trivial⟩ (.nonzero _)
  | injective => exact numeral ⟨trivial,trivial⟩ (.injective _ _)
  | addZero => exact numeral trivial (.addZero _)
  | addSucc => exact numeral trivial (.addSucc _ _)
  | mulZero => exact numeral trivial (.mulZero _)
  | mulSucc => exact numeral trivial (.mulSucc _ _)
  | ltZero => exact numeral ⟨trivial,trivial⟩ (.ltZero _)
  | ltSucc =>
    exact numeral (by simp [Formula.iffF,Formula.both,Formula.neg,ground]) (.ltSucc _ _)

end Googology.Z.First.Omega
