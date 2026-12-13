import GoogologyProofs.Z2.Access

namespace Googology.Z2.SelfOrder
open Formula Extend Induct Access Radix

/-- For every address x, either it has no predecessor, or all of its
nonzero positions lie at or below a position with natural index i < x. -/
def emptyAt (p : Formula) (x : Term) := all (neg (pair p (v 0) x.shift))
def cap (p : Formula) (x : Term) :=
  imp (neg (emptyAt p x)) (someN (both (lt (v 0) x.shift) (ceilingF p (v 0) x.shift)))

def laws (p : Formula) :=
  both (guardF p) (both (all (all (imp p (Radix.code p)))) (all (cap p (v 0))))

def checked (p : Formula) := both (laws p) p
def previous (p : Formula) (x : Term) :=
  all (imp (lt (v 0) x.shift) (accessibleF p (v 0)))

variable {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {x : Term}
include a

theorem laws_arith {n} : arithmetic n (laws p) := by
  have grow {f : Formula} (h : arithmetic 2 f) : arithmetic (n+1+1) f := by
    rw [← pair_id h]
    exact Product.pair_arith h (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have u : arithmetic (n+1+1) (pair p (v 0) (v 1)) :=
    Product.pair_arith a (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have k : arithmetic (n+1+1) (ceilingF p (v 0) (v 1)) :=
    ceilingF_arith a (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have g : arithmetic n (guardF p) := guardF_arith a
  simp only [laws,cap,emptyAt,both,neg,someN,arithmetic,g,grow a,grow (code_arith a),
    show (v 0).shift = v 1 from rfl,u,k,Term.scopedAt,and_true,true_and]
  simp

theorem checked_arith : arithmetic 2 (checked p) := ⟨⟨laws_arith a,a,trivial⟩,trivial⟩

theorem laws_sub (σ : Nat → Term) : (laws p).sub σ = laws p :=
  Formula.fixed (laws_arith (n := 0) a) (fun _ l => (Nat.not_lt_zero _ l).elim)

theorem previous_sub (x : Term) (σ : Nat → Term) :
    (previous p x).sub σ = previous p (x.sub σ) := by
  simp only [previous,sub,acc_sub a,Term.sub,Term.shift_sub];rfl

theorem prog_power (b : From Γ (laws p)) (g : From Γ (progressive p)) :
    From Γ (progressive (Radix.code p)) := by
  apply From.mp (From.discharge (p := laws p) ?_) b
  apply From.mp (From.discharge (p := progressive p) ?_) g.add
  apply From.gen
  have h : From ((progressive p :: laws p :: Γ).map Formula.shift) (progressive p).shift :=
    .hyp List.mem_cons_self
  apply From.discharge
  apply From.mp (From.openAll h).add
  apply From.gen
  apply From.discharge
  let Δ := p :: (smaller (Radix.code p)).shift :: (progressive p).shift.shift ::
    (laws p).shift.shift :: (Γ.map Formula.shift).map Formula.shift
  have l : From Δ (laws p).shift.shift := .hyp (by simp [Δ])
  conv at l => rhs; simp only [Formula.shift,laws_sub a]
  have r : From Δ (imp p (Radix.code p)) := by
    have e := ((From.left (From.right l)).specialize (v 1)).specialize (v 0)
    have f {q : Formula} (k : arithmetic 2 q) :
        (q.sub (Term.up (push (v 1) Term.var))).inst (v 0) = q := by
      rw [inst,sub_sub]
      apply Formula.fixed k
      intro i t
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
    change From Δ (imp ((p.sub (Term.up (push (v 1) Term.var))).inst (v 0))
      (((Radix.code p).sub (Term.up (push (v 1) Term.var))).inst (v 0))) at e
    rw [f a,f (code_arith a)] at e
    exact e
  have s : From Δ (smaller (Radix.code p)).shift := .hyp (by simp [Δ])
  exact .mp (From.openAll s) (.mp r (.hyp List.mem_cons_self))

theorem level_of (g : From Γ (progressive (Radix.code p))) (b : From Γ (guardF p))
    (h : From Γ (accessibleF p x)) : From Γ (level p x) := by
  have d := From.close (From.discharge (From.discharge (level_step a)))
  have s := From.mp (From.mp (.known d) g) b
  have u := instantiate a _ h s
  rw [inst,level_sub a] at u
  exact u

theorem at_level (b : From Γ (laws p)) (g : From Γ (progressive p))
    (h : From Γ (accessibleF p x)) : From Γ (level p x) :=
  level_of a (prog_power a b g) (From.left b) h

theorem no_pred (h : From Γ (emptyAt p x)) (g : From Γ (progressive p)) :
    From Γ (neg (mem x 0)) := by
  have t := g.specialize x
  rw [← prev_zero a] at t
  simp only [inst,sub,prev_sub a] at t
  apply From.mp t
  apply From.mp (From.discharge (p := emptyAt p x) ?_) h
  apply From.gen
  apply From.discharge
  let Δ := pair p (v 0) x.shift :: (emptyAt p x).shift :: Γ.map Formula.shift
  have k : From Δ (emptyAt p x).shift := .hyp (by simp [Δ])
  exact From.absurd (.mp (From.openAll k) (.hyp List.mem_cons_self))

namespace Criterion

variable {L : Formula} (closed : arithmetic 0 L)
  (parts : ∀ {Δ}, From Δ L → From Δ (guardF p) ∧ From Δ (all (cap p (v 0))))
  (power : ∀ {Δ}, From Δ L → From Δ (progressive p) → From Δ (progressive (Radix.code p)))

omit a in
theorem constant (σ : Nat → Term) (h : arithmetic 0 L) : L.sub σ = L :=
  Formula.fixed h (fun _ l => (Nat.not_lt_zero _ l).elim)

include closed parts power

theorem one_at :
    From [progressive p,previous p (v 0),L] excluded := by
  let Γ := [progressive p,previous p (v 0),L]
  have g : From Γ (progressive p) := .hyp List.mem_cons_self
  have l : From Γ L := .hyp (by simp [Γ])
  apply From.byCases (f := emptyAt p (v 0))
  · exact no_pred a (.hyp List.mem_cons_self) g.add
  have bound : From Γ (cap p (v 0)) := by
    have k := ((parts l).2).specialize (v 0)
    simp only [inst,cap,emptyAt,someN,both,neg,sub,pair_sub a,ceilingF_sub a] at k
    exact k
  apply From.useN (From.mp bound.add (.hyp List.mem_cons_self))
  let W := both (lt (v 0) (v 1)) (ceilingF p (v 0) (v 1))
  let Δ := W :: (neg (emptyAt p (v 0))).shift :: Γ.map Formula.shift
  have w : From Δ W := .hyp List.mem_cons_self
  have k : From Δ (previous p (v 0)).shift := .hyp (by simp [Δ,Γ])
  have u : From Δ (accessibleF p (v 0)) := .mp (From.openAll k) (From.left w)
  have m : From Δ L.shift := .hyp (by simp [Δ,Γ])
  have z : From Δ (progressive p).shift := .hyp (by simp [Δ,Γ])
  conv at m => rhs; rw [Formula.shift,constant _ closed]
  conv at z => rhs; rw [Formula.shift,Access.prog_sub a]
  apply From.mp (use_level a (level_of a (power m z) (parts m).1 u) (v 1))
  apply From.mp (From.discharge (p := ceilingF p (v 0) (v 1)) ?_) (From.right w)
  apply From.gen
  apply From.discharge
  let D := far p (v 1) (v 0) (v 2) :: (ceilingF p (v 0) (v 1)).shift :: Δ.map Formula.shift
  have e : From D (ceilingF p (v 0) (v 1)).shift := .hyp (by simp [D])
  exact From.absurd (.mp (From.openAll e) (.hyp List.mem_cons_self))

theorem every : From [L] (all (accessibleF p (v 0))) := by
  apply From.mp (.known (derive Natural.presentation.arith Natural.least_nat _))
  apply From.gen
  apply From.discharge
  have eq : prevF natural (accessibleF p (v 0)) = previous p (v 0) := by
    unfold prevF previous
    rw [acc_sub a];rfl
  change From [prevF natural (accessibleF p (v 0)),L.shift] (accessibleF p (v 0))
  rw [eq,Formula.shift,constant _ closed]
  apply From.setGen
  apply From.discharge
  have f : (previous p (v 0)).shiftSet = previous p (v 0) := by
    simp only [previous,Formula.shiftSet,rename,acc_rename a]
  simp only [List.map_cons,List.map_nil,f,show L.shiftSet = L from
    rename_arith (closed) _]
  exact one_at a closed parts power

variable (wide : arithmetic 2 L)
include wide

theorem valid : From [L,progressive (both L p)] (all excluded) := by
  have l : From [L,progressive (both L p)] L := .hyp List.mem_cons_self
  have t := From.mp (.known (From.close (From.discharge (every a closed parts power)))) l
  apply From.mp (From.discharge (p := all (accessibleF p (v 0))) ?_) t
  apply From.gen
  let Δ := [(all (accessibleF p (v 0))).shift,L.shift,(progressive (both L p)).shift]
  have k : From Δ (all (accessibleF p (v 0))).shift := .hyp List.mem_cons_self
  apply use_at a (From.openAll k)
  apply From.gen
  apply From.discharge
  let D := smaller p :: Δ.map Formula.shift
  have arith : arithmetic 2 (both L p) := ⟨⟨wide,a,trivial⟩,trivial⟩
  have g : From D (progressive (both L p)).shift.shift := .hyp (by simp [D,Δ])
  conv at g => rhs; rw [Formula.shift,Access.prog_sub (arith)]
  apply From.mp (From.openAll g)
  apply From.gen
  apply From.discharge
  let E := both L p :: D.map Formula.shift
  have s : From E (smaller p).shift := .hyp (by simp [E,D])
  exact .mp (From.openAll s) (From.right (.hyp (p := both L p) List.mem_cons_self))

theorem least_checked : Proves (least (both L p)) := by
  apply Proves.setGen
  apply From.close
  apply From.discharge
  apply From.byCases (f := L)
  · exact valid a closed parts power wide
  apply From.gen
  let Δ := [(neg L).shift,(progressive (both L p)).shift]
  have g : From Δ (progressive (both L p)).shift := .hyp (by simp [Δ])
  apply From.mp (From.openAll g)
  apply From.gen
  apply From.discharge
  let D := both L p :: Δ.map Formula.shift
  have n : From D (neg L).shift.shift := .hyp (by simp [D,Δ])
  conv at n => rhs; simp only [Formula.shift,neg,sub,constant _ closed]
  exact From.absurd (.mp n (From.left (.hyp (p := both L p) List.mem_cons_self)))

end Criterion

omit a in
theorem parts (h : From Γ (laws p)) : From Γ (guardF p) ∧ From Γ (all (cap p (v 0))) :=
  ⟨From.left h,From.right (From.right h)⟩

theorem one_at :
    From [progressive p,previous p (v 0),laws p] excluded :=
  Criterion.one_at a (laws_arith a) parts (prog_power a)

theorem every : From [laws p] (all (accessibleF p (v 0))) :=
  Criterion.every a (laws_arith a) parts (prog_power a)

theorem valid : From [laws p,progressive (checked p)] (all excluded) :=
  Criterion.valid a (laws_arith a) parts (prog_power a) (laws_arith a)

theorem least_checked : Proves (least (checked p)) :=
  Criterion.least_checked a (laws_arith a) parts (prog_power a) (laws_arith a)

end Googology.Z2.SelfOrder
