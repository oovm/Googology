import GoogologyProofs.Z2.SelfOrder

namespace Googology.Z2.Seeded
open Formula Extend Induct Radix SelfOrder

def sq (x : Term) := Term.mul x x
def base (y : Term) := someN (eq y.shift (sq (v 0)))
def below (q : Formula) (y x : Term) :=
  someN (both (eq y.shift (sq (v 0))) (pair q (v 0) x.shift))

def initial (p q : Formula) :=
  all (all (imp (pair p (v 0) (sq (v 1))) (below q (v 0) (v 1))))
def splitF (p : Formula) :=
  all (all (imp p (imp (neg (Radix.code p)) (base (v 0)))))

def laws (p q : Formula) :=
  both (guardF p) (both (all (cap p (v 0))) (both (initial p q) (splitF p)))
def checked (p q : Formula) := both (laws p q) p

variable {p q : Formula} (a : arithmetic 2 p) (b : arithmetic 2 q) {Γ : List Formula}

include a b in
theorem laws_arith {n} : arithmetic n (laws p q) := by
  have grow {f : Formula} (h : arithmetic 2 f) : arithmetic (n+1+1) f := by
    rw [← pair_id h]
    exact Product.pair_arith h (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have g : arithmetic n (guardF p) := guardF_arith a
  have c : arithmetic n (all (cap p (v 0))) :=
    (SelfOrder.laws_arith (n := n) a).1.2.1.1.2.1
  simp only [laws,initial,splitF,base,below,sq,someN,both,neg,arithmetic,g,
    show arithmetic (n+1) (cap p (v 0)) from c,grow a,grow (code_arith a),and_true,true_and]
  repeat' first | apply Product.pair_arith a | apply Product.pair_arith b | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift,Term.sub]

theorem parts (h : From Γ (laws p q)) : From Γ (guardF p) ∧ From Γ (all (cap p (v 0))) :=
  ⟨From.left h,From.left (From.right h)⟩

def omitted := neg (mem (sq (v 0)) 0)

include a b
theorem base_induction (d : Proves (least q)) :
    From [progressive p,laws p q] (all omitted) := by
  apply From.mp (.known (derive b d omitted))
  apply From.gen
  apply From.discharge
  let G := [prevF q omitted,(progressive p).shift,(laws p q).shift]
  have g : From G (progressive p).shift := .hyp (by simp [G])
  conv at g => rhs; rw [Formula.shift,Access.prog_sub a]
  have t := g.specialize (sq (v 0))
  rw [← prev_zero a] at t
  simp only [inst,sub,prev_sub a] at t
  apply From.mp t
  apply From.gen
  apply From.discharge
  let D := pair p (v 0) (sq (v 1)) :: G.map Formula.shift
  have l : From D (laws p q).shift.shift := .hyp (by simp [D,G])
  have w : From D (initial p q).shift.shift := From.left (From.right (From.right l))
  have r : From D (imp (pair p (v 0) (sq (v 1))) (below q (v 0) (v 1))) := by
    have u := (w.specialize (v 1)).specialize (v 0)
    simp only [below,sq,someN,both,neg,inst,sub,pair_sub a,pair_sub b,
      Term.sub,Term.up,Term.shift,v,push] at u
    exact u
  apply From.useN (.mp r (.hyp List.mem_cons_self))
  let W := both (eq (v 1) (sq (v 0))) (pair q (v 0) (v 2))
  let E := W :: D.map Formula.shift
  have w : From E W := .hyp List.mem_cons_self
  have h : From E (prevF q omitted).shift.shift := .hyp (by simp [E,D,G])
  have use : From E (imp (pair q (v 0) (v 2)) omitted) := by
    have e : prevF q omitted = all (imp (pair q (v 0) (v 1)) omitted) := by
      rw [pair_id b];rfl
    rw [e] at h
    have u := h.specialize (v 0)
    simp only [inst,sub,pair_sub b,Term.sub,Term.up,Term.shift,v,push] at u
    exact u
  apply From.discharge
  exact .mp (From.mp use (From.right w)).add (From.move (From.left w).add (.hyp List.mem_cons_self))

theorem prog_power (d : Proves (least q)) (l : From Γ (laws p q)) (g : From Γ (progressive p)) :
    From Γ (progressive (Radix.code p)) := by
  have u := From.close (From.discharge (From.discharge (base_induction a b d)))
  have k := From.mp (From.mp (.known u) l) g
  apply From.mp (From.discharge (p := splitF p) ?_) (From.right (From.right (From.right l)))
  apply From.mp (From.discharge (p := all omitted) ?_) k.add
  apply From.mp (From.discharge (p := progressive p) ?_) g.add.add
  apply From.gen
  apply From.discharge
  let G := [progressive p,all omitted,splitF p] ++ Γ
  have h : From (smaller (Radix.code p) :: G.map Formula.shift) (progressive p).shift :=
    .hyp (by simp [G])
  apply From.mp (From.openAll h)
  apply From.gen
  apply From.discharge
  let D := p :: (smaller (Radix.code p)).shift :: (G.map Formula.shift).map Formula.shift
  have f : From D (splitF p).shift.shift := .hyp (by simp [D,G])
  have r : From D (imp p (imp (neg (Radix.code p)) (base (v 0)))) := by
    have ar : arithmetic 2 (imp p (imp (neg (Radix.code p)) (base (v 0)))) :=
      ⟨a,⟨code_arith a,trivial⟩,by simp [base,sq,someN,neg,arithmetic,Term.scopedAt,Term.shift,Term.sub]⟩
    have w : From D (all (all (imp p (imp (neg (Radix.code p)) (base (v 0)))))) := by
      unfold splitF at f
      conv at f => rhs; simp only [Formula.shift,Criterion.constant _ (show arithmetic 0 (all (all (imp p (imp (neg (Radix.code p)) (base (v 0)))))) from ar)]
      exact f
    have e := (w.specialize (v 1)).specialize (v 0)
    simp only [inst,sub_sub] at e
    exact (Formula.fixed ar (σ := fun i => (Term.up (push (v 1) Term.var) i).sub
      (push (v 0) Term.var)) (by intro i hi;rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl)) ▸ e
  apply From.byCases (f := Radix.code p)
  · have s : From D (smaller (Radix.code p)).shift := .hyp (by simp [D])
    exact .mp (From.openAll s).add (.hyp List.mem_cons_self)
  apply From.useN (.mp (From.mp r (.hyp List.mem_cons_self)).add (.hyp List.mem_cons_self))
  let E := eq (v 1) (sq (v 0)) :: (neg (Radix.code p)).shift :: D.map Formula.shift
  have o : From E (all omitted).shift := .hyp (by simp [E,D,G,omitted,sq,Formula.shift,neg,sub,Term.sub,Term.up,push,Term.shift,v])
  apply From.discharge
  have eqn : From E (eq (v 1) (sq (v 0))) := .hyp List.mem_cons_self
  exact .mp (From.openAll o).add (From.move eqn.add (.hyp List.mem_cons_self))

theorem least_checked (d : Proves (least q)) : Proves (least (checked p q)) :=
  Criterion.least_checked a (laws_arith a b) parts (prog_power a b d) (laws_arith a b)

end Googology.Z2.Seeded
