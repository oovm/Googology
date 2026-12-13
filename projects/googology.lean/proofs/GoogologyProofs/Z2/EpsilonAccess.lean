import GoogologyProofs.Z2.EpsilonRules

namespace Googology.Z2.EpsilonOrder
open Formula Extend Radix Induct Access SelfOrder
open Seeded (below sq)

variable {p q : Formula} (hp : arithmetic 2 p) (hq : arithmetic 2 q)
variable {Γ : List Formula} {a x : Term}

include hp

theorem predecessor_access (h : From Γ (all (imp (pair p (v 0) x.shift)
    (accessibleF p (v 0))))) : From Γ (accessibleF p x) := by
  let A := all (imp (pair p (v 0) x.shift) (accessibleF p (v 0)))
  apply From.mp (From.discharge (p := A) ?_) h
  apply From.setGen
  apply From.discharge
  let D := progressive p :: A.shiftSet :: Γ.map Formula.shiftSet
  have g : From D (progressive p) := .hyp List.mem_cons_self
  have t := g.specialize x
  rw [← prev_zero hp] at t
  simp only [inst,sub,prev_sub hp] at t
  apply From.mp t
  apply From.gen
  apply From.discharge
  let E := pair p (v 0) x.shift :: D.map Formula.shift
  have k : From E A.shiftSet.shift := .hyp (by simp [E,D])
  have f : A.shiftSet = A := by
    simp only [A,Formula.shiftSet,rename,pair,rename_sub,rename_arith hp,acc_rename hp]
  rw [f] at k
  have r : From E (progressive p).shift := .hyp (by simp [E,D])
  conv at r => rhs; rw [Formula.shift,Access.prog_sub hp]
  exact use_at hp (.mp (From.openAll k) (.hyp List.mem_cons_self)) r

theorem empty_access (h : From Γ (emptyAt p x)) : From Γ (accessibleF p x) := by
  apply predecessor_access hp
  apply From.mp (From.discharge (p := emptyAt p x) ?_) h
  apply From.gen
  apply From.discharge
  let D := pair p (v 0) x.shift :: (emptyAt p x).shift :: Γ.map Formula.shift
  have k : From D (emptyAt p x).shift := .hyp (by simp [D])
  exact From.absurd (.mp (From.openAll k) (.hyp List.mem_cons_self))

theorem close_edges (h : From Γ (edges p a x))
    (k : From Γ (earlierAt p (Radix.code p) a x)) : From Γ (accessibleF p x) := by
  apply predecessor_access hp
  apply From.mp (From.discharge (p := edges p a x) ?_) h
  apply From.mp (From.discharge (p := earlierAt p (Radix.code p) a x) ?_) k.add
  apply From.gen
  apply From.discharge
  let D := pair p (v 0) x.shift :: (earlierAt p (Radix.code p) a x).shift ::
    (edges p a x).shift :: Γ.map Formula.shift
  have e : From D (edges p a x).shift := .hyp (by simp [D])
  have f : From D (earlierAt p (Radix.code p) a x).shift := .hyp (by simp [D])
  have w := From.mp (From.openAll e) (.hyp List.mem_cons_self)
  exact .mp (.mp (From.openAll f) (From.left w)) (From.right w)

theorem radix_access {i : Term} (g : From Γ (guardF p)) (c : From Γ (ceilingF p i x))
    (u : From Γ (accessibleF p i)) : From Γ (accessibleF (Radix.code p) x) := by
  apply From.mp (From.discharge (p := guardF p) ?_) g
  apply From.mp (From.discharge (p := ceilingF p i x) ?_) c.add
  apply From.mp (From.discharge (p := accessibleF p i) ?_) u.add.add
  apply From.setGen
  apply From.discharge
  let D := progressive (Radix.code p) :: (accessibleF p i).shiftSet ::
    (ceilingF p i x).shiftSet :: (guardF p).shiftSet :: Γ.map Formula.shiftSet
  have h : From D (accessibleF p i).shiftSet := .hyp (by simp [D])
  have l : From D (guardF p).shiftSet := .hyp (by simp [D])
  have z : From D (ceilingF p i x).shiftSet := .hyp (by simp [D])
  conv at h => rhs; rw [Formula.shiftSet,acc_rename hp]
  conv at l => rhs; rw [Formula.shiftSet,rename_arith (guardF_arith (n := 0) hp)]
  have f : (ceilingF p i x).shiftSet = ceilingF p i x := by
    simp only [ceilingF,far,pivot,atDigit,fetch,remF,Product.addr,someN,both,neg,
      Formula.shiftSet,rename,pair,rename_sub,rename_arith hp]
  rw [f] at z
  apply From.mp (use_level hp (level_of hp (.hyp List.mem_cons_self) l h) x)
  apply From.mp (From.discharge (p := ceilingF p i x) ?_) z
  apply From.gen
  apply From.discharge
  let E := far p i.shift (v 0) x.shift :: (ceilingF p i x).shift :: D.map Formula.shift
  have e : From E (ceilingF p i x).shift := .hyp (by simp [E])
  exact From.absurd (.mp (From.openAll e) (.hyp List.mem_cons_self))

include hq

theorem radix_step (k : From Γ (past p q a)) (l : From Γ (rules p q)) :
    From Γ (Induct.stepF (Radix.code p) (within p a.shift (v 0))) := by
  apply From.mp (From.discharge (p := rules p q) ?_) l
  apply From.mp (From.discharge (p := past p q a) ?_) k.add
  apply From.gen
  apply From.discharge
  rw [prev_eq hp (code_arith hp)]
  apply From.discharge
  let D := under p (v 0) a.shift :: earlierAt p (Radix.code p) a.shift (v 0) ::
    (past p q a).shift :: (rules p q).shift :: Γ.map Formula.shift
  have u : From D (under p (v 0) a.shift) := .hyp List.mem_cons_self
  have f : From D (past p q a).shift := .hyp (by simp [D])
  have r : From D (rules p q).shift := .hyp (by simp [D])
  rw [rules_shift hp hq] at r
  conv at f => rhs; rw [Formula.shift,past_sub hp hq]
  apply From.byCases (f := below q (v 0) a.shift)
  · exact prior_acc hp f.add (.hyp List.mem_cons_self)
  have m := From.mp (policy_at hp hq r _ _) u
  have e : From D (earlierAt p (Radix.code p) a.shift (v 0)) := .hyp (by simp [D])
  exact close_edges hp (From.left (.mp m.add (.hyp List.mem_cons_self))) e.add

theorem via_radix (k : From Γ (past p q a)) (l : From Γ (rules p q))
    (b : From Γ (under p x a)) (u : From Γ (accessibleF (Radix.code p) x)) :
    From Γ (accessibleF p x) := by
  have t := instantiate (code_arith hp) _ u (radix_step hp hq k l)
  rw [inst,within_sub hp,Term.cancel] at t
  exact .mp t b

theorem all_below (k : From Γ (past p q a)) (l : From Γ (rules p q)) :
    From Γ (all (within p a.shift (v 0))) := by
  apply From.mp (.known (derive Natural.presentation.arith Natural.least_nat _))
  apply From.mp (From.discharge (p := rules p q) ?_) l
  apply From.mp (From.discharge (p := past p q a) ?_) k.add
  apply From.gen
  apply From.discharge
  rw [prev_eq hp Natural.presentation.arith]
  apply From.discharge
  let D := under p (v 0) a.shift :: earlierAt p natural a.shift (v 0) ::
    (past p q a).shift :: (rules p q).shift :: Γ.map Formula.shift
  have u : From D (under p (v 0) a.shift) := .hyp List.mem_cons_self
  have f : From D (past p q a).shift := .hyp (by simp [D])
  have r : From D (rules p q).shift := .hyp (by simp [D])
  rw [rules_shift hp hq] at r
  conv at f => rhs; rw [Formula.shift,past_sub hp hq]
  apply From.byCases (f := below q (v 0) a.shift)
  · exact prior_acc hp f.add (.hyp List.mem_cons_self)
  apply From.byCases (f := emptyAt p (v 0))
  · exact empty_access hp (.hyp List.mem_cons_self)
  have m := From.mp (policy_at hp hq r _ _) u
  apply From.useN (From.mp (From.right (From.mp m.add (.hyp List.mem_cons_self))).add
    (.hyp List.mem_cons_self))
  let W := both (lt (v 0) (v 1)) (both (under p (v 0) a.shift.shift)
    (ceilingF p (v 0) (v 1)))
  let E := W :: (neg (emptyAt p (v 0))).shift :: (neg (below q (v 0) a.shift)).shift ::
    D.map Formula.shift
  have w : From E W := .hyp List.mem_cons_self
  have old : From E (earlierAt p natural a.shift (v 0)).shift := .hyp (by simp [E,D])
  have point : From E (accessibleF p (v 0)) :=
    .mp (.mp (From.openAll old) (From.left w)) (From.left (From.right w))
  have g : From E (rules p q).shift.shift := .hyp (by simp [E,D])
  have t : From E (past p q a).shift.shift := .hyp (by simp [E,D])
  have z : From E (under p (v 0) a.shift).shift := .hyp (by simp [E,D])
  conv at g => rhs; rw [rules_shift hp hq,rules_shift hp hq]
  conv at t => rhs; simp only [Formula.shift,past_sub hp hq]
  conv at z => rhs; rw [Formula.shift,under_sub hp]
  rw [Formula.shift,acc_sub hp]
  exact via_radix hp hq t g z (radix_access hp (From.left g) (From.right (From.right w)) point)

theorem mark_step (k : From Γ (past p q a)) (l : From Γ (rules p q)) :
    From Γ (accessibleF p (sq a)) :=
  predecessor_access hp (all_below hp hq k l)

theorem all_past (d : Proves (least q)) :
    From [rules p q] (all (accessibleF p (sq (v 0)))) := by
  apply From.mp (.known (derive hq d _))
  apply From.gen
  apply From.discharge
  have e : prevF q (accessibleF p (sq (v 0))) = past p q (v 0) := by
    unfold prevF past
    rw [show (v 0).shift = v 1 from rfl,pair_id hq,acc_sub hp];rfl
  simp only [e,List.map_cons,List.map_nil,rules_shift hp hq]
  exact mark_step hp hq (.hyp List.mem_cons_self) (.hyp (by simp))

theorem every (d : Proves (least q)) :
    From [rules p q] (all (accessibleF p (v 0))) := by
  let A := all (accessibleF p (sq (v 0)))
  apply From.mp (From.discharge (p := A) ?_) (all_past hp hq d)
  apply From.gen
  let D := [A.shift,(rules p q).shift]
  have r : From D (rules p q).shift := .hyp (by simp [D])
  have top : From D (someN (under p (v 1) (v 0))) := From.openAll (From.right (From.right r))
  apply From.useN top
  let E := under p (v 1) (v 0) :: D.map Formula.shift
  have g : From E (rules p q).shift.shift := .hyp (by simp [E,D])
  rw [rules_shift hp hq,rules_shift hp hq] at g
  have k : From E (past p q (v 0)) := by
    apply From.gen
    apply From.discharge
    have m : From (pair q (v 0) (v 1) :: E.map Formula.shift) A.shift.shift.shift :=
      .hyp (by simp [E,D])
    have same : A.shift = A := by
      simp only [A,Formula.shift,sub,acc_sub hp];rfl
    rw [same,same] at m
    exact From.openAll (f := accessibleF p (sq (v 0))) m
  have t := (all_below hp hq k g).specialize (v 1)
  simp only [inst,within_sub hp] at t
  rw [Formula.shift,acc_sub hp]
  exact .mp t (.hyp List.mem_cons_self)

theorem valid (d : Proves (least q)) : From [(rules p q),progressive (both (rules p q) p)] (all excluded) := by
  have l : From [(rules p q),progressive (both (rules p q) p)] (rules p q) := .hyp List.mem_cons_self
  have t := From.mp (.known (From.close (From.discharge (every hp hq d)))) l
  apply From.mp (From.discharge (p := all (accessibleF p (v 0))) ?_) t
  apply From.gen
  let Δ := [(all (accessibleF p (v 0))).shift,(rules p q).shift,(progressive (both (rules p q) p)).shift]
  have k : From Δ (all (accessibleF p (v 0))).shift := .hyp List.mem_cons_self
  apply use_at hp (From.openAll k)
  apply From.gen
  apply From.discharge
  let D := smaller p :: Δ.map Formula.shift
  have arith : arithmetic 2 (both (rules p q) p) := ⟨⟨rules_arith hp hq,hp,trivial⟩,trivial⟩
  have g : From D (progressive (both (rules p q) p)).shift.shift := .hyp (by simp [D,Δ])
  conv at g => rhs; rw [Formula.shift,Access.prog_sub (arith)]
  apply From.mp (From.openAll g)
  apply From.gen
  apply From.discharge
  let E := both (rules p q) p :: D.map Formula.shift
  have s : From E (smaller p).shift := .hyp (by simp [E,D])
  exact .mp (From.openAll s) (From.right (.hyp (p := both (rules p q) p) List.mem_cons_self))

theorem least_checked (d : Proves (least q)) : Proves (least (both (rules p q) p)) := by
  apply Proves.setGen
  apply From.close
  apply From.discharge
  apply From.byCases (f := (rules p q))
  · exact valid hp hq d
  apply From.gen
  let Δ := [(neg (rules p q)).shift,(progressive (both (rules p q) p)).shift]
  have g : From Δ (progressive (both (rules p q) p)).shift := .hyp (by simp [Δ])
  apply From.mp (From.openAll g)
  apply From.gen
  apply From.discharge
  let D := both (rules p q) p :: Δ.map Formula.shift
  have n : From D (neg (rules p q)).shift.shift := .hyp (by simp [D,Δ])
  conv at n => rhs; simp only [Formula.shift,neg,sub,Criterion.constant _ (rules_arith (n := 0) hp hq)]
  exact From.absurd (.mp n (From.left (.hyp (p := both (rules p q) p) List.mem_cons_self)))

end Googology.Z2.EpsilonOrder
