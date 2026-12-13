import GoogologyProofs.Z2.EpsilonRules
import GoogologyProofs.Z2.FragmentAccess

namespace Googology.Z2.EpsilonOrder
open Fragment
variable {n : Nat}
open Formula Extend Radix Induct Access SelfOrder
open Seeded (below sq)

variable {p q : Formula} (hp : arithmetic 2 p) (hq : arithmetic 2 q)
variable {Γ : List Formula} {a x : Term}

include hp

theorem within_blocks (a x : Term) : blocks true (within p a x) = 1 := by
  have e := (blocks_zero p false).mpr (open_arithmetic hp)
  simp only [within,blocks,under,pair,blocks_sub,access_blocks hp]
  simp [e]

theorem predecessor_access (h : Ctx (n+1) Γ (all (imp (pair p (v 0) x.shift)
    (accessibleF p (v 0))))) : Ctx (n+1) Γ (accessibleF p x) := by
  let A := all (imp (pair p (v 0) x.shift) (accessibleF p (v 0)))
  apply Ctx.mp (Ctx.discharge (p := A) ?_) h
  apply Ctx.setGen
  apply Ctx.discharge
  let D := progressive p :: A.shiftSet :: Γ.map Formula.shiftSet
  have g : Ctx (n+1) D (progressive p) := .hyp List.mem_cons_self
  have t := g.specialize x
  rw [← prev_zero hp] at t
  simp only [inst,sub,prev_sub hp] at t
  apply Ctx.mp t
  apply Ctx.gen
  apply Ctx.discharge
  let E := pair p (v 0) x.shift :: D.map Formula.shift
  have k : Ctx (n+1) E A.shiftSet.shift := .hyp (by simp [E,D])
  have f : A.shiftSet = A := by
    simp only [A,Formula.shiftSet,rename,pair,rename_sub,rename_arith hp,acc_rename hp]
  rw [f] at k
  have r : Ctx (n+1) E (progressive p).shift := .hyp (by simp [E,D])
  conv at r => rhs; rw [Formula.shift,Access.prog_sub hp]
  exact use_access hp (.mp (Ctx.openAll k) (.hyp List.mem_cons_self)) r

theorem empty_access (h : Ctx (n+1) Γ (emptyAt p x)) : Ctx (n+1) Γ (accessibleF p x) := by
  apply predecessor_access hp
  apply Ctx.mp (Ctx.discharge (p := emptyAt p x) ?_) h
  apply Ctx.gen
  apply Ctx.discharge
  let D := pair p (v 0) x.shift :: (emptyAt p x).shift :: Γ.map Formula.shift
  have k : Ctx (n+1) D (emptyAt p x).shift := .hyp (by simp [D])
  exact Ctx.absurd (.mp (Ctx.openAll k) (.hyp List.mem_cons_self))

theorem close_edges (h : Ctx (n+1) Γ (edges p a x))
    (k : Ctx (n+1) Γ (earlierAt p (Radix.code p) a x)) : Ctx (n+1) Γ (accessibleF p x) := by
  apply predecessor_access hp
  apply Ctx.mp (Ctx.discharge (p := edges p a x) ?_) h
  apply Ctx.mp (Ctx.discharge (p := earlierAt p (Radix.code p) a x) ?_) k.add
  apply Ctx.gen
  apply Ctx.discharge
  let D := pair p (v 0) x.shift :: (earlierAt p (Radix.code p) a x).shift ::
    (edges p a x).shift :: Γ.map Formula.shift
  have e : Ctx (n+1) D (edges p a x).shift := .hyp (by simp [D])
  have f : Ctx (n+1) D (earlierAt p (Radix.code p) a x).shift := .hyp (by simp [D])
  have w := Ctx.mp (Ctx.openAll e) (.hyp List.mem_cons_self)
  exact .mp (.mp (Ctx.openAll f) (Ctx.left w)) (Ctx.right w)

theorem radix_access {i : Term} (g : Ctx (n+1) Γ (guardF p)) (c : Ctx (n+1) Γ (ceilingF p i x))
    (u : Ctx (n+1) Γ (accessibleF p i)) : Ctx (n+1) Γ (accessibleF (Radix.code p) x) := by
  apply Ctx.mp (Ctx.discharge (p := guardF p) ?_) g
  apply Ctx.mp (Ctx.discharge (p := ceilingF p i x) ?_) c.add
  apply Ctx.mp (Ctx.discharge (p := accessibleF p i) ?_) u.add.add
  apply Ctx.setGen
  apply Ctx.discharge
  let D := progressive (Radix.code p) :: (accessibleF p i).shiftSet ::
    (ceilingF p i x).shiftSet :: (guardF p).shiftSet :: Γ.map Formula.shiftSet
  have h : Ctx (n+1) D (accessibleF p i).shiftSet := .hyp (by simp [D])
  have l : Ctx (n+1) D (guardF p).shiftSet := .hyp (by simp [D])
  have z : Ctx (n+1) D (ceilingF p i x).shiftSet := .hyp (by simp [D])
  conv at h => rhs; rw [Formula.shiftSet,acc_rename hp]
  conv at l => rhs; rw [Formula.shiftSet,rename_arith (guardF_arith (n := 0) hp)]
  have f : (ceilingF p i x).shiftSet = ceilingF p i x := by
    simp only [ceilingF,far,pivot,atDigit,fetch,remF,Product.addr,someN,both,neg,
      Formula.shiftSet,rename,pair,rename_sub,rename_arith hp]
  rw [f] at z
  apply Ctx.mp (use_level_at hp (level_from_access hp (.hyp List.mem_cons_self) l h) x)
  apply Ctx.mp (Ctx.discharge (p := ceilingF p i x) ?_) z
  apply Ctx.gen
  apply Ctx.discharge
  let E := far p i.shift (v 0) x.shift :: (ceilingF p i x).shift :: D.map Formula.shift
  have e : Ctx (n+1) E (ceilingF p i x).shift := .hyp (by simp [E])
  exact Ctx.absurd (.mp (Ctx.openAll e) (.hyp List.mem_cons_self))

include hq

theorem radix_step (k : Ctx (n+1) Γ (past p q a)) (l : Ctx (n+1) Γ (rules p q)) :
    Ctx (n+1) Γ (Induct.stepF (Radix.code p) (within p a.shift (v 0))) := by
  apply Ctx.mp (Ctx.discharge (p := rules p q) ?_) l
  apply Ctx.mp (Ctx.discharge (p := past p q a) ?_) k.add
  apply Ctx.gen
  apply Ctx.discharge
  rw [prev_eq hp (code_arith hp)]
  apply Ctx.discharge
  let D := under p (v 0) a.shift :: earlierAt p (Radix.code p) a.shift (v 0) ::
    (past p q a).shift :: (rules p q).shift :: Γ.map Formula.shift
  have u : Ctx (n+1) D (under p (v 0) a.shift) := .hyp List.mem_cons_self
  have f : Ctx (n+1) D (past p q a).shift := .hyp (by simp [D])
  have r : Ctx (n+1) D (rules p q).shift := .hyp (by simp [D])
  rw [rules_shift hp hq] at r
  conv at f => rhs; rw [Formula.shift,past_sub hp hq]
  apply Ctx.byCases (f := below q (v 0) a.shift)
  · exact prior_acc hp f.add (.hyp List.mem_cons_self)
  have m := Ctx.mp (policy_at hp hq r _ _) u
  have e : Ctx (n+1) D (earlierAt p (Radix.code p) a.shift (v 0)) := .hyp (by simp [D])
  exact close_edges hp (Ctx.left (.mp m.add (.hyp List.mem_cons_self))) e.add

theorem via_radix (k : Ctx (n+1) Γ (past p q a)) (l : Ctx (n+1) Γ (rules p q))
    (b : Ctx (n+1) Γ (under p x a)) (u : Ctx (n+1) Γ (accessibleF (Radix.code p) x)) :
    Ctx (n+1) Γ (accessibleF p x) := by
  have t := point (code_arith hp) (within p a.shift (v 0))
    (by rw [within_blocks hp];omega) u (radix_step hp hq k l)
  rw [inst,within_sub hp,Term.cancel] at t
  exact .mp t b

theorem all_below (k : Ctx (n+1) Γ (past p q a)) (l : Ctx (n+1) Γ (rules p q)) :
    Ctx (n+1) Γ (all (within p a.shift (v 0))) := by
  apply Ctx.mp (.known (along_budget Natural.presentation.arith NatOrder.least_nat
    (within p a.shift (v 0)) (by rw [within_blocks hp];omega)))
  apply Ctx.mp (Ctx.discharge (p := rules p q) ?_) l
  apply Ctx.mp (Ctx.discharge (p := past p q a) ?_) k.add
  apply Ctx.gen
  apply Ctx.discharge
  rw [prev_eq hp Natural.presentation.arith]
  apply Ctx.discharge
  let D := under p (v 0) a.shift :: earlierAt p natural a.shift (v 0) ::
    (past p q a).shift :: (rules p q).shift :: Γ.map Formula.shift
  have u : Ctx (n+1) D (under p (v 0) a.shift) := .hyp List.mem_cons_self
  have f : Ctx (n+1) D (past p q a).shift := .hyp (by simp [D])
  have r : Ctx (n+1) D (rules p q).shift := .hyp (by simp [D])
  rw [rules_shift hp hq] at r
  conv at f => rhs; rw [Formula.shift,past_sub hp hq]
  apply Ctx.byCases (f := below q (v 0) a.shift)
  · exact prior_acc hp f.add (.hyp List.mem_cons_self)
  apply Ctx.byCases (f := emptyAt p (v 0))
  · exact empty_access hp (.hyp List.mem_cons_self)
  have m := Ctx.mp (policy_at hp hq r _ _) u
  apply Ctx.useN (Ctx.mp (Ctx.right (Ctx.mp m.add (.hyp List.mem_cons_self))).add
    (.hyp List.mem_cons_self))
  let W := both (lt (v 0) (v 1)) (both (under p (v 0) a.shift.shift)
    (ceilingF p (v 0) (v 1)))
  let E := W :: (neg (emptyAt p (v 0))).shift :: (neg (below q (v 0) a.shift)).shift ::
    D.map Formula.shift
  have w : Ctx (n+1) E W := .hyp List.mem_cons_self
  have old : Ctx (n+1) E (earlierAt p natural a.shift (v 0)).shift := .hyp (by simp [E,D])
  have point : Ctx (n+1) E (accessibleF p (v 0)) :=
    .mp (.mp (Ctx.openAll old) (Ctx.left w)) (Ctx.left (Ctx.right w))
  have g : Ctx (n+1) E (rules p q).shift.shift := .hyp (by simp [E,D])
  have t : Ctx (n+1) E (past p q a).shift.shift := .hyp (by simp [E,D])
  have z : Ctx (n+1) E (under p (v 0) a.shift).shift := .hyp (by simp [E,D])
  conv at g => rhs; rw [rules_shift hp hq,rules_shift hp hq]
  conv at t => rhs; simp only [Formula.shift,past_sub hp hq]
  conv at z => rhs; rw [Formula.shift,under_sub hp]
  rw [Formula.shift,acc_sub hp]
  exact via_radix hp hq t g z (radix_access hp (Ctx.left g) (Ctx.right (Ctx.right w)) point)

theorem mark_step (k : Ctx (n+1) Γ (past p q a)) (l : Ctx (n+1) Γ (rules p q)) :
    Ctx (n+1) Γ (accessibleF p (sq a)) :=
  predecessor_access hp (all_below hp hq k l)

theorem all_past (d : Proof (n+1) (least q)) :
    Ctx (n+1) [rules p q] (all (accessibleF p (sq (v 0)))) := by
  apply Ctx.mp (.known (along_budget hq d (accessibleF p (sq (v 0)))
    (by rw [access_blocks hp];omega)))
  apply Ctx.gen
  apply Ctx.discharge
  have e : prevF q (accessibleF p (sq (v 0))) = past p q (v 0) := by
    unfold prevF past
    rw [show (v 0).shift = v 1 from rfl,pair_id hq,acc_sub hp];rfl
  simp only [e,List.map_cons,List.map_nil,rules_shift hp hq]
  exact mark_step hp hq (.hyp List.mem_cons_self) (.hyp (by simp))

theorem every (d : Proof (n+1) (least q)) :
    Ctx (n+1) [rules p q] (all (accessibleF p (v 0))) := by
  let A := all (accessibleF p (sq (v 0)))
  apply Ctx.mp (Ctx.discharge (p := A) ?_) (all_past hp hq d)
  apply Ctx.gen
  let D := [A.shift,(rules p q).shift]
  have r : Ctx (n+1) D (rules p q).shift := .hyp (by simp [D])
  have top : Ctx (n+1) D (someN (under p (v 1) (v 0))) := Ctx.openAll (Ctx.right (Ctx.right r))
  apply Ctx.useN top
  let E := under p (v 1) (v 0) :: D.map Formula.shift
  have g : Ctx (n+1) E (rules p q).shift.shift := .hyp (by simp [E,D])
  rw [rules_shift hp hq,rules_shift hp hq] at g
  have k : Ctx (n+1) E (past p q (v 0)) := by
    apply Ctx.gen
    apply Ctx.discharge
    have m : Ctx (n+1) (pair q (v 0) (v 1) :: E.map Formula.shift) A.shift.shift.shift :=
      .hyp (by simp [E,D])
    have same : A.shift = A := by
      simp only [A,Formula.shift,sub,acc_sub hp];rfl
    rw [same,same] at m
    exact Ctx.openAll (f := accessibleF p (sq (v 0))) m
  have t := (all_below hp hq k g).specialize (v 1)
  simp only [inst,within_sub hp] at t
  rw [Formula.shift,acc_sub hp]
  exact .mp t (.hyp List.mem_cons_self)

theorem valid (d : Proof (n+1) (least q)) : Ctx (n+1) [(rules p q),progressive (both (rules p q) p)] (all excluded) := by
  have l : Ctx (n+1) [(rules p q),progressive (both (rules p q) p)] (rules p q) := .hyp List.mem_cons_self
  have t := Ctx.mp (.known (Ctx.close (Ctx.discharge (every hp hq d)))) l
  apply Ctx.mp (Ctx.discharge (p := all (accessibleF p (v 0))) ?_) t
  apply Ctx.gen
  let Δ := [(all (accessibleF p (v 0))).shift,(rules p q).shift,(progressive (both (rules p q) p)).shift]
  have k : Ctx (n+1) Δ (all (accessibleF p (v 0))).shift := .hyp List.mem_cons_self
  apply use_access hp (Ctx.openAll k)
  apply Ctx.gen
  apply Ctx.discharge
  let D := smaller p :: Δ.map Formula.shift
  have arith : arithmetic 2 (both (rules p q) p) := ⟨⟨rules_arith hp hq,hp,trivial⟩,trivial⟩
  have g : Ctx (n+1) D (progressive (both (rules p q) p)).shift.shift := .hyp (by simp [D,Δ])
  conv at g => rhs; rw [Formula.shift,Access.prog_sub (arith)]
  apply Ctx.mp (Ctx.openAll g)
  apply Ctx.gen
  apply Ctx.discharge
  let E := both (rules p q) p :: D.map Formula.shift
  have s : Ctx (n+1) E (smaller p).shift := .hyp (by simp [E,D])
  exact .mp (Ctx.openAll s) (Ctx.right (.hyp (p := both (rules p q) p) List.mem_cons_self))

theorem least_at (d : Proof (n+1) (least q)) : Proof (n+1) (least (both (rules p q) p)) := by
  apply Proof.setGen
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.byCases (f := (rules p q))
  · exact valid hp hq d
  apply Ctx.gen
  let Δ := [(neg (rules p q)).shift,(progressive (both (rules p q) p)).shift]
  have g : Ctx (n+1) Δ (progressive (both (rules p q) p)).shift := .hyp (by simp [Δ])
  apply Ctx.mp (Ctx.openAll g)
  apply Ctx.gen
  apply Ctx.discharge
  let D := both (rules p q) p :: Δ.map Formula.shift
  have n : Ctx (n+1) D (neg (rules p q)).shift.shift := .hyp (by simp [D,Δ])
  conv at n => rhs; simp only [Formula.shift,neg,sub,Criterion.constant _ (rules_arith (n := 0) hp hq)]
  exact Ctx.absurd (.mp n (Ctx.left (.hyp (p := both (rules p q) p) List.mem_cons_self)))

theorem least_checked (d : Proves (least q)) : Proves (least (both (rules p q) p)) := by
  obtain ⟨m,h⟩ := exhaust d
  exact (least_at hp hq (h.raise (Nat.le_succ m))).forget

end Googology.Z2.EpsilonOrder
