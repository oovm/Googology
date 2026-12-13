import GoogologyProofs.Z2.EpsilonFormula

namespace Googology.Z2.EpsilonOrder
open Formula Extend Radix Induct Access SelfOrder
open Seeded (below sq)

def under (p : Formula) (x a : Term) := pair p x (sq a)
def boundF (p : Formula) (a x : Term) :=
  imp (neg (emptyAt p x)) (someN (both (lt (v 0) x.shift)
    (both (under p (v 0) a.shift) (ceilingF p (v 0) x.shift))))
def edges (p : Formula) (a x : Term) :=
  all (imp (pair p (v 0) x.shift)
    (both (pair (Radix.code p) (v 0) x.shift) (under p (v 0) a.shift)))
def policy (p q : Formula) (a x : Term) :=
  imp (under p x a) (imp (neg (below q x a)) (both (edges p a x) (boundF p a x)))
def rules (p q : Formula) :=
  both (guardF p) (both (all (all (policy p q (v 1) (v 0))))
    (all (someN (under p (v 1) (v 0)))))
def past (p q : Formula) (a : Term) :=
  all (imp (pair q (v 0) a.shift) (accessibleF p (sq (v 0))))
def within (p : Formula) (a x : Term) := imp (under p x a) (accessibleF p x)
def earlierAt (p r : Formula) (a x : Term) :=
  all (imp (pair r (v 0) x.shift) (within p a.shift (v 0)))

variable {p q : Formula} (hp : arithmetic 2 p) (hq : arithmetic 2 q)
variable {Γ : List Formula} {a x : Term}

include hp
theorem under_sub (x a : Term) (σ : ℕ → Term) :
    (under p x a).sub σ = under p (x.sub σ) (a.sub σ) := by
  simp only [under,Seeded.sq,pair_sub hp,Term.sub]

theorem within_sub (a x : Term) (σ : ℕ → Term) :
    (within p a x).sub σ = within p (a.sub σ) (x.sub σ) := by
  simp only [within,sub,under_sub hp,acc_sub hp]

theorem earlier_sub {r} (hr : arithmetic 2 r) (a x : Term) (σ : ℕ → Term) :
    (earlierAt p r a x).sub σ = earlierAt p r (a.sub σ) (x.sub σ) := by
  simp only [earlierAt,sub,pair_sub hr,within_sub hp,Term.shift_sub];rfl

theorem prev_eq {r} (hr : arithmetic 2 r) (a : Term) :
    prevF r (within p a.shift (v 0)) = earlierAt p r a.shift (v 0) := by
  unfold prevF earlierAt
  rw [show (v 0).shift = v 1 from rfl,pair_id hr,within_sub hp,Term.shift_sub];rfl

theorem edge_sub (a x : Term) (σ : ℕ → Term) :
    (edges p a x).sub σ = edges p (a.sub σ) (x.sub σ) := by
  simp only [edges,both,neg,sub,pair_sub hp,pair_sub (code_arith hp),under_sub hp,Term.shift_sub];rfl

theorem bound_sub (a x : Term) (σ : ℕ → Term) :
    (boundF p a x).sub σ = boundF p (a.sub σ) (x.sub σ) := by
  simp only [boundF,emptyAt,someN,both,neg,sub,pair_sub hp,under_sub hp,
    ceilingF_sub hp,Term.sub,Term.shift_sub];rfl

include hq

theorem past_sub (a : Term) (σ : ℕ → Term) :
    (past p q a).sub σ = past p q (a.sub σ) := by
  simp only [past,sub,pair_sub hq,Term.shift_sub,acc_sub hp];rfl

theorem policy_sub (a x : Term) (σ : ℕ → Term) :
    (policy p q a x).sub σ = policy p q (a.sub σ) (x.sub σ) := by
  simp only [policy,below,Seeded.sq,neg,both,someN,sub,edge_sub hp,bound_sub hp,
    under_sub hp,pair_sub hq,Term.sub,Term.shift_sub];rfl

theorem rules_arith {n : ℕ} : arithmetic n (rules p q) := by
  have g : arithmetic n (guardF p) := guardF_arith hp
  simp only [rules,policy,boundF,emptyAt,edges,under,below,Seeded.sq,someN,neg,both,arithmetic,g,
    and_true,true_and]
  repeat' first | apply Product.pair_arith hp | apply Product.pair_arith hq |
    apply Product.pair_arith (code_arith hp) | apply ceilingF_arith hp | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift,Term.sub]

theorem rules_shift : (rules p q).shift = rules p q :=
  Criterion.constant _ (rules_arith hp hq)

open Fragment
variable {n : Nat}

theorem policy_at (l : Ctx n Γ (rules p q)) (a x : Term) :
    Ctx n Γ (policy p q a x) := by
  have h := ((Ctx.left (Ctx.right l)).specialize a).specialize x
  simp only [inst,policy_sub hp hq,Term.sub,Term.up,push,v,Term.cancel] at h
  exact h

omit hq in
theorem prior_acc (k : Ctx n Γ (past p q a)) (b : Ctx n Γ (below q x a)) :
    Ctx n Γ (accessibleF p x) := by
  apply Ctx.mp (Ctx.discharge (p := past p q a) ?_) k
  apply Ctx.useN b.add
  let W := both (eq x.shift (sq (v 0))) (pair q (v 0) a.shift)
  let D := W :: (past p q a).shift :: Γ.map Formula.shift
  have old : Ctx n D (past p q a).shift := .hyp (by simp [D])
  have w : Ctx n D W := .hyp List.mem_cons_self
  have u := Ctx.mp (Ctx.openAll old) (Ctx.right w)
  rw [Formula.shift,acc_sub hp]
  have e := Ctx.left w
  have reverse := Ctx.mp (.known (.replace (eq (v 0) x.shift.shift) x.shift (sq (v 0)))) e
  simp only [inst,sub,Term.cancel] at reverse
  have sym : Ctx n D (eq (sq (v 0)) x.shift) := .mp reverse (.known (.refl x.shift))
  have transfer := Ctx.mp (.known (.replace (accessibleF p (v 0)) (sq (v 0)) x.shift)) sym
  simp only [inst,acc_sub hp] at transfer
  exact .mp transfer u

end Googology.Z2.EpsilonOrder
