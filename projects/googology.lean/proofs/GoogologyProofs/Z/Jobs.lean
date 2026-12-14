import GoogologyProofs.Z.Check

namespace Googology.Z.Trial
open Z2

/-- A signed arithmetic assertion, with the first untested argument of
    a positive universal. Environments are finite, defaulting to zero. -/
structure Job where
  p : Formula
  v : List Nat
  sign : Bool
  start : Nat := 0
  deriving DecidableEq

def env (v : List Nat) (i : Nat) := v[i]?.getD 0

theorem env_cons (v : List Nat) (n : Nat) : env (n :: v) = push n (env v) := by
  funext i; cases i <;> rfl

def truth (p : Formula) (v : List Nat) : Prop :=
  p.holds (env v) (fun _ _ => False)

theorem all_iff (p : Formula) (v : List Nat) :
    truth (.all p) v ↔ ∀ n, truth p (n :: v) := by
  simp only [truth,Formula.holds,env_cons]

def Good : Job → Prop
  | ⟨.all p,v,true,k⟩ => ∀ n ≥ k, truth p (n :: v)
  | ⟨p,v,true,_⟩ => truth p v
  | ⟨p,v,false,_⟩ => ¬ truth p v

theorem yes (p : Formula) (v) : Good ⟨p,v,true,0⟩ ↔ truth p v := by
  cases p <;> try rfl
  simp [Good,all_iff]

theorem no (p : Formula) (v k) : Good ⟨p,v,false,k⟩ ↔ ¬ truth p v := by
  cases p <;> rfl

def expand : Job → Nat → Option (List Job)
  | ⟨.bot,_,s,_⟩,_ => if s then none else some []
  | ⟨.eq a b,v,s,_⟩,_ => if (a.eval (env v) == b.eval (env v)) == s then some [] else none
  | ⟨.lt a b,v,s,_⟩,_ => if decide (a.eval (env v) < b.eval (env v)) == s then some [] else none
  | ⟨.mem _ _,_,_,_⟩,_ | ⟨.sets _,_,_,_⟩,_ => none
  | ⟨.imp a b,v,true,_⟩,n =>
      if n = 0 then some [⟨a,v,false,0⟩] else some [⟨b,v,true,0⟩]
  | ⟨.imp a b,v,false,_⟩,_ => some [⟨a,v,true,0⟩,⟨b,v,false,0⟩]
  | ⟨.all p,v,true,k⟩,_ => some [⟨p,k::v,true,0⟩,⟨.all p,v,true,k+1⟩]
  | ⟨.all p,v,false,_⟩,n => some [⟨p,n::v,false,0⟩]

def sweep : List Job → List Nat → Option (List Job)
  | [],[] => some []
  | j :: js,n :: ns => do
    let a ← expand j n
    let b ← sweep js ns
    return a ++ b
  | _,_ => none

def Closed (R : Job → Prop) : Prop :=
  ∀ j, R j → ∃ n js, expand j n = some js ∧ ∀ t ∈ js, R t

/-- Every set that can keep all its assertions alive is truthful.
    No effectiveness or uniformity assumption on the choices is used. -/
theorem truthful {R} (closed : Closed R) (j) (h : R j) : Good j := by
  obtain ⟨p,v,s,k⟩ := j
  induction p generalizing v s k with
  | bot | eq | lt | mem | sets =>
    obtain ⟨n,js,e,_⟩ := closed _ h
    cases s <;> simp [expand] at e <;> simp_all [Good,truth,Formula.holds]
  | imp p q ih jh =>
    obtain ⟨n,js,e,more⟩ := closed _ h
    cases s with
    | false =>
      cases e
      exact fun f => (no q v 0).mp (jh _ _ _ (more _ (by simp)))
        (f ((yes p v).mp (ih _ _ _ (more _ (by simp)))))
    | true =>
      simp only [expand] at e
      split at e <;> cases e
      · exact fun a => False.elim ((no p v 0).mp (ih _ _ _ (more _ (by simp))) a)
      · exact fun _ => (yes q v).mp (jh _ _ _ (more _ (by simp)))
  | all p ih =>
    cases s with
    | false =>
      obtain ⟨n,js,e,more⟩ := closed _ h
      cases e
      exact (no _ _ _).mpr fun a => (no p (n::v) 0).mp (ih _ _ _ (more _ (by simp)))
        ((all_iff _ _).mp a n)
    | true =>
      intro n l
      have step (m) (r : R ⟨.all p,v,true,m⟩) :
          R ⟨p,m::v,true,0⟩ ∧ R ⟨.all p,v,true,m+1⟩ := by
        obtain ⟨_,_,e,g⟩ := closed _ r
        cases e
        exact ⟨g _ (by simp),g _ (by simp)⟩
      have keep : R ⟨.all p,v,true,n⟩ := by
        induction n,l using Nat.le_induction with
        | base => exact h
        | succ m _ h => exact (step m h).2
      exact (yes p _).mp (ih _ _ _ (step n keep).1)

theorem sweep_member {xs ns ys} (h : sweep xs ns = some ys) {j} (m : j ∈ xs) :
    ∃ n ts, expand j n = some ts ∧ ∀ t ∈ ts, t ∈ ys := by
  induction xs generalizing ns ys with
  | nil => simp at m
  | cons a xs ih =>
    cases ns with
    | nil => cases h
    | cons n ns =>
      cases e : expand a n with
      | none => simp [sweep,e] at h
      | some u =>
        cases g : sweep xs ns with
        | none => simp [sweep,e,g] at h
        | some v =>
          simp [sweep,e,g] at h
          subst ys
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨n,u,e,fun _ z => List.mem_append_left _ z⟩
          · obtain ⟨k,w,d,b⟩ := ih g m
            exact ⟨k,w,d,fun t z => List.mem_append_right _ (b t z)⟩

def Ready (j : Job) := (∃ k, Formula.arithmetic k j.p) ∧ Good j

theorem ready_closed : Closed Ready := by
  rintro ⟨p,v,s,k⟩ ⟨⟨m,a⟩,h⟩
  change Formula.arithmetic m p at a
  cases p with
  | mem | sets => cases a
  | bot | eq | lt =>
    cases s <;> simp [Good,truth,Formula.holds] at h <;>
      exact ⟨0,[],by simp [expand,h],by simp⟩
  | imp p q =>
    have ap : ∃ n, Formula.arithmetic n p := ⟨m,a.1⟩
    have aq : ∃ n, Formula.arithmetic n q := ⟨m,a.2⟩
    cases s with
    | true =>
      by_cases g : truth p v
      · refine ⟨1,_,rfl,?_⟩
        simp only [List.mem_singleton,forall_eq]
        exact ⟨aq,(yes _ _).mpr (h g)⟩
      · refine ⟨0,_,rfl,?_⟩
        simp only [List.mem_singleton,forall_eq]
        exact ⟨ap,(no _ _ _).mpr g⟩
    | false =>
      change ¬ (truth p v → truth q v) at h
      obtain ⟨l,r⟩ := not_imp.mp h
      refine ⟨0,_,rfl,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨⟨ap,(yes _ _).mpr l⟩,⟨aq,(no _ _ _).mpr r⟩⟩
  | all p =>
    cases s with
    | true =>
      change ∀ n ≥ k, truth p (n :: v) at h
      refine ⟨0,_,rfl,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨⟨⟨m+1,a⟩,(yes _ _).mpr (h k le_rfl)⟩,
        ⟨⟨m,a⟩,fun n l => h n (Nat.le_trans (Nat.le_succ k) l)⟩⟩
    | false =>
      rw [no,all_iff] at h
      obtain ⟨n,g⟩ := Classical.not_forall.mp h
      refine ⟨n,_,rfl,?_⟩
      simp only [List.mem_singleton,forall_eq]
      exact ⟨⟨m+1,a⟩,(no _ _ _).mpr g⟩

theorem ready_sweep {xs : List Job} (h : ∀ j ∈ xs, Ready j) :
    ∃ ns ys, sweep xs ns = some ys ∧ ∀ t ∈ ys, Ready t := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,u,e,l⟩ := ready_closed a (h _ (by simp))
    obtain ⟨ns,v,g,r⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    exact ⟨n::ns,u++v,by simp [sweep,e,g],fun t m =>
      (List.mem_append.mp m).elim (l t) (r t)⟩

end Googology.Z.Trial
