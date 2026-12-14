import GoogologyProofs.Z.Jobs

namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

def claim (p : Formula) (y x : Nat) : Job := ⟨p,[y,x],true,0⟩

theorem claim_iff (p : Formula) (y x : Nat) : Good (claim p y x) ↔ rel p y x := by
  rw [claim,yes,truth,env_cons,env_cons]
  have e : env [] = fun _ => 0 := by funext i; simp [env]
  rw [e]; rfl

structure Point where
  pos : Nat
  pending : List Job
  deriving DecidableEq

/-- An instruction chooses a smaller position and the choices for this
    round. A failed check rejects the entire transition. -/
def next (p : Formula) (x : Point) (i : Nat × List Nat) : Option Point := do
  let t ← sweep (claim p i.1 x.pos :: x.pending) i.2
  return ⟨i.1,t⟩

def machine (p : Formula) : VM Point (Nat × List Nat) :=
  ⟨fun a i b => next p a i = some b⟩

theorem step_iff {p a b} :
    (machine p).Step b a ↔
    ∃ ns, sweep (claim p b.pos a.pos :: a.pending) ns = some b.pending := by
  constructor
  · rintro ⟨⟨y,ns⟩,e⟩
    change next p a (y,ns) = some b at e
    cases h : sweep (claim p y a.pos :: a.pending) ns with
    | none => simp [next,h] at e
    | some t =>
      simp [next,h] at e
      subst b; exact ⟨ns,h⟩
  · rintro ⟨ns,e⟩
    exact ⟨(b.pos,ns),by change next p _ _ = _; simp [next,e]⟩

theorem run_descends {p : Formula} (f : Nat → Point)
    (steps : ∀ n, (machine p).Step (f (n+1)) (f n)) (i : Nat) :
    rel p (f (i+1)).pos (f i).pos := by
  let batch := fun i => claim p (f (i+1)).pos (f i).pos :: (f i).pending
  let R := fun j => ∃ n, j ∈ batch n
  have closed : Closed R := by
    rintro j ⟨n,m⟩
    obtain ⟨ns,e⟩ := step_iff.mp (steps n)
    obtain ⟨k,u,h,r⟩ := sweep_member e m
    exact ⟨k,u,h,fun t l => ⟨n+1,List.mem_cons_of_mem _ (r t l)⟩⟩
  exact (claim_iff ..).mp (truthful closed _ ⟨i,List.mem_cons_self ..⟩)

theorem terminates {p : Formula} (wf : WellFounded (rel p)) : (machine p).Terminates := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    ⟨fun n => (f n).pos,run_descends f h⟩

def Clean (a : Point) := ∀ j ∈ a.pending, Ready j

theorem lift_step {p} (arith : Formula.arithmetic 2 p) {a : Point}
    (g : Clean a) {y} (l : rel p y a.pos) :
    ∃ b, (machine p).Step b a ∧ b.pos = y ∧ Clean b := by
  have c : Ready (claim p y a.pos) := ⟨⟨2,arith⟩,(claim_iff ..).mpr l⟩
  obtain ⟨ns,t,h,r⟩ := ready_sweep (xs := claim p y a.pos :: a.pending) (by
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact c
    · exact g j m)
  exact ⟨⟨y,t⟩,step_iff.mpr ⟨ns,h⟩,rfl,r⟩

noncomputable section

theorem lower (P : OrderCode) (a : Point) (g : Clean a) :
    typein P.earlier a.pos ≤ (machine P.code).ordinalRank (terminates (P.evidence.wf P.arith)) a := by
  induction a using (terminates (P.evidence.wf P.arith)).induction with
  | h a ih =>
    apply le_of_not_gt
    intro l
    obtain ⟨y,e⟩ := typein_surj P.earlier (l.trans (typein_lt_type _ _))
    have r := (typein_lt_typein P.earlier).mp (e.trans_lt l)
    obtain ⟨b,step,u,v⟩ := lift_step P.arith g r
    have d := ih b step v
    rw [u,e] at d
    exact ((machine P.code).rank_lt (terminates (P.evidence.wf P.arith)) step).not_ge d

theorem base_step (a b : Point) (h : (machine natural).Step b a) : b.pos < a.pos := by
  obtain ⟨ns,e⟩ := step_iff.mp h
  obtain ⟨n,t,d,_⟩ := sweep_member e (List.mem_cons_self ..)
  simp [claim,natural,expand,Term.eval,env] at d
  exact d.1

theorem base_exact (x : Nat) :
    (machine natural).ordinalRank (terminates Nat.lt_wfRel.wf) ⟨x,[]⟩ = x := by
  apply le_antisymm
  · exact (machine natural).rank_le _ (fun a => a.pos)
      (fun _ _ h => by exact_mod_cast base_step _ _ h) _
  · have h := lower OrderCode.base ⟨x,[]⟩ (by simp [Clean])
    have r : typein Natural.presentation.earlier x = (x : O) :=
      (Natural.presentation.exact_rank _).symm.trans (Natural.rank x)
    exact r.ge.trans h

end
end Googology.Z.Trial
