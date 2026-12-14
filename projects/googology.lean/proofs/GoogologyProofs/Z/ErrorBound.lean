import GoogologyProofs.Z.SeedRank

noncomputable section
namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal
open scoped Ordinal

def depth : Formula → Nat
  | .imp p q => max (depth p) (depth q) + 1
  | .all p => depth p + 1
  | _ => 0

/-- The second component bounds the distance to a counterexample. -/
inductive Fault : Job → Nat → Prop where
  | plain (p : Formula) (v : List Nat) (s : Bool)
      (bad : ¬Good ⟨p,v,s,0⟩) (small : ∀ q, p = .all q → s = false) :
      Fault ⟨p,v,s,0⟩ 0
  | universal (p : Formula) (v : List Nat) (k d : Nat) (bad : ¬truth p ((k+d)::v)) :
      Fault ⟨.all p,v,true,k⟩ d

theorem fault_of_bad (p v s) (bad : ¬Good ⟨p,v,s,0⟩) : ∃ d, Fault ⟨p,v,s,0⟩ d := by
  cases s with
  | false => exact ⟨0,.plain _ _ _ bad (by simp)⟩
  | true =>
    cases p with
    | all p =>
      rw [yes,all_iff] at bad
      obtain ⟨n,h⟩ := Classical.not_forall.mp bad
      exact ⟨n,.universal _ _ _ _ (by simpa using h)⟩
    | _ => exact ⟨0,.plain _ _ _ bad (by simp)⟩

def cost (j : Job) (d : Nat) : O := ω * (depth j.p : O) + d

theorem cost_lt {j t : Job} (l : depth j.p < depth t.p) (d e : Nat) :
    cost j d < cost t e := by
  have u : ω * (depth j.p : O) + d < ω * ((depth j.p + 1 : Nat) : O) := by
    rw [Nat.cast_add_one,← Order.succ_eq_add_one,Ordinal.mul_succ]
    exact add_lt_add_of_le_of_lt le_rfl (natCast_lt_omega0 d)
  have h : ((depth j.p + 1 : Nat) : O) ≤ (depth t.p : O) := by exact_mod_cast l
  exact u.trans_le ((mul_le_mul_right h ω).trans le_self_add)

theorem fault_step {j d n ts} (f : Fault j d) (step : expand j n = some ts) :
    ∃ t ∈ ts, ∃ e, Fault t e ∧ cost t e < cost j d := by
  have child (p : Formula) (v : List Nat) (s : Bool) (m : (⟨p,v,s,0⟩ : Job) ∈ ts)
      (l : depth p < depth j.p) (bad : ¬Good ⟨p,v,s,0⟩) :
      ∃ t ∈ ts, ∃ e, Fault t e ∧ cost t e < cost j d := by
    obtain ⟨e,h⟩ := fault_of_bad p v s bad
    exact ⟨_,m,e,h,cost_lt l e d⟩
  cases f with
  | universal p v k d bad =>
    cases step
    cases d with
    | zero =>
      apply child p (k::v) true (by simp) (Nat.lt_succ_self _)
      exact fun h => bad ((yes ..).mp h)
    | succ d =>
      refine ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),d,
        .universal p v (k+1) d (by rwa [show k+1+d = k+d.succ by omega]),?_⟩
      exact add_lt_add_of_le_of_lt le_rfl (by exact_mod_cast Nat.lt_succ_self d)
  | plain p v s bad small =>
    cases p with
    | bot | eq | lt | mem | sets =>
      cases s <;> simp [expand] at step <;> simp_all [Good,truth,Formula.holds]
    | imp p q =>
      have lp : depth p < depth (.imp p q) := Nat.lt_succ_of_le (le_max_left ..)
      have lq : depth q < depth (.imp p q) := Nat.lt_succ_of_le (le_max_right ..)
      cases s with
      | false =>
        cases step
        by_cases h : truth p v
        · apply child q v false (by simp) lq
          exact fun u => bad (fun a => (no ..).mp u (a h))
        · apply child p v true (by simp) lp
          exact fun u => h ((yes ..).mp u)
      | true =>
        simp only [expand] at step
        split at step <;> cases step
        · apply child p v false (by simp) lp
          exact fun u => bad (fun a => False.elim ((no ..).mp u a))
        · apply child q v true (by simp) lq
          exact fun u => bad (fun _ => (yes ..).mp u)
    | all p =>
      have eq := small p rfl
      subst s
      cases step
      apply child p (n::v) false (by simp) (Nat.lt_succ_self _)
      exact fun u => bad ((no ..).mpr (fun a => (no ..).mp u ((all_iff ..).mp a n)))

theorem fault_bound {p} (w : (machine p).Terminates) (a : Point) {j d}
    (m : j ∈ a.pending) (f : Fault j d) : (machine p).ordinalRank w a ≤ cost j d := by
  induction a using w.induction generalizing j d with
  | h a ih =>
    rw [(machine p).rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨b,e⟩
    obtain ⟨ns,h⟩ := step_iff.mp e
    obtain ⟨n,ts,l,all⟩ := sweep_member h (List.mem_cons_of_mem _ m)
    obtain ⟨t,u,k,g,r⟩ := fault_step f l
    exact Order.succ_le_iff.mpr ((ih b e (all t u) g).trans_lt r)

theorem cost_small (j : Job) (d : Nat) : cost j d < (ω : O) * ω := by
  have u : ω * (depth j.p : O) + d < ω * ((depth j.p + 1 : Nat) : O) := by
    rw [Nat.cast_add_one,← Order.succ_eq_add_one,Ordinal.mul_succ]
    exact add_lt_add_of_le_of_lt le_rfl (natCast_lt_omega0 d)
  exact u.trans (mul_lt_mul_of_pos_left (natCast_lt_omega0 _) omega0_pos)

theorem false_step {p} (w : (machine p).Terminates) {a b : Point}
    (step : (machine p).Step b a) (bad : ¬rel p b.pos a.pos) :
    (machine p).ordinalRank w b < (ω : O) * ω := by
  obtain ⟨ns,h⟩ := step_iff.mp step
  obtain ⟨n,ts,l,all⟩ := sweep_member h (List.mem_cons_self ..)
  obtain ⟨d,f⟩ := fault_of_bad p [b.pos,a.pos] true (fun g => bad ((claim_iff ..).mp g))
  obtain ⟨t,u,k,g,r⟩ := fault_step f l
  exact (fault_bound w b (all t u) g).trans_lt (r.trans (cost_small _ _))

/-- The bound works for arbitrary proved relations, including non-linear
    and non-recursive ones, and for every list of pending checks. -/
theorem point_upper {p} (w : WellFounded (rel p)) (a : Point) :
    (machine p).ordinalRank (terminates w) a ≤ (ω : O) * ω + @WellFounded.rank _ (rel p) w a.pos := by
  let := w
  induction a using (terminates w).induction with
  | h a ih =>
    rw [(machine p).rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨b,e⟩
    apply Order.succ_le_iff.mpr
    by_cases l : rel p b.pos a.pos
    · exact (ih b e).trans_lt (add_lt_add_of_le_of_lt le_rfl (WellFounded.rank_lt_of_rel l))
    · exact (false_step _ e l).trans_le le_self_add

/-- No linearity or recursive comparison is required for this direction. -/
theorem point_lower {p} (a : Formula.arithmetic 2 p) (w : WellFounded (rel p))
    (x : Point) (g : Clean x) :
    @WellFounded.rank _ (rel p) w x.pos ≤ (machine p).ordinalRank (terminates w) x := by
  let := w
  induction x using (terminates w).induction with
  | h x ih =>
    rw [WellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨y,l⟩
    obtain ⟨b,h,e,v⟩ := lift_step a g l
    have d := ih b h v
    rw [e] at d
    exact Order.succ_le_iff.mpr (d.trans_lt ((machine p).rank_lt _ h))

/-- The remaining comparison question refers only to proofs and relations.
    It contains no states, positions in a run, or machine ranks. -/
def BoundedAt (n : Nat) (α : O) : Prop :=
  ∀ (p : Formula) (a : Formula.arithmetic 2 p) (e : Evidence p), e.cost ≤ n →
    ∀ x, @WellFounded.rank _ (rel p) (e.wf a) x < α

theorem necessary {n : Nat} {α : O} (u : height (.finite (n+1)) ≤ α) :
    BoundedAt n α := by
  intro p a e l x
  let c := ticket e
  have r := ticket_rows e a
  have s : program.Step (.inr (c,⟨x,[]⟩)) (.inl (.finite (n+1))) :=
    (start_iff ..).mpr ⟨c,x,_,r,Nat.succ_le_succ l,rfl⟩
  have d : rank (.inr (ticket e,⟨x,[]⟩)) < α := (program.rank_lt wf s).trans_le u
  rw [point_rank r] at d
  have m : (ticket e).code = p := ticket_code e
  have k : ∀ q : Formula, q = p → ∀ w : (machine q).Terminates,
      @WellFounded.rank _ (rel p) (e.wf a) x ≤ (machine q).ordinalRank w ⟨x,[]⟩ := by
    rintro _ rfl w
    exact point_lower a (e.wf a) _ (by simp [Clean])
  exact (k _ m _).trans_lt d

theorem sufficient {n : Nat} {α : O} (b : BoundedAt n α) :
    height (.finite (n+1)) ≤ (ω : O) * ω + α := by
  rw [height,rank,program.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨z,s⟩
  obtain ⟨c,x,k,r,f,rfl⟩ := (start_iff ..).mp s
  change k ≤ n+1 at f
  obtain ⟨a,e,l⟩ := c.correct r
  apply Order.succ_le_iff.mpr
  change rank (.inr (c,⟨x,[]⟩)) < _
  rw [point_rank r]
  exact (point_upper (e.wf a) _).trans_lt
    (add_lt_add_of_le_of_lt le_rfl (b _ a e (by omega) x))

theorem exact_iff (n : Nat)
    (absorb : (ω : O) * ω + finitePTO n = finitePTO n) :
    height (.finite (n+1)) = finitePTO n ↔ BoundedAt n (finitePTO n) := by
  exact ⟨fun h => necessary h.le,
    fun b => le_antisymm ((sufficient b).trans absorb.le) (finite_lower n)⟩

theorem limit_of_finite
    (h : ∀ n, height (.finite (n+1)) = finitePTO n) : height .omega = omegaPTO := by
  rw [omega_exact,exhausted]
  exact congrArg iSup (funext h)

end Googology.Z.Trial
