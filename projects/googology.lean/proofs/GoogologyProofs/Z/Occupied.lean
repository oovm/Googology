import GoogologyProofs.Z.Reach
import GoogologyProofs.Z.First

namespace Googology.Z.Trial
open Z2 Formula Arithmetic Uniform

/-- For an admitted comparison with an outer numerical universal, every
    true descent leaves another obligation for subsequent rounds. -/
def live (j : Job) : Nat :=
  match j.p,j.sign with
  | .all _,true => 1
  | _,_ => 0

def loadOf (js : List Job) := (js.map live).sum

theorem live_expand {j k js} (h : expand j k = some js) : live j ≤ loadOf js := by
  rcases j with ⟨p,v,s,m⟩
  cases p <;> cases s <;> try exact Nat.zero_le _
  cases h
  simp [loadOf,live]

theorem live_sweep {js ns ts} (h : sweep js ns = some ts) : loadOf js ≤ loadOf ts := by
  induction js generalizing ns ts with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    cases ns with
    | nil => cases h
    | cons k ns =>
      cases e : expand j k with
      | none => simp [sweep,e] at h
      | some u =>
        cases f : sweep js ns with
        | none => simp [sweep,e,f] at h
        | some t =>
          simp [sweep,e,f] at h
          subst ts
          simpa [loadOf] using Nat.add_le_add (live_expand e) (ih f)

theorem load_le (js : List Job) : loadOf js ≤ js.length := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    have one : live j ≤ 1 := by unfold live; split <;> decide
    simpa [loadOf,Nat.add_comm] using Nat.add_le_add one ih

theorem fills {js : List Job} (n : Nat) (h : n+1 ≤ js.length) :
    ∀ r ∈ batches n js, r ≠ [] := by
  induction n generalizing js with
  | zero =>
    simp only [batches,List.mem_singleton]
    rintro _ rfl e
    simp [e] at h
  | succ n ih =>
    let w := (js.length + (n+1)) / (n+2)
    have pos : 0 < w := Nat.div_pos (by omega) (by omega)
    have room : w ≤ js.length - (n+1) := by
      let k := js.length - (n+2)
      have e : js.length = k+(n+2) := by omega
      have l : w < k+2 := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+2)).mpr
        have u : k ≤ k*(n+2) := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.add_mul,Nat.two_mul]
        omega
      omega
    intro r m
    rw [batches] at m
    rcases List.mem_cons.mp m with rfl|t
    · intro f
      have e := congrArg List.length f
      rw [List.length_take,List.length_nil] at e
      change min w js.length = 0 at e
      omega
    · apply ih (js := js.drop w) _ _ t
      rw [List.length_drop]
      omega

theorem live_step {p a b} (e : (machine (.all p)).Step b a) :
    loadOf a.pending + 1 ≤ loadOf b.pending := by
  obtain ⟨ns,h⟩ := step_iff.mp e
  simpa [loadOf,claim,live,Nat.add_comm] using live_sweep h

/-- A chain is supplied for the original comparison, not the VM. -/
theorem live_path {c : Ticket} {m} (hc : c.rows = some m)
    {p} (u : c.code = .all p) (f : Nat → Nat) (k : Nat)
    (d : ∀ i < k, rel c.code (f (i+1)) (f i)) :
    ∃ a : Point, a.pos = f k ∧ Clean a ∧ k ≤ loadOf a.pending ∧
      program.Steps (.inr (c,a)) (.inl (.finite m)) := by
  induction k with
  | zero =>
    exact ⟨⟨f 0,[]⟩,rfl,by simp [Clean],Nat.zero_le _,
      .single ((start_iff ..).mpr ⟨c,_,m,hc,le_rfl,rfl⟩)⟩
  | succ k ih =>
    obtain ⟨a,h,g,l,path⟩ := ih (fun i e => d i (by omega))
    have below : rel c.code (f (k+1)) a.pos := h.symm ▸ d k (by omega)
    obtain ⟨b,step,e,clean⟩ := lift_step (Ticket.correct hc).1 g below
    have t : (machine (.all p)).Step b a := u ▸ step
    exact ⟨b,e,clean,(Nat.succ_le_succ l).trans (live_step t),
      .head ((move_iff ..).mpr ⟨m,b,hc,step,rfl⟩) path⟩

theorem occupied {c : Ticket} {n} (hc : c.rows = some (n+1))
    {p} (u : c.code = .all p) (f : Nat → Nat)
    (d : ∀ i < n+1, rel c.code (f (i+1)) (f i)) :
    ∃ a : Point, zms.vm.Steps (.rows (grid c a.pos (batches n a.pending)))
      (.seed (.finite (n+1))) ∧ ∀ r ∈ batches n a.pending, r ≠ [] := by
  obtain ⟨a,_,_,l,path⟩ := live_path hc u f (n+1) d
  have e : index c = n := Nat.succ.inj (ticket_index hc)
  refine ⟨a,?_,fills n (l.trans (load_le _))⟩
  apply (zms.paths (s := .inl (.finite (n+1)))).mpr
  refine ⟨_,path,?_⟩
  change _ = matrix (.inr (c,a))
  rw [matrix,e]


namespace Example
open First

/-- A universal presentation of <. Its extra argument is immaterial to
    truth but each successive instance must still be visited by the VM. -/
def less := all (lt (.var 1) (.var 2))

theorem arithmetic_less : arithmetic 2 less := by
  exact ⟨show 1 < 3 by decide,show 2 < 3 by decide⟩

theorem less_ti : TI less := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.mp (.known Number.natural_ti)
  apply Ctx.gen
  apply Ctx.discharge
  let Γ := [smaller natural,(progressive less).shift]
  have h : Ctx Γ (progressive less).shift := .hyp (by simp [Γ])
  apply Ctx.mp (Ctx.openAll h)
  apply Ctx.gen
  apply Ctx.discharge
  have f : Ctx (less :: Γ.map Formula.shift) (smaller natural).shift :=
    .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have u : Ctx (less :: Γ.map Formula.shift) less := .hyp List.mem_cons_self
  exact .mp (Ctx.openAll f) (u.specialize .zero)

/-- Make the proof use exactly the stated number of sorts. This witnesses
    occupancy only, not separation of successive ordinal bounds. -/
theorem certificate (n : Nat) :
    ∃ c : Ticket, c.rows = some (n+2) ∧ c.code = less := by
  obtain ⟨d,l⟩ := (First.induction_iff arithmetic_less).mpr less_ti
  have g : d.cost = 1 := Nat.le_antisymm l (by
    have a := d.level_le
    change 1 ≤ d.cost at a
    exact a)
  cases n with
  | zero =>
    exact ⟨ticket (.proof d),by rw [ticket_rows _ arithmetic_less,Evidence.cost,g],rfl⟩
  | succ n =>
    let f := Form.include₂ (Arithmetic.inductionOn less)
    let q := Form.sets n (.eq .zero .zero)
    let t : Deriv f := .mp (.mp (.ax (.konst f q)) d) (.setGen n (.ax (.refl .zero)))
    have e : t.cost = n+2 := by
      have h : f.level = 1 := rfl
      simp only [t,Deriv.cost,Rule.out,Form.level,h,q,g]
      omega
    exact ⟨ticket (.proof t),by rw [ticket_rows _ arithmetic_less,Evidence.cost,e],rfl⟩

theorem all_rows (n : Nat) :
    ∃ c : Ticket, ∃ a : Point,
      zms.vm.Steps (.rows (grid c a.pos (batches (n+1) a.pending))) (.seed (.finite (n+2))) ∧
      ∀ r ∈ batches (n+1) a.pending, r ≠ [] := by
  obtain ⟨c,h,u⟩ := certificate n
  refine ⟨c,occupied h (p := lt (.var 1) (.var 2)) u (fun i => n+2-i) ?_⟩
  intro i l
  rw [u]
  change ∀ _ : Nat, n+2-(i+1) < n+2-i
  omega

end Example

end Googology.Z.Trial
