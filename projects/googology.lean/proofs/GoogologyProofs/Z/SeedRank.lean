import GoogologyProofs.Z.Seed

noncomputable section
namespace Googology.Z.Trial
open Z2 Arithmetic Uniform Ordinal

abbrev rank := program.ordinalRank wf
abbrev height (b : Bound) := rank (.inl b)

theorem point_rank {c : Ticket} {k} (h : c.rows = some k) (a : Point) :
    rank (.inr (c,a)) = (machine c.code).ordinalRank (point_wf h) a := by
  induction a using (point_wf h).induction with
  | h a ih =>
    apply le_antisymm
    · rw [rank,program.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨z,e⟩
      obtain ⟨_,t,_,step,rfl⟩ := (move_iff ..).mp e
      exact Order.succ_le_iff.mpr ((ih t step).trans_lt ((machine c.code).rank_lt _ step))
    · rw [(machine c.code).rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,step⟩
      exact Order.succ_le_iff.mpr ((ih t step).symm.trans_lt
        (program.rank_lt wf ((move_iff ..).mpr ⟨k,t,h,step,rfl⟩)))

theorem covers (P : OrderCode) {b : Bound} (fit : b.fits (P.evidence.cost+1)) :
    P.height ≤ height b := by
  apply le_of_not_gt
  intro l
  obtain ⟨x,e⟩ := typein_surj P.earlier l
  let c := ticket P.evidence
  have r := ticket_rows P.evidence P.arith
  have start : program.Step (.inr (c,⟨x,[]⟩)) (.inl b) :=
    (start_iff ..).mpr ⟨c,x,_,r,fit,rfl⟩
  have d := program.rank_lt wf start
  change rank (.inr (ticket P.evidence,⟨x,[]⟩)) < height b at d
  rw [point_rank r] at d
  have u := lower P ⟨x,[]⟩ (by simp [Clean])
  have eq : c.code = P.code := ticket_code _
  have transfer {p q : Formula} (e : p = q) (w : (machine p).Terminates)
      (v : (machine q).Terminates) (a : Point) :
      (machine p).ordinalRank w a = (machine q).ordinalRank v a := by subst q; rfl
  change (machine c.code).ordinalRank (point_wf r) ⟨x,[]⟩ < height b at d
  rw [transfer eq _ (terminates (P.evidence.wf P.arith))] at d
  exact d.not_ge (e.ge.trans u)

theorem finite_lower (n : Nat) : finitePTO n ≤ height (.finite (n+1)) := by
  apply Ordinal.iSup_le
  intro P
  exact covers P.val (Nat.succ_le_succ P.property)

theorem three_lower : Z2.pto ≤ height (.finite 3) :=
  second_pto.ge.trans (finite_lower 2)

theorem one_exact : height (.finite 1) = omega0 := by
  refine le_antisymm ?_ (zero_pto.ge.trans (finite_lower 0))
  rw [height,rank,program.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨z,h⟩
  obtain ⟨c,x,k,r,f,rfl⟩ := (start_iff ..).mp h
  obtain ⟨a,e,g⟩ := c.correct r
  have eq : c.code = natural := by
    have zero : e.cost ≤ 0 := by change k ≤ 1 at f; omega
    generalize c.code = p at e
    cases e with
    | nat => rfl
    | proof d =>
      have u := d.level_le.trans zero
      simp [Arithmetic.inductionOn,Form.include₂,Form.level,excluded,Formula.neg] at u
  change Order.succ (rank (.inr (c,⟨x,[]⟩))) ≤ omega0
  rw [point_rank r, Order.succ_le_iff]
  suffices ∀ p : Formula, p = natural → ∀ w : (machine p).Terminates,
      (machine p).ordinalRank w ⟨x,[]⟩ < omega0 from this _ eq _
  rintro _ rfl w
  rw [base_exact]
  exact natCast_lt_omega0 x

theorem mono {m n : Nat} (l : m ≤ n) : height (.finite m) ≤ height (.finite n) := by
  rw [height,rank,program.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨z,h⟩
  obtain ⟨c,x,k,r,f,g⟩ := (start_iff ..).mp h
  exact Order.succ_le_iff.mpr (program.rank_lt wf
    ((start_iff ..).mpr ⟨c,x,k,r,Nat.le_trans f l,g⟩))

theorem omega_step (z : Node) :
    program.Step z (.inl .omega) ↔ ∃ n, program.Step z (.inl (.finite (n+1))) := by
  simp only [start_iff]
  constructor
  · rintro ⟨c,x,k,r,_,g⟩
    exact ⟨k,c,x,k,r,Nat.le_succ k,g⟩
  · rintro ⟨_,c,x,k,r,_,g⟩
    exact ⟨c,x,k,r,trivial,g⟩

theorem omega_exact : height .omega = ⨆ n, height (.finite (n+1)) := by
  apply le_antisymm
  · rw [height,rank,program.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨z,h⟩
    obtain ⟨n,e⟩ := (omega_step z).mp h
    exact Order.succ_le_iff.mpr ((program.rank_lt wf e).trans_le
      (Ordinal.le_iSup (fun n => height (.finite (n+1))) n))
  · apply Ordinal.iSup_le
    intro n
    rw [height,rank,program.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨z,h⟩
    exact Order.succ_le_iff.mpr (program.rank_lt wf ((omega_step z).mpr ⟨n,h⟩))

theorem omega_lower : omegaPTO ≤ height .omega := by
  apply Ordinal.iSup_le
  intro P
  exact covers P trivial

end Googology.Z.Trial
