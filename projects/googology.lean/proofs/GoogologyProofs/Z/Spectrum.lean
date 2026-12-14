import GoogologyProofs.Z.Epsilon

noncomputable section
namespace Googology
open Ordinal

namespace VM
variable {S I : Type} (M : VM S I) (wf : M.Terminates)

/-- Strict descendants realize every smaller rank, even for a machine
    whose branches are incomparable. -/
theorem rank_spectrum (s : S) (α : Ordinal.{0}) :
    (∃ t, M.Steps t s ∧ M.ordinalRank wf t = α) ↔ α < M.ordinalRank wf s := by
  constructor
  · rintro ⟨t,p,rfl⟩
    induction p with
    | single e => exact M.rank_lt wf e
    | tail _ e ih => exact ih.trans (M.rank_lt wf e)
  · induction s using wf.induction with
    | h s ih =>
      intro h
      rw [M.rank_eq wf] at h
      obtain ⟨⟨t,e⟩,l⟩ := Ordinal.lt_iSup_iff.mp h
      rcases (Order.lt_succ_iff.mp l).eq_or_lt with r|r
      · exact ⟨t,.single e,r.symm⟩
      obtain ⟨u,p,k⟩ := ih t e r
      exact ⟨u,.tail p e,k⟩

end VM

namespace Z.Trial
open Arithmetic Uniform

/-- Removing pending checks can only increase the available choices.
    This also controls parsed points which have no execution history. -/
theorem erase_pending {p : Z2.Formula} (w : (machine p).Terminates)
    (a : Point) (extra : List Job) :
    (machine p).ordinalRank w ⟨a.pos,a.pending ++ extra⟩ ≤ (machine p).ordinalRank w a := by
  induction a using w.induction generalizing extra with
  | h a ih =>
    rw [(machine p).rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨b,h⟩
    obtain ⟨ns,g⟩ := step_iff.mp h
    let js := claim p b.pos a.pos :: a.pending
    change sweep (js ++ extra) ns = some b.pending at g
    rw [sweep_split] at g
    cases x : sweep js (ns.take js.length) with
    | none => simp [x] at g
    | some left =>
      cases y : sweep extra (ns.drop js.length) with
      | none => simp [x,y] at g
      | some right =>
        simp [x,y] at g
        have step : (machine p).Step ⟨b.pos,left⟩ a := step_iff.mpr ⟨_,x⟩
        have u := ih _ step right
        change (machine p).ordinalRank w ⟨b.pos,left ++ right⟩ ≤ _ at u
        rw [g] at u
        exact Order.succ_le_iff.mpr (u.trans_lt ((machine p).rank_lt w step))

theorem point_below {c : Ticket} {k} (g : c.rows = some k) (a : Point)
    {b : Bound} (h : b.fits k) : rank (.inr (c,a)) < height b := by
  have e : program.Step (.inr (c,⟨a.pos,[]⟩)) (.inl b) :=
    (start_iff ..).mpr ⟨c,a.pos,k,g,h,rfl⟩
  refine lt_of_le_of_lt ?_ (program.rank_lt wf e)
  change rank _ ≤ rank _
  rw [point_rank g,point_rank g]
  exact erase_pending (point_wf g) ⟨a.pos,[]⟩ a.pending

namespace Notation
variable {A : Type} [DecidableEq A] (N : Notation A)

/-- The domain consists of data, with the seed outside as its bound. -/
def Data (b : Bound) (x : A) : Prop :=
  ∃ c a k, N.read x = some (.inr (c,a)) ∧ c.rows = some k ∧ b.fits k

theorem data_of_path {x : A} {b : Bound} (p : N.vm.Steps x (N.write (.inl b))) :
    N.Data b x := by
  obtain ⟨s,g,rfl⟩ := (N.paths).mp p
  obtain ⟨c,a,k,rfl,t,f,_⟩ := replay g
  exact ⟨c,a,k,N.recover _,t,f⟩

theorem data_all (x : A) : N.Data .omega x ↔ ∃ n, N.Data (.finite (n+1)) x := by
  constructor
  · rintro ⟨c,a,k,h,t,_⟩
    exact ⟨k,c,a,k,h,t,Nat.le_succ k⟩
  · rintro ⟨_,c,a,k,h,t,_⟩
    exact ⟨c,a,k,h,t,trivial⟩

theorem spectrum (b : Bound) (α : O) :
    (∃ x, N.vm.Steps x (N.write (.inl b)) ∧ N.vm.ordinalRank N.terminates x = α) ↔
      α < height b := by
  rw [N.vm.rank_spectrum,N.exact_rank]

theorem data_spectrum (b : Bound) (α : O) :
    (∃ x, N.Data b x ∧ N.vm.ordinalRank N.terminates x = α) ↔ α < height b := by
  constructor
  · rintro ⟨x,⟨c,a,k,m,r,f⟩,rfl⟩
    rw [← N.canonical m,N.exact_rank]
    exact point_below r a f
  · intro l
    obtain ⟨x,p,r⟩ := (N.spectrum ..).mpr l
    exact ⟨x,N.data_of_path p,r⟩

end Notation

theorem word_exhaustion (α : O) :
    (∃ w, zss.vm.Steps w [1] ∧ zssRank w = α) ↔ α < omegaPTO := by
  rw [← limit_exact]
  exact zss.spectrum .omega α

theorem all_words (α : O) :
    (∃ w, zss.Data .omega w ∧ zssRank w = α) ↔ α < omegaPTO := by
  rw [← limit_exact]
  exact zss.data_spectrum .omega α

theorem all_matrices (α : O) :
    (∃ m, zms.Data .omega m ∧ zms.vm.ordinalRank zms.terminates m = α) ↔ α < omegaPTO := by
  rw [← limit_exact]
  exact zms.data_spectrum .omega α

end Z.Trial
end Googology
