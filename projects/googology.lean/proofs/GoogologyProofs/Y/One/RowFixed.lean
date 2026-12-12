import GoogologyProofs.Y.One.Solid

noncomputable section
namespace Googology.Y.One.Prime
open BM4 Ordinal Triangle

theorem follow {s t : Tape} (p : Relation.TransGen BM4.machine.Step s t)
    (c : Chart t) (x : Term) (eq : Zero.word t = x.val) :
    Chart s ∧ ∃ y : Term, Zero.word s = y.val ∧ WordLt y x := by
  have step {a b : Tape} (e : BM4.machine.Step a b) (ch : Chart b)
      (v : Term) (id : Zero.word b = v.val) :
      Chart a ∧ ∃ u : Term, Zero.word a = u.val ∧ WordLt u v := by
    obtain ⟨d,live,rfl⟩ := e
    have g : raw.Step (Zero.word (BM4.expand b d)) v.val := by
      rw [← id]
      exact ⟨d,(Zero.Native.nonempty _).mpr live,ch.instruction_eq live d⟩
    exact ⟨ch.expand live d,⟨_,.next v.property g⟩,rfl,step_lt (legal v.property) g⟩
  induction p generalizing x with
  | single e => exact step e c x eq
  | tail _ e ih =>
    obtain ⟨b,y,id,l⟩ := step e c x eq
    obtain ⟨u,z,r,h⟩ := ih b y id
    exact ⟨u,z,r,lt_trans h l⟩

theorem lower_index {o : ℕ} (pos : 0 < o) (x : BM4.State) {t : Tape} (h : Solid t)
    (c : Chart t) (pad : Pads x.val t o) (y : State) (eq : Zero.word t = y.val.val)
    (a : Acc program.Step y.val) : BM4.rank x ≤ index y a := by
  induction x using BM4.terminates.induction generalizing t y with
  | h x ih =>
    unfold BM4.rank
    rw [vm.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨u,e⟩
    obtain ⟨v,path,more,solid⟩ := simulate pad pos h (marked x) c.marked e
    obtain ⟨ch,z,id,lt⟩ := follow path c y.val eq
    have live : 0 < v.length := by rw [more.len];omega
    let z' : State := ⟨z,id ▸ solid.single ch.marked live⟩
    have b : Acc program.Step z := accessible_of_path (by rw [One.paths];exact lt) a
    exact Order.succ_le_iff.mpr ((ih u e solid ch more z' id b).trans_lt
      (index_lt (x := z') b a lt))

theorem solid_taper (n) : Solid (taper n) := by
  intro i pos hi
  simp only [taper,tab_length] at hi
  rw [taper_at (by omega)]
  exact pos

def peak (h : ℕ) : State := ⟨powerTerm (h+1),by
  change Single (Lift.branch (h+1))
  rw [← taper_word]
  exact (solid_taper _).single (taper_chart _).marked (by simp [taper])⟩

theorem peak_lower (h : ℕ) (pos : 0 < h) :
    rowType h ≤ index (peak h) (First.power_acc (h+1)) := by
  rw [rowType_rank]
  apply lower_index pos _ (solid_taper (h+1)) (taper_chart (h+1)) _ _ (taper_word _)
  change Pads (BM4.seed (h+1)) (taper (h+1)) h
  refine ⟨by simp [taper,BM4.seed,Nat.add_assoc],?_,?_⟩
  · intro i hi
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Nat.zero_le _
    · rw [taper_at le_rfl];exact le_rfl
  · intro i hi r hr
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (Nat.not_lt_zero _ hr).elim
    · rw [taper_at le_rfl];rfl

theorem peak_index (h : ℕ) (pos : 0 < h) :
    index (peak h) (First.power_acc (h+1)) = rowType h := by
  refine le_antisymm ?_ (peak_lower h pos)
  have g := power (peak h) (First.power_acc (h+1))
  exact (isNormal_opow one_lt_omega0).strictMono.le_apply.trans_eq
    (g.symm.trans (First.power_type h))

theorem row_fixed (h : ℕ) (pos : 0 < h) : ω ^ rowType h = rowType h := by
  have g := power (peak h) (First.power_acc (h+1))
  rw [peak_index h pos] at g
  exact g.symm.trans (First.power_type h)

theorem zero_fixed : ω ^ type Zero.Native.Earlier = type Zero.Native.Earlier := by
  rw [← units_limit]
  have cont : ω ^ (⨆ h, width (units_terminate (h+1))) =
      ⨆ h, ω ^ width (units_terminate (h+1)) :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [cont]
  simp only [units_width,row_fixed _ (Nat.succ_pos _)]

theorem three_index : index (Prime.seed 1) three_accessible = type Zero.Native.Earlier :=
  (isNormal_opow one_lt_omega0).strictMono.injective (three.symm.trans zero_fixed.symm)

end Googology.Y.One.Prime
