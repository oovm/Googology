import GoogologyProofs.Z2.EpsilonClosure

noncomputable section
namespace Googology.Z2.OmegaMatch
open Ordinal Y.Zero.Native

/-- Membership is stated entirely in the native word order. -/
def Covered (x : Y.Zero.Native.Term) := ∃ n, Earlier x (showWord (finiteCut n))
abbrev Word := { x // Covered x }
abbrev Prior := Subrel Earlier Covered

def machine : VM Word ℕ where
  exec x i y := program.exec x.val i y.val

theorem below (x : Y.Zero.Native.Term) :
    Covered x ↔ typein Earlier x < omegaStage.height := by
  rw [Covered,native_covered_iff,exact_rank,omega_exact]

theorem closed {x y} (h : Covered x) (e : Earlier y x) : Covered y :=
  (below y).mpr (((typein_lt_typein _).mpr e).trans ((below x).mp h))

theorem instruction (x : Word) (i : ℕ) (y : Y.Zero.Native.Term) :
    program.exec x.val i y ↔ ∃ b : Covered y, machine.exec x i ⟨y,b⟩ :=
  ⟨fun h => ⟨closed x.property (sound ⟨i,h⟩),h⟩,fun ⟨_,h⟩ => h⟩

theorem paths : machine.Steps = Prior := by
  funext x y
  apply propext
  constructor
  · intro p
    induction p with
    | single h => exact sound h
    | tail _ e ih => exact lt_trans ih (sound e)
  · intro e
    have h : program.Steps x.val y.val := by rw [Y.Zero.Native.paths];exact e
    suffices ∀ {a b}, program.Steps a b → ∀ (ha : Covered a) (hb : Covered b),
        machine.Steps ⟨a,ha⟩ ⟨b,hb⟩ from this h _ _
    intro a b t
    induction t with
    | single g => exact fun _ _ => .single g
    | tail _ g ih => exact fun ha hb => (ih ha (closed hb (sound g))).tail g

theorem order_type : type Prior = epsilon ω := by
  have r (x : Word) : typein Prior x = typein Earlier x.val := by
    let e : InitialSeg Prior Earlier := {
      toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := Iff.rfl
      mem_range_of_rel' := fun x y h => ⟨⟨y,closed x.property h⟩,rfl⟩ }
    exact (typein_apply e x).symm
  apply le_antisymm
  · by_contra! l
    obtain ⟨x,h⟩ := typein_surj Prior l
    have k := (below x.val).mp x.property
    rw [← r x,h,omega_exact] at k
    exact lt_irrefl _ k
  · by_contra! l
    obtain ⟨x,h⟩ := typein_surj Earlier (l.trans_le Y.One.Prime.epsilon_bound)
    have u := (below x).mpr (h.trans_lt (l.trans_eq omega_exact.symm))
    exact (typein_lt_type Prior ⟨x,u⟩).ne ((r ⟨x,u⟩).trans h)

def fromNative : machine.Descent omegaStage.earlier where
  holds x m := typein Earlier x.val = typein omegaStage.earlier m
  lower := by
    intro x y n h g
    have l := (typein_lt_typein _).mpr (sound (a := y.val) (b := x.val) g)
    obtain ⟨m,e⟩ := typein_surj omegaStage.earlier ((below y.val).mp y.property)
    exact ⟨m,(typein_lt_typein _).mp (e.trans_lt (l.trans_eq h)),e.symm⟩

def intoNative : omegaStage.machine.Descent Prior where
  holds n x := typein omegaStage.earlier n = typein Earlier x.val
  lower := by
    intro n m x h g
    have l := ((typein_lt_typein _).mpr (omegaStage.instruction.mp g)).trans_eq h
    obtain ⟨y,e⟩ := typein_surj Earlier (l.trans (typein_lt_type _ _))
    have t := (typein_lt_typein _).mp (e.trans_lt l)
    exact ⟨⟨y,closed x.property t⟩,t,e.symm⟩

theorem both_ways :
    (∀ x, ∃ m, fromNative.holds x m) ∧ (∀ m, ∃ x, intoNative.holds m x) := by
  constructor
  · intro x
    obtain ⟨m,e⟩ := typein_surj omegaStage.earlier ((below x.val).mp x.property)
    exact ⟨m,e.symm⟩
  · intro m
    have h := typein_lt_type omegaStage.earlier m
    have le : omegaStage.height ≤ type Earlier := omega_exact.trans_le Y.One.Prime.epsilon_bound
    obtain ⟨x,e⟩ := typein_surj Earlier (h.trans_le le)
    exact ⟨⟨x,(below x).mpr (e.trans_lt h)⟩,e.symm⟩

theorem marker (n : ℕ) : fromNative.holds
    ⟨showWord (finiteCut n),n+1,orderIso.map_rel_iff.mpr (cut_strict.mpr n.lt_succ_self)⟩
    (EpsilonOrder.mark n) := by
  change typein Earlier (showWord (finiteCut n)) = typein omegaStage.earlier (EpsilonOrder.mark n)
  rw [← exact_rank,rank_eq,cut_height,marker_height]

end Googology.Z2.OmegaMatch
