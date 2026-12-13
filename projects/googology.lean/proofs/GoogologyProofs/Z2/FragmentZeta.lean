import GoogologyProofs.Z2.FragmentEpsilon

noncomputable section
namespace Googology.Z2.Fragment.Zeta
open Ordinal EpsilonOrder Y.One.Prime

abbrev Stage := {P : Certified 1 // Unbounded P.val}

def start : Stage := ⟨naturalOrder 1,natural_unbounded⟩

def next (P : Stage) : Stage :=
  ⟨enumerate (n := 0) P.val P.property,by
    apply unbounded_of_limit
    rw [show (enumerate (n := 0) P.val P.property).val.height = epsilon P.val.val.height from
      enum_height (n := 0) P.val P.property]
    simpa only [omega0_opow_epsilon] using
      isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos P.val.val.height).ne'⟩

def stage (k : ℕ) : Stage := next^[k] start

def order (k : ℕ) : Presentation := (stage k).val.val

theorem certified (k : ℕ) : Proof 1 (least (order k).code) := (stage k).val.property

theorem step (k : ℕ) : stage (k+1) = next (stage k) :=
  Function.iterate_succ_apply' next k start

theorem base : (order 0).height = ω := Natural.height

theorem first : order 1 = omegaStage := rfl

theorem successor (k : ℕ) : (order (k+1)).height = epsilon (order k).height := by
  unfold order
  rw [step]
  exact enum_height (n := 0) (stage k).val (stage k).property

theorem marker (k i : ℕ) : typein (order (k+1)).earlier (mark i) =
    epsilon (typein (order k).earlier i) := by
  unfold order
  rw [step]
  exact label_exact (stage k).val.val (stage k).property i

theorem instruction (k x i y : ℕ) :
    (order (k+1)).machine.exec (mark x) (mark i) (mark y) ↔
      (order k).machine.exec x i y := by
  have eq : mark y = mark i ↔ y = i := by
    refine ⟨fun e => ?_,fun h => h ▸ rfl⟩
    have t := congrArg (typein (order (k+1)).earlier) e
    rw [marker,marker] at t
    exact (typein_injective (order k).earlier) (normal_epsilon.strictMono.injective t)
  change mark y = mark i ∧ (order (k+1)).earlier (mark y) (mark x) ↔
    y = i ∧ (order k).earlier y x
  rw [eq,← typein_lt_typein (order (k+1)).earlier,marker,marker,
    normal_epsilon.strictMono.lt_iff_lt,typein_lt_typein]

theorem increasing : StrictMono (fun k => (order k).height) := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k with
  | zero => rw [successor,base];exact omega0_lt_epsilon _
  | succ k ih =>
    change (order k).height < (order (k+1)).height at ih
    rw [successor (k+1),successor k]
    rw [successor] at ih
    exact normal_epsilon.strictMono ih

theorem below (k : ℕ) : (order k).height < veblen 2 0 := by
  have e : epsilon (veblen 2 0) = veblen 2 0 :=
    veblen_veblen_of_lt (show (1 : Ordinal.{0}) < 2 from one_lt_two) _
  induction k with
  | zero => rw [base];exact (omega0_lt_epsilon _).trans_eq e
  | succ k ih => rw [successor];exact (normal_epsilon.strictMono ih).trans_eq e

theorem cofinal : (⨆ k, (order k).height) = veblen 2 0 := by
  let l := ⨆ k, (order k).height
  have e : epsilon l = l := by
    have t : epsilon l = ⨆ k, epsilon (order k).height :=
      normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
    refine le_antisymm (t.trans_le (Ordinal.iSup_le fun k => ?_)) normal_epsilon.strictMono.le_apply
    rw [← successor]
    exact Ordinal.le_iSup (fun i => (order i).height) (k+1)
  have h : l ∈ Set.range (veblen (1+1)) := by
    rw [veblen_add_one,mem_range_deriv (isNormal_veblen 1)]
    exact e
  obtain ⟨a,ha⟩ := h
  refine le_antisymm (Ordinal.iSup_le fun k => (below k).le) ?_
  rw [show (2 : Ordinal.{0}) = 1+1 from one_add_one_eq_two.symm]
  exact ((veblen_right_strictMono _).monotone (show 0 ≤ a from zero_le)).trans_eq ha

theorem ranks {a : Ordinal.{0}} : a < veblen 2 0 ↔
    ∃ k i, (order k).machine.ordinalRank (order k).terminates i = a := by
  constructor
  · rw [← cofinal,Ordinal.lt_iSup_iff]
    rintro ⟨k,l⟩
    obtain ⟨i,e⟩ := typein_surj (order k).earlier l
    exact ⟨k,i,((order k).exact_rank i).trans e⟩
  · rintro ⟨k,i,rfl⟩
    rw [Presentation.exact_rank]
    exact (typein_lt_type _ _).trans (below k)

/-- Transfer precisely the ranks in the common initial segment.
This does not assume that the native order reaches ζ₀. -/
theorem native_iff (x : Y.Zero.Native.Term) :
    (∃ k i, (order k).machine.ordinalRank (order k).terminates i =
      Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates x) ↔
    typein Y.Zero.Native.Earlier x < veblen 2 0 := by
  rw [← ranks,Y.Zero.Native.exact_rank]

theorem first_segment (x : OmegaMatch.Word) :
    ∃ i, (order 1).machine.ordinalRank (order 1).terminates i =
      Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates x.val := by
  obtain ⟨i,e⟩ := OmegaMatch.both_ways.1 x
  refine ⟨i,?_⟩
  rw [Presentation.exact_rank,Y.Zero.Native.exact_rank,first]
  exact e.symm

end Googology.Z2.Fragment.Zeta
