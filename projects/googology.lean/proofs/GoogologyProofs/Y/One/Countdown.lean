import GoogologyProofs.Y.One.Stack
import GoogologyProofs.Y.One.SpineBatch

namespace Googology.Y.One.Countdown
open Spine
open Prime (State)

def top (x : State) := tip x.val.val

/-- The register counts down. Only a return can expose a larger register.
The stack below it is the official expansion at the chosen index. -/
def machine : VM State ℕ where
  exec x d y :=
    (top x = 2 ∧ d = 0 ∧ y.val.val = x.val.val.dropLast) ∨
    (2 < top x ∧ ∃ u, instruction x.val.val d = some u ∧ y.val.val = u ++ [top x-1])

variable {x y : State} {d : ℕ}

theorem node (h : 2 < top x) : Node x.val.val := ⟨x.val.property,x.property,h⟩

theorem push (h : 2 < top x) (e : Prime.machine.exec x d y) :
    ∃ z, machine.exec x d z ∧ z.val.val = y.val.val ++ [top x-1] := by
  let i := y.val.val.length - (x.val.val.length-1)
  have g := node h
  have eq : read x.val.val i = y.val.val := original g.std g.active e.2
  have s : Standard (y.val.val ++ [top x-1]) := by
    rw [← eq]
    exact contains g.std g.active (by omega) (g.digit_floor i)
  exact ⟨⟨⟨_,s⟩,single_append y.property (show 1 < top x-1 by omega)⟩,
    .inr ⟨h,_,e.2,rfl⟩,rfl⟩

theorem sound (e : machine.Step y x) : Prime.Earlier y x := by
  obtain ⟨d,⟨_,_,eq⟩|⟨h,u,f,eq⟩⟩ := e
  · exact step_lt (legal x.val.property) ⟨0,x.property.1,by rw [eq];exact One.zero (legal x.val.property) x.property.1⟩
  have g := node h
  let i := u.length - (x.val.val.length-1)
  have eq' : y.val.val = read x.val.val i ++ [top x-1] := by
    rw [eq,show read x.val.val i = u from original g.std g.active f]
  change y.val.val < x.val.val
  rw [eq']
  have pre : read x.val.val i ++ [top x-1] ≤ read x.val.val (i+1) := by
    rw [next g.std g.active]
    rcases (show top x-1 ≤ digit x.val.val i from g.digit_floor i).eq_or_lt with a|a
    · rw [a]
    · exact le_of_lt (at_digit a)
  exact pre.trans_lt (descends g.std g.active _)

/-- At a tip of 2 the only single-block target is the original prefix. -/
theorem pop (e : Prime.machine.exec x d y) (low : ¬2 < top x) :
    top x = 2 ∧ y.val.val = x.val.val.dropLast := by
  let n := x.val.val.length-1
  have len : x.val.val.length = n+1 := by
    have := List.length_pos_iff.mpr x.property.1
    unfold n;omega
  have eq : (initial x.val.val).value n = top x := rfl
  have pos : 0 < n := by
    by_contra! zero
    have f : (initial x.val.val).value n = 1 := by
      simp [initial,show n = 0 by omega,← List.head?_eq_getElem?,
        (legal x.val.property).2.resolve_left x.property.1]
    have a : instruction x.val.val d = some x.val.val.dropLast := by
      unfold instruction
      exact ite_eq_left f
    apply y.property.1
    rw [Option.some.inj (e.2.symm.trans a)]
    exact List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast];omega)
  have v := x.property.2 n pos (by omega)
  have two : top x = 2 := by omega
  let u : Term := ⟨_,prefix_standard x.val.property (List.dropLast_prefix _)⟩
  have s := Prime.single_drop x.property len pos
  have out := Prime.two (legal x.val.property) x.property len (eq.trans two) d
  have le := Prime.cap (x := y) (u := u) (d := d) y.val
    (Option.some.inj (e.2.symm.trans out)) s le_rfl
  exact ⟨two,le_antisymm le (prefix_le (by
    rw [Option.some.inj (e.2.symm.trans out)]
    cases d with
    | zero => exact List.prefix_rfl
    | succ d => exact List.prefix_append _ _))⟩

/-- A round ends at the first return. The list records every instruction. -/
inductive Round : State → List ℕ → State → Prop
  | ret {x y : State} (h : top x = 2) (e : machine.exec x 0 y) : Round x [0] y
  | push {x y z : State} {d : ℕ} {ds : List ℕ} (h : 2 < top x)
      (e : machine.exec x d z) (r : Round z ds y) : Round x (d :: ds) y

def rounds : VM State (List ℕ) := ⟨Round⟩

theorem dec (h : 2 < top x) (e : machine.Step y x) : top y + 1 = top x := by
  obtain ⟨_,⟨b,_⟩|⟨_,u,_,eq⟩⟩ := e
  · omega
  unfold top at *
  rw [eq,tip_end];omega

variable {ds : List ℕ}

theorem Round.length (r : Round x ds y) : ds.length + 1 = top x := by
  induction r with
  | ret h _ => exact h.symm
  | push h e _ ih =>
    rw [List.length_cons,ih,dec h ⟨_,e⟩]

theorem Round.path (r : Round x ds y) : machine.Steps y x := by
  induction r with
  | ret _ e => exact .single ⟨_,e⟩
  | push _ e _ ih => exact ih.tail ⟨_,e⟩

theorem drain {x : State} {a : ℕ} (l : 1 < a) (eq : x.val.val = y.val.val ++ [a]) :
    Round x (List.replicate (a-1) 0) y := by
  have high : top x = a := by rw [top,eq,tip_end]
  by_cases b : 2 < a
  · have s : Standard (y.val.val ++ [a]) := eq ▸ x.val.property
    have st := Fan.lower_to (b := a-1) s (by omega) (by omega)
    let z : State := ⟨⟨_,st⟩,single_append y.property (show 1 < a-1 by omega)⟩
    have e : machine.exec x 0 z := by
      refine .inr ⟨by omega,_,One.zero (legal x.val.property) x.property.1,?_⟩
      rw [high,eq,List.dropLast_concat]
    rw [show a-1 = (a-1-1)+1 by omega,List.replicate_succ]
    exact .push (by omega) e (drain (x := z) (a := a-1) (by omega) rfl)
  · rw [show a-1 = 1 by omega,List.replicate_one]
    exact .ret (by omega) (.inl ⟨by omega,rfl,by rw [eq,List.dropLast_concat]⟩)
termination_by a

theorem replay (h : 2 < top x) (e : Prime.machine.exec x d y) :
    Round x (d :: List.replicate (top x-2) 0) y := by
  obtain ⟨z,g,eq⟩ := push h e
  exact .push h g (drain (a := top x-1) (by omega) eq)

theorem simulate (e : Prime.machine.Step y x) : rounds.Step y x := by
  obtain ⟨d,f⟩ := e
  by_cases h : 2 < top x
  · exact ⟨_,replay h f⟩
  obtain ⟨a,b⟩ := pop f h
  exact ⟨_,Round.ret a (.inl ⟨a,rfl,b⟩)⟩

theorem total (h : 2 < top x) (d : ℕ) : ∃ y, Prime.machine.exec x d y := by
  obtain ⟨v,e,_⟩ := One.total x.val x.property.1 d
  have len : x.val.val.length = x.val.val.length-1+1 := by
    have := List.length_pos_iff.mpr x.property.1;omega
  exact ⟨⟨v,Prime.large (legal x.val.property) x.property len h e⟩,e⟩

theorem run (x : State) (ds : List ℕ) (len : ds.length+2 = top x) :
    ∃ y, Round x (ds ++ [0]) y := by
  induction ds generalizing x with
  | nil =>
    have t : top x = 2 := len.symm
    have l : x.val.val.length = x.val.val.length-1+1 := by
      have := List.length_pos_iff.mpr x.property.1;omega
    have z : 0 < x.val.val.length-1 := by
      by_contra! b
      have one : top x = 1 := by
        simp [top,tip,initial,show x.val.val.length-1 = 0 by omega,← List.head?_eq_getElem?,
          (legal x.val.property).2.resolve_left x.property.1]
      omega
    exact ⟨⟨⟨_,prefix_standard x.val.property (List.dropLast_prefix _)⟩,Prime.single_drop x.property l z⟩,
      .ret t (.inl ⟨t,rfl,rfl⟩)⟩
  | cons d ds ih =>
    rw [List.length_cons] at len
    have h : 2 < top x := by omega
    obtain ⟨y,f⟩ := total h d
    obtain ⟨z,e,_⟩ := push h f
    have k := dec h (show machine.Step z x from ⟨d,e⟩)
    obtain ⟨v,r⟩ := ih z (by omega)
    exact ⟨v,.push h e r⟩

theorem Round.prefix (r : Round x ds y) : x.val.val.dropLast <+: y.val.val := by
  induction r with
  | ret h e =>
    rcases e with ⟨_,_,eq⟩|⟨b,_⟩
    · rw [eq]
    · omega
  | @push x y z d ds h e _ ih =>
    rcases e with ⟨t,_⟩|⟨_,u,f,eq⟩
    · omega
    rw [eq,List.dropLast_concat] at ih
    exact (branches (Nat.zero_le d) (One.zero (legal x.val.property) x.property.1) f).trans ih

theorem Round.lt (r : Round x ds y) : Prime.Earlier y x :=
  machine.sound_paths Prime.Earlier (fun _ _ e => sound e) (fun l u => lt_trans l u) r.path

/-- The first index traps every return between two successive native outputs. -/
theorem between {lo hi : State} (h : 2 < top x) (r : Round x (d :: ds) y)
    (a : Prime.machine.exec x d lo) (b : Prime.machine.exec x (d+1) hi) :
    lo.val.val <+: y.val.val ∧ Prime.Earlier y hi := by
  cases r with
  | ret low _ => omega
  | push high e rest =>
    rename_i z
    rcases e with ⟨v,_⟩|⟨_,u,f,eq⟩
    · omega
    have eq' : u = lo.val.val := Option.some.inj (f.symm.trans a.2)
    subst u
    have l := rest.prefix
    rw [eq,List.dropLast_concat] at l
    refine ⟨l,lt_of_lt_of_le (show y.val.val < z.val.val from rest.lt) ?_⟩
    have g := node h
    let i := lo.val.val.length - (x.val.val.length-1)
    have left : read x.val.val i = lo.val.val := original g.std g.active a.2
    have k := Prime.branching (x := x) (n := x.val.val.length-1)
      (by have := List.length_pos_iff.mpr x.property.1;omega) h a b
    have right := original g.std g.active b.2
    have less : i < hi.val.val.length - (x.val.val.length-1) :=
      (rise g.std g.active).lt_iff_lt.mp (by rw [left,right];exact k)
    apply le_trans _ ((rise g.std g.active).monotone (Nat.succ_le_of_lt less) |>.trans_eq right)
    rw [eq,next g.std g.active,left]
    rcases (show top x-1 ≤ digit x.val.val i from g.digit_floor i).eq_or_lt with t|t
    · rw [t]
    · exact le_of_lt (at_digit t)

theorem to_native (a : Acc rounds.Step x) : Acc program.Step x.val := by
  apply Prime.to_full
  induction a with
  | intro x _ ih => exact .intro x fun y e => ih y (simulate e)

theorem of_native (a : Acc program.Step x.val) : Acc machine.Step x := by
  have b : Acc WordLt x.val := by rw [← paths];exact a.transGen
  have c : Acc Prime.Earlier x := InvImage.accessible (r := WordLt) (a := x) Subtype.val b
  clear a b
  induction c with
  | intro x _ ih => exact .intro x fun y e => ih y (sound e)

theorem of_machine (a : Acc machine.Step x) : Acc rounds.Step x := by
  have b := a.transGen
  clear a
  induction b with
  | intro x _ ih =>
    constructor
    rintro y ⟨_,r⟩
    exact ih y (Round.path r)

theorem exact_rounds : Acc rounds.Step x ↔ Acc program.Step x.val :=
  ⟨to_native,fun a => of_machine (of_native a)⟩

theorem exact_steps : Acc machine.Step x ↔ Acc program.Step x.val :=
  ⟨fun a => to_native (of_machine a),of_native⟩

theorem termination : program.Terminates ↔ ∀ n, Acc rounds.Step (Prime.seed n) :=
  seed_test.trans (forall_congr' fun n => (exact_rounds (x := Prime.seed n)).symm)

/-- Choosing 1 first at [1,4] exposes [1,3,3]. Its entire fan of
official expansions is realized on the second choice. -/
theorem four (d : ℕ) : ∃ y, Round (Prime.seed 2) [1,d,0] y ∧ y.val.val = Cross.branch d := by
  let z : State := ⟨Cross.top,single_append (Prime.seed 1).property (show 1 < 3 by decide)⟩
  have start : machine.exec (Prime.seed 2) 1 z :=
    .inr ⟨by decide,_,seed_instruction 2 1,rfl⟩
  have h : 2 < top z := by decide
  obtain ⟨y,e⟩ := total h d
  exact ⟨y,.push (by decide) start (replay h e),Option.some.inj (e.2.symm.trans (Cross.instruction_eq d))⟩

/-- A choice of complete rounds, with unbounded first indices at each high tip. -/
structure Policy (M : VM State ℕ) : Prop where
  returns : ∀ {x y}, M.Step y x → rounds.Step y x
  choose : ∀ x, 2 < top x → ∀ d, ∃ k ≥ d, ∃ y ds, M.Step y x ∧ Round x (k :: ds) y
  pop : ∀ {x y}, top x = 2 → Prime.machine.Step y x → M.Step y x

variable {M : VM State ℕ}

/-- The current representative can be an upper bound. Arbitrarily late
first indices cover every smaller target, even at later calls. -/
theorem Policy.cover (p : Policy M) (l : Prime.Earlier y x) :
    ∃ z, M.Step z x ∧ y.val.val ≤ z.val.val := by
  obtain ⟨v,⟨d,e⟩,alt⟩ := Prime.covers_one l
  have le : y.val.val ≤ v.val.val := alt.elim (fun a => by rw [a]) (fun a => le_of_lt a)
  by_cases h : 2 < top x
  · obtain ⟨k,hk,z,ds,step,r⟩ := p.choose x h d
    obtain ⟨t,a⟩ := total h k
    obtain ⟨u,b⟩ := total h (k+1)
    exact ⟨z,step,le.trans (prefix_le ((branches hk e.2 a.2).trans (between h r a b).1))⟩
  exact ⟨v,p.pop (Countdown.pop e h).1 ⟨d,e⟩,le⟩

def Policy.descent (p : Policy M) : rounds.Descent M.Step where
  holds x v := x.val.val ≤ v.val.val
  lower := by
    rintro x y v le ⟨ds,r⟩
    exact p.cover (lt_of_lt_of_le (show y.val.val < x.val.val from Round.lt r) le)

def Policy.inclusion (p : Policy M) : M.Descent rounds.Step where
  holds x v := x = v
  lower := by
    rintro x y v rfl e
    exact ⟨y,p.returns e,rfl⟩

theorem Policy.exact (p : Policy M) : Acc M.Step x ↔ Acc program.Step x.val :=
  ⟨fun a => to_native (p.descent.accessible a (s := x) le_rfl),
    fun a => p.inclusion.accessible (exact_rounds.mpr a) rfl⟩

theorem Policy.rank (p : Policy M) (a : Acc M.Step x) (b : Acc rounds.Step x) :
    a.rank = b.rank :=
  le_antisymm (p.inclusion.rank_le b rfl) (p.descent.rank_le a (s := x) le_rfl)

/-- One free positive integer per round, reused until the return. -/
def uniform : VM State ℕ where
  exec x d y := Round x (List.replicate (top x-2) (d+1) ++ [0]) y

theorem uniform_policy : Policy uniform where
  returns := by
    rintro x y ⟨d,e⟩
    exact ⟨_,e⟩
  choose := by
    intro x h d
    obtain ⟨y,r⟩ := run x (List.replicate (top x-2) (d+1)) (by rw [List.length_replicate];omega)
    refine ⟨d+1,by omega,y,List.replicate (top x-3) (d+1) ++ [0],⟨d,r⟩,?_⟩
    rw [show top x-2 = top x-3+1 by omega,List.replicate_succ] at r
    exact r
  pop := by
    rintro x y h ⟨d,e⟩
    have a := Countdown.pop e (by omega)
    refine ⟨0,?_⟩
    change Round x (List.replicate (top x-2) 1 ++ [0]) y
    rw [h]
    exact .ret h (.inl ⟨h,rfl,a.2⟩)

theorem uniform_iff : Acc uniform.Step x ↔ Acc program.Step x.val := uniform_policy.exact

noncomputable section
open Ordinal

theorem height (a : Acc rounds.Step x) (b : Acc program.Step x.val) :
    a.rank = Prime.index x b := by
  induction a with
  | intro x prev ih =>
    have a : Acc rounds.Step x := .intro x prev
    apply le_antisymm
    · rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,ds,r⟩
      have t : Acc program.Step y.val := to_native (prev y ⟨ds,r⟩)
      exact Order.succ_le_iff.mpr ((ih y ⟨ds,r⟩ t).trans_lt (Prime.index_lt t b (Round.lt r)))
    · apply (Prime.index_le b _).mpr
      intro y e
      exact (ih y (simulate e) (b.inv e)).symm.trans_lt (a.rank_lt_of_rel (simulate e))

theorem limit (wf : program.Terminates) :
    One.limit wf = ⨆ n, ((termination.mp wf) n).rank := by
  rw [Stack.limit wf]
  apply congrArg iSup
  funext n
  exact (Stack.single_height (Prime.seed n) (wf.apply _) _).trans
    (height _ (wf.apply _)).symm

theorem uniform_limit (wf : program.Terminates) :
    One.limit wf = ⨆ n, ((uniform_iff (x := Prime.seed n)).mpr (wf.apply _)).rank := by
  rw [limit wf]
  apply congrArg iSup
  funext n
  exact (uniform_policy.rank _ _).symm

end

end Googology.Y.One.Countdown
