import GoogologyProofs.Y.One.GridSuffix

namespace Googology.Y.One.Cell
open Spine Ordinal

variable {x y : Term} {s : Word}

/-- Prepend a unit on the diagonal. The first two output columns are
fixed, so only the rest is kept in the suffix machine. -/
def code (x : Term) := (Triangle.encode (1 :: x.val)).drop 2

theorem legal (x : Term) : Sequence.Legal (1 :: x.val) := by
  refine ⟨?_,.inr rfl⟩
  simpa only [List.forall_mem_cons] using And.intro (by decide : 0 < 1) (One.legal x.property).1

theorem header (ne : x.val ≠ []) :
    Triangle.encode (1 :: x.val) = 1 :: 2 :: code x := by
  have h := (One.legal x.property).2.resolve_left ne
  unfold code
  generalize x.val = u at h ne ⊢
  cases u with
  | nil => contradiction
  | cons a u =>
    obtain rfl : a = 1 := Option.some.inj h
    let f := (initial (1 :: 1 :: u)).value
    have a : Triangle.read f 0 0 = 1 := by rw [Triangle.read,ite_eq_right (lt_irrefl _)];rfl
    have b : Triangle.read f 1 0 = 2 := by
      rw [Triangle.read,ite_eq_left (by decide),a,Triangle.read,ite_eq_right (lt_irrefl _)];rfl
    simp only [Triangle.encode,List.length_cons,List.range_succ_eq_map,List.map_cons]
    change Triangle.read f 0 0 :: Triangle.read f 1 0 :: _ = _
    rw [a,b];rfl

theorem high (l : 1 < x.val.length) : 3 < tip (code x) := by
  let i := x.val.length
  let f := (initial (1 :: x.val)).value
  have p : ∀ j, j ≤ i → 0 < f j := (anchored (legal x) (n := i) rfl).pos
  have a := Triangle.positive (p i le_rfl) 2
  have b := Triangle.positive (p (i-1) (by omega)) 1
  have c := Triangle.positive (p (i-1-1) (by omega)) 0
  have big : 3 < Triangle.read f i 0 := by
    have lt : 1 < i := l
    rw [Triangle.read,ite_eq_left (by omega),Triangle.read.eq_1 f i 1,ite_eq_left lt,
      Triangle.read.eq_1 f (i-1) 0,ite_eq_left (by omega)]
    change 3 < Triangle.read f i 2 + Triangle.read f (i-1) 1 +
      (Triangle.read f (i-1) 1 + Triangle.read f (i-1-1) 0)
    omega
  have h := Triangle.at_index (w := 1 :: x.val) (i := i) (Nat.lt_succ_self _)
  rw [header (x := x) (List.length_pos_iff.mp (by omega))] at h
  have len : (code x).length = i-1 := by simp [code,i]
  change 3 < Triangle.read (initial (1 :: x.val)).value i 0 at big
  rw [← h,show i = i-1-1+2 by unfold i;omega] at big
  rw [tip,len]
  exact big

theorem step (e : program.Step y x) (ne : y.val ≠ []) :
    Suffix.machine.Step (code y) (code x) := by
  obtain ⟨d,u⟩ := e
  have live : x.val ≠ [] := u.1
  have len : 1 < x.val.length := by
    by_contra! b
    have eq : x.val = [1] := by
      have h := (One.legal x.property).2.resolve_left live
      generalize x.val = w at b h live ⊢
      cases w with
      | nil => contradiction
      | cons a w =>
        simp at b h
        rw [b,h]
    have r := u.2
    change instruction x.val d = some y.val at r
    rw [eq] at r
    exact ne (Option.some.inj r.symm)
  have h : raw.Step (1 :: y.val) (1 :: x.val) :=
    ⟨d,Offset.append_exec (u := [1]) (legal x) (One.legal x.property) u⟩
  obtain ⟨j,_,r⟩ := Triangle.step (legal x) h
  rw [header live,header ne] at r
  exact ⟨j,.inr ⟨high len,r⟩⟩

theorem encode_seed (n : ℕ) : code (One.seed n) = [n+5] := by
  let f := (initial [1,1,n+2]).value
  change [Triangle.read f 2 0] = _
  have a : Triangle.read f 0 0 = 1 := by rw [Triangle.read,ite_eq_right (lt_irrefl _)];rfl
  have b : Triangle.read f 1 1 = 1 := by rw [Triangle.read,ite_eq_right (lt_irrefl _)];rfl
  rw [Triangle.read,ite_eq_left (by decide),Triangle.read.eq_1 f 2 1,ite_eq_left (by decide),
    Triangle.read.eq_1 f 2 2,ite_eq_right (lt_irrefl _),Triangle.read.eq_1 f 1 0,
    ite_eq_left (by decide),a,b]
  rfl

/-- The only native step missing from the simulation is the last pop. -/
theorem simulated (R : Term → Word → Prop)
    (next : ∀ {x y s}, R x s → program.Step y x → y.val ≠ [] →
      ∃ t, Suffix.machine.Step t s ∧ R y t)
    (b : Acc Suffix.machine.Step s) (eq : R x s) :
    ∃ a : Acc program.Step x, a.rank ≤ 1 + b.rank := by
  induction b generalizing x with
  | intro s prev ih =>
    have b : Acc Suffix.machine.Step s := .intro s prev
    have lower (y : Term) (e : program.Step y x) :
        ∃ a : Acc program.Step y, a.rank < 1 + b.rank := by
      by_cases ne : y.val = []
      · have dead : ∀ z, ¬program.Step z y := by rintro z ⟨_,l,_⟩;exact l ne
        have a : Acc program.Step y := .intro _ fun z h => (dead z h).elim
        refine ⟨a,lt_of_le_of_lt (b := 0) ?_ (lt_of_lt_of_le zero_lt_one (le_self_add))⟩
        rw [Acc.rank_eq]
        exact Ordinal.iSup_le fun z => (dead z.val z.property).elim
      obtain ⟨u,h,r⟩ := next eq e ne
      obtain ⟨a,t⟩ := ih u h (x := y) r
      exact ⟨a,t.trans_lt (add_lt_add_right (b.rank_lt_of_rel h) _)⟩
    refine ⟨.intro x (fun y e => (lower y e).choose),?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun y => Order.succ_le_iff.mpr (lower y.val y.property).choose_spec

theorem recover (b : Acc Suffix.machine.Step s) (eq : code x = s) :
    ∃ a : Acc program.Step x, a.rank ≤ 1 + b.rank :=
  simulated (fun z u => code z = u) (by
    rintro z y _ rfl e ne
    exact ⟨_,step e ne,rfl⟩) b eq

theorem decode (n : ℕ) (b : Acc Suffix.machine.Step [n+5]) :
    ∃ a : Acc program.Step (One.seed n), a.rank ≤ 1 + b.rank :=
  recover b (encode_seed n)

end Googology.Y.One.Cell
