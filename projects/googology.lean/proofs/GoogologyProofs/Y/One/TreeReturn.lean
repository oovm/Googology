import GoogologyProofs.Y.One.TreeRead

namespace Googology.Y.One.TreeSum
open Spine Triangle Ordinal
open Graft (word)
open Suffix (weight)

variable {v s : Word} {n : ℕ} {p z : Prime.State}

namespace Call
variable (h : Call v n)
include h

theorem suffix : ∃ s, code v = 1 :: 2 :: s ∧ Tail s ∧ tip s = 5 := by
  have pos := h.frame.positive
  have len : (row v).length = n+1 := by simp [row,h.len]
  have e : (initial (code v)).value 1 = 2 := h.toInput.base
  have l : (initial (code v)).value (1+n) = 5 := h.pending
  have high (j) (a : 0 < j) (b : j ≤ n) : 2 < (initial (code v)).value (1+j) := by
    obtain ⟨u,f⟩ := h.toInput.edge a b
    have r := h.toInput.above ((Layer.hit f).1.le.trans b)
    have t := h.high _ a b
    rw [h.toInput.add b f];omega
  unfold code at e l high ⊢
  generalize row v = w at len e l high ⊢
  cases w with
  | nil => simp at len
  | cons x s =>
    obtain rfl : x = 2 := e
    refine ⟨s,rfl,?_,?_⟩
    · intro x u
      obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp u
      simp at len
      have q := high (i+1) (by omega) (by omega)
      rw [show 1+(i+1) = i+2 by omega] at q
      simpa only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem b,Option.getD_some] using q
    · simp at len
      rw [show 1+n = s.length-1+2 by omega] at l
      exact l

theorem sync (eq : code v = 1 :: 2 :: s) (d) :
    ∃ t, Tail t ∧ Suffix.machine.exec s d t ∧
      instruction v (d+1) = some (v.dropLast ++ 2 :: t) := by
  obtain ⟨u,e,g,f⟩ := h.suffix
  obtain rfl : u = s := (List.cons.inj (List.cons.inj (e.symm.trans eq)).2).2
  have b : 3 < tip u := by omega
  obtain ⟨t,a,r,_⟩ := Suffix.exposed g b d
  have q := h.encoded d
  rw [eq,r] at q
  have step : 2 :: t = rest v n d := (List.cons.inj (Option.some.inj q)).2
  exact ⟨t,a,.inr ⟨b,r⟩,by rw [h.native,step]⟩

end Call

/-- The old stack is a separate obligation. Its accessibility is not
assumed when extracting the suffix from an accessible call. -/
structure Return (z p : Prime.State) (s : Word) : Prop where
  form : word z = word p ++ [3]
  call : Call (word z) (word p).length
  eq : code (word z) = 1 :: 2 :: s

namespace Return
variable (h : Return z p s)
include h

theorem high : 3 < tip s := by
  obtain ⟨u,e,_,l⟩ := h.call.suffix
  obtain rfl : u = s := (List.cons.inj (List.cons.inj (e.symm.trans h.eq)).2).2
  omega

theorem zero : program.exec z.val 0 p.val := by
  refine ⟨z.property.1,?_⟩
  rw [One.zero (legal z.val.property) z.property.1]
  change some (word z).dropLast = some (word p)
  rw [h.form,List.dropLast_concat]

theorem step (d) : ∃ t, Tail t ∧ Suffix.machine.exec s d t ∧
    ∃ y : Prime.State, program.exec z.val (d+1) y.val ∧ word y = word p ++ 2 :: t := by
  obtain ⟨t,g,e,r⟩ := h.call.sync h.eq d
  rw [show (word z).dropLast = word p by rw [h.form,List.dropLast_concat]] at r
  exact ⟨t,g,e,⟨⟨_,.next z.val.property ⟨_,z.property.1,r⟩⟩,g.single p.property⟩,
    ⟨z.property.1,r⟩,rfl⟩

theorem split : Acc program.Step z.val ↔ Acc program.Step p.val ∧ Acc Suffix.machine.Step s := by
  constructor
  · intro a
    refine ⟨a.inv ⟨_,h.zero⟩,?_⟩
    constructor
    rintro t ⟨d,e⟩
    obtain ⟨u,g,f,y,r,eq⟩ := h.step d
    rw [SharedRoot.unique h.high e f]
    exact Suffix.accessible g eq (a.inv ⟨_,r⟩)
  · rintro ⟨ap,b⟩
    constructor
    rintro y ⟨d,e⟩
    cases d with
    | zero => rw [Offset.unique e h.zero];exact ap
    | succ d =>
      obtain ⟨t,g,f,u,r,eq⟩ := h.step d
      rw [Offset.unique e r]
      exact (Suffix.split g eq).mpr ⟨ap,b.inv ⟨_,f⟩⟩

theorem cost (a : Acc program.Step z.val) (ap : Acc program.Step p.val)
    (b : Acc Suffix.machine.Step s) : before a = before ap * weight b.rank := by
  choose t g e y r f using h.step
  let price (d) := (b.inv (show Suffix.machine.Step (t d) _ from ⟨d,e d⟩)).rank
  have eq (d) : before (a.inv (show program.Step (y d).val _ from ⟨_,r d⟩)) =
      before ap * weight (price d) :=
    (Suffix.factor (g d) (b.inv ⟨d,e d⟩) (z := y d) (p := p) ap (f d)).choose_spec
  have big : 2 < (initial (word z)).value (word p).length := by rw [h.call.last];decide
  have rise (d) : WordLt (y d).val (y (d+1)).val :=
    Prime.branching (x := z) h.call.len big (r d) (r (d+1))
  have inc (d) : price d < price (d+1) := by
    have lt := Offset.rank_lt (a.inv ⟨_,r d⟩) (a.inv ⟨_,r (d+1)⟩) (rise d)
    rw [eq,eq] at lt
    exact lt_of_not_ge fun le => lt.not_ge (mul_le_mul_right (Suffix.monotone le) _)
  have sup : b.rank = ⨆ d, price d := by
    apply le_antisymm
    · rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨u,d,pair⟩
      obtain rfl := SharedRoot.unique h.high pair (e d)
      exact (Order.succ_le_iff.mpr (inc d)).trans (Ordinal.le_iSup price (d+1))
    · exact Ordinal.iSup_le fun d => (b.rank_lt_of_rel ⟨d,e d⟩).le
  rw [sup,Suffix.sup,Ordinal.mul_iSup]
  have cap (d) : before (a.inv (show program.Step (y d).val _ from ⟨_,r d⟩)) ≤
      ⨆ i, before ap * weight (price i) :=
    (eq d).le.trans (Ordinal.le_iSup (fun i => before ap * weight (price i)) d)
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro u ⟨d,ex⟩
    cases d with
    | zero =>
      obtain rfl := Offset.unique ex h.zero
      exact (Offset.rank_lt ap (a.inv ⟨_,r 0⟩)
        (Prime.branching (x := z) h.call.len big h.zero (r 0))).trans_le (cap 0)
    | succ d =>
      obtain rfl := Offset.unique ex (r d)
      exact (Offset.rank_lt (a.inv ⟨_,r d⟩) (a.inv ⟨_,r (d+1)⟩) (rise d)).trans_le (cap (d+1))
  · apply Ordinal.iSup_le
    intro d
    rw [← eq d]
    exact (Offset.rank_lt _ a (One.sound ⟨_,r d⟩)).le

end Return
end Googology.Y.One.TreeSum
