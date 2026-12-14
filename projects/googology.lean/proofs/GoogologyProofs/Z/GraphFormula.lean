import GoogologyProofs.Z2.RadixSyntax

namespace Googology.Z.Definable
open Z2 Formula Extend
open Radix (fetch fetch_iff fetch_arith scoped_shift eval_shift)
open Product (addr addr_holds)

/-- Binary graph of a number function in the arithmetic language.
    The input has slot 0 and the result has slot 1. -/
def Graph (f : Nat → Nat) :=
  ∃ p, arithmetic 2 p ∧ ∀ x y, rel p x y ↔ y = f x

theorem graph_holds {p} {f : Nat → Nat} (a : arithmetic 2 p)
    (e : ∀ x y, rel p x y ↔ y = f x) (env S t u) :
    holds env S (pair p t u) ↔ u.eval env = f (t.eval env) :=
  (Product.pair_holds a ..).trans (e ..)

def combine (p q : Formula) :=
  someN (someN (both (pair p (v 2) (v 1))
    (both (pair q (v 2) (v 0)) (addr (v 3) (v 1) (v 0)))))

def compose (p q : Formula) :=
  someN (both (pair q (v 1) (v 0)) (pair p (v 0) (v 2)))

def start (p : Formula) (z t : Term) :=
  someN (both (pair p z.shift (v 0)) (fetch t.shift .zero (v 0)))

def link (q : Formula) (z t i : Term) :=
  someN (someN (someN (someN (
    both (fetch t.shift.shift.shift.shift i.shift.shift.shift.shift (v 3))
    (both (addr (v 2) i.shift.shift.shift.shift (v 3))
    (both (addr (v 1) z.shift.shift.shift.shift (v 2))
    (both (pair q (v 1) (v 0))
      (fetch t.shift.shift.shift.shift (.succ i.shift.shift.shift.shift) (v 0)))))))))

def recursion (p q : Formula) :=
  someN (someN (someN (both (addr (v 3) (v 2) (v 1))
    (both (start p (v 2) (v 0))
    (both (all (imp (lt (v 0) (v 2)) (link q (v 3) (v 1) (v 0))))
      (fetch (v 0) (v 1) (v 4)))))))

theorem addr_arith {k x y z} (a : Term.scopedAt k x) (b : Term.scopedAt k y)
    (c : Term.scopedAt k z) : arithmetic k (addr x y z) := by
  simp [addr,arithmetic,both,neg,Term.scopedAt,a,b,c]

local macro "arith_goal" : tactic => `(tactic|
  (repeat' first
    | assumption
    | apply addr_arith
    | apply fetch_arith
    | apply scoped_shift
    | refine And.intro ?_ ?_
    | exact True.intro
    | exact Nat.zero_lt_succ _
    | solve | simp [Term.scopedAt]))

theorem start_arith {p k z t} (a : arithmetic 2 p) (hz : Term.scopedAt k z)
    (ht : Term.scopedAt k t) : arithmetic k (start p z t) := by
  have b := Product.pair_arith (n := k+1) (x := z.shift) (y := v 0) a
    (scoped_shift hz) (Nat.zero_lt_succ _)
  simp only [start,someN,both,neg,arithmetic,and_true,b]
  arith_goal

theorem link_arith {q k z t i} (a : arithmetic 2 q) (hz : Term.scopedAt k z)
    (ht : Term.scopedAt k t) (hi : Term.scopedAt k i) :
    arithmetic k (link q z t i) := by
  have b := Product.pair_arith (n := k+4) (x := v 1) (y := v 0) a
    (by simp [Term.scopedAt]) (Nat.zero_lt_succ _)
  simp only [link,someN,both,neg,arithmetic,and_true,b]
  repeat' first | apply fetch_arith | apply addr_arith | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift]; arith_goal

theorem rec_arith {p q} (a : arithmetic 2 p) (b : arithmetic 2 q) :
    arithmetic 2 (recursion p q) := by
  have u := start_arith (k := 5) (z := v 2) (t := v 0) a (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  have w := link_arith (k := 6) (z := v 3) (t := v 1) (i := v 0) b
    (by simp [Term.scopedAt]) (by simp [Term.scopedAt]) (by simp [Term.scopedAt])
  simp only [recursion,someN,both,neg,arithmetic,and_true,u,w]
  arith_goal

theorem start_iff {p} {f : Nat → Nat} (a : arithmetic 2 p) (e : ∀ x y, rel p x y ↔ y = f x)
    (env S z t) : holds env S (start p z t) ↔ Digits.digit (t.eval env) 0 = f (z.eval env) := by
  simp [start,holds_someN,holds_both,graph_holds a e,fetch_iff,v,eval_shift,Term.eval,push,eq_comm]

theorem link_iff {q} {g : Nat → Nat} (b : arithmetic 2 q) (e : ∀ x y, rel q x y ↔ y = g x)
    (env S z t i) : holds env S (link q z t i) ↔
      Digits.digit (t.eval env) (i.eval env + 1) =
        g (Nat.pair (z.eval env) (Nat.pair (i.eval env) (Digits.digit (t.eval env) (i.eval env)))) := by
  simp [link,holds_someN,holds_both,graph_holds b e,addr_holds,fetch_iff,v,
    eval_shift,Term.eval,push,eq_comm]

def recFn (f g : Nat → Nat) (z n : Nat) :=
  Nat.rec (motive := fun _ => Nat) (f z) (fun i a => g (Nat.pair z (Nat.pair i a))) n

theorem trace_iff (f g : Nat → Nat) (z n y : Nat) :
    (∃ t, Digits.digit t 0 = f z ∧
      (∀ i < n, Digits.digit t (i+1) = g (Nat.pair z (Nat.pair i (Digits.digit t i)))) ∧
      y = Digits.digit t n) ↔ y = recFn f g z n := by
  constructor
  · rintro ⟨t,a,b,rfl⟩
    suffices ∀ i ≤ n, Digits.digit t i = recFn f g z i from this n le_rfl
    intro i l
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [b i l,ih (Nat.le_of_succ_le l)]
      rfl
  · intro h
    let xs := (List.range (n+1)).map (recFn f g z)
    let t := Nat.pair (n+1) (Nat.unbeta xs)
    have e (i : Nat) (l : i ≤ n) : Digits.digit t i = recFn f g z i := by
      have u := Nat.beta_unbeta_coe xs ⟨i,by simpa [xs] using l⟩
      simpa [Digits.digit,t,xs,Nat.lt_succ_of_le l] using u
    refine ⟨t,e 0 (Nat.zero_le _),?_,h.trans (e n le_rfl).symm⟩
    intro i l
    rw [e _ l,e i l.le]
    rfl

theorem rec_iff {p q} {f g : Nat → Nat} (a : arithmetic 2 p) (b : arithmetic 2 q)
    (u : ∀ x y, rel p x y ↔ y = f x) (w : ∀ x y, rel q x y ↔ y = g x) (x y : Nat) :
    rel (recursion p q) x y ↔ y = Nat.unpaired (recFn f g) x := by
  simp only [rel,recursion,holds_someN,holds_both,addr_holds,start_iff a u,link_iff b w,
    fetch_iff,holds,Term.eval,push]
  constructor
  · rintro ⟨z,n,t,rfl,u,w,l⟩
    rw [Nat.unpaired,Nat.unpair_pair]
    exact (trace_iff f g z n y).mp ⟨t,u,w,l⟩
  · intro h
    obtain ⟨t,t0,d,r⟩ := (trace_iff f g x.unpair.1 x.unpair.2 y).mpr h
    exact ⟨_,_,t,(Nat.pair_unpair x).symm,t0,d,r⟩

theorem of_prim {f : Nat → Nat} (h : Nat.Primrec f) : Graph f := by
  induction h with
  | zero =>
    exact ⟨.eq (v 1) .zero,⟨show 1 < 2 by decide,trivial⟩,fun _ _ => Iff.rfl⟩
  | succ =>
    exact ⟨.eq (v 1) (.succ (v 0)),⟨show 1 < 2 by decide,show 0 < 2 by decide⟩,
      fun _ _ => Iff.rfl⟩
  | left =>
    refine ⟨someN (addr (v 1) (v 2) (v 0)),?_,?_⟩
    · simp only [someN,neg,arithmetic,and_true]; arith_goal
    · intro x y
      simp only [rel,holds_someN,addr_holds,Term.eval,push]
      constructor
      · rintro ⟨b,rfl⟩; simp
      · rintro rfl; exact ⟨_,(Nat.pair_unpair x).symm⟩
  | right =>
    refine ⟨someN (addr (v 1) (v 0) (v 2)),?_,?_⟩
    · simp only [someN,neg,arithmetic,and_true]; arith_goal
    · intro x y
      simp only [rel,holds_someN,addr_holds,Term.eval,push]
      constructor
      · rintro ⟨b,rfl⟩; simp
      · rintro rfl; exact ⟨_,(Nat.pair_unpair x).symm⟩
  | pair _ _ ih jh =>
    obtain ⟨p,a,u⟩ := ih
    obtain ⟨q,b,w⟩ := jh
    refine ⟨combine p q,?_,?_⟩
    · simp only [combine,someN,neg,both,arithmetic,and_true]
      repeat' first | apply Product.pair_arith a | apply Product.pair_arith b |
        apply addr_arith | refine And.intro ?_ ?_
      all_goals simp [Term.scopedAt]
    · intro x y
      simp [rel,combine,holds_someN,holds_both,graph_holds a u,graph_holds b w,
        addr_holds,Term.eval,push]
  | comp _ _ ih jh =>
    obtain ⟨p,a,u⟩ := ih
    obtain ⟨q,b,w⟩ := jh
    refine ⟨compose p q,?_,?_⟩
    · simp only [compose,someN,neg,both,arithmetic,and_true]
      repeat' first | apply Product.pair_arith a | apply Product.pair_arith b |
        refine And.intro ?_ ?_
      all_goals simp [Term.scopedAt]
    · intro x y
      simp [rel,compose,holds_someN,holds_both,graph_holds a u,graph_holds b w,
        Term.eval,push]
  | prec _ _ ih jh =>
    obtain ⟨p,a,u⟩ := ih
    obtain ⟨q,b,w⟩ := jh
    exact ⟨recursion p q,rec_arith a b,rec_iff a b u w⟩

theorem binary {r : Nat → Nat → Prop} (h : PrimrecRel r) :
    ∃ p, arithmetic 2 p ∧ rel p = r := by
  classical
  let f := fun x : Nat => if r x.unpair.1 x.unpair.2 then 1 else 0
  have u : Primrec f := Primrec.ite
    (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
    (Primrec.const 1) (Primrec.const 0)
  obtain ⟨q,a,e⟩ := of_prim (Primrec.nat_iff.mp u)
  refine ⟨someN (both (addr (v 0) (v 1) (v 2)) (pair q (v 0) (.succ .zero))),?_,?_⟩
  · simp only [someN,neg,both,arithmetic,and_true]
    repeat' first | apply Product.pair_arith a | apply addr_arith | refine And.intro ?_ ?_
    all_goals simp [Term.scopedAt]
  · funext x y
    apply propext
    simp [rel,holds_someN,holds_both,graph_holds a e,addr_holds,Term.eval,push,f]

end Googology.Z.Definable
