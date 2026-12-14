import GoogologyProofs.Z.TableWellOrder

namespace Googology.Z.Table
open Z2

variable {A : Type} [Primcodable A]

theorem bounded {b : A → Nat} {P : A → Nat → Prop} (h : Primrec b)
    (g : PrimrecPred (fun t : A × Nat => P t.1 t.2)) :
    PrimrecPred (fun a => ∀ i < b a, P a i) := by
  have u : PrimrecRel (fun i a => P a i) :=
    g.comp (Primrec.snd.pair Primrec.fst)
  exact (u.forall_mem_list.comp (Primrec.list_range.comp h) Primrec.id).of_eq
    (fun _ => by simp)

theorem some_lt {b : A → Nat} {P : A → Nat → Prop} (h : Primrec b)
    (g : PrimrecPred (fun t : A × Nat => P t.1 t.2)) :
    PrimrecPred (fun a => ∃ i < b a, P a i) := by
  exact (bounded (P := fun a i => ¬ P a i) h g.not).not.of_eq
    (fun a => by simp only [Classical.not_forall,not_not,exists_prop])

theorem impl {p q : A → Prop} (a : PrimrecPred p) (b : PrimrecPred q) :
    PrimrecPred (fun x => p x → q x) :=
  (a.not.or b).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem iffP {p q : A → Prop} (a : PrimrecPred p) (b : PrimrecPred q) :
    PrimrecPred (fun x => p x ↔ q x) :=
  ((impl a b).and (impl b a)).of_eq fun _ => iff_iff_implies_and_implies.symm

theorem prim_reach (p : Formula) : Primrec (reach p) := by
  induction p with
  | imp _ _ ih jh =>
    exact Primrec.nat_max.comp
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) ih))
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) jh))
  | all _ ih =>
    exact Primrec.nat_max.comp
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (ih.comp (Primrec.snd.comp Primrec.unpair))))
      (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) ih))
  | _ => exact Primrec.const 0

def Readable (f : A → Stream) := ∀ i : A → Nat, Primrec i → Primrec (fun a => f a (i a))

theorem Readable.branchAt {f : A → Stream} (h : Readable f) {j : A → Nat} (g : Primrec j) :
    Readable (fun a => branch (f a) (j a)) :=
  fun _ l => h _ (Primrec.succ.comp (Primrec₂.natPair.comp g l))

def EnvPrim (v : A → Stream) := ∀ i, Primrec (fun a => v a i)

theorem EnvPrim.cons {v : A → Stream} (h : EnvPrim v) {x : A → Nat} (g : Primrec x) :
    EnvPrim (fun a => push (x a) (v a)) := by
  intro i
  cases i with
  | zero => exact g
  | succ i => exact h i

theorem EnvPrim.term {v : A → Stream} (h : EnvPrim v) (t : Term) :
    Primrec (fun a => t.eval (v a)) := by
  induction t with
  | var i => exact h i
  | zero => exact Primrec.const 0
  | succ _ ih => exact Primrec.succ.comp ih
  | add _ _ ih jh => exact Primrec.nat_add.comp ih jh
  | mul _ _ ih jh => exact Primrec.nat_mul.comp ih jh

theorem prim_test (p : Formula) (s : Bool) {v f : A → Stream} {n : A → Nat}
    (hv : EnvPrim v) (hf : Readable f) (hn : Primrec n) :
    PrimrecPred (fun a => test p s (v a) (f a) (n a)) := by
  induction p generalizing s v f n with
  | bot => exact Primrec.eq.comp (Primrec.const s) (Primrec.const false)
  | eq a b =>
    exact iffP (Primrec.eq.comp (hv.term a) (hv.term b))
      (Primrec.eq.comp (Primrec.const s) (Primrec.const true))
  | lt a b =>
    exact iffP (Primrec.nat_lt.comp (hv.term a) (hv.term b))
      (Primrec.eq.comp (Primrec.const s) (Primrec.const true))
  | mem | sets =>
    exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)).of_eq
      (fun _ => by simp [test])
  | imp p q ih jh =>
    cases s with
    | false =>
      exact (ih true hv (hf.branchAt (Primrec.const 0)) hn).and
        (jh false hv (hf.branchAt (Primrec.const 1)) hn)
    | true =>
      have d := Primrec.eq.comp (hf _ (Primrec.const 0)) (Primrec.const 0)
      have u := ih false hv (hf.branchAt (Primrec.const 0)) hn
      have w := jh true hv (hf.branchAt (Primrec.const 1)) hn
      exact ((impl d u).and (impl d.not w)).of_eq (fun a => by
        by_cases e : f a 0 = 0 <;> simp [test,e])
  | all p ih =>
    cases s with
    | true =>
      have u := Primrec.fst.comp (Primrec.unpair.comp hn)
      exact ih true (hv.cons u) (hf.branchAt u) (Primrec.snd.comp (Primrec.unpair.comp hn))
    | false => exact ih false (hv.cons (hf _ (Primrec.const 0))) (hf.branchAt (Primrec.const 0)) hn

theorem prim_len : Primrec len := Primrec.fst.comp Primrec.unpair

theorem prim_data {x : A → Nat} (h : Primrec x) : Readable (fun a => data (x a)) := by
  intro i l
  have u := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp h))
  exact Primrec.nat_mod.comp (Primrec.fst.comp u)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp l) (Primrec.snd.comp u)))

theorem prim_edge (p : Formula) {x i n : A → Nat} (hx : Primrec x) (hi : Primrec i) (hn : Primrec n) :
    PrimrecPred (fun a => edge p (data (x a)) (i a) (n a)) := by
  have v : EnvPrim (fun _ : A => fun _ => 0) := fun _ => Primrec.const 0
  have posAt {j : A → Nat} (g : Primrec j) : Primrec (fun a => pos (data (x a)) (j a)) :=
    Primrec.fst.comp (Primrec.unpair.comp (prim_data hx _ g))
  have c : Readable (fun a => cell (data (x a)) (i a + 1)) := fun _ g =>
    Primrec.snd.comp (Primrec.unpair.comp ((prim_data hx).branchAt (Primrec.succ.comp hi) _ g))
  exact prim_test p true ((v.cons (posAt hi)).cons (posAt (Primrec.succ.comp hi))) c hn

theorem prim_ok (p : Formula) : PrimrecPred (ok p) := by
  have x : Primrec (fun a : (Nat × Nat) × Nat => a.1.1) := Primrec.fst.comp Primrec.fst
  have i : Primrec (fun a : (Nat × Nat) × Nat => a.1.2) := Primrec.snd.comp Primrec.fst
  have n : Primrec (fun a : (Nat × Nat) × Nat => a.2) := Primrec.snd
  have addr := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.succ.comp i) ((prim_reach p).comp n))
  unfold ok Pass
  apply bounded prim_len
  apply bounded (prim_len.comp Primrec.fst)
  exact impl (Primrec.nat_lt.comp addr (prim_len.comp x)) (prim_edge p x i n)

theorem prim_has (p : Formula) {x i : A → Nat} (a : Primrec x) (b : Primrec i) :
    PrimrecPred (fun t => Has p (x t) (i t)) :=
  ((prim_ok p).comp a).and (Primrec.nat_lt.comp b (prim_len.comp a))

theorem prim_near (p : Formula) {x y i : A → Nat} (a : Primrec x) (b : Primrec y)
    (c : Primrec i) : PrimrecPred (fun t => near p (x t) (y t) (i t)) :=
  (prim_has p a c).and ((prim_has p b c).not.or
    (Primrec.nat_lt.comp (prim_data a _ c) (prim_data b _ c)))

theorem prim_equal (p : Formula) {x y i : A → Nat} (a : Primrec x) (b : Primrec y)
    (c : Primrec i) : PrimrecPred (fun t => equal p (x t) (y t) (i t)) :=
  (iffP (prim_has p a c) (prim_has p b c)).and
    (impl (prim_has p a c) (Primrec.eq.comp (prim_data a _ c) (prim_data b _ c)))

theorem prim_match (p : Formula) {x y k : A → Nat} (a : Primrec x) (b : Primrec y)
    (c : Primrec k) : PrimrecPred (fun t => Match p (x t) (y t) (k t)) := by
  unfold Match
  apply bounded c
  exact prim_equal p (a.comp Primrec.fst) (b.comp Primrec.fst) Primrec.snd

theorem finite_compare (p x y) :
    Before p x y ↔ (∃ i < len x, Match p x y i ∧ near p x y i) ∨
      (Match p x y (max (len x) (len y)) ∧ x < y) := by
  constructor
  · rintro (⟨i,m,r⟩|⟨m,l⟩)
    · exact .inl ⟨i,r.1.2,m,r⟩
    · exact .inr ⟨fun i _ => m i,l⟩
  · rintro (⟨i,_,m,r⟩|⟨m,l⟩)
    · exact .inl ⟨i,m,r⟩
    · refine .inr ⟨fun i => ?_,l⟩
      by_cases h : i < max (len x) (len y)
      · exact m i h
      have no : ¬ Has p x i := fun a => h (a.2.trans_le (le_max_left ..))
      exact ⟨iff_of_false no (fun a => h (a.2.trans_le (le_max_right ..))),
        fun a => (no a).elim⟩

theorem primitive (p : Formula) : PrimrecRel (Before p) := by
  have x : Primrec (fun t : (Nat × Nat) × Nat => t.1.1) := Primrec.fst.comp Primrec.fst
  have y : Primrec (fun t : (Nat × Nat) × Nat => t.1.2) := Primrec.snd.comp Primrec.fst
  have d := (prim_match p x y Primrec.snd).and (prim_near p x y Primrec.snd)
  have u := prim_match p (Primrec.fst (α := Nat) (β := Nat)) Primrec.snd
    (Primrec.nat_max.comp (prim_len.comp Primrec.fst) (prim_len.comp Primrec.snd))
  have g := some_lt (P := fun a : Nat × Nat => fun i => Match p a.1 a.2 i ∧ near p a.1 a.2 i)
    (prim_len.comp Primrec.fst) d
  exact (g.or (u.and (Primrec.nat_lt.comp Primrec.fst Primrec.snd))).of_eq
    (fun a => (finite_compare p a.1 a.2).symm)

end Googology.Z.Table
