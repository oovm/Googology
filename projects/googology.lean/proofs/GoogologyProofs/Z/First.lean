import GoogologyProofs.Z.SecondOrder
import GoogologyProofs.Z2.Fragment
import GoogologyProofs.Z2.Induct

namespace Googology.Z.First
open Z2 Formula Extend Induct Arithmetic

/-- Number logic with predicate parameters. There is no rule for binding a
    predicate. When compiling open schemata, unused set binders go to ⊥. -/
inductive Proof : Formula → Prop where
  | k (p q) : Proof (imp p (imp q p))
  | s (p q r) : Proof (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | dne (p) : Proof (imp (neg (neg p)) p)
  | mp {p q} : Proof (imp p q) → Proof p → Proof q
  | gen {p} : Proof p → Proof (all p)
  | spec (p t) : Proof (imp (all p) (inst p t))
  | dist (p q) : Proof (imp (all (imp p.shift q)) (imp p (all q)))
  | refl (t) : Proof (eq t t)
  | replace (p a b) : Proof (imp (eq a b) (imp (inst p a) (inst p b)))
  | nonzero (a) : Proof (neg (eq (.succ a) .zero))
  | injective (a b) : Proof (imp (eq (.succ a) (.succ b)) (eq a b))
  | addZero (a) : Proof (eq (.add a .zero) a)
  | addSucc (a b) : Proof (eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZero (a) : Proof (eq (.mul a .zero) .zero)
  | mulSucc (a b) : Proof (eq (.mul a (.succ b)) (.add (.mul a b) a))
  | ltZero (a) : Proof (neg (lt a .zero))
  | ltSucc (a b) : Proof (iffF (lt a (.succ b)) (imp (neg (lt a b)) (eq a b)))
  | induction (p) : Proof (inductionF p)

theorem Proof.forget {p} (d : Proof p) : Z2.Proves p := by
  induction d with
  | k => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | mp _ _ l r => exact .mp l r
  | gen _ ih => exact .gen ih
  | spec => exact .spec _ _
  | dist => exact .dist _ _
  | refl => exact .refl _
  | replace => exact .replace _ _ _
  | nonzero => exact .nonzero _
  | injective => exact .injective _ _
  | addZero => exact .addZero _
  | addSucc => exact .addSucc _ _
  | mulZero => exact .mulZero _
  | mulSucc => exact .mulSucc _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | induction => exact .induction _

def flat : Formula → Formula
  | .bot => .bot
  | .eq x y => .eq x y
  | .lt x y => .lt x y
  | .mem x i => .mem x i
  | .imp p q => .imp (flat p) (flat q)
  | .all p => .all (flat p)
  | .sets _ => .bot

theorem flat_sub (p : Formula) (σ) : flat (p.sub σ) = (flat p).sub σ := by
  induction p generalizing σ <;> simp_all [sub,flat]

theorem flat_id {p : Formula} (a : firstOrder p) : flat p = p := by
  induction p <;> simp_all [flat,firstOrder]

theorem flat_level (p : Formula) : (Form.include₂ (flat p)).level ≤ 1 := by
  induction p <;> simp_all [flat,Form.include₂,Form.level]

section
open Arithmetic.Form

theorem project_rule (a : Rule) (h : a.out.level ≤ 1) : Proof a.out.erase := by
  cases a with
  | konst => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | spec p t =>
    simp only [Rule.out,erase,Form.inst,erase_sub]
    exact .spec _ _
  | setSpec => simp [Rule.out,level] at h
  | dist p q =>
    simp only [Rule.out,erase,Form.shift,erase_sub]
    exact .dist _ _
  | setDist => simp [Rule.out,level] at h
  | refl => exact .refl _
  | replace p a b =>
    simp only [Rule.out,erase,Form.inst,erase_sub]
    exact .replace p.erase a b
  | nonzero => exact .nonzero _
  | injective => exact .injective _ _
  | addZero => exact .addZero _
  | addSucc => exact .addSucc _ _
  | mulZero => exact .mulZero _
  | mulSucc => exact .mulSucc _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | induction p =>
    simp only [Rule.out,Arithmetic.inductionF,erase,Form.inst,erase_sub]
    exact .induction p.erase
  | comprehension k p => cases k <;> simp [Rule.out,Arithmetic.collect,existsS,Form.neg,level] at h

theorem project_tree {p} (d : Deriv p) (h : d.cost ≤ 1) : Proof p.erase := by
  induction d with
  | ax a => exact project_rule a h
  | mp _ _ ih jh =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    exact .mp (ih l) (jh r)
  | gen _ ih => exact .gen (ih h)
  | setGen k _ _ => simp [Deriv.cost] at h

end

section
open Arithmetic.Form

private theorem embed_ax {p : Formula} (a : Rule) (e : include₂ (flat p) = a.out) :
    Provable 1 (include₂ (flat p)) := by
  have bound := flat_level p
  rw [e] at bound ⊢
  exact ⟨.ax a,bound⟩

theorem compile {p : Formula} (h : Proof p) : Provable 1 (include₂ (flat p)) := by
  induction h with
  | k p q => exact embed_ax (.konst (include₂ (flat p)) (include₂ (flat q))) rfl
  | s p q r => exact embed_ax (.s (include₂ (flat p)) (include₂ (flat q)) (include₂ (flat r))) rfl
  | dne p => exact embed_ax (.dne (include₂ (flat p))) rfl
  | mp _ _ ih jh =>
    obtain ⟨a,l⟩ := ih
    obtain ⟨b,r⟩ := jh
    exact ⟨.mp a b,max_le l r⟩
  | gen _ ih =>
    obtain ⟨a,l⟩ := ih
    exact ⟨.gen a,l⟩
  | spec p t =>
    apply embed_ax (.spec (include₂ (flat p)) t)
    simp only [include₂,Formula.inst,flat,flat_sub,include_sub]; rfl
  | dist p q =>
    apply embed_ax (.dist (include₂ (flat p)) (include₂ (flat q)))
    simp only [include₂,Formula.shift,flat,flat_sub,include_sub]; rfl
  | refl t => exact embed_ax (.refl t) rfl
  | replace p a b =>
    apply embed_ax (.replace (include₂ (flat p)) a b)
    simp only [include₂,Formula.inst,flat,flat_sub,include_sub]; rfl
  | nonzero a => exact embed_ax (.nonzero a) rfl
  | injective a b => exact embed_ax (.injective a b) rfl
  | addZero a => exact embed_ax (.addZero a) rfl
  | addSucc a b => exact embed_ax (.addSucc a b) rfl
  | mulZero a => exact embed_ax (.mulZero a) rfl
  | mulSucc a b => exact embed_ax (.mulSucc a b) rfl
  | ltZero a => exact embed_ax (.ltZero a) rfl
  | ltSucc a b => exact embed_ax (.ltSucc a b) rfl
  | induction p =>
    apply embed_ax (.induction (include₂ (flat p)))
    simp only [Z2.inductionF,include₂,Formula.inst,flat,flat_sub,include_sub]; rfl

end

theorem first_order {p : Formula} (a : firstOrder p) :
    Provable 1 (Form.include₂ p) ↔ Proof p := by
  constructor
  · rintro ⟨d,l⟩
    simpa using project_tree d l
  · intro d
    simpa only [flat_id a] using compile d

theorem open_body {p : Formula} (a : arithmetic 2 p) :
    firstOrder (Arithmetic.inductionOn p) := by
  simp only [Arithmetic.inductionOn,progressive,smaller,excluded,neg,firstOrder,
    Formula.open_arithmetic a, and_self]

abbrev TI (p : Formula) := Proof (Arithmetic.inductionOn p)

theorem induction_iff {p : Formula} (a : arithmetic 2 p) :
    Provable 1 (Form.include₂ (Arithmetic.inductionOn p)) ↔ TI p :=
  first_order (open_body a)

/-- A temporary assumption list. Discharge compiles back to K, S and MP. -/
inductive Ctx (Γ : List Formula) : Formula → Prop where
  | known {p} : Proof p → Ctx Γ p
  | hyp {p} : p ∈ Γ → Ctx Γ p
  | mp {p q} : Ctx Γ (imp p q) → Ctx Γ p → Ctx Γ q

namespace Ctx
variable {Γ : List Formula} {p q r : Formula}

theorem weaken (h : Ctx Γ p) (q : Formula) : Ctx Γ (imp q p) :=
  .mp (.known (.k p q)) h

theorem ident (p : Formula) : Proof (imp p p) :=
  .mp (.mp (.s p (imp p p) p) (.k p (imp p p))) (.k p p)

theorem discharge (h : Ctx (p :: Γ) q) : Ctx Γ (imp p q) := by
  induction h with
  | known d => exact (known d).weaken _
  | hyp m =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact known (ident _)
    · exact (hyp tail).weaken _
  | mp _ _ ih jh => exact .mp (.mp (.known (.s _ _ _)) ih) jh

theorem close (h : Ctx [] p) : Proof p := by
  induction h with
  | known d => exact d
  | hyp m => simp at m
  | mp _ _ ih jh => exact .mp ih jh

theorem add {s : Formula} (g : Ctx Γ p) : Ctx (s :: Γ) p := by
  induction g with
  | known d => exact .known d
  | hyp m => exact .hyp (List.mem_cons_of_mem _ m)
  | mp _ _ l r => exact .mp l r

theorem gen (h : Ctx (Γ.map Formula.shift) p) : Ctx Γ (all p) := by
  induction Γ generalizing p with
  | nil => exact .known (.gen (close h))
  | cons a Γ ih =>
    have f := ih (p := imp a.shift p) (discharge h)
    have b : Ctx Γ (imp a (all p)) := .mp (.known (.dist _ _)) f
    exact .mp b.add (.hyp (by simp))

theorem specialize (h : Ctx Γ (all p)) (t : Term) : Ctx Γ (p.inst t) :=
  .mp (.known (.spec p t)) h

theorem absurd (h : Ctx Γ bot) : Ctx Γ p :=
  .mp (.known (.dne p)) (h.weaken (neg p))

theorem left (h : Ctx Γ (both p q)) : Ctx Γ p := by
  apply Ctx.mp (.known (.dne p))
  apply discharge
  apply Ctx.mp h.add
  apply discharge
  apply discharge
  exact .mp (.hyp (p := neg p) (by simp)) (.hyp (by simp))

theorem right (h : Ctx Γ (both p q)) : Ctx Γ q := by
  apply Ctx.mp (.known (.dne q))
  apply discharge
  apply Ctx.mp h.add
  exact (hyp (by simp : neg q ∈ neg q :: Γ)).weaken _

theorem move {a b : Term} {i} (e : Ctx Γ (.eq a b)) (m : Ctx Γ (.mem a i)) :
    Ctx Γ (.mem b i) := .mp (.mp (.known (.replace (.mem (.var 0) i) a b)) e) m

end Ctx
theorem Ctx.join {Γ : List Formula} {p q} (h : Ctx Γ p) (k : Ctx Γ q) :
    Ctx Γ (both p q) := by
  apply Ctx.discharge
  exact .mp (.mp (.hyp List.mem_cons_self) h.add) k.add

theorem Ctx.openAll {Γ : List Formula} {f : Formula} (h : Ctx Γ (all f).shift) :
    Ctx Γ f := by
  have d : Ctx Γ ((f.sub (Term.up (fun i => v (i+1)))).inst (v 0)) := h.specialize (v 0)
  rw [sub_first,show push (v 0) (fun i => v (i+1)) = Term.var by funext i;cases i <;> rfl,sub_id] at d
  exact d

theorem Ctx.useN {Γ : List Formula} {f g : Formula} (h : Ctx Γ (someN f))
    (k : Ctx (f :: Γ.map Formula.shift) g.shift) : Ctx Γ g := by
  apply Ctx.mp (.known (.dne g))
  apply Ctx.discharge
  apply Ctx.mp h.add
  apply Ctx.gen
  apply Ctx.discharge
  have u : Ctx (f :: (neg g).shift :: Γ.map Formula.shift) g.shift :=
    (Ctx.discharge k).add.add.mp (.hyp List.mem_cons_self)
  exact .mp (.hyp (p := (neg g).shift) (by simp)) u

theorem Ctx.byCases {Γ : List Formula} {f g : Formula}
    (h : Ctx (f :: Γ) g) (k : Ctx (neg f :: Γ) g) : Ctx Γ g := by
  apply Ctx.mp (.known (.dne g))
  apply Ctx.discharge
  have no : Ctx (neg g :: Γ) (neg f) := by
    apply Ctx.discharge
    exact .mp (.hyp (p := neg g) (by simp))
      (.mp (Ctx.discharge h).add.add (.hyp List.mem_cons_self))
  exact .mp (.hyp List.mem_cons_self) (.mp (Ctx.discharge k).add no)


namespace Number

private def P := progressive natural
private def L := smaller natural

theorem base : Proof (L.inst .zero) := by
  change Proof (all (imp (lt (.var 0) .zero) excluded))
  apply Proof.gen
  apply Ctx.close
  apply Ctx.discharge
  exact Ctx.absurd (.mp (.known (.ltZero (.var 0))) (.hyp (by simp)))

theorem advance :
    Proof (imp P (all (imp L (L.sub (push (.succ (.var 0)) (fun i => .var (i+1)))))) ) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.gen
  change Ctx [L.shift,P] (imp (lt (.var 0) (.succ (.var 1))) excluded)
  apply Ctx.discharge
  let y := Term.var 0
  let x := Term.var 1
  let Γ := [lt y (.succ x),L.shift,P]
  have smallerX : Ctx Γ L.shift := .hyp (by simp [Γ])
  have ind : Ctx Γ P := .hyp (by simp [Γ])
  have mid : Ctx Γ (imp L.shift (neg (mem x 0))) := ind.specialize x
  have nx := Ctx.mp mid smallerX
  have l : Ctx Γ (lt y (.succ x)) := .hyp (by simp [Γ])
  have casesLt : Ctx Γ (imp (neg (lt y x)) (eq y x)) :=
    .mp (Ctx.left (.known (.ltSucc y x))) l
  have no : Ctx Γ (imp (mem y 0) (neg (lt y x))) := by
    apply Ctx.discharge
    apply Ctx.discharge
    have below : Ctx (lt y x :: mem y 0 :: Γ) (lt y x) := .hyp (by simp)
    have use : Ctx (lt y x :: mem y 0 :: Γ) L.shift := .hyp (by simp [Γ])
    have hy : Ctx (lt y x :: mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp (.mp (use.specialize y) below) hy
  have transport : Ctx Γ (imp (eq y x) (imp (mem y 0) (mem x 0))) :=
    .known (.replace (.mem (.var 0) 0) y x)
  have result : Ctx Γ (neg (mem y 0)) := by
    apply Ctx.discharge
    have hy : Ctx (mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp nx.add (.mp (.mp transport.add (.mp casesLt.add (.mp no.add hy))) hy)
  exact result

theorem natural_ti : TI natural := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  have p : Ctx [P] P := .hyp (by simp)
  have ind : Ctx [P] (all L) :=
    .mp (.known (.mp (.induction L) base)) (.mp (.known advance) p)
  have step : Ctx [P] (imp L excluded) := p.specialize (.var 0)
  exact .mp step (ind.specialize (.var 0))

end Number

end Googology.Z.First
