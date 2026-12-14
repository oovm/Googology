import GoogologyProofs.Z.Derivation

namespace Googology.Z.Arithmetic
open Z2 Form

theorem Rule.project (a : Rule) (h : a.out.level ≤ 2) : Z2.Proves a.out.erase := by
  cases a with
  | konst => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | spec p t =>
    simp only [out,erase,inst,erase_sub]
    exact .spec _ _
  | setSpec k p i =>
    cases k with
    | zero =>
      simp only [out,erase,instAt,erase_rename]
      exact .setSpec _ _
    | succ k => simp [out,level] at h
  | dist p q =>
    simp only [out,erase,shift,erase_sub]
    exact .dist _ _
  | setDist k p q =>
    cases k with
    | zero =>
      simp only [out,erase,liftAt,erase_rename]
      exact .setDist _ _
    | succ k => simp [out,level] at h
  | refl => exact .refl _
  | replace p a b =>
    simp only [out,erase,inst,erase_sub]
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
    simp only [out,inductionF,erase,inst,erase_sub]
    exact .induction p.erase
  | comprehension k p =>
    cases k with
    | zero =>
      simp only [out,collect,existsS,iffF,both,neg,erase,liftAt,erase_rename]
      exact .collect p.erase
    | succ k => simp [out,collect,existsS,neg,level] at h

theorem Deriv.project {p} (d : Deriv p) (h : d.cost ≤ 2) : Z2.Proves p.erase := by
  induction d with
  | ax a => exact a.project h
  | mp _ _ ih jh =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    exact .mp (ih l) (jh r)
  | gen _ ih => exact .gen (ih h)
  | setGen k _ ih =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    have e : k = 0 := by omega
    subst k; exact .setGen (ih r)

private theorem embed_ax {p : Formula} (a : Rule) (e : include₂ p = a.out) :
    Provable 2 (include₂ p) := by
  have bound := include_level p
  rw [e] at bound ⊢
  exact ⟨.ax a,bound⟩

private theorem rename_at (p : Formula) (f : Nat → Nat) :
    include₂ (p.rename f) = (include₂ p).rename (changeAt 0 f) :=
  include_rename p (changeAt 0 f)

theorem embed {p : Formula} (h : Z2.Proves p) : Provable 2 (include₂ p) := by
  induction h with
  | k p q => exact embed_ax (.konst (include₂ p) (include₂ q)) rfl
  | s p q r => exact embed_ax (.s (include₂ p) (include₂ q) (include₂ r)) rfl
  | dne p => exact embed_ax (.dne (include₂ p)) rfl
  | mp _ _ ih jh =>
    obtain ⟨a,l⟩ := ih
    obtain ⟨b,r⟩ := jh
    exact ⟨.mp a b,max_le l r⟩
  | gen _ ih =>
    obtain ⟨a,l⟩ := ih
    exact ⟨.gen a,l⟩
  | setGen _ ih =>
    obtain ⟨a,l⟩ := ih
    exact ⟨.setGen 0 a,max_le le_rfl l⟩
  | spec p t =>
    apply embed_ax (.spec (include₂ p) t)
    simp only [include₂,Formula.inst,include_sub]; rfl
  | setSpec p i =>
    apply embed_ax (.setSpec 0 (include₂ p) i)
    simp only [include₂,Formula.instSet,rename_at]; rfl
  | dist p q =>
    apply embed_ax (.dist (include₂ p) (include₂ q))
    simp only [include₂,Formula.shift,include_sub]; rfl
  | setDist p q =>
    apply embed_ax (.setDist 0 (include₂ p) (include₂ q))
    simp only [include₂,Formula.shiftSet,rename_at]; rfl
  | refl t => exact embed_ax (.refl t) rfl
  | replace p a b =>
    apply embed_ax (.replace (include₂ p) a b)
    simp only [include₂,Formula.inst,include_sub]; rfl
  | nonzero a => exact embed_ax (.nonzero a) rfl
  | injective a b => exact embed_ax (.injective a b) rfl
  | addZero a => exact embed_ax (.addZero a) rfl
  | addSucc a b => exact embed_ax (.addSucc a b) rfl
  | mulZero a => exact embed_ax (.mulZero a) rfl
  | mulSucc a b => exact embed_ax (.mulSucc a b) rfl
  | ltZero a => exact embed_ax (.ltZero a) rfl
  | ltSucc a b => exact embed_ax (.ltSucc a b) rfl
  | induction p =>
    apply embed_ax (.induction (include₂ p))
    simp only [Z2.inductionF,include₂,Formula.inst,include_sub]; rfl
  | collect p =>
    apply embed_ax (.comprehension 0 (include₂ p))
    simp only [Z2.comprehension,Formula.someS,Formula.iffF,Formula.both,Formula.neg,
      include₂,Formula.shiftSet,rename_at]; rfl

theorem second_order (p : Formula) : Provable 2 (include₂ p) ↔ Z2.Proves p := by
  refine ⟨?_,embed⟩
  rintro ⟨d,l⟩
  simpa using d.project l

/-- The open predicate parameter is available already in first-order
    induction. Binding it requires one more sort. -/
def inductionOn (p : Formula) := Formula.imp (Z2.progressive p) (Formula.all Z2.excluded)

theorem rename_arith {p : Formula} {n} (a : Formula.arithmetic n p) (f : Nat → Nat) :
    p.rename f = p := by
  induction p generalizing n with
  | bot | eq | lt => rfl
  | mem | sets => cases a
  | imp p q ih jh => rw [Formula.rename,ih a.1,jh a.2]
  | all p ih => rw [Formula.rename,ih a]

theorem open_iff {p : Formula} (a : Formula.arithmetic 2 p) :
    Provable 2 (include₂ (inductionOn p)) ↔ Z2.Proves (Z2.least p) := by
  rw [second_order]
  refine ⟨fun h => .setGen h,fun h => ?_⟩
  have d : Z2.Proves ((inductionOn p).instSet 0) :=
    .mp (.setSpec (inductionOn p) 0) h
  simpa only [inductionOn,Formula.instSet,Z2.progressive,Z2.smaller,Z2.excluded,
    Formula.neg,Formula.rename,rename_arith a,push] using d

end Googology.Z.Arithmetic
