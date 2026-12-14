import GoogologyProofs.Z.Sorts

namespace Googology.Z.Sorts
open Z2 Arithmetic Form

variable {L : Language}

theorem bound_lang {p : Form} (h : InLang L p) {n : Nat} (b : ∀ k, L k → k ≤ n) :
    p.level ≤ n+2 := by
  induction p with
  | member k i j => exact Nat.add_le_add_right (b _ h.2) 2
  | imp p q ih jh => exact max_le (ih h.1) (jh h.2)
  | all p ih => exact ih h
  | sets k p ih => exact max_le (Nat.add_le_add_right (b k h.1) 2) (ih h.2)
  | _ => simp [level]

def Compiled (L : Language) (p : Form) :=
  ∃ d : Deriv p, ∀ n, (∀ k, L k → k ≤ n) → d.cost ≤ n+2

theorem compile {p : Form} (d : Proves L p) : Compiled L p := by
  induction d
  case mp ih jh =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,g⟩ := jh
    exact ⟨.mp x y,fun n b => max_le (h n b) (g n b)⟩
  case gen ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨.gen x,h⟩
  case setGen h _ ih =>
    obtain ⟨x,g⟩ := ih
    exact ⟨.setGen _ x,fun n b => max_le (Nat.add_le_add_right (b _ h) 2) (g n b)⟩
  case' k => refine ⟨.ax (.konst _ _),?_⟩
  case' s => refine ⟨.ax (.s _ _ _),?_⟩
  case' dne => refine ⟨.ax (.dne _),?_⟩
  case' spec => refine ⟨.ax (.spec _ _),?_⟩
  case' setSpec => refine ⟨.ax (.setSpec _ _ _),?_⟩
  case' dist => refine ⟨.ax (.dist _ _),?_⟩
  case' setDist => refine ⟨.ax (.setDist _ _ _),?_⟩
  case' refl => refine ⟨.ax (.refl _),?_⟩
  case' replace p a b _ => refine ⟨.ax (.replace p a b),?_⟩
  case' nonzero => refine ⟨.ax (.nonzero _),?_⟩
  case' injective => refine ⟨.ax (.injective _ _),?_⟩
  case' addZero => refine ⟨.ax (.addZero _),?_⟩
  case' addSucc => refine ⟨.ax (.addSucc _ _),?_⟩
  case' mulZero => refine ⟨.ax (.mulZero _),?_⟩
  case' mulSucc => refine ⟨.ax (.mulSucc _ _),?_⟩
  case' ltZero => refine ⟨.ax (.ltZero _),?_⟩
  case' ltSucc => refine ⟨.ax (.ltSucc _ _),?_⟩
  case' induction p _ => refine ⟨.ax (.induction p),?_⟩
  case' comprehend k p h _ => refine ⟨.ax (.comprehension k p),?_⟩; cases k
  all_goals
    intro n b
    try have hk := b _ (by assumption)
    simp only [Deriv.cost,Rule.out,level,Form.neg,Form.inst,Form.shift,Form.instAt,Form.liftAt,
      level_sub,level_rename,Arithmetic.inductionF,collect,existsS,Form.iffF,Form.both,max_le_iff]
    repeat' apply And.intro
    all_goals first | exact bound_lang (by assumption) b | exact Nat.add_le_add_right (b _ (by assumption)) 2 | omega

theorem finite_iff (n : Nat) (p : Form) : Proves (finite n) p ↔ Provable (n+2) p := by
  refine ⟨fun d => ?_,project n⟩
  obtain ⟨a,h⟩ := compile d
  exact ⟨a,h n (fun _ e => e)⟩

theorem forget {p : Form} (d : Proves L p) : Proves unrestricted p := by
  induction d with
  | k => exact .k (in_all _) (in_all _)
  | s => exact .s (in_all _) (in_all _) (in_all _)
  | dne => exact .dne (in_all _)
  | mp _ _ l r => exact .mp l r
  | gen _ ih => exact .gen ih
  | setGen _ _ ih => exact .setGen trivial ih
  | spec => exact .spec _ (in_all _)
  | setSpec => exact .setSpec _ trivial (in_all _)
  | dist => exact .dist (in_all _) (in_all _)
  | setDist => exact .setDist trivial (in_all _) (in_all _)
  | refl => exact .refl _
  | @replace p a b _ => exact .replace (p := p) a b (in_all p)
  | nonzero => exact .nonzero _
  | injective => exact .injective _ _
  | addZero => exact .addZero _
  | addSucc => exact .addSucc _ _
  | mulZero => exact .mulZero _
  | mulSucc => exact .mulSucc _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | induction => exact .induction (in_all _)
  | @comprehend k p _ _ => exact .comprehend (k := k) trivial (in_all p)

theorem compact (p : Form) :
    Proves unrestricted p ↔ ∃ n, Proves (finite n) p := by
  constructor
  · intro h
    obtain ⟨d,_⟩ := compile h
    exact ⟨d.cost,project _ ⟨d,Nat.le_add_right _ _⟩⟩
  · rintro ⟨_,h⟩
    exact forget h

end Googology.Z.Sorts
