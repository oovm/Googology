import GoogologyProofs.Z.ImageFormula

namespace Googology.Z.Table
open Z2 Formula Induct Arithmetic

/-- Discharge the induction assumption before embedding the implication
    in a higher-order proof. No reflection principle is involved. -/
theorem specialize_induction {p : Formula} (a : arithmetic 2 p) (b : Formula) :
    Proves (imp (least p) (imp (stepF p b) (all b))) := by
  apply From.close
  apply From.discharge
  apply From.discharge
  apply From.useSet (.known (.collect (neg b)))
  have same : (least p).shiftSet = least p := by
    simp only [least,progressive,smaller,excluded,neg,Formula.shiftSet,rename,
      Formula.rename_arith a]
    rfl
  simp only [List.map_cons,List.map_nil,same]
  let Γ := [linkF b,(stepF p b).shiftSet,least p]
  have old : From Γ (least p) := .hyp (by simp [Γ])
  have use := From.mp (.known (.setSpec (imp (progressive p) (all excluded)) 0)) old
  simp only [instSet,progressive,smaller,rename,Formula.rename_arith a] at use
  have actual : From Γ (imp (progressive p) (all excluded)) := use
  have rule : From Γ (progressive p) := by
    have closed := From.close (From.discharge (From.discharge (Induct.transfer (b := b) a)))
    exact .mp (.mp (.known closed) (.hyp (by simp [Γ]))) (.hyp (by simp [Γ]))
  have gone := From.mp actual rule
  suffices From Γ (all b.shiftSet) from this
  have h : From ((all excluded) :: Γ) (all b.shiftSet) := by
    apply From.gen
    have conn : From (((all excluded) :: Γ).map Formula.shift) (linkF b).shift :=
      .hyp (List.mem_map_of_mem (by simp [Γ]))
    have cur : From (((all excluded) :: Γ).map Formula.shift)
        (iffF (mem (.var 0) 0) (neg b.shiftSet)) := From.openAll conn
    have e : From (((all excluded) :: Γ).map Formula.shift) (all excluded) :=
      .hyp List.mem_cons_self
    apply From.mp (.known (.dne _))
    apply From.discharge
    exact .mp (e.specialize (.var 0)).add (.mp (From.right cur).add (.hyp List.mem_cons_self))
  exact .mp (From.discharge h) gone

def descentF (p q r : Formula) := imp (progressive q) (stepF p (neg r))
def inhabitedF (q r : Formula) := imp (progressive q) (imp (all (neg r)) (all excluded))

theorem combine {p q r : Formula} (a : arithmetic 2 p)
    (d : Proves (descentF p q r)) (i : Proves (inhabitedF q r)) :
    Proves (imp (least p) (Arithmetic.inductionOn q)) := by
  apply From.close
  apply From.discharge
  apply From.discharge
  let Γ := [progressive q,least p]
  have h : From Γ (progressive q) := .hyp List.mem_cons_self
  have l : From Γ (least p) := .hyp (by simp [Γ])
  have allGone := From.mp (From.mp (.known (specialize_induction a (neg r))) l)
    (From.mp (.known d) h)
  exact .mp (.mp (.known i) h) allGone

theorem lift_proof {n : Nat} (l : 2 ≤ n) {p q r : Formula} (a : arithmetic 2 p)
    (d : Proves (descentF p q r)) (i : Proves (inhabitedF q r))
    (h : Provable n (Form.include₂ (Arithmetic.inductionOn p))) :
    Provable n (Form.include₂ (Arithmetic.inductionOn q)) := by
  obtain ⟨u,e⟩ := (Arithmetic.embed (combine a d i)).weaken l
  obtain ⟨t,f⟩ := h
  exact ⟨.mp u (.setGen 0 t),max_le e (max_le l f)⟩

theorem open_below_iff {p q} (b : arithmetic 2 q) (e : rel q = Before p) (env S) :
    holds env S (progressive q) ↔ OpenBelow p (S 0) := by
  change (∀ x, (∀ y, holds (push y (push x env)) S q → ¬ S 0 y) → ¬ S 0 x) ↔ _
  simp only [rel_iff b,e,OpenBelow]
  constructor
  · intro d x h
    by_contra no
    exact d x (fun y l u => no ⟨y,u,l⟩) h
  · intro d x h u
    obtain ⟨y,g,l⟩ := d x u
    exact h y l g

theorem image_laws {p q r} (a : arithmetic 2 p) (b : arithmetic 2 q) (e : rel q = Before p)
    (h : ∀ v S, holds v S r ↔ Image p (S 0) (v 0)) (env S) :
    holds env S (descentF p q r) ∧ holds env S (inhabitedF q r) := by
  constructor
  · intro prog x prev claim
    have d := (open_below_iff b e _ _).mp prog
    obtain ⟨y,u,g⟩ := image_down a d x ((h _ _).mp claim)
    have k := prev y ((rel_iff a _ _ _ _).mpr g)
    apply k
    rw [holds_sub]
    exact (h _ _).mpr u
  · intro prog no x hx
    obtain ⟨y,u⟩ := image_nonempty ⟨x,hx⟩ ((open_below_iff b e _ _).mp prog)
    exact no y ((h _ _).mpr u)

end Googology.Z.Table
