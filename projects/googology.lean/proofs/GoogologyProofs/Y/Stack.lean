import GoogologyProofs.Y.Sum

namespace Googology.Y.Zero
open BM4

abbrev ht (s : Tape) (i : ℕ) := (cell s i).height
abbrev par (s : Tape) (i r : ℕ) := (cell s i).parent r

def candidate (s : Tape) (i : ℕ) : ℕ → ℕ
  | 0 => i - 1
  | r+1 => par s i r

/-- Comparison certificate for the search stack. To get from a to a
sibling of i, skip zero or more parents and compare the next differences. -/
inductive Above (s : Tape) : ℕ → ℕ → ℕ → Prop where
  | top {r i a} : ht s i ≤ r → Above s r i a
  | peer {r i a} : r < ht s i → r < ht s a → par s i r = par s a r →
      Above s (r+1) i a → Above s r i a
  | skip {r i a} : r < ht s a → Above s r i (par s a r) → Above s r i a

def Stacked (s : Tape) : Prop :=
  ∀ i, i < s.length → ∀ r, r < ht s i →
    candidate s i r = par s i r ∨ Above s r i (candidate s i r)

def Edge (s : Tape) (r p a : ℕ) := r < ht s a ∧ p = par s a r
abbrev Chain (s : Tape) (r : ℕ) := Relation.ReflTransGen (Edge s r)

variable {s t : Tape} {r i a b : ℕ}

theorem Above.le {f} (m : Marked s f) (v : Above s r i a)
    (hi : i < s.length) (ha : a < s.length) : read s i r ≤ read s a r := by
  induction v with
  | top endRow =>
    rw [past endRow]
    exact positive _ _ _
  | @peer r i a l u e _ ih =>
    rw [active m hi l,active m ha u]
    exact Nat.add_le_add (ih hi ha) (congrArg (fun j => read s j r) e).le
  | @skip r i a u _ ih =>
    rw [active m ha u]
    exact (ih hi ((m.back a ha r u).1.trans ha)).trans (Nat.le_add_left _ _)

theorem Above.chain (v : Above s r i a) (live : r < ht s i) :
    Chain s r (par s i r) a := by
  induction v with
  | top h => omega
  | peer _ u e _ _ => exact .single ⟨u,e⟩
  | skip u _ ih => exact (ih live).tail ⟨u,rfl⟩

theorem Above.extend (v : Above s r i a) (p : Chain s r a b) : Above s r i b := by
  induction p with
  | refl => exact v
  | tail _ e ih =>
    obtain ⟨u,rfl⟩ := e
    exact .skip u ih

theorem Chain.le {f} (m : Marked s f) (p : Chain s r a b) (hb : b < s.length) : a ≤ b := by
  induction p with
  | refl => exact le_rfl
  | @tail x y _ e ih =>
    obtain ⟨u,rfl⟩ := e
    have lt := (m.back y hb r u).1
    exact (ih (lt.trans hb)).trans lt.le

theorem Stacked.down (h : Stacked s)
    (hi : i < s.length) (u : r < ht s i) :
    Chain s r (par s i r) (candidate s i r) := by
  rcases h i hi r u with e | v
  · rw [e]
  · exact v.chain u

theorem Stacked.lower {f} (m : Marked s f) (h : Stacked s) (p : Chain s (r+1) a b)
    (hb : b < s.length) : Chain s r a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind y ih =>
    rcases p.cases_tail with rfl | ⟨x,pre,u,rfl⟩
    · exact .refl
    have up : r < ht s y := by omega
    have step : Chain s (r+1) (par s y (r+1)) (par s y r) := h.down hb u
    have mid := (m.back y hb r up).1
    have small := (m.back y hb (r+1) u).1
    have next := ih _ mid step (mid.trans hb)
    exact ((ih _ small pre (small.trans hb)).trans next).tail ⟨up,rfl⟩

theorem Stacked.below {f} (m : Marked s f) (h : Stacked s) {k}
    (hi : i < s.length) (u : k < ht s i) (le : r ≤ k) : Chain s r (par s i k) i := by
  induction le using Nat.decreasingInduction with
  | self => exact .single ⟨u,rfl⟩
  | of_succ _ _ ih => exact h.lower m ih hi

/-- Transfer a stack certificate when the source and target columns agree
above a given row. Only active fields on the right are observed. -/
theorem Above.transfer {f} (m : Marked s f) (v : Above s r i a) {i' a' : ℕ}
    (ha : a < s.length)
    (left : ∀ l, r ≤ l → (l < ht s i ↔ l < ht t i') ∧
      (l < ht s i → par s i l = par t i' l))
    (right : ∀ j, j < a → cell t j = cell s j)
    (atA : ∀ l, r ≤ l → l < ht s a → l < ht t a' ∧ par s a l = par t a' l) :
    Above t r i' a' := by
  induction v generalizing a' with
  | top z => exact .top (le_of_not_gt fun g => (not_lt.mpr z) ((left _ le_rfl).1.mpr g))
  | peer u w e _ ih =>
    obtain ⟨z,q⟩ := atA _ le_rfl w
    exact .peer ((left _ le_rfl).1.mp u) z (((left _ le_rfl).2 u).symm.trans (e.trans q))
      (ih ha (fun l h => left l (by omega)) right (fun l h => atA l (by omega)))
  | @skip r i a w _ ih =>
    obtain ⟨z,q⟩ := atA _ le_rfl w
    have b : par s a r < a := (m.back a ha r w).1
    apply Above.skip z
    rw [← q]
    apply ih (b.trans ha) left (fun j hj => right j (hj.trans b))
    simp only [ht,par,right _ b]
    exact fun _ _ hl => ⟨hl,trivial⟩

theorem Stacked.keep {f} (m : Marked s f) (h : Stacked s)
    (hi : i < s.length) (eq : ∀ j, j ≤ i → cell t j = cell s j)
    (u : r < ht t i) : candidate t i r = par t i r ∨ Above t r i (candidate t i r) := by
  have e : candidate t i r = candidate s i r := by cases r <;> simp [candidate,par,eq i le_rfl]
  have old : r < ht s i := by simpa only [ht,eq i le_rfl] using u
  have lo : candidate s i r ≤ i := by
    cases r with
    | zero => simp [candidate]
    | succ r => exact (m.back i hi r (by unfold ht at old;omega)).1.le
  rw [e]
  rcases h i hi r old with g | v
  · left;simpa only [par,eq i le_rfl] using g
  · right
    apply v.transfer m (lo.trans_lt hi) _ (fun j hj => eq j (hj.le.trans lo))
    · simp only [ht,par,eq _ lo]
      exact fun _ _ hl => ⟨hl,trivial⟩
    · simp [ht,par,eq _ le_rfl]

theorem seed_stacked (h : ℕ) : Stacked (seed h) := by
  intro i hi r u
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (Nat.not_lt_zero _ u).elim
  · left;cases r <;> rfl

end Googology.Y.Zero
