import GoogologyProofs.Y.One.TrackContext

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon

abbrev Pred := Word → Prop
def Stable (P : Pred) (v : Word) := ∀ p, P p → P (p ++ v)
def lift (t : ℕ) (P : Pred) (w : Word) := Positive w ∧ Stable P (wrap t w)

/-- A test inserts a word into a context. The condition on the last gap
can be forgotten when composing, but is essential for local expansion. -/
structure Tests (t : ℕ) (R P : Pred) (last : ℕ → Prop) : Prop where
  positive : ∀ {w}, P w → Positive w
  check : ∀ {w}, Positive w →
    (∀ r b f, Ctx t r b f → last b → (∀ x, P x → R (f x)) → R (f w)) → P w

def Ready (t : ℕ) (R P : Pred) := Tests t R P (· = t) ∧ Stable P [1]

def Core : ℕ → Pred
  | 0 => Scope.Ranked
  | i+1 => fun w => Positive w ∧ ∀ P, Ready (i+2) (Core i) P → Stable P (wrap (i+3) w)

abbrev Model (i : ℕ) (P : Pred) := Tests (i+2) (Core i) P (fun _ => True)
abbrev Good (i : ℕ) (P : Pred) := Ready (i+2) (Core i) P

variable {P R : Pred} {i t c r b s l : ℕ} {f g : Word → Word} {w v p : Word}
  {cond : ℕ → Prop}

theorem forget (m : Tests t R P cond) : Tests t R P (fun _ => True) :=
  ⟨m.positive,fun h a => m.check h fun n j f x _ => a n j f x trivial⟩

theorem positive (a : Core i w) : Positive w := by
  cases i with
  | zero => exact ((show Scope.Ranked w from a).choose_spec native).1
  | succ i => exact a.1

theorem self (i) : Tests (i+2) (Core i) (Core i) (· = i+2) :=
  ⟨positive,fun _ a => a 0 _ id .root rfl (fun _ h => h)⟩

theorem nest (a : Ctx t r c f) (h : Ctx c s l g) (le : t ≤ c) :
    Ctx t (r+s) l (fun w => f (g w)) := by
  cases h with
  | root => exact a
  | push d y z =>
    obtain ⟨_,h⟩ := compose a d le
    rw [← Nat.add_assoc]
    exact .push h y (le.trans z)

theorem lower (m : Tests (i+3) (Core (i+1)) P cond) :
    Tests (i+2) (Core i) P cond := by
  refine ⟨m.positive,fun {w} h a => m.check h ?_⟩
  intro r b f t k test
  refine ⟨pos t (by omega) h,?_⟩
  intro Q u p y
  refine u.1.check (append_positive (u.1.positive y)
    (Nest.positive (root_wrap (by omega : 2 ≤ i+3) _))) ?_
  intro s l g z e view
  subst l
  have d : Ctx (i+2) (s+(i+3)) (i+3) (fun x => g (p ++ wrap (i+3) x)) :=
    .push z (u.1.positive y) (by omega)
  refine a _ _ _ (nest d t (by omega)) k (fun x hx => view _ ?_)
  exact (test x hx).2 Q u p y

theorem flatten (m : Tests (i+2) (Core i) P cond) : Tests 2 Scope.Ranked P cond := by
  induction i with
  | zero => exact m
  | succ i ih => exact ih (lower m)

theorem lifted (m : Tests t R P cond) (h : t ≤ c) :
    Tests t R (lift c P) (· = c) := by
  refine ⟨fun a => a.1,fun {w} hw a => ⟨hw,fun p y => ?_⟩⟩
  have z : Positive (wrap c w) := by
    intro j l
    cases j with
    | zero => exact Nat.zero_lt_one
    | succ j =>
      simp only [wrap,up,List.singleton_append,List.length_cons,List.length_map] at l
      have g : j < w.length := by omega
      have u := hw j g
      simp [initial,List.getElem?_eq_getElem g] at u
      simp [initial,wrap,up,List.getElem?_eq_getElem g];omega
  refine m.check (append_positive (m.positive y) z) ?_
  intro r b f k _ test
  exact a _ _ _ (.push k (m.positive y) h) rfl fun x hx => test _ (hx.2 _ y)

end Googology.Y.One.Track
