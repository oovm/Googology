import GoogologyProofs.Y.One.SpineCritical

namespace Googology.Y.One.Spine

variable {w v p : Word} {a b j k n : ℕ}

theorem Critical.lower (c : Critical (p ++ [b])) (lt : a < b)
    (g : Standard (p ++ [a])) : Ready (p ++ [a]) := by
  have t := c.tip_large
  rw [tip_end] at t
  have eq : b-1+1 = b := by omega
  have h : Standard (p ++ [b-1+1]) := by rw [eq];exact c.std
  have l := one h (by omega)
  rw [eq] at l
  have r := c.below
  rw [l] at r
  apply ready_le r g
  rcases (show a ≤ b-1 by omega).eq_or_lt with e|e
  · rw [e]
  exact le_of_lt (at_digit e)

theorem Critical.same_digit (c : Critical (p ++ [a])) (d : Critical (p ++ [b])) : a = b := by
  rcases lt_trichotomy a b with l|e|l
  · exact (c.fails (d.lower l c.std)).elim
  · exact e
  · exact (d.fails (c.lower l d.std)).elim

theorem Critical.before_next (c : Critical w) (e : machine.exec w (j,a) v)
    (d : Critical v) : Ready (read w j) ∧ ¬Ready (read w (j+1)) := by
  obtain ⟨_,_,le,rfl⟩ := e
  change a ≤ digit w j at le
  refine ⟨d.left,fun h => d.fails (ready_le h d.std ?_)⟩
  rw [next c.std c.active]
  rcases le.eq_or_lt with eq|lt
  · rw [eq]
  exact le_of_lt (at_digit lt)

theorem Critical.unique (c : Critical w)
    (e : machine.exec w (j,a) v) (d : Critical v)
    {u : Word} (f : machine.exec w (k,b) u) (g : Critical u) :
    j = k ∧ a = b ∧ v = u := by
  obtain ⟨r,h⟩ := c.before_next e d
  obtain ⟨s,t⟩ := c.before_next f g
  have eq : j = k := by
    rcases lt_trichotomy j k with l|l|l
    · exact (h (ready_le s (standard c.std c.active _) ((rise c.std c.active).monotone l))).elim
    · exact l
    · exact (t (ready_le r (standard c.std c.active _) ((rise c.std c.active).monotone l))).elim
  subst k
  obtain ⟨_,_,_,rfl⟩ := e
  obtain ⟨_,_,_,rfl⟩ := f
  have id : a = b := d.same_digit g
  exact ⟨rfl,id,by rw [id]⟩

/-- A putative boundary is followed by the original digit instructions.
Criticality is a property of the trace, not an extra runtime test. -/
structure Cut (x : ℕ → Word) (i b : ℕ → ℕ) : Prop where
  seed : ∃ n : ℕ, x 0 = [1,n+3]
  trace : Trace x i b
  critical : ∀ k, Critical (x k)

variable {x y : ℕ → Word} {i l r s : ℕ → ℕ}

theorem Cut.exists_of_failure (fail : ¬program.Terminates) : ∃ x i b, Cut x i b := by
  obtain ⟨n,c⟩ := Critical.first_seed fail
  let State := {w // Critical w}
  have step (q : State) : ∃ j a : ℕ, ∃ v : State, machine.exec q.val (j,a) v.val := by
    obtain ⟨j,a,e,d⟩ := q.property.successor
    exact ⟨j,a,⟨_,d⟩,e⟩
  choose j a f edge using step
  let seq := Nat.rec (motive := fun _ => State) ⟨_,c⟩ (fun _ v => f v)
  exact ⟨fun k => (seq k).val,fun k => j (seq k),fun k => a (seq k),
    ⟨n,rfl⟩,fun k => edge (seq k),fun k => (seq k).property⟩

theorem Cut.unique (c : Cut x i r) (d : Cut y l s) : x = y ∧ i = l ∧ r = s := by
  have step (k : ℕ) (e : x k = y k) :
      i k = l k ∧ r k = s k ∧ x (k+1) = y (k+1) :=
    (c.critical k).unique (j := i k) (a := r k) (c.trace k) (c.critical _)
      (k := l k) (b := s k) (by rw [e];exact d.trace k) (d.critical _)
  have eq (k) : x k = y k := by
    induction k with
    | zero =>
      obtain ⟨n,h⟩ := c.seed
      obtain ⟨m,g⟩ := d.seed
      have u : Critical ([1] ++ [n+3]) := by change Critical [1,n+3];rw [← h];exact c.critical 0
      have v : Critical ([1] ++ [m+3]) := by change Critical [1,m+3];rw [← g];exact d.critical 0
      rw [h,g,u.same_digit v]
    | succ k ih => exact (step k ih).2.2
  exact ⟨funext eq,funext fun k => (step k (eq k)).1,funext fun k => (step k (eq k)).2.1⟩

theorem Cut.gate (c : Cut x i r) (k : ℕ) : frontier (x (k+1)).dropLast < r k := by
  have eq := (c.trace k).2.2.2
  have d := c.critical (k+1)
  rw [eq] at d
  rw [eq,List.dropLast_concat]
  exact d.gap ((c.critical k).single_read (c.trace k).1)

theorem Cut.alternatives (c : Cut x i r) :
    (∃ a m, 2 ≤ a ∧ Missing x a m) ∨
      (∀ a, ∃ m, ∀ k ≥ m, a < frontier (x k).dropLast) := by
  obtain ⟨n,z⟩ := c.seed
  exact c.trace.alternatives z c.gate

theorem cut_criterion : program.Terminates ↔ ¬ ∃ x i b, Cut x i b := by
  refine ⟨fun wf ⟨x,i,b,c⟩ => (c.critical 0).fails ⟨(c.critical 0).std,wf.apply _⟩,?_⟩
  exact fun h => Classical.byContradiction fun fail => h (Cut.exists_of_failure fail)

end Googology.Y.One.Spine
