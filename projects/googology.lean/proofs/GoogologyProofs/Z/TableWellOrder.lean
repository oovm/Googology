import GoogologyProofs.Z.TableOrder

noncomputable section
namespace Googology.Z.Table
open Z2 Ordinal

variable {p : Formula} {f : Nat → Nat}

theorem chain (h : ∀ n, Before p (f (n+1)) (f n)) {n m} (l : n < m) :
    Before p (f m) (f n) := by
  induction m,l using Nat.le_induction with
  | base => exact h _
  | succ m _ ih => exact trans (h m) ih

def Stable (p : Formula) (f : Nat → Nat) (k N : Nat) :=
  ∀ n ≥ N, ∀ m ≥ N, Match p (f n) (f m) k

theorem after {k N} (h : ∀ n, Before p (f (n+1)) (f n)) (s : Stable p f k N)
    {m n} (a : N ≤ m) (b : m ≤ n) (u : Has p (f m) k) :
    Has p (f n) k ∧ data (f n) k ≤ data (f m) k := by
  rcases b.eq_or_lt with rfl|l
  · exact ⟨u,le_rfl⟩
  have keep (e : equal p (f n) (f m) k) :=
    And.intro (e.1.mpr u) (e.2 (e.1.mpr u)).le
  rcases chain h l with ⟨i,e,r⟩|⟨e,_⟩
  · rcases lt_trichotomy i k with g|rfl|g
    · exact (r.not_equal (s n (a.trans l.le) m a i g)).elim
    · exact ⟨r.1,(r.2.resolve_left (not_not.mpr u)).le⟩
    · exact keep (e _ g)
  · exact keep (e k)

theorem occurs {k N} (h : ∀ n, Before p (f (n+1)) (f n)) (s : Stable p f k N) :
    ∃ n ≥ N, Has p (f n) k := by
  by_contra missing
  have drops (n : Nat) (l : N ≤ n) : f (n+1) < f n := by
    rcases h n with ⟨i,_,r⟩|⟨_,r⟩
    · by_cases g : i < k
      · exact (r.not_equal (s _ (Nat.le.step l) n l i g)).elim
      · exact (missing ⟨_,Nat.le.step l,r.1.1,lt_of_le_of_lt (le_of_not_gt g) r.1.2⟩).elim
    · exact r
  have bound (n : Nat) : f (N+n) + n ≤ f N := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := drops (N+n) (by omega)
      change f (N+n+1) + (n+1) ≤ f N
      omega
  have := bound (f N + 1)
  omega

theorem stabilizes (h : ∀ n, Before p (f (n+1)) (f n)) (k : Nat) :
    ∃ N, Stable p f k N := by
  classical
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ i l => (Nat.not_lt_zero i l).elim⟩
  | succ k ih =>
    obtain ⟨N,s⟩ := ih
    have ex : ∃ d, ∃ n ≥ N, Has p (f n) k ∧ data (f n) k = d := by
      obtain ⟨n,l,u⟩ := occurs h s
      exact ⟨_,n,l,u,rfl⟩
    obtain ⟨m,a,u,t⟩ := Nat.find_spec ex
    have fixed (n) (b : m ≤ n) : Has p (f n) k ∧ data (f n) k = Nat.find ex := by
      obtain ⟨g,l⟩ := after h s a b u
      exact ⟨g,le_antisymm (l.trans_eq t) (Nat.find_min' ex ⟨n,a.trans b,g,rfl⟩)⟩
    refine ⟨m,?_⟩
    intro x l y r i z
    rcases Nat.lt_succ_iff_lt_or_eq.mp z with b|rfl
    · exact s _ (a.trans l) _ (a.trans r) i b
    · exact ⟨iff_of_true (fixed x l).1 (fixed y r).1,
        fun _ => (fixed x l).2.trans (fixed y r).2.symm⟩

theorem infinite_table (h : ∀ n, Before p (f (n+1)) (f n)) :
    ∃ g, ∀ k, Pass p g k := by
  choose N s using stabilizes h
  let g := fun i => data (f (N (i+1))) i
  refine ⟨g,fun k => ?_⟩
  obtain ⟨n,l,u⟩ := occurs h (s k)
  refine Pass.initial u.1 ?_ u.2.le
  intro i b
  let m := max n (N (i+1))
  have e := s k n l m (l.trans (le_max_left ..)) i b
  have a : Has p (f n) i := ⟨u.1,b.trans u.2⟩
  have r := s (i+1) m (le_max_right ..) (N (i+1)) le_rfl i (Nat.lt_succ_self i)
  exact (e.2 a).trans (r.2 (e.1.mp a))

theorem well_order (a : Formula.arithmetic 2 p) (w : WellFounded (rel p)) :
    IsWellOrder Nat (Before p) where
  wf := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨f,h⟩
    obtain ⟨g,l⟩ := infinite_table h
    exact no_branch a w g l
  trichotomous x y l r := ((linear p x y).resolve_left l).resolve_right r

theorem covers (a : Formula.arithmetic 2 p) (w : WellFounded (rel p))
    (g : Stream) (k : Nat) (h : Settled p g k) :
    @WellFounded.rank _ (rel p) w (pos g k) ≤
      @typein Nat (Before p) (well_order a w) (write g (k+1)) := by
  let := well_order a w
  let := w
  suffices ∀ x : Nat, ∀ g k, Settled p g k → pos g k = x →
      WellFounded.rank (rel p) x ≤ typein (Before p) (write g (k+1)) from this _ g k h rfl
  intro x
  induction x using w.induction with
  | h x ih =>
    rintro f i settled rfl
    rw [WellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨y,l⟩
    obtain ⟨u,e,r,t⟩ := settled.extend a l
    have d := (typein_lt_typein (Before p)).mpr (extends_before settled.pass t.pass e)
    exact Order.succ_le_iff.mpr ((ih y l u _ t r).trans_lt d)

theorem rank_below (a : Formula.arithmetic 2 p) (w : WellFounded (rel p)) (x : Nat) :
    @WellFounded.rank _ (rel p) w x < @Ordinal.type Nat (Before p) (well_order a w) := by
  let := well_order a w
  let g := fun _ : Nat => Nat.pair x 0
  have e : pos g 0 = x := by simp [pos,g]
  have l := covers a w g 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
  rw [e] at l
  exact l.trans_lt (typein_lt_type _ _)

end Googology.Z.Table
