import GoogologyProofs.Z.TableOrder

namespace Googology.Z.Table
open Z2

/-- A prefix is minimal if no member of X beats it before position k.
    X is a single free unary predicate. All other variables are numbers. -/
def Best (p : Formula) (X : Nat → Prop) (k x : Nat) :=
  X x ∧ ∀ y, X y → ∀ i < k, Match p y x i → ¬near p y x i

def OpenBelow (p : Formula) (X : Nat → Prop) :=
  ∀ x, X x → ∃ y, X y ∧ Before p y x

variable {p : Formula} {X : Nat → Prop} {x y z k : Nat}

theorem Best.shorter (b : Best p X k x) {j : Nat} (l : j ≤ k) : Best p X j x :=
  ⟨b.1,fun y a i h => b.2 y a i (h.trans_le l)⟩

theorem Best.agree (b : Best p X k x) (c : Best p X k y) : Match p x y k := by
  intro i h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e : Match p x y i := fun j l => ih j l (l.trans h)
    have l := c.2 x b.1 i h e
    have r := b.2 y c.1 i h (fun j u => (e j u).symm)
    have same : Has p x i ↔ Has p y i :=
      ⟨fun a => Classical.byContradiction fun n => l ⟨a,.inl n⟩,fun a => Classical.byContradiction fun n => r ⟨a,.inl n⟩⟩
    exact ⟨same,fun a => le_antisymm (le_of_not_gt fun d => r ⟨same.mp a,.inr d⟩)
      (le_of_not_gt fun d => l ⟨a,.inr d⟩)⟩

theorem Best.of_match (b : Best p X k x) (c : X y) (e : Match p y x k) : Best p X k y := by
  refine ⟨c,?_⟩
  intro z a i l u r
  exact b.2 z a i l (fun j h => (u j h).trans (e j (h.trans l))) (r.right (e i l))

theorem Best.down (b : Best p X k x) (c : X y) (e : Before p y x) : Best p X k y := by
  apply b.of_match c
  rcases e with ⟨i,u,r⟩|⟨u,_⟩
  · have l : k ≤ i := le_of_not_gt fun h => b.2 y c i h u r
    exact fun j h => u j (h.trans_le l)
  · exact fun i _ => u i

theorem Best.next_data (b : Best p X k x) (d : OpenBelow p X) :
    ∃ y, Best p X k y ∧ Has p y k := by
  classical
  have ex : ∃ y, Best p X k y := ⟨x,b⟩
  obtain ⟨z,u,l⟩ := d _ (Nat.find_spec ex).1
  have c := (Nat.find_spec ex).down u l
  refine ⟨z,c,?_⟩
  rcases l with ⟨i,e,r⟩|⟨_,r⟩
  · have a : k ≤ i := le_of_not_gt fun g => (Nat.find_spec ex).2 z u i g e r
    exact ⟨r.1.1,a.trans_lt r.1.2⟩
  · exact (r.not_ge (Nat.find_min' ex c)).elim

theorem Best.extend (b : Best p X k x) (d : OpenBelow p X) :
    ∃ y, Best p X (k+1) y ∧ Has p y k := by
  classical
  obtain ⟨y,c,a⟩ := b.next_data d
  have ex : ∃ n, ∃ z, Best p X k z ∧ Has p z k ∧ data z k = n :=
    ⟨_,y,c,a,rfl⟩
  obtain ⟨z,g,u,t⟩ := Nat.find_spec ex
  refine ⟨z,⟨g.1,?_⟩,u⟩
  intro v f i h e r
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|rfl
  · exact g.2 v f i l e r
  · have q := Nat.find_min' ex ⟨v,g.of_match f e,r.1,rfl⟩
    exact (r.2.resolve_left (not_not.mpr u)).not_ge (t.le.trans q)

theorem best_exists (ne : ∃ x, X x) (d : OpenBelow p X) (k : Nat) :
    ∃ x, Best p X k x := by
  induction k with
  | zero =>
    obtain ⟨x,h⟩ := ne
    exact ⟨x,h,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨_,b⟩ := ih
    obtain ⟨z,c,_⟩ := b.extend d
    exact ⟨z,c⟩

theorem Best.full (b : Best p X (k+1) x) (d : OpenBelow p X) : Has p x k := by
  obtain ⟨y,c,u⟩ := (b.shorter (Nat.le_succ k)).extend d
  exact (b.agree c k (Nat.lt_succ_self _)).1.mpr u

def Image (p : Formula) (X : Nat → Prop) (v : Nat) :=
  ∃ i x, Best p X (i+1) x ∧ pos (data x) i = v

theorem compatible (d : OpenBelow p X) (a : Best p X (k+1) x)
    {l : Nat} (b : Best p X l y) (h : k < l) : data x k = data y k :=
  (a.agree (b.shorter h) k (Nat.lt_succ_self _)).2 (a.full d)

/-- The digit at k is determined by the least prefix of length k+1.
    No choice of a descending sequence of table codes is needed. -/
noncomputable def digitAt (ne : ∃ x, X x) (d : OpenBelow p X) (k : Nat) : Nat := by
  classical
  exact data (Nat.find (best_exists ne d (k+1))) k

theorem Best.read {ne : ∃ x, X x} (d : OpenBelow p X) (b : Best p X k x) :
    Same (digitAt ne d) (data x) k := by
  classical
  intro j l
  exact compatible d (Nat.find_spec (best_exists ne d (j+1))) b l

theorem best_pass (ne : ∃ x, X x) (d : OpenBelow p X) (k : Nat) :
    Pass p (digitAt ne d) k := by
  obtain ⟨x,h⟩ := best_exists ne d (k+1)
  obtain ⟨a,l⟩ := h.full d
  exact a.initial (fun j b => (h.read (ne := ne) d j (b.trans (Nat.lt_succ_self _))).symm) l.le

theorem image_nonempty (ne : ∃ x, X x) (d : OpenBelow p X) : ∃ v, Image p X v := by
  obtain ⟨x,h⟩ := best_exists ne d 1
  exact ⟨_,0,x,h,rfl⟩

theorem image_down (a : Formula.arithmetic 2 p) (d : OpenBelow p X) :
    ∀ v, Image p X v → ∃ u, Image p X u ∧ rel p u v := by
  rintro _ ⟨i,x,b,rfl⟩
  have ne : ∃ x, X x := ⟨x,b.1⟩
  obtain ⟨y,c⟩ := best_exists ne d (i+2)
  refine ⟨_,⟨i+1,y,c,rfl⟩,?_⟩
  have l := branch_descends a (best_pass ne d) i
  unfold pos at l
  rw [c.read (ne := ne) d _ (Nat.lt_succ_self (i+1)),
    b.read (ne := ne) d _ (Nat.lt_succ_self i)] at l
  exact l

/-- A least-element principle for the single image predicate suffices. -/
theorem transfer (a : Formula.arithmetic 2 p)
    (ind : (∀ v, (∀ u, rel p u v → ¬Image p X u) → ¬Image p X v) →
      ∀ v, ¬Image p X v) (ne : ∃ x, X x) : ¬OpenBelow p X := by
  intro d
  obtain ⟨x,h⟩ := image_nonempty ne d
  exact ind (fun v smaller hv => by
    obtain ⟨u,hu,l⟩ := image_down a d v hv
    exact smaller u l hu) x h

end Googology.Z.Table
