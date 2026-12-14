import GoogologyProofs.Z.AdjacentLift

namespace Googology.Z.Table
open Z2

/-- A player may demand any finite extension. Replies must preserve
    the entries already seen, and the number of remaining demands drops. -/
def Survives (p : Formula) : Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | r+1,k,x => ∀ m, ∃ y, Has p y (k+m) ∧ Same (data x) (data y) k ∧
      Survives p r (k+m+1) y

theorem survives_of_best {p X k x} (o : OpenBelow p X) (b : Best p X k x) (r) :
    Survives p r k x := by
  induction r generalizing k x with
  | zero => trivial
  | succ r ih =>
    intro m
    obtain ⟨y,h⟩ := best_exists ⟨x,b.1⟩ o (k+m+1)
    refine ⟨y,h.full o,fun i l => ?_,ih h⟩
    exact compatible o (b.shorter l) h (by omega)

/-- A pending test is licensed for every sufficiently long continuation.
    A test number may depend on all previous replies. -/
def Licensed (p : Formula) (k x : Nat) (T : Stream → Nat → Prop) :=
  ∀ n, ∃ m, ∀ y, Has p y (k+m) → Same (data x) (data y) k → T (data y) n

theorem Licensed.later {p k x T} (l : Licensed p k x T) {y j}
    (a : k ≤ j) (s : Same (data x) (data y) k) : Licensed p j y T := by
  intro n
  obtain ⟨m,g⟩ := l n
  exact ⟨m,fun z h e => g z ⟨h.1,by have := h.2; omega⟩
    (fun i t => (s i t).trans (e i (t.trans_le a)))⟩

theorem Licensed.map {p k x T U} (l : Licensed p k x T)
    (f : Nat → Nat) (h : ∀ n y, Same (data x) (data y) k → T (data y) (f n) → U (data y) n) :
    Licensed p k x U := by
  intro n
  obtain ⟨m,g⟩ := l (f n)
  exact ⟨m,fun y a e => h n y e (g y a e)⟩

/-- Only the finite address needed for the current decision is fixed.
    Future indices may still be chosen after this decision. -/
def LocalRead (F : Stream → Stream) :=
  ∀ i, ∃ m, ∀ f g, Same f g m → F f i = F g i

theorem LocalRead.branch {F} (h : LocalRead F) (i) :
    LocalRead (fun f => Table.branch (F f) i) :=
  fun j => h (Nat.pair i j+1)

theorem freeze {p k x r F} (s : Survives p (r+1) k x) (h : LocalRead F) :
    ∃ j y, k ≤ j ∧ Same (data x) (data y) k ∧ Survives p r j y ∧
      ∀ z, Same (data y) (data z) j → F (data z) 0 = F (data y) 0 := by
  obtain ⟨m,e⟩ := h 0
  obtain ⟨y,_,g,t⟩ := s m
  exact ⟨_,y,by omega,g,t,fun z a => (e _ _ (fun i l => a i (by omega))).symm⟩

theorem force_test {p q : Formula} {b k x r} (a : Formula.arithmetic b q)
    (s : Survives p r k x) (d : Trial.depth q < r) (sign : Bool) (v : Stream)
    {F : Stream → Stream} (h : LocalRead F)
    (l : Licensed p k x (fun f => test q sign v (F f))) : TrueAt q sign v := by
  induction q generalizing b k x r sign v F with
  | mem | sets => cases a
  | bot | eq | lt =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨m,j⟩ := l 0
      obtain ⟨y,u,t,_⟩ := s m
      have z := j y u t
      cases sign <;> simp_all only [TrueAt,Formula.holds,test,Bool.false_eq_true,iff_false,
        iff_true,Bool.true_eq_false]
  | imp q t ih jh =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Trial.depth] at d
      obtain ⟨j,y,bnd,g,live,e⟩ := freeze s h
      have next := l.later bnd g
      cases sign with
      | true =>
        by_cases z : F (data y) 0 = 0
        · have u := ih a.1 live (by omega) false v (h.branch 0)
            (next.map id (fun n w f l => by simpa [test,e w f,z] using l))
          simp only [TrueAt,Formula.holds,Bool.false_eq_true,iff_false,iff_true] at u ⊢
          exact fun t => (u t).elim
        · have u := jh a.2 live (by omega) true v (h.branch 1)
            (next.map id (fun n w f l => by simpa [test,e w f,z] using l))
          exact ⟨fun _ => rfl,fun _ _ => u.mpr rfl⟩
      | false =>
        have u := ih a.1 live (by omega) true v (h.branch 0)
          (next.map id (fun _ _ _ l => l.1))
        have z := jh a.2 live (by omega) false v (h.branch 1)
          (next.map id (fun _ _ _ l => l.2))
        exact ⟨fun t => z.mp (t (u.mpr rfl)),fun t => Bool.noConfusion t⟩
  | all q ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Trial.depth] at d
      obtain ⟨j,y,bnd,g,live,e⟩ := freeze s h
      have next := l.later bnd g
      cases sign with
      | true =>
        refine ⟨fun _ => rfl,fun _ t => ?_⟩
        exact (ih a live (by omega) true (push t v) (h.branch t)
          (next.map (Nat.pair t) (fun n w f l => by simpa [test] using l))).mpr rfl
      | false =>
        have u := ih a live (by omega) false (push (F (data y) 0) v) (h.branch 0)
          (next.map id (fun n w f l => by simpa [test,e w f] using l))
        exact ⟨fun t => u.mp (t _),fun t => Bool.noConfusion t⟩

theorem force_edge {p : Formula} (a : Formula.arithmetic 2 p) {i k x : Nat} (b : i+1 < k)
    (s : Survives p (Trial.depth p+1) k x) :
    rel p (pos (data x) (i+1)) (pos (data x) i) := by
  let F := fun f => cell f (i+1)
  have h : LocalRead F := by
    intro j
    exact ⟨Nat.pair (i+1) j + 2,fun f g e =>
      congrArg (fun v : Nat => v.unpair.2) (e _ (Nat.lt_succ_self _))⟩
  apply (force_test a s (Nat.lt_succ_self _) true (args (data x) i) h ?_).mpr rfl
  intro n
  refine ⟨n+last p i n,fun y u e => ?_⟩
  have g := u.2
  have m := u.1 i (by omega) n (by omega) (by omega)
  have eq : args (data x) i = args (data y) i := by
    simp only [args,pos,e i (by omega),e (i+1) b]
  rw [eq]
  exact m

theorem finite_adjacent {p : Formula} (a : Formula.arithmetic 2 p) {X i x y}
    (o : OpenBelow p X) (l : Best p X (i+1) x) (r : Best p X (i+2) y) :
    rel p (pos (data y) (i+1)) (pos (data x) i) := by
  have e := force_edge a (i := i) (Nat.lt_succ_self _) (survives_of_best o r _)
  unfold pos at e ⊢
  rwa [compatible o l r (by omega)]

end Googology.Z.Table
