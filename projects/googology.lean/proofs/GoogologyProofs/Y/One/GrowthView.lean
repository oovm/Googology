import GoogologyProofs.Y.One.GrowthVM

namespace Googology.Y.One.Growth
open Triangle

private theorem bound_iff (x : BM4.State) (n : ℕ) :
    BM4.Bounded n (Zero.mountain (Zero.Native.showWord x).val) ↔ BM4.Bounded n x.val := by
  have same := Zero.reconstruct x
  change BM4.Bounded n (Zero.mountain (Zero.word x.val)) ↔ _
  constructor
  · intro h i hi
    rw [← (same.cols i hi).height]
    exact h _ (by rwa [same.length])
  · intro h i hi
    rw [same.length] at hi
    rw [(same.cols i hi).height]
    exact h _ hi

/-- On official zero Y, even a whole path cannot break a row bound. -/
theorem zero_bound {x y : Zero.Native.Term} {n : ℕ}
    (p : Zero.Native.program.Steps y x) (b : BM4.Bounded n (Zero.mountain x.val)) :
    BM4.Bounded n (Zero.mountain y.val) := by
  obtain ⟨u,rfl⟩ := Zero.Native.onto x
  obtain ⟨v,rfl⟩ := Zero.Native.onto y
  rw [Zero.Native.paths] at p
  exact (bound_iff v n).mpr (BM4.bounded_path (Zero.Native.orderIso.map_rel_iff.mp p)
    ((bound_iff u n).mp b))

/-- Two-column calls can have the same structure at any prescribed
number of layers while the diagonal payload still changes. -/
def series (n d : ℕ) : Term :=
  ⟨geometric (n+2) d,.next (One.seed (n+1)).property ⟨d,by simp [One.seed],seed_instruction (n+1) d⟩⟩

@[simp] theorem size (n d) : (series n d).val.length = d+1 := by
  simp [series,geometric]

theorem series_wrap (l n d : ℕ) : wrap l (series n d) = series (n+l) d := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [wrap,ih]
    exact Subtype.ext (geometric_succ (n+l+1) d)

theorem uniform_view {n l : ℕ} (h : l ≤ n) (d : ℕ) :
    fixed l (initial (series n d).val) (d+1) := by
  have g := (shape l (series (n-l) d) _ rfl).1
  rwa [size,series_wrap,Nat.sub_add_cancel h] at g

theorem series_step {n d r k : ℕ} (h : k+1 ≤ n) (pos : 0 < d) (B : ℕ → ℕ)
    (big : B (d+1) < r) :
    (machine k (fun x => B x.val.length)).Step (series n r) (series (n+1) d) := by
  have pre : (One.seed (n+1)).val <+: (series (n+1) d).val := by
    have eq : (series (n+1) 1).val = (One.seed (n+1)).val := by
      simp [series,geometric,One.seed,show List.range 2 = [0,1] from rfl]
    rw [← eq]
    exact branches (w := (One.seed (n+2)).val) pos (seed_instruction (n+2) 1) (seed_instruction (n+2) d)
  refine ⟨r,One.seed (n+1-(k+1)),series (n-(k+1)) r,?_⟩
  rw [wrap_seed,series_wrap,Nat.sub_add_cancel (by omega : k+1 ≤ n+1),Nat.sub_add_cancel h]
  simp only [size]
  refine ⟨pre,⟨by simp [One.seed],seed_instruction (n+1) r⟩,trivial,r,by simp,?_⟩
  rwa [((uniform_view h r).1 r (by omega)).1]

/-- An unbounded set of payloads has an unbounded part with one tag. -/
private theorem choose_tag {T : Type} [Fintype T] (f : ℕ → T) (p : ℕ → Prop)
    (hp : ∀ l, ∃ n, l ≤ n ∧ p n) : ∃ t, ∀ l, ∃ n, l ≤ n ∧ p n ∧ f n = t := by
  classical
  by_contra! h
  choose b hb using h
  obtain ⟨n,le,u⟩ := hp (Finset.univ.sup b)
  exact hb (f n) n ((Finset.le_sup (f := b) (Finset.mem_univ _)).trans le) u rfl

/-- Even when every successive word grows, finite control cannot
turn structural observations into an accessible relational witness. -/
theorem no_graph_descent {L T : Type} [Fintype T] {lt : L → L → Prop}
    (k : ℕ) (B depth : ℕ → ℕ) (tag : Term → T)
    (D : (machine k (fun x => B x.val.length)).Descent lt)
    (blind : ∀ x y : Term, x.val.length = y.val.length →
      fixed (depth x.val.length) (initial x.val) x.val.length →
      fixed (depth y.val.length) (initial y.val) y.val.length →
      tag x = tag y → ∀ a, D.holds x a → D.holds y a)
    (start : ∀ n, ∃ a, Acc lt a ∧ D.holds (One.seed n) a) : False := by
  let many (d : ℕ) (a : L) := ∀ l, ∃ n, l ≤ n ∧ D.holds (series n d) a
  have impossible (a : L) (acc : Acc lt a) : ∀ d, 0 < d → many d a → False := by
    induction acc with
    | intro a _ ih =>
      intro d pos live
      let r := B (d+1)+1
      let depthAt := depth (r+1)
      obtain ⟨t,ht⟩ := choose_tag (fun n => tag (series n r))
        (fun n => k+1 ≤ n ∧ D.holds (series (n+1) d) a) (by
          intro l
          obtain ⟨n,hi,ok⟩ := live (l+k+2)
          exact ⟨n-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩)
      obtain ⟨n,hn,⟨hi,src⟩,eq⟩ := ht depthAt
      obtain ⟨b,step,dst⟩ := D.lower src (series_step hi pos B (show B (d+1) < r from Nat.lt_succ_self _))
      apply ih b step r (Nat.succ_pos _)
      intro l
      obtain ⟨m,hm,_,same⟩ := ht (l+depthAt)
      refine ⟨m,by omega,blind _ _ (by simp) ?_ ?_ (eq.trans same.symm) b dst⟩
      · rw [size];exact uniform_view hn _
      · rw [size];exact uniform_view (show depthAt ≤ m by omega) _
  obtain ⟨t,ht⟩ := choose_tag (fun n => tag (series n 1)) (fun _ => True)
    (fun l => ⟨l,le_rfl,trivial⟩)
  obtain ⟨n,hn,_,e⟩ := ht (depth 2)
  obtain ⟨a,acc,ok⟩ := start n
  have id : series n 1 = One.seed n := Subtype.ext (by
    simp [series,geometric,One.seed,show List.range 2 = [0,1] from rfl])
  rw [← id] at ok
  apply impossible a acc 1 (by decide)
  intro l
  obtain ⟨m,hm,_,g⟩ := ht (l+depth 2)
  refine ⟨m,by omega,blind _ _ (by simp) ?_ ?_ (e.trans g.symm) a ok⟩
  · rw [size];exact uniform_view hn _
  · rw [size];exact uniform_view (show depth 2 ≤ m by omega) _

/-- The same restriction applies to the official program. The
comparison can use all of the available history in every label. -/
theorem native_obstruction {L T : Type} [Fintype T] {lt : L → L → Prop}
    (depth : ℕ → ℕ) (tag : Term → T) (D : program.Descent lt)
    (blind : ∀ x y : Term, x.val.length = y.val.length →
      fixed (depth x.val.length) (initial x.val) x.val.length →
      fixed (depth y.val.length) (initial y.val) y.val.length →
      tag x = tag y → ∀ a, D.holds x a → D.holds y a)
    (start : ∀ n, ∃ a, Acc lt a ∧ D.holds (One.seed n) a) : False := by
  have step {x y : Term} {a : L} (h : D.holds x a) (e : program.Steps y x) :
      ∃ b, Relation.TransGen lt b a ∧ D.holds y b := by
    induction e generalizing a with
    | single g =>
      obtain ⟨b,l,p⟩ := D.lower h g
      exact ⟨b,.single l,p⟩
    | tail _ g ih =>
      obtain ⟨b,l,p⟩ := D.lower h g
      obtain ⟨c,m,q⟩ := ih p
      exact ⟨c,.tail m l,q⟩
  let E : (machine 0 (fun x => x.val.length)).Descent (Relation.TransGen lt) :=
    ⟨D.holds,fun h e => step h (path _ _ e)⟩
  refine no_graph_descent 0 id depth tag E blind ?_
  intro n
  obtain ⟨a,acc,p⟩ := start n
  exact ⟨a,acc.transGen,p⟩

end Googology.Y.One.Growth
