import GoogologyProofs.Y.One.Prefix

namespace Googology.Y.One
open Sequence

abbrev Reach := Relation.ReflTransGen raw.Step

theorem legal_reach {x y} (h : Legal y) (p : Reach x y) : Legal x := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head step _ ih => exact preserves ih step

theorem reach_prefix {a b : List ℕ} (h : Legal b) (pre : a <+: b) : Reach a b := by
  obtain ⟨s,rfl⟩ := pre
  induction s using List.reverseRecOn with
  | nil => simp;exact .refl
  | append_singleton s x ih =>
    rw [← List.append_assoc] at h ⊢
    have step : raw.Step (a ++ s) (a ++ s ++ [x]) :=
      ⟨0,by simp,by simpa using zero h (by simp)⟩
    exact (ih (preserves h step)).tail step

/-- A run cannot escape the cone above a prefix without passing through it. -/
theorem barrier {a b x : List ℕ} (h : Legal b) (pre : a <+: b) (p : Reach x b) :
    Reach x a ∨ a <+: x := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr pre
  | @head x y e path ih =>
    rcases ih with reached | prefix'
    · exact .inl (reached.head e)
    by_cases l : y.length ≤ a.length
    · have eq := prefix'.eq_of_length_le l
      rw [eq]
      exact .inl (.single e)
    right
    apply List.IsPrefix.trans _ (unchanged (legal_reach h path) e)
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    rw [List.getElem?_dropLast,ite_eq_left (by omega)]
    exact List.prefix_iff_getElem?.mp prefix' i hi

private theorem compare_child {s a b} (h : Legal s) (e : raw.Step a s) (p : Reach b s) :
    Reach a b ∨ Reach b a := by
  rcases p.cases_tail with rfl | ⟨z,path,edge⟩
  · exact .inl (.single e)
  have hz := preserves h edge
  have ha := preserves h e
  obtain ⟨i,_,first⟩ := e
  obtain ⟨j,_,second⟩ := edge
  rcases le_total i j with le | le
  · rcases barrier hz (branches le first second) path with reached | pre
    · exact .inr reached
    · exact .inl (reach_prefix (legal_reach hz path) pre)
  · exact .inr (path.trans (reach_prefix ha (branches le second first)))

theorem compare_from {s a b} (h : Legal s) (p : Reach a s) (q : Reach b s) :
    Reach a b ∨ Reach b a := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr q
  | head e path ih =>
    rcases ih with left | right
    · exact .inl (left.head e)
    · exact compare_child (legal_reach h path) e right

theorem seed_run {i j : ℕ} (le : i ≤ j) : Reach [1,i+2] [1,j+2] := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.tail (seed_step _)

theorem generated_iff {w} : Standard w ↔ ∃ n : ℕ, Reach w [1,n+2] := by
  constructor
  · intro h
    induction h with
    | start e =>
      obtain ⟨n,rfl⟩ := e
      exact ⟨n,.refl⟩
    | next _ e ih =>
      obtain ⟨n,p⟩ := ih
      exact ⟨n,p.head e⟩
  · rintro ⟨n,p⟩
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .start ⟨n,rfl⟩
    | head e _ ih => exact .next ih e

theorem lift_path {x y : Term} (p : Reach x.val y.val) : x = y ∨ program.Steps x y := by
  suffices ∀ w, Reach w y.val → ∀ z : Term, z.val = w → z = y ∨ program.Steps z y from
    this _ p x rfl
  intro w q
  induction q using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ e => .inl (Subtype.ext e)
  | @head a b e tail ih =>
    intro z eq
    obtain ⟨n,path⟩ := generated_iff.mp y.property
    let t : Term := ⟨b,generated_iff.mpr ⟨n,tail.trans path⟩⟩
    have edge : program.Step z t := show raw.Step z.val b from eq.symm ▸ e
    exact .inr ((ih t rfl).elim (fun h => .single (h ▸ edge)) (fun r => r.head edge))

theorem comparable (x y : Term) : x = y ∨ program.Steps x y ∨ program.Steps y x := by
  obtain ⟨i,p⟩ := generated_iff.mp x.property
  obtain ⟨j,q⟩ := generated_iff.mp y.property
  have old : Legal [1,max i j+2] := by simp [Legal]
  rcases compare_from old (p.trans (seed_run (le_max_left i j)))
      (q.trans (seed_run (le_max_right i j))) with l | r
  · exact (lift_path (x := x) (y := y) l).imp_right Or.inl
  · exact (lift_path (x := y) (y := x) r).imp Eq.symm Or.inr

theorem path_lt {x y : Term} (p : program.Steps x y) : WordLt x y :=
  program.sound_paths WordLt sound (fun l r => lt_trans l r) p

theorem paths : program.Steps = WordLt := by
  funext x y
  apply propext
  refine ⟨path_lt,fun h => ?_⟩
  rcases comparable x y with eq | p | p
  · subst y;exact (lt_irrefl x.val h).elim
  · exact p
  · exact (lt_asymm h (path_lt p)).elim

theorem below_iff {x y : Term} : x.val ≤ y.val ↔ Reach x.val y.val := by
  constructor
  · intro le
    rcases le.lt_or_eq with h | h
    · have p : program.Steps x y := by rw [paths];exact h
      clear h le
      induction p with
      | single e => exact .single e
      | tail _ e ih => exact ih.tail e
    · rw [h]
  · intro p
    rcases lift_path (x := x) (y := y) p with rfl | lt
    · exact le_rfl
    · exact (show x.val < y.val from path_lt lt).le

theorem covers : program.Covers WordLt := by
  intro a b lt
  have p : program.Steps a b := by rw [paths];exact lt
  cases p with
  | single e => exact ⟨_,e,.inl rfl⟩
  | tail path e => exact ⟨_,e,.inr (path_lt path)⟩

end Googology.Y.One
