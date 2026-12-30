module
public import GoogologyProofs.GrahamCube.Directions

/-! The paper's four-step recurrence with unordered, non-loop direction labels. -/
@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid.Tail
variable {k l n : Nat}

def width (k l : Nat) := H k l + 1

variable {c : Coloring n}
private theorem rows (sym : Undirected c) (loops : ∀ x, c x x = false) (s : Stage c k (width k l + l)) :
    ∃ u v : Vertex (width k l), u ≠ v ∧ ∀ x y p q,
      c (s.map x (join u p)) (s.map y (join u q)) =
      c (s.map x (join v p)) (s.map y (join v q)) := by
  classical
  let a := fun (u : Vertex (width k l)) (x : Vertex k) (p : Vertex l) => s.map x (join u p)
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun r => Record c (a r)) (by
    simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,dir_card]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine ⟨u,v,ne,fun x y p q => ?_⟩
  exact (s.same (canonical x y)).trans ((read_eq sym loops e (diff x y,p,q)).trans
    (s.same (canonical x y)).symm)

private def tail (x : Vertex (k+1)) : Vertex k := fun i => x i.succ

private theorem extract (sym : Undirected c) (loops : ∀ x, c x x = false) (s : Stage c k (width k l + l)) : Nonempty (Stage c (k+1) l) := by
  obtain ⟨u,v,ne,eq⟩ := rows sym loops s
  refine ⟨⟨fun x p => s.map (tail x) (join (pick u v (x 0)) p),?_,?_,?_⟩⟩
  · intro x y p q h
    obtain ⟨t,f⟩ := s.inj h
    obtain ⟨e,g⟩ := join_inj f
    refine ⟨?_,g⟩
    funext i
    exact Fin.cases (pick_inj ne e) (fun j => congrFun t j) i
  · intro a b d e p q r t h g
    exact s.rect (fun i => h i.succ) (join_rect (pick_rect u v (h 0)) g)
  · intro x y z w p q h
    have t : Same (tail x) (tail y) (tail z) (tail w) := fun i => h i.succ
    refine (s.same t).trans ?_
    have first := h 0
    cases a : x 0 <;> cases b : y 0 <;> cases d : z 0 <;> cases e : w 0 <;>
      simp [a,b,d,e,pick,eq] at first ⊢

def step (k l : Nat) := width k l + l

def B (l : Nat) := step 0 (step 1 (step 2 (step 3 l)))

theorem four (f : Coloring (B l)) (sym : Undirected f) (loops : ∀ x, f x x = false) : Nonempty (Stage f 4 l) := by
  obtain ⟨s₁⟩ := extract sym loops (k := 0) (l := step 1 (step 2 (step 3 l))) (start f)
  obtain ⟨s₂⟩ := extract sym loops (k := 1) (l := step 2 (step 3 l)) s₁
  obtain ⟨s₃⟩ := extract sym loops (k := 2) (l := step 3 l) s₂
  exact extract sym loops (k := 3) (l := l) s₃

end GoogologyProofs.GrahamCube.Grid.Tail
