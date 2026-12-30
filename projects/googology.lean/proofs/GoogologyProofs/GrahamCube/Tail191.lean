module
public import GoogologyProofs.GrahamCube.Count191
public import GoogologyProofs.GrahamCube.SharpBlocks
public import GoogologyProofs.GrahamCube.Minimum

/-! Realize the 40+3·9 bits from the counted records on the four-block slice. -/
@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid.Tail
variable {n : Nat} {c : Coloring n}

abbrev P := Dir 4 0 → Bool
abbrev UnitStep := Option (Fin 4 × Bool)
abbrev D := UnitStep → Bool
abbrev Slice191 (c : Coloring n) := Stage c 4 (42+149)

def dir (t : UnitStep) : Delta 4 := fun i =>
  match t with
  | none => none
  | some (j,b) => if i = j then some b else none

theorem short_diff {x y : Inner} (e : Short x y) : ∃ t, dir t = diff x y := by
  by_cases xy : x = y
  · subst y
    exact ⟨none,funext fun i => by simp [dir,diff]⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Classical.byContradiction fun h =>
    xy (funext fun i => Classical.byContradiction fun u => h ⟨i,u⟩)
  refine ⟨some (i,x i),funext fun j => ?_⟩
  by_cases h : x j = y j
  · have ji : j ≠ i := fun a => hi (a ▸ h)
    simp [dir,diff,h,ji]
  · rw [e j i h hi]
    simp [dir,diff,hi]

variable {i m : Nat} (s : Stage c 4 (i+m))

def cell (j : Vertex m) (r : Vertex i) (x : Inner) := s.map x (join r j)

def inside (j : Vertex m) (r : Vertex i) : P := Record c (fun x _ => cell s j r x)

def horiz (j : Vertex m) (r u : Vertex i) : D := fun t =>
  c (cell s j r (lhs (dir t))) (cell s j u (rhs (dir t)))

def vert (j k : Vertex m) (r : Vertex i) := c (cell s j r black) (cell s k r black)

theorem inside_eq (sym : Undirected c) (loops : ∀ x, c x x = false) {j k : Vertex m} {r u : Vertex i}
    (e : inside s j r = inside s k u) (x y : Inner) :
    c (cell s j r x) (cell s j r y) = c (cell s k u x) (cell s k u y) := by
  let z : Vertex 0 := fun _ => false
  exact (s.same (canonical x y)).trans ((read_eq sym loops e (diff x y,z,z)).trans
    (s.same (canonical x y)).symm)

theorem horiz_eq {j k : Vertex m} {r u : Vertex i} (e : horiz s j r u = horiz s k r u)
    {x y : Inner} (h : Short x y) :
    c (cell s j r x) (cell s j u y) = c (cell s k r x) (cell s k u y) := by
  obtain ⟨t,ht⟩ := short_diff h
  have m := congrFun e t
  simp only [horiz,ht] at m
  exact (s.same (canonical x y)).trans (m.trans (s.same (canonical x y)).symm)

def embed (j k : Vertex m) (r u : Vertex i) (a : Point) :=
  cell s (pick j k a.2.2) (pick r u a.2.1) a.1

theorem transfer_match (lemma6 : NineOne) (sym : Undirected c) (loops : ∀ x, c x x = false)
    (matchFound : ∃ j k r u, j ≠ k ∧ r ≠ u ∧ inside s j r = inside s j u ∧ inside s k r = inside s k u ∧
      inside s j r = inside s k r ∧ horiz s j r u = horiz s k r u ∧ vert s j k r = vert s j k u) :
    HasPlane c := by
  obtain ⟨j,k,r,u,jk,ru,a,b,d,h,v⟩ := matchFound
  have inj : Function.Injective (embed s j k r u) := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ eq
    obtain ⟨xx,m⟩ := s.inj eq
    obtain ⟨yy,zz⟩ := join_inj m
    exact Prod.ext xx (Prod.ext (pick_inj ru yy) (pick_inj jk zz))
  have al : Aligned (fun x y => c (embed s j k r u x) (embed s j k r u y)) := by
    constructor
    · exact fun _ _ => sym _ _
    · exact fun _ _ _ _ _ _ _ _ e => s.same e
    · intro x y p q
      cases p <;> cases q
      · rfl
      · exact inside_eq s sym loops d.symm x y
      · exact inside_eq s sym loops a.symm x y
      · exact inside_eq s sym loops (d.trans b).symm x y
    · exact fun _ _ e => horiz_eq s h.symm e
    · intro x
      have st : Same x x black black := by intro i; simp
      exact (s.same st).trans (v.symm.trans (s.same st).symm)
  obtain ⟨x,y,z,w,t,xy,xz,⟨i,row,col⟩,six⟩ := lemma6 _ al
  have box : Box (embed s j k r u x) (embed s j k r u y) (embed s j k r u z) (embed s j k r u w) :=
    ⟨inj.ne xy,inj.ne xz,s.rect i (join_rect (pick_rect r u row) (pick_rect j k col))⟩
  exact ⟨_,_,_,_,t,box.distinct,box.coplanar,six⟩

theorem transfer191 (t : Slice191 c) (lemma6 : NineOne) (sym : Undirected c) (loops : ∀ x, c x x = false) :
    HasPlane c := by
  classical
  apply transfer_match t lemma6 sym loops
  exact match191
    (by simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
    (by simp only [P,Fintype.card_fun,Fintype.card_bool,dir_card]; rfl)
    (by simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
    (by simp only [D,UnitStep,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool])
    (inside t) (horiz t) (vert t)

end GoogologyProofs.GrahamCube.Grid.Tail
