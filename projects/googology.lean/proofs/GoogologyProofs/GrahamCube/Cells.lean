module

public import GoogologyProofs.GrahamCube.Grid
public import GoogologyProofs.GrahamCube.Tower

/-! A six-cube written as four four-cubes. The exact interface between
extraction and the finite obstruction, with no colour normalization. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid

abbrev Point := Inner × Bool × Bool
abbrev Paint := Point → Point → Bool

def Flat (a b d e : Point) : Prop := Rect a.1 b.1 d.1 e.1 ∧
  Pattern a.2.1 b.2.1 d.2.1 e.2.1 ∧ Pattern a.2.2 b.2.2 d.2.2 e.2.2

def Won (f : Paint) := ∃ a b d e t, a ≠ b ∧ a ≠ d ∧ Flat a b d e ∧ Six f a b d e t

def Short (x y : Inner) := ∀ i j, x i ≠ y i → x j ≠ y j → i = j

structure Aligned (f : Paint) : Prop where
  sym : ∀ a b, f a b = f b a
  signed : ∀ x y z w r s j k, Same x y z w → f (x,r,j) (y,s,k) = f (z,r,j) (w,s,k)
  inside : ∀ x y r j, f (x,r,j) (y,r,j) = f (x,false,false) (y,false,false)
  nine : ∀ x y, Short x y → f (x,false,true) (y,true,true) = f (x,false,false) (y,true,false)
  one : ∀ x, f (x,true,false) (x,true,true) = f (x,false,false) (x,false,true)

def NineOne := ∀ f : Paint, Aligned f → Won f

variable {n : Nat} {c : Coloring n} {s : Sheet c} {x y : Row} {j k : Col}

def lift (s : Sheet c) (x y : Row) (j k : Col) (a : Point) : Vertex n :=
  atCell s (pick x y a.2.1) (pick j k a.2.2) a.1

theorem Match.injective (h : Match s x y j k) : Function.Injective (lift s x y j k) := by
  rintro ⟨a,r,t⟩ ⟨b,u,v⟩ eq
  obtain ⟨ab,e⟩ := s.inj eq
  obtain ⟨ru,tv⟩ := join_inj e
  exact Prod.ext ab (Prod.ext (pick_inj h.rows ru) (pick_inj h.cols tv))

theorem Match.aligned (h : Match s x y j k) (sym : Undirected c) :
    Aligned (fun a b => c (lift s x y j k a) (lift s x y j k b)) := by
  constructor
  · exact fun _ _ => sym _ _
  · exact fun _ _ _ _ _ _ _ _ e => s.same e
  · intro a b r t
    cases r <;> cases t
    · rfl
    · exact congrFun h.common.symm (a,b)
    · exact congrFun h.first.symm (a,b)
    · exact congrFun (h.common.trans h.second).symm (a,b)
  · intro a b _
    exact congrFun h.horizontal.symm (a,b)
  · intro a
    have st : Same a a black black := by intro i; simp
    exact (s.same st).trans (h.vertical.symm.trans (s.same st).symm)

theorem transfer (obstruction : NineOne) (sym : Undirected c) (s : Sheet c) : HasPlane c := by
  obtain ⟨x,y,j,k,h⟩ := grid s
  obtain ⟨a,b,d,e,t,ab,ad,⟨inner,row,col⟩,mono⟩ := obstruction _ (h.aligned sym)
  have box : Box (lift s x y j k a) (lift s x y j k b) (lift s x y j k d) (lift s x y j k e) :=
    ⟨h.injective.ne ab,h.injective.ne ad,s.rect inner (join_rect (pick_rect x y row) (pick_rect j k col))⟩
  exact ⟨_,_,_,_,t,box.distinct,box.coplanar,mono⟩

theorem reduction (obstruction : NineOne) :
    ∃ d, d < tower 8 ∧ ∀ f : Coloring d, Undirected f → HasPlane f := by
  refine ⟨budget (258+1800),eight_bound,fun f sym => ?_⟩
  obtain ⟨s⟩ := four (l := 258+1800) f
  exact transfer obstruction sym s

end GoogologyProofs.GrahamCube.Grid
