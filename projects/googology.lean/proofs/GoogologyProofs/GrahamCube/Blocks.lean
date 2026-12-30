module

public import GoogologyProofs.GrahamCube.Geometry
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Combinatorics.Pigeonhole

/-! Extract signed directions one block at a time. Counting all ordered
pairs, including the diagonal, keeps the recurrence elementary. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid
variable {k l n : Nat}

def join (x : Vertex k) (y : Vertex l) : Vertex (k+l) := Fin.addCases (motive := fun _ => Bool) x y

theorem join_inj {x y : Vertex k} {p q : Vertex l} (h : join x p = join y q) : x = y ∧ p = q := by
  constructor
  · funext i; simpa [join] using congrFun h (i.castAdd l)
  · funext i; simpa [join] using congrFun h (i.natAdd k)

def Rect (a b c d : Vertex k) := ∀ i, Pattern (a i) (b i) (c i) (d i)

theorem join_rect {a b c d : Vertex k} {x y z w : Vertex l}
    (h : Rect a b c d) (g : Rect x y z w) : Rect (join a x) (join b y) (join c z) (join d w) := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [join] using h j
  | right j => simpa [join] using g j

def pick {α : Type} (a b : α) (i : Bool) := if i then b else a

theorem pick_inj {α : Type} {a b : α} (h : a ≠ b) : Function.Injective (pick a b) := by
  intro i j e
  cases i <;> cases j <;> simp [pick,h,h.symm] at e ⊢

theorem pick_rect (x y : Vertex k) {a b c d : Bool} (p : Pattern a b c d) :
    Rect (pick x y a) (pick x y b) (pick x y c) (pick x y d) := by
  intro i
  rcases p with ⟨e,f⟩|⟨e,f⟩ <;> simp [Pattern,e,f]

/-- Equal signed differences, including when both pairs are stationary. -/
def Same (x y z w : Vertex k) := ∀ i,
  ((x i).toNat : ℤ) - (y i).toNat = ((z i).toNat : ℤ) - (w i).toNat

structure Stage (c : Coloring n) (k l : Nat) where
  map : Vertex k → Vertex l → Vertex n
  inj : ∀ {x y p q}, map x p = map y q → x = y ∧ p = q
  rect : ∀ {a b d e p q r s}, Rect a b d e → Rect p q r s →
    Rect (map a p) (map b q) (map d r) (map e s)
  same : ∀ {x y z w p q}, Same x y z w → c (map x p) (map y q) = c (map z p) (map w q)

def start (c : Coloring n) : Stage c 0 n where
  map _ p := p
  inj := fun h => ⟨funext fun i => Fin.elim0 i,h⟩
  rect := fun _ g => g
  same := fun _ => rfl

def width (k l : Nat) := 2 ^ (k + l) * 2 ^ (k + l) + 1

variable {c : Coloring n}
private theorem rows (s : Stage c k (width k l + l)) :
    ∃ u v : Vertex (width k l), u ≠ v ∧ ∀ x y p q,
      c (s.map x (join u p)) (s.map y (join u q)) =
      c (s.map x (join v p)) (s.map y (join v q)) := by
  classical
  let table := fun (u : Vertex (width k l)) (t : (Vertex k × Vertex l) × (Vertex k × Vertex l)) =>
    c (s.map t.1.1 (join u t.1.2)) (s.map t.2.1 (join u t.2.2))
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt table (by
    simp only [Vertex,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    apply Nat.pow_lt_pow_right (by decide)
    simp only [width,Nat.pow_add]; omega)
  exact ⟨u,v,ne,fun x y p q => congrFun e ((x,p),(y,q))⟩

private def tail (x : Vertex (k+1)) : Vertex k := fun i => x i.succ

private theorem extract (s : Stage c k (width k l + l)) : Nonempty (Stage c (k+1) l) := by
  obtain ⟨u,v,ne,eq⟩ := rows s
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

def budget (l : Nat) := step 0 (step 1 (step 2 (step 3 l)))

theorem four (f : Coloring (budget l)) : Nonempty (Stage f 4 l) := by
  obtain ⟨s₁⟩ := extract (k := 0) (l := step 1 (step 2 (step 3 l))) (start f)
  obtain ⟨s₂⟩ := extract (k := 1) (l := step 2 (step 3 l)) s₁
  obtain ⟨s₃⟩ := extract (k := 2) (l := step 3 l) s₂
  exact extract (k := 3) (l := l) s₃


end GoogologyProofs.GrahamCube.Grid
