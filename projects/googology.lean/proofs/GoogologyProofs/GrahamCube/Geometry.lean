module

public import GoogologyProofs.GrahamCube.Resolution
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.GroupTheory.Perm.Basic

/-! Coplanarity is real affine dependence, independent of the certificate.
For four distinct cube vertices it is equivalent, up to order, to a box. -/

@[expose] public section

namespace GoogologyProofs.GrahamCube

abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Coloring (n : Nat) := Vertex n → Vertex n → Bool
variable {n : Nat}

def Undirected (c : Coloring n) : Prop := ∀ x y, c x y = c y x

def Invariant (c : Coloring n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, c (x ∘ σ) (y ∘ σ) = c x y

def Distinct (x y z w : Vertex n) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

def bit (x : Vertex n) (i : Fin n) : ℝ := if x i then 1 else 0

def Coplanar (x y z w : Vertex n) : Prop :=
  ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a + b + c + d = 0 ∧
    ∀ i, a * bit x i + b * bit y i + c * bit z i + d * bit w i = 0

def HasPlane (c : Coloring n) : Prop :=
  ∃ x y z w b, Distinct x y z w ∧ Coplanar x y z w ∧ Six c x y z w b

def Pattern (a b c d : Bool) : Prop := (a = b ∧ c = d) ∨ (a = c ∧ b = d)

def Box (x y z w : Vertex n) : Prop :=
  x ≠ y ∧ x ≠ z ∧ ∀ i, Pattern (x i) (y i) (z i) (w i)

variable {x y z w : Vertex n}

private theorem diff {x y : Vertex n} (h : x ≠ y) : ∃ i, x i ≠ y i :=
  Classical.byContradiction fun he => h (funext fun i => Classical.byContradiction fun h' => he ⟨i,h'⟩)

theorem Box.distinct (h : Box x y z w) : Distinct x y z w := by
  obtain ⟨xy, xz, pat⟩ := h
  obtain ⟨i, hi⟩ := diff xy
  obtain ⟨j, hj⟩ := diff xz
  obtain ⟨xi, yi⟩ := (pat i).resolve_left (fun h => hi h.1)
  obtain ⟨xj, zj⟩ := (pat j).resolve_right (fun h => hj h.1)
  exact ⟨xy, xz, fun e => hi ((congrFun e i).trans yi.symm),
    fun e => hi (xi.trans (congrFun e i).symm),
    fun e => hj (xj.trans ((congrFun e j).trans zj.symm)),
    fun e => hi (xi.trans ((congrFun e i).trans yi.symm))⟩

theorem Box.coplanar (h : Box x y z w) : Coplanar x y z w := by
  refine ⟨1,-1,-1,1,.inl one_ne_zero, by norm_num, fun i => ?_⟩
  unfold bit
  rcases h.2.2 i with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e,f] <;> linarith

private theorem triple (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {a b c : ℝ}
    (tot : a + b + c = 0) (eq : ∀ i, a * bit x i + b * bit y i + c * bit z i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have sep {u v t : Vertex n} (ne : u ≠ v) {p q r : ℝ}
      (s : p + q + r = 0) (e : ∀ i, p * bit u i + q * bit v i + r * bit t i = 0) :
      p = 0 ∨ q = 0 := by
    obtain ⟨i,hi⟩ := diff ne
    specialize e i
    unfold bit at e
    cases hu : u i <;> cases hv : v i <;> cases ht : t i <;>
      simp [hu,hv,ht] at hi e <;> first | left; linarith | right; linarith
  have ab := sep (t := z) xy tot eq
  have ac := sep (t := y) (p := a) (q := c) (r := b) xz (by linarith) (fun i => by linarith [eq i])
  have bc := sep (t := x) (p := b) (q := c) (r := a) yz (by linarith) (fun i => by linarith [eq i])
  rcases ab with h|h <;> rcases ac with g|g <;> rcases bc with f|f <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem coord {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d = 0) (ne : a+d ≠ 0) {i : Fin n}
    (e : a * bit x i + b * bit y i + c * bit z i + d * bit w i = 0) :
    Pattern (x i) (y i) (z i) (w i) := by
  unfold bit at e
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> cases hw : w i <;>
    simp [hx,hy,hz,hw,Pattern] at e ⊢ <;>
    first | exact ha (by linarith) | exact hb (by linarith) | exact hc (by linarith)
          | exact hd (by linarith) | exact ne (by linarith)

/-- A nontrivial dependence has full support (no three cube vertices are
collinear). Each nonconstant column is therefore split 2+2. At least one
pair of coefficients has nonzero sum, ruling out that partition throughout. -/
theorem Coplanar.boxes (p : Coplanar x y z w) (h : Distinct x y z w) :
    Box x y z w ∨ Box x y w z ∨ Box x z w y := by
  obtain ⟨a,b,c,d,nonzero,s,e⟩ := p
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := h
  have ha : a ≠ 0 := by
    intro h; subst a
    simp only [zero_mul,zero_add] at s e
    obtain ⟨r,t,u⟩ := triple yz yw zw s e
    simp [r,t,u] at nonzero
  have hb : b ≠ 0 := by
    intro h; subst b
    simp only [zero_mul,add_zero] at s e
    exact ha (triple xz xw zw s e).1
  have hc : c ≠ 0 := by
    intro h; subst c
    simp only [zero_mul,add_zero] at s e
    exact ha (triple xy xw yw s e).1
  have hd : d ≠ 0 := by
    intro h; subst d
    simp only [zero_mul,add_zero] at s e
    exact ha (triple xy xz yz s e).1
  by_cases ad : a+d = 0
  · by_cases ac : a+c = 0
    · exact .inr (.inr ⟨xz,xw, fun i => coord ha hc hd hb (by linarith) (by intro ab; apply ha; linarith)
        (by linarith [e i])⟩)
    · exact .inr (.inl ⟨xy,xw, fun i => coord ha hb hd hc (by linarith) ac (by linarith [e i])⟩)
  · exact .inl ⟨xy,xz,fun i => coord ha hb hc hd s ad (e i)⟩

theorem hasPlane_iff_boxes {c : Coloring n} (sym : Undirected c) :
    HasPlane c ↔ ∃ x y z w b, Box x y z w ∧ Six c x y z w b := by
  constructor
  · rintro ⟨x,y,z,w,b,h,p,xy,xz,xw,yz,yw,zw⟩
    rcases p.boxes h with a|a|a
    · exact ⟨x,y,z,w,b,a,xy,xz,xw,yz,yw,zw⟩
    · exact ⟨x,y,w,z,b,a,xy,xw,xz,yw,yz,(sym w z).trans zw⟩
    · exact ⟨x,z,w,y,b,a,xz,xw,xy,zw,(sym z y).trans yz,(sym w y).trans yw⟩
  · rintro ⟨x,y,z,w,b,a,m⟩
    exact ⟨x,y,z,w,b,a.distinct,a.coplanar,m⟩

end GoogologyProofs.GrahamCube
