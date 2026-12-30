import GoogologyProofs.GrahamCube.Normalize
import GoogologyProofs.GrahamCube.GridReplay

/-! Every edge label refers to a concrete representative. The table is not
assumed injective or exhaustive: each use is checked against the grid rules. -/
namespace GoogologyProofs.GrahamCube.Grid
open Slice

def rep (tab i : Nat) := tab >>> (12*i)
def value (f : Paint) (tab i : Nat) := f (pt (rep tab i)) (pt (rep tab i >>> 6))

instance (x y z w : Inner) : Decidable (Same x y z w) := by unfold Same; infer_instance
instance (x y : Inner) : Decidable (Short x y) := by unfold Short; infer_instance
instance (x y z w : Point) : Decidable (Flat x y z w) := by unfold Flat Rect Pattern; infer_instance

def Rel (a b u v : Point) : Prop :=
  Same a.1 b.1 u.1 v.1 ∧ ((a.2 = u.2 ∧ b.2 = v.2) ∨
    (a.2 = b.2 ∧ u.2 = v.2) ∨
    (a.2 = (false,true) ∧ b.2 = (true,true) ∧ u.2 = (false,false) ∧ v.2 = (true,false) ∧ Short a.1 b.1) ∨
    (a.2 = (true,false) ∧ b.2 = (true,true) ∧ u.2 = (false,false) ∧ v.2 = (false,true) ∧ a.1 = b.1))

instance (a b u v : Point) : Decidable (Rel a b u v) := by unfold Rel; infer_instance

variable {f : Paint} {a b u v : Point}
theorem Aligned.rel (h : Aligned f) (r : Rel a b u v) : f a b = f u v := by
  obtain ⟨x,p⟩ := a; obtain ⟨y,q⟩ := b; obtain ⟨z,r'⟩ := u; obtain ⟨w,s⟩ := v
  simp only [Rel] at r
  obtain ⟨e,t⟩ := r
  refine Eq.trans ?_ (h.signed x y z w r'.1 s.1 r'.2 s.2 e)
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,sh⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · exact (h.inside _ _ _ _).trans (h.inside _ _ _ _).symm
  · exact h.nine _ _ sh
  · exact h.one _

def Label (tab : Nat) (x y : Point) (i : Nat) : Prop :=
  let u := pt (rep tab i)
  let v := pt (rep tab i >>> 6)
  Rel x y u v ∨ Rel y x u v

instance (tab : Nat) (x y : Point) (i : Nat) : Decidable (Label tab x y i) := by
  unfold Label; dsimp; infer_instance

theorem Aligned.label (h : Aligned f) {tab i : Nat} (l : Label tab a b i) : f a b = value f tab i := by
  rcases l with e|e
  · exact h.rel e
  · exact (h.sym _ _).trans (h.rel e)

private theorem force {v : Nat → Bool} {p n i : Nat} {s : Bool} (no : ¬ Holds v p n)
    (h : (if s then p else n).testBit i = true) : v i = !s := by
  cases s <;> cases e : v i
  · exact False.elim (no ⟨i,.inr ⟨h,e⟩⟩)
  · rfl
  · rfl
  · exact False.elim (no ⟨i,.inl ⟨h,e⟩⟩)

def EdgeOK (tab m : Nat) (x y : Point) (i : Nat) : Bool :=
  decide (Label tab x y i) && m.testBit i

def rectOK (tab p n : Nat) (s : Bool) (x y z w i j k l r t : Nat) : Bool :=
  let m := if s then p else n
  let a := pt x; let b := pt y; let d := pt z; let e := pt w
  decide (a ≠ b ∧ a ≠ d ∧ Flat a b d e) && EdgeOK tab m a b i && EdgeOK tab m a d j &&
    EdgeOK tab m a e k && EdgeOK tab m b d l && EdgeOK tab m b e r && EdgeOK tab m d e t

theorem rectangle (f : Paint) (h : Best f) (tab p n : Nat) (s : Bool) (x y z w i j k l r t : Nat)
    (ok : rectOK tab p n s x y z w i j k l r t = true) : Holds (value f tab) p n := by
  by_contra no
  have edge {a b : Point} {u : Nat} (g : EdgeOK tab (if s then p else n) a b u = true) :
      f a b = !s := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
    exact (h.label (of_decide_eq_true a)).trans (force no b)
  simp only [rectOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ab,ad,flat⟩,e₁⟩,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩ := ok
  exact h.avoid ⟨_,_,_,_,_,ab,ad,flat,edge e₁,edge e₂,edge e₃,edge e₄,edge e₅,edge e₆⟩

def makeMove (p t : Nat) (b : Bool) : Move :=
  ⟨fun i => ⟨(p >>> (2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩,fun i => t.testBit i.val,b⟩

def known (p n : Nat) (b : Bool) (i : Nat) : Bool := (if b then n else p).testBit i

def improve (tab p n : Nat) (g : Move) : List (Nat × Nat) → List Nat → List Nat → Bool
  | (x,y)::ps, i::is, j::js =>
    let a := pt x; let b := pt y
    let now := n.testBit i
    let after := n.testBit j ^^ g.swap
    decide (Label tab a b i) && decide (Label tab (g.map a) (g.map b) j) &&
      known p n now i && known p n (n.testBit j) j &&
      (if now == after then improve tab p n g ps is js else !now && after)
  | _,_,_ => false

private theorem lex_better {p n tab : Nat} (h : Aligned f) (no : ¬ Holds (value f tab) p n)
    (g : Move) (ps : List (Nat × Nat)) (is js : List Nat) (ok : improve tab p n g ps is js = true) :
    ps.map (fun (i,j) => f (pt i) (pt j)) < ps.map (fun (i,j) => g.paint f (pt i) (pt j)) := by
  have read {x y : Point} {i : Nat} (e : Label tab x y i) (a : known p n (n.testBit i) i = true) :
      f x y = n.testBit i := by
    rw [h.label e]
    cases hi : n.testBit i
    · simp [known,hi] at a
      exact force (s := true) no a
    · exact force (s := false) no hi
  induction ps generalizing is js with
  | nil => simp [improve] at ok
  | cons a ps ih =>
    obtain ⟨x,y⟩ := a
    cases is with
    | nil => simp [improve] at ok
    | cons i is =>
      cases js with
      | nil => simp [improve] at ok
      | cons j js =>
        simp only [improve,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
        have ab : g.paint f (pt x) (pt y) = (n.testBit j ^^ g.swap) := congrArg (· ^^ g.swap) (read b d)
        simp only [List.map_cons,read a c,ab]
        split at e
        · next he =>
            rw [beq_iff_eq.mp he]
            exact List.Lex.cons (ih is js e)
        · have l := Bool.and_eq_true_iff.mp e
          exact List.Lex.rel (by rw [Bool.not_eq_true' _ |>.mp l.1,l.2]; exact Bool.false_lt_true)


def better (tab p n code t : Nat) (b : Bool) (dest : List Nat) :=
  let g := makeMove code t b
  decide (∀ i j, g.perm i = g.perm j → i = j) &&
    improve tab p n g pairs [1,2,4,8,3,64,5,65,9,67,6,95,10,97,12,140] dest

theorem symmetry (f : Paint) (h : Best f) (tab p n code t : Nat) (b : Bool) (dest : List Nat)
    (ok : better tab p n code t b dest = true) : Holds (value f tab) p n := by
  by_contra no
  obtain ⟨inj,imp⟩ := Bool.and_eq_true_iff.mp ok
  exact h.max (makeMove code t b) (fun i j => of_decide_eq_true inj i j)
    (lex_better h.toAligned no _ _ _ _ imp)

end GoogologyProofs.GrahamCube.Grid
