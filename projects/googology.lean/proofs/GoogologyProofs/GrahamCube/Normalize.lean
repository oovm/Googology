module
public import GoogologyProofs.GrahamCube.Cells
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Max

/-! Normalization by a maximal 16-bit prefix, not by assuming a majority. -/
@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid

structure Move where
  perm : Fin 4 → Fin 4
  flip : Inner
  swap : Bool

def Move.act (g : Move) (x : Inner) : Inner := fun i => x (g.perm i) ^^ g.flip i
def Move.map (g : Move) (x : Point) : Point := (g.act x.1,x.2)
def Move.paint (g : Move) (f : Paint) : Paint := fun a b => f (g.map a) (g.map b) ^^ g.swap

variable {f : Paint} {g : Move}

private theorem same_act {x y z w : Inner} (h : Same x y z w) :
    Same (g.act x) (g.act y) (g.act z) (g.act w) := by
  intro i
  have e := h (g.perm i)
  unfold Move.act
  cases g.flip i
  · simpa using e
  · revert e
    cases x (g.perm i) <;> cases y (g.perm i) <;> cases z (g.perm i) <;> cases w (g.perm i) <;> decide

private theorem short_act {x y : Inner} (h : Short x y) (inj : Function.Injective g.perm) :
    Short (g.act x) (g.act y) := by
  intro i j a b
  apply inj
  exact h _ _ (fun e => a (by simp [Move.act,e])) (fun e => b (by simp [Move.act,e]))

theorem Aligned.act (h : Aligned f) (inj : Function.Injective g.perm) : Aligned (g.paint f) := by
  constructor
  · exact fun a b => congrArg (fun t => t ^^ g.swap) (h.sym _ _)
  · exact fun _ _ _ _ _ _ _ _ e => congrArg (fun t => t ^^ g.swap) (h.signed _ _ _ _ _ _ _ _ (same_act e))
  · exact fun _ _ _ _ => congrArg (fun t => t ^^ g.swap) (h.inside _ _ _ _)
  · exact fun _ _ e => congrArg (fun t => t ^^ g.swap) (h.nine _ _ (short_act e inj))
  · exact fun _ => congrArg (fun t => t ^^ g.swap) (h.one _)

theorem Move.pull (inj : Function.Injective g.perm) (h : Won (g.paint f)) : Won f := by
  have mono : Function.Injective g.map := by
    intro x y e
    have eq : g.act x.1 = g.act y.1 := congrArg Prod.fst e
    refine Prod.ext (funext fun i => ?_) (show (g.map x).2 = (g.map y).2 from congrArg Prod.snd e)
    obtain ⟨j,rfl⟩ := inj.bijective_of_finite.surjective i
    simpa [Move.act] using congrFun eq j
  obtain ⟨x,y,z,w,t,xy,xz,⟨r,a,b⟩,six⟩ := h
  refine ⟨g.map x,g.map y,g.map z,g.map w,t ^^ g.swap,mono.ne xy,mono.ne xz,⟨?_,a,b⟩,?_⟩
  · intro i
    rcases r (g.perm i) with ⟨p,q⟩|⟨p,q⟩ <;> simp [Move.map,Move.act,Pattern,p,q]
  · have back {u v : Point} (e : g.paint f u v = t) : f (g.map u) (g.map v) = (t ^^ g.swap) := by
      rw [← e]; simp [Move.paint]
    obtain ⟨a,b,c,d,e,i⟩ := six
    exact ⟨back a,back b,back c,back d,back e,back i⟩

def pt (i : Nat) : Point := (fun j => i.testBit j.val,i.testBit 4,i.testBit 5)

def pairs : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(0,8),(0,3),(1,2),(0,5),(1,4),(0,9),(1,8),
   (0,6),(2,4),(0,10),(2,8),(0,12),(4,8)]

def score (f : Paint) := pairs.map fun (i,j) => f (pt i) (pt j)

structure Best (f : Paint) : Prop extends Aligned f where
  avoid : ¬ Won f
  max : ∀ g : Move, Function.Injective g.perm → ¬ (score f < score (g.paint f))

private theorem maximum {α : Type} [Fintype α] (P : α → Prop) (s : α → List Bool) (a : α) (ha : P a) :
    ∃ d, P d ∧ ∀ b, P b → s b ≤ s d := by
  classical
  let t := Finset.univ.filter P
  obtain ⟨d,hd,top⟩ := Finset.exists_max_image t s ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  exact ⟨d,(Finset.mem_filter.mp hd).2,fun b h => top b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

theorem normalize (h : Aligned f) (a : ¬ Won f) : ∃ d, Best d := by
  classical
  obtain ⟨d,⟨al,no⟩,top⟩ := maximum (fun d => Aligned d ∧ ¬ Won d) score f ⟨h,a⟩
  exact ⟨d,al,no,fun g inj => not_lt_of_ge (top (g.paint d) ⟨al.act inj,fun e => no (Move.pull inj e)⟩)⟩

end GoogologyProofs.GrahamCube.Grid
