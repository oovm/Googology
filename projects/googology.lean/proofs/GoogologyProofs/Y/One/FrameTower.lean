import GoogologyProofs.Y.One.FramePitch

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Nest (up)

variable {s : Word} {n d i : ℕ}

theorem Above.down (h : Above (n+1) s) : Above n s :=
  fun a m => by have := h a m;omega

theorem Above.raise (h : Above n s) (k : ℕ) : Above (n+k) (up k s) := by
  intro x m
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
  have := h a b
  omega

theorem tower_high (h : Above (n+2) s) (d : ℕ) : Above (n+1) (tower n s d) := by
  induction d generalizing n s with
  | zero => exact h.down
  | succ d ih => exact h.down.join (ih (n := n+1) (h.raise 1))

theorem shift (i : ℕ) (s : Word) : up i (up 1 s) = up (i+1) s := by
  simp only [up,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intros
  omega

theorem tower_iff (h : Above (n+2) s) (d : ℕ) :
    Acc (vm (n+1)).Step (tower n s d) ↔
      ∀ i, i ≤ d → Acc (vm (n+1+i)).Step (up i s) := by
  induction d generalizing n s with
  | zero => simp [tower,up]
  | succ d ih =>
    have u : Above (n+1+2) (up 1 s) := h.raise 1
    rw [tower,split h.down (tower_high u d),ih u]
    constructor
    · rintro ⟨a,b⟩ i hi
      cases i with
      | zero => simpa [up] using a
      | succ i =>
        have r := b i (by omega)
        rw [shift,show n+1+1+i = n+1+(i+1) by omega] at r
        exact r
    · intro f
      refine ⟨by simpa [up] using f 0 (by omega),?_⟩
      intro i hi
      rw [shift,show n+1+1+i = n+1+(i+1) by omega]
      exact f (i+1) (by omega)

/-- All copies of the waiting word have smaller length than the
original call. The level and the numeric entries can grow together. -/
theorem promotion (h : Above (n+2) s) :
    Acc (vm (n+1)).Step (s ++ [n+4]) ↔
      ∀ i, Acc (vm (n+1+i)).Step (up i s) := by
  constructor
  · intro a i
    exact (tower_iff h i).mp (a.inv ⟨i,launch h i⟩) i le_rfl
  · intro f
    constructor
    rintro t ⟨d,e⟩
    rw [unique (by rw [tip_end];omega) e (launch h d)]
    exact (tower_iff h d).mpr fun i _ => f i

theorem tower_rank (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) :
    a.rank = ⨆ d, (a.inv (show (vm (n+1)).Step (tower n s d) _ from ⟨d,launch h d⟩)).rank := by
  have high : Above (n+1) (s ++ [n+4]) := List.forall_mem_append.mpr ⟨h.down,by simp⟩
  have big : n+1+2 < tip (s ++ [n+4]) := by rw [tip_end];omega
  exact (evaluate big _ (launch h) (fun d => a.inv ⟨d,launch h d⟩)
    (fun d => rank_lt _ _ (growing high big (launch h d) (launch h (d+1)) (tower_high h _)))).choose_spec

theorem promoted_lt (h : Above (n+2) s) (a : Acc (vm (n+1)).Step (s ++ [n+4])) (i : ℕ) :
    ((promotion h).mp a i).rank < a.rank := by
  have le (d : ℕ) (g : Acc (vm (n+1)).Step (tower n s d)) :
      ((tower_iff h d).mp g d le_rfl).rank ≤ g.rank := by
    clear a
    induction d generalizing n s with
    | zero =>
      have eq : up 0 s = s := by simp [up]
      change Acc (vm (n+1)).Step s at g
      exact le_of_eq (by
        have same {u v : Word} (e : u = v) (a : Acc (vm (n+1)).Step u)
            (b : Acc (vm (n+1)).Step v) : a.rank = b.rank := by cases e;rfl
        exact same eq _ g)
    | succ d ih =>
      have u : Above (n+1+2) (up 1 s) := h.raise 1
      have v := tower_high u d
      have inner := ((split h.down v).mp g).2
      have bound := (ih u inner).trans (strict h.down v g).2
      have same {r k : ℕ} {x y : Word} (er : r = k) (ex : x = y)
          (a : Acc (vm r).Step x) (b : Acc (vm k).Step y) : a.rank = b.rank := by
        cases er;cases ex;rfl
      exact (same (show n+1+(d+1) = n+1+1+d by omega) (shift d s).symm _ _).le.trans bound
  exact (le i (a.inv ⟨i,launch h i⟩)).trans_lt (a.rank_lt_of_rel ⟨i,launch h i⟩)

end Googology.Y.One.Level
end
