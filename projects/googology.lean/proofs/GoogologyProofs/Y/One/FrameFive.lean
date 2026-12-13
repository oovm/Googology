import GoogologyProofs.Y.One.FrameEntry

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal Double
open Nest (up)

theorem chain (d n : ℕ) :
    Tower.chain n d = (n+2) :: tower n [n+5] d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [Tower.chain,tower,ih]
    rfl

theorem weight (d : ℕ) : Suffix.weight (nest H d) = Tower.height d := by
  have fp : ω ^ H = H := Prime.zero_fixed
  induction d with
  | zero => rw [Suffix.weight,nest,fp,fp,Tower.height]
  | succ d ih =>
    rw [Tower.height,← ih,Suffix.weight,Suffix.weight,nest,opow_add,fp,opow_mul,fp]

theorem initial_column (d : ℕ) (b : Acc (vm 1).Step (tower 0 [5] d)) :
    b.rank = nest H d := by
  have g : Tail (tower 0 [5] d) := tower_high (by simp [Above]) d
  have eq : Graft.word (Ladder.child d) = Graft.word (Prime.seed 1) ++ 2 :: tower 0 [5] d := by
    rw [Tower.word_eq,chain];rfl
  have v := (Suffix.factor g b (p := Prime.seed 1) (z := Ladder.child d)
    three_accessible eq).choose_spec
  have eqH : H * Suffix.weight b.rank = H * Tower.height d :=
    (congrArg (· * Suffix.weight b.rank)
      (show H = Triangle.before three_accessible from One.First.initial_type.symm)).trans
      (v.symm.trans (Tower.rank d).choose_spec)
  have id : Suffix.weight b.rank = Suffix.weight (nest H d) :=
    ((isNormal_mul_right Double.positive).strictMono.injective eqH).trans (weight d).symm
  have inj := (isNormal_opow (a := (ω : O)) one_lt_omega0).strictMono.injective
  exact inj (inj id)

theorem strip {s : Word} {n : ℕ} (h : Above (n+2) s)
    (e : ∀ d, ∃ b : Acc (vm (n+1)).Step (tower n s d), b.rank = nest H d) :
    ∀ d, ∃ b : Acc (vm (n+2)).Step (tower (n+1) (up 1 s) d), b.rank = nest H d := by
  intro d
  have g := tower_high (n := n+1) (s := up 1 s) (h.raise 1) d
  obtain ⟨a,v⟩ := e (d+1)
  obtain ⟨b,r⟩ := e 0
  have c := ((split h.down g).mp a).2
  have x := height h.down g a b c
  have y : b.rank = H := r
  have z : H + ω ^ c.rank = H + ω ^ nest H d := by
    calc
      _ = b.rank + ω ^ c.rank := congrArg (· + ω ^ c.rank) y.symm
      _ = a.rank := x.symm
      _ = nest H (d+1) := v
      _ = _ := rfl
  exact ⟨c,(isNormal_opow one_lt_omega0).strictMono.injective
    ((isNormal_add_right H).strictMono.injective z)⟩

theorem columns (i d : ℕ) :
    ∃ b : Acc (vm (i+1)).Step (tower i [i+5] d), b.rank = nest H d := by
  induction i generalizing d with
  | zero =>
    have a := five_four.inv (show (vm 1).Step (tower 0 [5] d) [5,4] from
      ⟨d,launch (n := 0) (s := [5]) (by simp [Above]) d⟩)
    exact ⟨a,initial_column d a⟩
  | succ i ih => exact strip (n := i) (s := [i+5]) (by simp [Above]) ih d

theorem five : Uniform 0 [5] H := by
  intro i
  rw [show up i [5] = [i+5] by simp [up,Nat.add_comm],Nat.zero_add]
  exact columns i 0

theorem fives_height (i k : ℕ) (a : Acc (vm (i+1)).Step ((i+5) :: List.replicate k (i+4))) :
    a.rank = epsilon (Prime.zeroIndex + ↑k) := by
  have f : Uniform i [i+5] (epsilon Prime.zeroIndex) := by
    have u := five.move i
    rw [Nat.zero_add,show up i [5] = [i+5] by simp [up,Nat.add_comm]] at u
    rw [Prime.epsilon_zero_type]
    exact u
  exact (f.iterate (by simp [Above]) k).base.choose_spec

end Googology.Y.One.Level
end
