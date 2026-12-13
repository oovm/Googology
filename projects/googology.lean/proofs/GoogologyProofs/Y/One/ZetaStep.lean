import GoogologyProofs.Y.One.ZetaFrame

noncomputable section
namespace Googology.Y.One.Zeta
open Nest Ribbon Pitch Ordinal Prime

def payload (v : Word) : ℕ → Word
  | 0 => v ++ [1]
  | d+1 => v ++ ([1] ++ block 0 (payload v d))

def arg (α : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => α+1
  | d+1 => α + weight (arg α d)

theorem front (u : Word) (δ d) : chunks u δ (d+1) = u ++ up δ (chunks u δ d) := by
  induction d with
  | zero => simp [chunks]
  | succ d ih =>
    conv => lhs; rw [chunks,ih]
    conv => rhs; rw [chunks]
    rw [show up δ (chunks u δ d ++ up ((d+1)*δ) u) =
      up δ (chunks u δ d) ++ up δ (up ((d+1)*δ) u) from List.map_append,Even.shifted,
      List.append_assoc,show (d+1+1)*δ = δ+(d+1)*δ by rw [Nat.succ_mul _ δ];omega]

theorem group (v : Word) (k d) :
    chunks (block k (v ++ [1])) 3 d = block k (payload v d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [front,ih,payload,← List.append_assoc,Ribbon.join k (v ++ [1])]
    have h : block k (payload v d) = up k (block 0 (payload v d)) := by
      rw [up,← Ribbon.raised,Nat.zero_add]
    rw [h,Even.shifted,Nat.add_comm 3 k];rfl

theorem lift_pair (k v) : block k (v ++ [1,3]) = block k (v ++ [1]) ++ [k+6] := by
  simp [block,show 3+(k+3) = k+6 by omega]

theorem runs {v : Word} (a : Positive v) (k) :
    Runs k (block k (v ++ [1,3])) (fun d => block k (payload v d)) := by
  intro s p ctx hw d
  rw [up,← Ribbon.raised,lift_pair,← List.append_assoc] at hw ⊢
  rw [up,← Ribbon.raised,← group]
  exact Pitch.instruction_eq (frame a ctx hw) (by omega) hw d

theorem realize {v : Word} {α : Ordinal.{0}} (c : ∀ B, Holds B v α) (d) (B : Base) :
    Holds B (payload v d) (arg α d) := by
  induction d generalizing B with
  | zero => exact one B (c B)
  | succ d ih =>
    have a : Times B (block 0 (payload v d)) (weight (arg α d)) := (ih (derived B)).2 0
    have r : Batch.Rooted [1] 1 := ⟨by decide,rfl,by intro i l h;change i < 1 at h;omega⟩
    simpa only [payload,arg,one_mul] using a r (one B) (c B)

def bound (α : Ordinal.{0}) := ⨆ d, weight (arg α d)

theorem action {v : Word} {α : Ordinal.{0}} (c : ∀ B, Holds B v α) (B : Base) (k) :
    level B k (block k (v ++ [1,3])) (bound α) := by
  have a := (c B).1
  have pos : Positive (v ++ [1,3]) := append_positive a (Even.carried B).1
  have l : (block k (v ++ [1,3])).length = v.length+3+1 := by simp [Ribbon.size]
  have b : 2 < (initial (block k (v ++ [1,3]))).value (v.length+3) :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k pos _ (by omega) (by omega))
  exact closed B k (Ribbon.rooted k pos) l b _ _ (runs a k) (fun d => (realize c d B).2 k)

end Googology.Y.One.Zeta
