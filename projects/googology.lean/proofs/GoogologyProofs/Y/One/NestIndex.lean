import GoogologyProofs.Y.One.NestTower

noncomputable section
namespace Googology.Y.One.Nest
open Prime Graft Ordinal Batch Tower Ribbon

variable (B : Base) {v w : Word} {α β : Ordinal.{0}}

def Holds (v : Word) (α : Ordinal.{0}) :=
  Positive v ∧ ∀ k, level B k (block k v) (Ribbon.weight α)

def Add (w : Word) (β : Ordinal.{0}) :=
  ∀ {v α}, Holds B v α → Holds B (v ++ w) (α + β)

theorem start : Holds B [] 0 := by
  refine ⟨by intro i h;simp at h,fun k => ?_⟩
  rw [Ribbon.weight,add_zero,epsilon_zero_type]
  exact pair B k

theorem up_chain (s k d v) : up s (Ribbon.chain k v d) = Ribbon.chain (k+s) v d := by
  induction d generalizing k with
  | zero => exact (Ribbon.raised k s v).symm
  | succ d ih =>
    rw [Ribbon.chain,Ribbon.chain,show up s (block k v ++ Ribbon.chain (k+1) v d) =
      up s (block k v) ++ up s (Ribbon.chain (k+1) v d) from List.map_append,ih,
      show k+1+s = k+s+1 by omega,show up s (block k v) = block (k+s) v from (Ribbon.raised k s v).symm]

theorem one : Add B [1] 1 := by
  intro v α h
  have pos : Positive (v ++ [1]) := append_positive h.1 (by
    intro i g;change i < 1 at g;rw [show i = 0 by omega];decide)
  refine ⟨pos,fun k => ?_⟩
  have e : block k (v ++ [1]) = block k v ++ [k+4] := by
    simp [block,show 1+(k+3) = k+4 by omega]
  have a := Ribbon.rooted k pos
  rw [e] at a ⊢
  rw [Ribbon.weight,← add_assoc,← Band.epsilon_eq]
  refine closed B k a (j := (block k v).length) (by simp) (by simp [initial])
    (Ribbon.chain k v) (Band.height (zeroIndex+α)) ?_ ?_
  · intro s p ctx hw d
    have shift : up s (block k v ++ [k+4]) = block (k+s) v ++ [k+s+4] := by
      rw [Ribbon.raised];simp [up,show k+4+s = k+s+4 by omega]
    rw [shift] at hw ⊢
    rw [up_chain];exact Ribbon.instruction_eq h.1 ctx hw d
  · intro d
    clear a e
    induction d generalizing k with
    | zero => exact h.2 k
    | succ d ih =>
      rw [Ribbon.chain,Band.height]
      exact ih (k+1) (Ribbon.rooted k h.1) (Band.high _) (h.2 k)

theorem add_limit (a : Rooted w 1) {f : ℕ → Word} {b : ℕ → Ordinal.{0}}
    (run : ∀ s p, Sequence.Legal (p ++ up (s+1) w) → ∀ d,
        instruction (p ++ up (s+1) w) d = some (p ++ up (s+1) (f d)))
    (sub : ∀ d, Add B (f d) (b d)) : Add B w (⨆ d, b d) := by
  intro v α c
  have pv := append_positive c.1 (Nest.positive a)
  refine ⟨pv,fun k => ?_⟩
  let j := (v ++ w).length+1
  have len : (block k (v ++ w)).length = j+1 := Ribbon.size k _
  have big : 2 < (initial (block k (v ++ w))).value j :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k pv _ (by unfold j;omega) (by omega))
  rw [Ordinal.add_iSup,continuous]
  refine closed B k (Ribbon.rooted k pv) len big (fun d => block k (v ++ f d)) _ ?_
    (fun d => (sub d c).2 k)
  intro s p _ hw d
  have eq (u : Word) : up s (block k (v ++ u)) = block (k+s) v ++ up (k+s+2+1) u := by
    rw [up,← Ribbon.raised,join];rfl
  rw [eq,← List.append_assoc] at hw ⊢
  rw [eq,← List.append_assoc]
  exact run _ _ hw d

def Times (v : Word) (α : Ordinal.{0}) :=
  ∀ {w β}, Rooted w 1 → Add B w β → Add B (w ++ v) (β * α)

theorem times_closed : Closed 0 (Times B) := by
  intro v j r _ _ f b run sub w β a h u γ c
  rw [Ordinal.mul_iSup]
  refine add_limit B (extend a (all_gt r)) (f := fun d => w ++ f d) ?_
    (fun d => sub d a h) c
  intro s p hw d
  have ctx : Context (0+(s+1)) (p ++ up (s+1) w) := by
    rw [Nat.zero_add]
    exact ⟨p,_,rfl,by rw [show s+2 = 1+(s+1) by omega];exact root_up a _⟩
  simp only [up,List.map_append,← List.append_assoc] at hw ⊢
  exact run _ _ ctx hw d

theorem times_finite (f : Times B v α) (r : Rooted v 2) (d : ℕ) :
    Times B (copies v d) (α ^ (d+1)) := by
  intro w β a h u γ c
  induction d generalizing u γ with
  | zero => rw [pow_one];exact f a h c
  | succ d ih =>
    rw [copies_succ,← List.append_assoc w,pow_succ α (d+1),← mul_assoc]
    exact f (extend_copies a r d) (fun {_ _} g => ih g) c

theorem repeat_add (r : Rooted w 1) (f : Add B w β) : Add B (w ++ [2]) (β * ω) := by
  intro v α c
  have cofinal : (⨆ d : ℕ, (↑(d+1 : ℕ) : Ordinal)) = ω := by
    rw [← iSup_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i : ℕ => (i : Ordinal)) (d+1)
    · exact Ordinal.iSup_le fun d => (show (d : Ordinal) ≤ ↑(d+1 : ℕ) by
        rw [Nat.cast_succ];exact le_self_add).trans
          (Ordinal.le_iSup (fun i : ℕ => (↑(i+1 : ℕ) : Ordinal)) d)
  rw [← cofinal,Ordinal.mul_iSup]
  refine add_limit B (extend r ?_) (f := copies w) ?_ ?_ c
  · intro i l;change i < 1 at l;rw [show i = 0 by omega];decide
  · intro s p _ d
    rw [up_copies]
    simpa only [up,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      show 2+(s+1) = 1+(s+1)+1 by omega] using Batch.repeat_eq (root_up r (s+1)) p d
  · intro d u γ a
    induction d with
    | zero => simpa only [copies,Nat.zero_add,Nat.cast_one,mul_one] using f a
    | succ d ih =>
      rw [copies_succ,← List.append_assoc,Nat.cast_succ,mul_add,mul_one,← add_assoc]
      exact f ih

end Googology.Y.One.Nest
