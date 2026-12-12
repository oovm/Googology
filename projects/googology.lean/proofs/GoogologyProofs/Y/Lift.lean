import GoogologyProofs.Y.Limit

noncomputable section
namespace Googology.Y.Lift
open Ordinal

/-- Columns with one extra copy of the preceding value at each lift. -/
def double : ℕ → ℕ
  | 0 => 1
  | i+1 => double i + double i

theorem double_eq (i) : double i = 2^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [double,ih,pow_succ,Nat.mul_two]

def branch (n : ℕ) := (List.range (n+1)).map double

theorem increasing : StrictMono branch := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : branch (n+1) = branch n ++ [double (n+1)] := by
    unfold branch
    rw [List.range_succ (n := n+1),List.map_append]
    rfl
  rw [h]
  have z : List.Lex (· < ·) ([] : List ℕ) [double (n+1)] := .nil
  change List.Lex (· < ·) (branch n) (branch n ++ [double (n+1)])
  simpa only [List.append_nil] using List.Lex.append_left _ z (branch n)

private theorem stair_lt (n : ℕ) : Flat.stair n < branch 2 := by
  change Flat.stair n < [1,2,4]
  match n with
  | 0 => exact List.Lex.cons List.Lex.nil
  | 1 => exact List.Lex.cons (List.Lex.cons List.Lex.nil)
  | n+2 =>
    simp only [Flat.stair,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact List.Lex.cons (List.Lex.cons (.rel (by decide)))

theorem flat_lt (x : Flat.Term) (n : ℕ) : x.val < branch (n+2) := by
  have bound {w} (h : Flat.Standard w) : w < branch 2 := by
    induction h with
    | start e => obtain ⟨i,rfl⟩ := e; exact stair_lt i
    | @next a b h step ih =>
      have l : Flat.Earlier ⟨b,.next h step⟩ ⟨a,h⟩ := Flat.sound step
      exact lt_trans l ih
  exact (bound x.property).trans_le (increasing.monotone (by omega))

theorem below (n : ℕ) : branch (n+2) < [1,3] := by
  simp only [branch,List.range_succ_eq_map,List.map_cons,List.map_map]
  exact List.Lex.cons (.rel (by decide))

abbrev Index := Sum Flat.Term ℕ
abbrev OrderRel := Sum.Lex Flat.Earlier (fun a b : ℕ => a < b)
def display : Index → List ℕ
  | .inl x => x.val
  | .inr n => branch (n+2)

theorem reflects {x y : Index} : display x < display y ↔ OrderRel x y := by
  cases x <;> cases y
  · exact ⟨fun h => .inl h,fun h => by cases h; assumption⟩
  · exact ⟨fun _ => .sep _ _,fun _ => flat_lt _ _⟩
  · exact ⟨fun h => (lt_asymm (flat_lt _ _) h).elim,fun h => by cases h⟩
  · simp only [display,increasing.lt_iff_lt,Nat.add_lt_add_iff_right]
    exact ⟨fun h => .inr h,fun h => by cases h; assumption⟩

theorem segment_type : type OrderRel = ε₀ + ω := by
  unfold OrderRel
  rw [type_sum_lex,Flat.limit,type_nat_lt]

/-- The lower bound asks only for particular instructions. No global
    convergence or exhaustiveness of the selected words is assumed here. -/
structure Routes (M : VM (List ℕ) ℕ) : Prop where
  lift : ∀ n, M.exec [1,3] n (branch n)
  stairs : ∀ n, M.exec [1,2,4] n (Flat.stair (n+1))
  flat : ∀ {w v}, Flat.Standard w → Flat.machine.Step v w → M.Step v w

def FromSeed (M : VM (List ℕ) ℕ) := M.Generated (fun x => x = [1,3])
abbrev State (M : VM (List ℕ) ℕ) := {w // FromSeed M w}
abbrev Before (M : VM (List ℕ) ℕ) (x y : State M) := x.val < y.val

variable {M : VM (List ℕ) ℕ} (p : Routes M)
include p

theorem reachable (x : Index) : FromSeed M (display x) := by
  have start : FromSeed M [1,3] := .start rfl
  have pow (n) : FromSeed M (branch n) := .next start ⟨n,p.lift n⟩
  cases x with
  | inr n => exact pow _
  | inl x =>
    change FromSeed M x.val
    have q := x.property
    generalize x.val = w at *
    induction q with
    | start e =>
      obtain ⟨n,rfl⟩ := e
      cases n with
      | zero => exact pow 0
      | succ n => exact .next (pow 2) ⟨n,p.stairs n⟩
    | next std e ih => exact .next ih (p.flat std e)

theorem lower [IsWellOrder (State M) (Before M)] :
    ε₀ + ω ≤ typein (Before M) (⟨[1,3],.start rfl⟩ : State M) := by
  let top : State M := ⟨[1,3],.start rfl⟩
  have lt (x : Index) : display x < top.val := by
    cases x with
    | inl a => exact lt_trans (flat_lt a 0) (below 0)
    | inr n => exact below n
  let f : OrderRel ↪r Subrel (Before M) (fun a => Before M a top) :=
    RelEmbedding.ofMonotone (fun x => ⟨⟨display x,reachable p x⟩,lt x⟩)
      (fun _ _ h => reflects.mpr h)
  rw [← segment_type,← type_subrel]
  exact f.ordinal_type_le

end Googology.Y.Lift
