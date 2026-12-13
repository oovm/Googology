import GoogologyProofs.Y.One.TrackLevel

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Slope

/-- Each nested delimiter increases the current gap by exactly one. -/
def row (i : ℕ) : ℕ → Word
  | 0 => [1]
  | d+1 => wrap (i+3) (row (i+1) d)

theorem rows (i d) : Core i (row i d) := by
  induction d generalizing i with
  | zero => exact unit i [] (nil i)
  | succ d ih => exact descend (ih (i+1))

theorem translate_row (i d) :
    up (digit i-1) (row i d) =
      [digit i] ++ (List.range d).map (fun j => digit (i+j+1)) := by
  have h := Slope.start i
  induction d generalizing i with
  | zero => simp [row,up];omega
  | succ d ih =>
    rw [row,wrap,show up (digit i-1) ([1] ++ up (i+3) (row (i+1) d)) =
      up (digit i-1) [1] ++ up (digit i-1) (up (i+3) (row (i+1) d)) from List.map_append,
      Even.shifted,show digit i-1+(i+3) = digit (i+1)-1 by rw [increment];omega,
      ih (i+1) (Slope.start _),List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [up,List.map_cons,List.map_nil,show 1+(digit i-1) = digit i by omega,
      List.singleton_append,Function.comp_def,Nat.add_zero]
    have e : (fun j : ℕ => digit (i+1+j+1)) = (fun j => digit (i+(j+1)+1)) := by
      funext j;congr 1;omega
    rw [e]

theorem form (d) : quad d = [1,3] ++ block 0 (row 0 d) := by
  have e := translate_row 0 d
  rw [show digit 0 = 4 by rw [digit,Cascade.start];rfl] at e
  change quad d = [1,3] ++ ([2,5] ++ up 3 (row 0 d))
  rw [show up 3 (row 0 d) = _ from e]
  simp only [Nat.zero_add]
  rfl

theorem ranked (d) : Scope.Ranked (row 0 d) := rows 0 d

end Googology.Y.One.Track
