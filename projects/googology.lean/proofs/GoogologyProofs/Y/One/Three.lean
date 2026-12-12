import GoogologyProofs.Y.One.Mask

namespace Googology.Y.One
open BM4

namespace Chart
variable {s : Tape} (c : Chart s)
include c

theorem instruction_eq (live : s ≠ []) (d : ℕ) :
    instruction (Zero.word s) d = some (Zero.word (BM4.expand s d)) := by
  let n := s.length-1
  let m := initial (Zero.word s)
  have pos := List.length_pos_iff.mpr live
  have len : s.length = n+1 := by omega
  have hi : n < s.length := by omega
  obtain ⟨_,mk⟩ := c.marked
  have same : Zero.Same (m.diagram n) s := by
    refine ⟨by simp [Layer.diagram,len],?_⟩
    intro i l
    unfold Layer.diagram
    rw [read_tab (by omega)]
    exact (c.column l).1
  have last : (Zero.word s)[n]?.getD 1 = Zero.read s n 0 := by
    rw [List.getElem?_eq_getElem (by simpa using hi),Zero.word_get];rfl
  unfold instruction
  simp only [Zero.word_length,show s.length-1 = n from rfl,last]
  cases h : (cell s n).height with
  | zero =>
    have g : grow s = s := by simp only [grow,show s.length-1 = n from rfl,h]
    rw [Zero.past h.le,ite_eq_left rfl,BM4.expand,Function.iterate_fixed g,Flat.word_drop]
  | succ k =>
    have u : k < (cell s n).height := by omega
    have lt := (mk.back n hi k u).1
    have diff : Zero.read s n 0 ≠ 1 := by
      rw [Zero.active mk hi (by omega)]
      exact (lt_of_le_of_lt (show 1 ≤ Zero.read s n 1 from Zero.positive _ _ _)
        (Nat.lt_add_of_pos_right (Zero.positive _ _ _))).ne'
    rw [ite_eq_right diff]
    have cp := (c.column hi).1
    exact (finish (m := m) (cp.height.trans h) (cp.parent k u) lt
      (fun i l => (c.column (by omega)).2) d).trans
        (congrArg some (same.expand mk live d).words)

theorem accessible_word : Acc raw.Step (Zero.word s) := by
  obtain ⟨_,m⟩ := c.marked
  have acc := BM4.accessible m
  clear m
  induction acc with
  | intro t _ ih =>
    constructor
    rintro y ⟨d,live,eq⟩
    have ne := (Zero.Native.nonempty _).mp live
    rw [c.instruction_eq ne d] at eq
    obtain rfl := Option.some.inj eq
    exact ih (BM4.expand t d) ⟨d,ne,rfl⟩ (c.expand ne d)

end Chart

theorem powers_accessible (n : ℕ) : Acc raw.Step (Lift.branch n) := by
  rw [← taper_word]
  exact (taper_chart n).accessible_word

theorem three_raw : Acc raw.Step [1,3] := by
  constructor
  rintro y ⟨n,_,e⟩
  rw [lifted_branch] at e
  exact Option.some.inj e ▸ powers_accessible n

theorem three_accessible : Acc program.Step (One.seed 1) :=
  InvImage.accessible (r := raw.Step) (a := One.seed 1) Subtype.val three_raw

theorem through_three {x : Term} (le : x.val ≤ [1,3]) : Acc program.Step x := by
  rcases le.lt_or_eq with lt | eq
  · have p : program.Steps x (One.seed 1) := by rw [paths];exact lt
    exact accessible_of_path p three_accessible
  · exact (Subtype.ext eq : x = One.seed 1).symm ▸ three_accessible

theorem three_terminates :
    (raw.generated (fun w => w = [1,3])).Terminates := by
  constructor
  intro x
  have acc {w} (h : Lift.FromSeed raw w) : Acc raw.Step w := by
    induction h with
    | start e => rw [show _ = [1,3] from e];exact three_raw
    | next _ e ih => exact ih.inv e
  exact InvImage.accessible (r := raw.Step) (a := x) Subtype.val (acc x.property)

end Googology.Y.One
