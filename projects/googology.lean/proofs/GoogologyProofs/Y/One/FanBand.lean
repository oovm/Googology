import GoogologyProofs.Y.One.FanShape

noncomputable section
namespace Googology.Y.One.Fan
open Nest Track Ribbon

def roll (i n : ℕ) : ℕ → Word
  | 0 => body 1 i n
  | d+1 => body 1 i n ++ up (i+3) (roll (i+1) n d)

theorem first (z i b) : sum (seed z i) 1 b = i+2+b := by
  induction b with
  | zero => rw [sum];rfl
  | succ b ih => rw [sum,sum,ih,show seed z i 0 = 1 by rfl];omega

theorem next (z i b) : sum (seed z i) 2 (b+1) = sum (seed (z+i+3) (i+1)) 2 b := by
  induction b with
  | zero =>
    conv => lhs;rw [sum,first,sum]
    rw [sum];simp [seed];omega
  | succ b ih =>
    conv => lhs;rw [sum,first,ih]
    conv => rhs;rw [sum,first]
    rw [show 1+1 = (2 : ℕ) by rfl]
    omega

theorem head (z i n) : group (seed z i) 2 n 0 = body z i n := by
  rw [group,next,sum,sum];rfl

theorem front (z i n d) :
    groups (seed z i) 2 n (d+1) = body z i n ++ groups (seed (z+i+3) (i+1)) 2 n d := by
  have move (k) : group (seed z i) 2 n (k+1) = group (seed (z+i+3) (i+1)) 2 n k := by
    rw [group,group,next,next]
  induction d with
  | zero => rw [groups,groups,groups,head,move]
  | succ d ih =>
    conv => lhs;rw [groups,ih,move,List.append_assoc]
    conv => rhs;rhs;rw [groups]

theorem shifted (s i n) : up s (body 1 i n) = body (s+1) i n := by
  simp [body,up];omega

theorem groups_eq (s i n d) : up s (roll i n d) = groups (seed (s+1) i) 2 n d := by
  induction d generalizing s i with
  | zero => rw [roll,shifted,groups,head]
  | succ d ih =>
    rw [roll,front,show up s (body 1 i n ++ up (i+3) (roll (i+1) n d)) =
      up s (body 1 i n) ++ up s (up (i+3) (roll (i+1) n d)) from List.map_append,
      shifted,Even.shifted,ih,show s+(i+3)+1 = s+1+i+3 by omega]

theorem runs (i n) : RunsAt (i+2) (body 1 i (n+1)) (roll i n) := by
  intro s p hw atRoot d
  rw [shifted] at hw atRoot ⊢
  rw [groups_eq]
  exact step (by omega) atRoot hw d

theorem wrap_eq (i n) : wrap (i+3) (List.replicate n 2) = body 1 i n := by
  simp [wrap,body,up];omega

theorem flat (i n) : Core (i+1) (List.replicate n 2) := by
  induction n generalizing i with
  | zero => exact Track.nil _
  | succ n ih =>
    have copy (d i Q) (q : Good i Q) : Stable Q (roll i n d) := by
      induction d generalizing i Q with
      | zero => rw [roll,← wrap_eq];exact (ih i).2 Q q
      | succ d rec =>
        have a := rec (i+1) _ (good (i+1)) _ (ih i)
        have g := a.2 Q q
        rw [wrap_plus,wrap_eq] at g
        exact g
    refine ⟨?_,fun Q q => ?_⟩
    · intro j l
      simp [initial,List.getElem?_eq_getElem l]
    · have a := root_wrap (by omega : 2 ≤ i+3) (List.replicate (n+1) 2)
      rw [wrap_eq] at a ⊢
      exact limit q a (runs i n) (fun d => copy d _ _ q)

theorem ranked (n) : Scope.Ranked (body 1 0 n) := by
  rw [← wrap_eq];exact descend (flat 0 n)

end Googology.Y.One.Fan
