import GoogologyProofs.Y.One.Slope

noncomputable section
namespace Googology.Y.One.Slope
open Nest Ribbon Scope Pitch

variable {n k : ℕ} {p w v : Word}

/-- The old spine identifies the parent even when its rightmost delimiter
has arbitrarily many fillers to its right. -/
theorem diff (a : Spine n v) (ctx : Tower.Context k p) (tail : Word)
    (hw : Sequence.Legal (p ++ block k v ++ strip (k+4+2*n) 2 w ++ tail)) :
    (initial (p ++ block k v ++ strip (k+4+2*n) 2 w ++ tail)).next.value
      (p ++ block k v).length = 2 := by
  let z := k+4+2*n
  let j := (p ++ block k v).length
  let m := initial (p ++ block k v ++ strip z 2 w ++ tail)
  have root : m.next.value p.length = 1 := by
    rw [List.append_assoc] at hw
    obtain ⟨ht,cap⟩ := Tower.root_shape (Ribbon.rooted k a.pos) ctx hw
    rw [← Layer.cap,ht] at cap
    unfold m
    rw [List.append_assoc];exact cap
  have b : m.value j = z := base _ _ _ _ _
  obtain ⟨q,_,e,c,_⟩ := Scope.locate (p := p) (k := k) a (strip z 2 w ++ tail)
    (by rw [List.append_assoc]) root
  have par : m.parent j = some (p.length+q) := by
    rw [Layer.parent,b,show j = p.length+(block k v).length from List.length_append];exact e
  change m.value (p.length+q) = _ at c
  change m.next.value j = _
  simp only [Layer.next,par,b,c,z];omega

def pack (w : Word) := strip 1 2 w

theorem shifted (s) (w) : up s (pack w) = strip (1+s) 2 w := by
  rw [pack,strip,strip,show up s ([1] ++ up (1+2) w) = up s [1] ++ up s (up (1+2) w)
    from List.map_append,Even.shifted,show s+(1+2) = 1+s+2 by omega];rfl

theorem run (a : Spine n v) (h : Positive w) (k) :
    Runs k (block k (v ++ up (2*n) (pack (w ++ [1]))))
      (fun d => block k (v ++ up (2*n) (chunks (pack w) 2 d))) := by
  intro s p ctx hw d
  let z := k+s+4+2*n
  have e : up (k+s+2*n+3) (pack (w ++ [1])) = strip z 2 w ++ [z+2+1] := by
    rw [shifted,show 1+(k+s+2*n+3) = z by unfold z;omega]
    simp only [strip,up,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [Nat.add_comm 1]
  rw [up,← Ribbon.raised] at hw ⊢
  rw [show up s (block k (v ++ up (2*n) (chunks (pack w) 2 d))) =
    block (k+s) (v ++ up (2*n) (chunks (pack w) 2 d)) from (Ribbon.raised _ _ _).symm]
  rw [suffix,e,← List.append_assoc,← List.append_assoc] at hw
  have u := step (by unfold z;omega : 2 ≤ z) (by decide : 0 < 2) h (diff a ctx _ hw) hw d
  rw [suffix,e,← List.append_assoc,← List.append_assoc,suffix,Even.shift_chunks,shifted,
    show 1+(k+s+2*n+3) = z by unfold z;omega,← List.append_assoc]
  exact u

def Ready (w : Word) := Positive w ∧ ∀ n, Stable n (pack w)

theorem all_copies (r : Ready w) (d n) : Stable n (chunks (pack w) 2 d) := by
  induction d generalizing n with
  | zero => exact r.2 n
  | succ d ih =>
    rw [Zeta.front]
    have b : Valid (n+1) (up 1 w) := by
      refine ⟨up_pos r.1 _,?_⟩
      rw [Scope.bind,Even.shifted];exact r.2 n
    have c := ih (n+1) _ b
    have g := c.2
    rw [bind_append,Scope.bind,Even.shifted] at g
    exact g

theorem extend (r : Ready w) : Ready (w ++ [1]) := by
  have pos := append_positive r.1 (Scope.positive (single 0))
  have pos' : Positive (pack (w ++ [1])) := by
    have e : pack (w ++ [1]) = Scope.bind (up 1 (w ++ [1])) := by rw [Scope.bind,Even.shifted];rfl
    rw [e];exact Nest.positive (root_bind _)
  refine ⟨pos,fun n p a => of_trail (append_positive (Scope.positive a) pos') ?_⟩
  intro f t
  have path := spine t (Scope.positive a)
  rw [trail_append t]
  refine ranked_limit (g := fun d => f p ++ up (2*n) (chunks (pack w) 2 d))
    (append_positive path.pos (up_pos pos' _)) (run path r.1) ?_
  intro d
  rw [← trail_append t]
  exact apply_trail t (all_copies r d n _ a)

theorem empty : Ready [] := ⟨Scope.positive (Scope.nil 0),Scope.unit⟩

theorem flat (d) : Ready (List.replicate d 1) := by
  induction d with
  | zero => exact empty
  | succ d ih => rw [List.replicate_succ'];exact extend ih

theorem ranked (r : Ready w) : Ranked (pack w) := r.2 0 [] (Scope.nil 0)

end Googology.Y.One.Slope
