import GoogologyProofs.Y.One.ScopeFrame

noncomputable section
namespace Googology.Y.One.Scope
open Nest Ribbon Pitch

variable {v w p : Word} {n : ℕ} {f : Word → Word}

def pieces (n : ℕ) (v : Word) (d : ℕ) := chunks (block 0 v) (2*n+3) d

def part (n : ℕ) (v : Word) : ℕ → Word
  | 0 => v
  | d+1 => v ++ up (2*n) (pieces n v d)

theorem group (n v d) : pieces n v d = block 0 (part n v d) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [pieces,Zeta.front,part,suffix,Nat.zero_add];rfl

theorem all_parts (t : Trail n f) (a : Valid n p) (b : Valid (n+1) w) (d) :
    Ranked (part n (f (p ++ bind w)) d) := by
  induction d with
  | zero => exact apply_trail t (b.2 p a)
  | succ d ih =>
    let v := f (p ++ bind w)
    have h : Preserve n (pieces n v d) := by rw [group];exact preserve ih n
    have u := h _ (root_bind w) b.2 p a
    have l := apply_trail t u
    rw [← List.append_assoc,trail_append t] at l
    exact l

theorem bump (t : Trail n f) (a : Valid n p) (b : Valid (n+1) w) :
    Ranked (f (p ++ bind (w ++ [1]))) := by
  let v := f (p ++ bind w)
  have path : Spine (n+1) v := spine (f := fun u => f (p ++ bind u)) (w := w) (.push t a) b.1
  have e : f (p ++ bind (w ++ [1])) = v ++ [2*(n+1)+1] := by
    rw [bind_append,← List.append_assoc,trail_append t,Even.shifted]
    change v ++ [1+(2*n+2)] = _
    rw [show 1+(2*n+2) = 2*(n+1)+1 by omega]
  rw [e]
  refine ranked_limit (g := part n v) (append_positive path.pos ?_) ?_ (all_parts t a b)
  · intro i h;change i < 1 at h;rw [show i = 0 by omega]
    change 0 < 2*(n+1)+1;omega
  intro k
  have eq (d) : block k (part n v d) = chunks (block k v) (2*(n+1)+1) d := by
    rw [← shifted_block,← group,pieces,Even.shift_chunks,shifted_block]
    rw [show 2*(n+1)+1 = 2*n+3 by omega]
  have g := runs path k
  simp only [eq]
  exact g

theorem unit (n) : Stable n [1] := by
  intro w b
  cases n with
  | zero =>
    obtain ⟨α,h⟩ := (show Ranked w from b)
    exact ⟨α+1,fun B => Nest.one B (h B)⟩
  | succ n =>
    have pos : Positive [1] := by
      intro i h;change i < 1 at h;rw [show i = 0 by omega];decide
    refine ⟨append_positive b.1 pos,fun p a => ?_⟩
    refine of_trail (append_positive (positive a) (Nest.positive (root_bind _))) ?_
    exact fun _ t => bump t a b

theorem nil (n) : Valid n [] := by
  cases n with
  | zero => exact ⟨0,Nest.start⟩
  | succ n => exact ⟨by intro i l;simp at l,fun p a => unit n p a⟩

theorem single (n) : Valid n [1] := unit n [] (nil n)

def odds (d : ℕ) := (List.range (d+1)).map (fun i => 1+2*i)

theorem odds_next (d) : odds (d+1) = bind (odds d) := by
  rw [odds,List.range_succ_eq_map,odds,bind,up,List.map_cons,List.map_map,List.map_map]
  simp only [List.singleton_append,Function.comp_def]
  congr 2

theorem valid_odds (d n) : Valid n (odds d) := by
  induction d generalizing n with
  | zero => exact single n
  | succ d ih =>
    rw [odds_next]
    exact (ih (n+1)).2 [] (nil n)

theorem row_eq (d) : Even.row d = block 0 (odds d) := by
  simp only [Even.row,block,odds,List.map_map,Function.comp_def]
  have e : (fun i : ℕ => 1+2*i+(0+3)) = (fun i => 4+2*i) := by funext;omega
  rw [e]

theorem row_ranked (d) : Ranked (odds d) := valid_odds d 0

end Googology.Y.One.Scope
