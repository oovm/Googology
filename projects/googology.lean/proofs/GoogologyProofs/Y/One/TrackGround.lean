import GoogologyProofs.Y.One.TrackLocal

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Pitch

variable {P : Pred} {w p : Word} {r : ℕ} {f : Word → Word}

def part (r : ℕ) (v : Word) : ℕ → Word
  | 0 => v
  | d+1 => v ++ up r (chunks (block 0 v) (r+3) d)

theorem pieces (k r v d) :
    block k (part r v d) = chunks (block k v) (r+3) d := by
  suffices e : block 0 (part r v d) = chunks (block 0 v) (r+3) d by
    rw [← Scope.shifted_block,e,Even.shift_chunks,Scope.shifted_block]
  cases d with
  | zero => rfl
  | succ d =>
    rw [part,suffix,Zeta.front,show 0+3+r = r+3 by omega]

theorem base_parts (m : Model 0 P) {b : ℕ} (t : Ctx 2 r b f)
    (view : ∀ x, P x → Scope.Ranked (f x)) (hp : P p) (hw : lift 2 P w) (d) :
    Scope.Ranked (part r (f (p ++ wrap 2 w)) d) := by
  induction d with
  | zero => exact view _ (hw.2 p hp)
  | succ d ih =>
    have h := preserve m ih
    rw [pieces] at h
    have z := view _ (h _ (root_wrap le_rfl w) hw.2 _ hp)
    rw [← List.append_assoc,translate t] at z
    exact z

theorem ground_run (t : Ctx 2 r 2 f) (h : Positive w) (k) :
    Runs k (block k (f (w ++ [1]))) (fun d => chunks (block k (f w)) (r+1) d) := by
  intro s p ctx hw d
  have e : block (k+s) (f (w ++ [1])) = block (k+s) (f w) ++ [k+s+2+(2+r)] := by
    rw [translate t,suffix];simp [up];omega
  rw [up,← Ribbon.raised,e,← List.append_assoc] at hw ⊢
  have g := Ribbon.rooted (k+s) (pos t le_rfl h)
  obtain ⟨ht,cap⟩ := Tower.root_shape g ctx hw
  rw [← Layer.cap,ht] at cap
  rw [Even.shift_chunks,up,← Ribbon.raised,show r+1 = 2+r-1 by omega]
  exact expand (block_path t h _) (by omega) le_rfl (by rw [show
    (initial _).next.value p.length = 1 from cap]) hw d

theorem ground (m : Model 0 P) : Stable (lift 2 P) [1] := by
  intro w hw
  have pos' := append_positive hw.1 (Scope.positive (Scope.single 0))
  refine ⟨pos',fun p hp => m.check (append_positive (m.positive hp)
    (Nest.positive (root_wrap le_rfl _))) ?_⟩
  intro r b f t _ view
  let g := fun v => f (p ++ wrap 2 v)
  have u : Ctx 2 (r+2) 2 g := .push t (m.positive hp) le_rfl
  change Scope.Ranked (g (w ++ [1]))
  refine Scope.ranked_limit (v := g (w ++ [1])) (g := part r (g w)) (pos u le_rfl pos') ?_
    (base_parts m t view hp hw)
  intro k
  simp only [pieces]
  exact ground_run u hw.1 k

end Googology.Y.One.Track
