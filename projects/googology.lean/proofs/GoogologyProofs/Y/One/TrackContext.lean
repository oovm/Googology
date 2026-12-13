import GoogologyProofs.Y.One.Track

namespace Googology.Y.One.Track
open Nest Ribbon Batch

def wrap (t : ℕ) (v : Word) := [1] ++ up t v

inductive Ctx (t : ℕ) : ℕ → ℕ → (Word → Word) → Prop
  | root : Ctx t 0 t id
  | push {r b f p c} : Ctx t r b f → Positive p → t ≤ c →
      Ctx t (r+c) c (fun w => f (p ++ wrap c w))

variable {r b t z c s l : ℕ} {v w p : Word} {f g : Word → Word}

theorem root_wrap (h : 2 ≤ t) (w : Word) : Rooted (wrap t w) 1 := by
  refine ⟨by decide,rfl,fun i a u => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    simp [wrap,up] at u
    simp [wrap,up,List.getElem?_eq_getElem u];omega

theorem wrap_plus (t v w) : wrap t (v ++ w) = wrap t v ++ up t w := by
  simp only [wrap,up,List.map_append,List.append_assoc]

theorem translate (a : Ctx t r b f) (v w : Word) :
    f (v ++ w) = f v ++ up r w := by
  induction a generalizing v w with
  | root => simp [up]
  | @push r b f p c _ _ _ ih =>
    dsimp only
    rw [wrap_plus,← List.append_assoc,ih (p ++ wrap c v) (up c w),Even.shifted]

theorem pos (a : Ctx t r b f) (ht : 2 ≤ t) (u : Positive w) : Positive (f w) := by
  induction a generalizing w with
  | root => exact u
  | push _ h l ih => exact ih (append_positive h (Nest.positive (root_wrap (ht.trans l) _)))

theorem compose (a : Ctx t r b f) (h : Ctx c s l g) (le : t ≤ c) :
    ∃ k, Ctx t (r+s) k (fun w => f (g w)) := by
  induction h with
  | root => exact ⟨_,a⟩
  | @push s l g p x _ y z ih =>
    obtain ⟨k,h⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨x,.push h y (le.trans z)⟩

/-- A shell has the same shift on the payload at all depths. -/
def shell (t z : ℕ) (u v : Word) := u ++ up (z+t-1) v

theorem shifted_wrap (s t : ℕ) (h : 2 ≤ t) (w) :
    up s (wrap t w) = Slope.strip (s+1) (t-1) w := by
  rw [wrap,Slope.strip,show up s ([1] ++ up t w) = up s [1] ++ up s (up t w)
    from List.map_append,Even.shifted,show s+1+(t-1) = s+t by omega,Nat.add_comm s 1];rfl

theorem path (a : Ctx t r b f) (ht : 2 ≤ t) (hz : 2 ≤ z) (u : Word)
    (h : ∀ v, Positive v → Start t z (shell t z u v)) (hw : Positive w) :
    Path t z (t+r) b (shell t z u (f w)) := by
  induction a generalizing w with
  | root => exact .base (h _ hw)
  | @push r b f p c a y g ih =>
    dsimp only
    rw [translate a,shell,show up (z+t-1) (f p ++ up r (wrap c w)) =
      up (z+t-1) (f p) ++ up (z+t-1) (up r (wrap c w)) from List.map_append,
      Even.shifted,shifted_wrap _ _ (ht.trans g),← List.append_assoc,
      show z+t-1+r+1 = z+(t+r) by omega,← Nat.add_assoc]
    exact .add (ih y) g hw

theorem block_path (a : Ctx 2 r b f) (hw : Positive w) (k : ℕ) :
    Path 2 (k+2) (2+r) b (block k (f w)) := by
  have eq (v) : shell 2 (k+2) [k+2,k+5] v = block k v := by
    rw [shell,show k+2+2-1 = k+3 by omega];rfl
  rw [← eq]
  refine path a le_rfl (by omega) _ ?_ hw
  intro v h
  rw [eq]
  exact ⟨Tower.nonempty (Ribbon.rooted _ h),rfl,tall k h⟩

theorem wrap_path (a : Ctx t r b f) (ht : 2 ≤ t) (hw : Positive w) (s : ℕ) (hs : 0 < s) :
    Path t (s+1) (t+r) b (up s (wrap t (f w))) := by
  have eq (v) : shell t (s+1) [s+1] v = up s (wrap t v) := by
    rw [shifted_wrap _ _ ht,shell,Slope.strip,show s+1+t-1 = s+1+(t-1) by omega]
  rw [← eq]
  refine path a ht (by omega) _ ?_ hw
  intro v h
  refine ⟨by simp [shell],rfl,fun i lo hi => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    simp [shell,up] at hi
    have u := h _ hi
    simp [initial,List.getElem?_eq_getElem hi] at u
    simp [shell,up,List.getElem?_eq_getElem hi];omega

theorem front_gap (a : Ctx 2 r b f) (hw : Positive w) (k : ℕ) (p tail : Word)
    (ctx : Tower.Context k p) (legal : Sequence.Legal (p ++ block k (f w) ++ [k+2+(2+r)] ++ tail)) :
    (initial (p ++ block k (f w) ++ [k+2+(2+r)] ++ tail)).next.value
      (p ++ block k (f w)).length = b := by
  let v := block k (f w)
  let x := k+2+(2+r)
  let m := initial (p ++ v ++ [x] ++ tail)
  have root : m.next.value p.length + 1 = 2 := by
    rw [List.append_assoc] at legal
    obtain ⟨h,c⟩ := Tower.root_shape (Ribbon.rooted k (pos a le_rfl hw)) ctx legal
    rw [← Layer.cap,h] at c
    unfold m
    rw [List.append_assoc,show (initial (p ++ v ++ ([x] ++ tail))).next.value p.length = 1 from c]
  obtain ⟨q,_,e,h,_⟩ := locate (p := p) (block_path a hw k) (by omega) le_rfl
    ([x] ++ tail) (by rw [List.append_assoc]) root
  have v' : m.value (p ++ v).length = x := by
    simp only [m,List.append_assoc (p ++ v),initial,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have par : m.parent (p ++ v).length = some (p.length+q) := by rw [Layer.parent,v',List.length_append];exact e
  change m.value (p.length+q) + b = x at h
  change m.next.value (p ++ v).length = _
  simp only [Layer.next,par,v'];omega

end Googology.Y.One.Track
