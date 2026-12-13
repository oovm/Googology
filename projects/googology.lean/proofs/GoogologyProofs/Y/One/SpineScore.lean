import GoogologyProofs.Y.One.SpineRows

noncomputable section
namespace Googology.Y.One.Spine
open Ordinal
open Prime (copies copies_succ)

/-- Finished blocks contribute on the left. The unfinished block must be
retained because its own exponent can change at the next letter. -/
def scan (s : ℕ) (r : Word → O) (a : O × Word) (x : ℕ) : O × Word :=
  if x = s then (a.1 + ω ^ r a.2, []) else (a.1, a.2 ++ [x])

def blocks (s : ℕ) (r : Word → O) (w : Word) := w.foldl (scan s r) (0,[])

def score : ℕ → ℕ → Word → O
  | 0, _, _ => 0
  | k+1, s, w =>
    let r := score k (s+1)
    let a := blocks s r w
    a.1 + ω ^ r a.2

variable {p t w : Word} {s k a b : ℕ}

theorem scan_above (r : Word → O) (z : O × Word) (h : ∀ x ∈ t, s < x) :
    t.foldl (scan s r) z = (z.1,z.2 ++ t) := by
  induction t generalizing z with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons,ih _ (fun y u => h y (List.mem_cons_of_mem _ u))]
    simp [scan,(h x (by simp)).ne']

theorem above_score (p : Word) (h : ∀ x ∈ t, s < x) (k : ℕ) :
    score (k+1) s (p ++ t) =
      (blocks s (score k (s+1)) p).1 +
        ω ^ score k (s+1) ((blocks s (score k (s+1)) p).2 ++ t) := by
  simp only [score,blocks,List.foldl_append,scan_above _ _ h]

theorem split_score (p : Word) (h : ∀ x ∈ t, s < x) (k : ℕ) :
    score (k+1) s (p ++ s :: t) = score (k+1) s p + ω ^ score k (s+1) t := by
  simp only [score,blocks,List.foldl_append,List.foldl_cons,scan_above _ _ h,scan,
    ite_true,List.nil_append]

theorem score_min (k s : ℕ) (w : Word) : score k s [] ≤ score k s w := by
  induction k generalizing s w with
  | zero => exact le_rfl
  | succ k ih =>
    let z := blocks s (score k (s+1)) w
    change 0 + ω ^ score k (s+1) [] ≤ z.1 + ω ^ score k (s+1) z.2
    exact add_le_add bot_le ((isNormal_opow one_lt_omega0).monotone (ih _ _))

theorem score_append (p : Word) (l : s ≤ b) (u : b < s+k) :
    score k s p < score k s (p ++ [b]) := by
  induction k generalizing p s with
  | zero => omega
  | succ k ih =>
    rcases l.eq_or_lt with rfl|lt
    · rw [split_score p (t := []) (by simp)]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    · rw [above_score p (t := [b]) (s := s) (by simpa) k,score]
      exact (isNormal_add_right _).strictMono
        ((isNormal_opow one_lt_omega0).strictMono (ih _ lt (by omega)))

theorem score_lower (p : Word) (l : s ≤ a) (h : a < b) (u : b < s+k) :
    score k s (p ++ [a]) < score k s (p ++ [b]) := by
  induction k generalizing p s with
  | zero => omega
  | succ k ih =>
    rw [above_score p (t := [b]) (s := s) (by simpa using l.trans_lt h) k]
    rcases l.eq_or_lt with rfl|lt
    · rw [split_score p (t := []) (by simp),score,add_assoc]
      apply (isNormal_add_right _).strictMono
      let q := (blocks s (score k (s+1)) p).2
      have bnd := score_append (k := k) q h (by omega)
      exact isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono bnd)
        ((isNormal_opow one_lt_omega0).strictMono ((score_min _ _ _).trans_lt bnd))
    · rw [above_score p (t := [a]) (s := s) (by simpa) k]
      exact (isNormal_add_right _).strictMono
        ((isNormal_opow one_lt_omega0).strictMono (ih _ lt (by omega)))

theorem score_copy (p : Word) (l : s ≤ a) (h : a < b) (u : b < s+k)
    (high : ∀ x ∈ t, a < x) (d : ℕ) :
    score k s (p ++ copies (a :: t) d) < score k s (p ++ (a :: t) ++ [b]) := by
  induction k generalizing p s with
  | zero => omega
  | succ k ih =>
    rcases l.eq_or_lt with rfl|lt
    · clear ih
      have hi : ∀ x ∈ t ++ [b], s < x := by
        rw [List.forall_mem_append];exact ⟨high,by simpa using h⟩
      rw [List.append_assoc,List.cons_append,split_score p hi]
      have small := (isNormal_opow one_lt_omega0).strictMono
        (score_append (k := k) t h (by omega))
      suffices ∃ c < ω ^ score k (s+1) (t ++ [b]),
          score (k+1) s (p ++ copies (s :: t) d) = score (k+1) s p + c by
        obtain ⟨c,lt,eq⟩ := this
        rw [eq]
        exact (isNormal_add_right _).strictMono lt
      induction d with
      | zero => exact ⟨_,small,split_score p high k⟩
      | succ d sub =>
        obtain ⟨c,lt,eq⟩ := sub
        exact ⟨_,isPrincipal_add_omega0_opow _ lt small,by
          rw [copies_succ,← List.append_assoc,split_score _ high,eq,add_assoc]⟩
    · have all : ∀ x ∈ a :: t, s < x := by
        simp only [List.forall_mem_cons]
        exact ⟨lt,fun x e => lt.trans (high x e)⟩
      have many : ∀ x ∈ copies (a :: t) d, s < x := by
        clear ih
        induction d with
        | zero => exact all
        | succ d sub => simp only [copies,List.forall_mem_append];exact ⟨all,sub⟩
      have last : ∀ x ∈ (a :: t) ++ [b], s < x := by
        rw [List.forall_mem_append];exact ⟨all,by simpa using lt.trans h⟩
      rw [List.append_assoc,above_score p many,above_score p last,← List.append_assoc]
      exact (isNormal_add_right _).strictMono
        ((isNormal_opow one_lt_omega0).strictMono (ih _ lt (by omega)))

end Googology.Y.One.Spine
