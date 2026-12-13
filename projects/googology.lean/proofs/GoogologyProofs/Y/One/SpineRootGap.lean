import GoogologyProofs.Y.One.SpinePeriod

namespace Googology.Y.One.Spine
open Googology.Y.One.Spine.Insert

variable {p u s w : Word} {a j : ℕ}

/-- When all intervening entries are at least the marked value, a
root to the left of the mark must skip the entire intervening word.
The compressed input only needs to be legal. -/
theorem root_gap (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y) (hi : ∀ y ∈ s, a ≤ y)
    (pne : p ≠ []) (g : Node (p ++ u ++ a :: s))
    (hit : RowScan.root (p ++ u ++ a :: s) = some j) (lt : j < (p ++ u).length) :
    j < p.length := by
  let w := p ++ a :: s
  let n := w.length-1
  have len : w.length = n+1 := by simp [n,w];omega
  have le : p.length ≤ n := by simp [n,w]
  have len' : (p ++ u ++ a :: s).length = u.length+n+1 := by
    simp only [w,List.length_append,List.length_cons] at len ⊢
    omega
  have pair := weak_aligned p pos hi ins
  have long := legal g.std
  have short : Sequence.Legal w := by
    refine ⟨fun y hy => long.1 y ?_,.inr ?_⟩
    · rcases List.mem_append.mp hy with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · have head := long.2.resolve_left (by simp)
      cases p with
      | nil => contradiction
      | cons b p => exact head
  have live : 1 < (initial (p ++ u ++ a :: s)).value (u.length+n) := by
    have h := g.active
    unfold Active at h
    rwa [len',Nat.add_sub_cancel] at h
  have val := pair.val n
  rw [after _ le] at val
  obtain ⟨o,e,_⟩ := resolve_ok 0 (anchored short len) (live.trans_eq val)
  obtain ⟨q,f,_⟩ := resolve_ok 0 (anchored long len') live
  rw [RowScan.root_eq long 0,len',Nat.add_sub_cancel,f,Option.map_some] at hit
  have eq := (Option.some.inj hit).symm.trans (pair.root_map le e f)
  rw [List.length_append] at lt
  by_cases h : o.root < p.length
  · rw [eq,before _ h];exact h
  · rw [eq,after _ (le_of_not_gt h)] at lt
    omega

theorem last_mark (hit : a ∈ w) :
    ∃ q t : Word, w = q ++ a :: t ∧ a ∉ t := by
  induction w using List.reverseRecOn with
  | nil => simp at hit
  | append_singleton w b ih =>
    by_cases e : b = a
    · exact ⟨w,[],by rw [e],by simp⟩
    obtain ⟨q,t,rfl,h⟩ := ih (by simpa [Ne.symm e] using hit)
    exact ⟨q,t ++ [b],by simp,by simp [h,Ne.symm e]⟩

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m l : ℕ}

theorem AboveFrom.later (f : AboveFrom x a m) (le : m ≤ l) : AboveFrom x a l :=
  fun k h => f k (le.trans h)

theorem word_tip {w : Word} (g : Node w) : w = w.dropLast ++ [tip w] := by
  cases w using List.reverseRecOn with
  | nil => exact (g.single.1 rfl).elim
  | append_singleton p a => rw [tip_end,List.dropLast_concat]

theorem Cut.return_root (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (le : m ≤ l) (seen : ∃ t : Word, (x m).dropLast ++ t = (x l).dropLast ∧ a ∈ t)
    (low : tip (x l) = a+1) :
    ∃ k > l, ∃ j < (x m).dropLast.length, RowScan.root (x k) = some j := by
  obtain ⟨v,eq,bound⟩ := f.extend le
  obtain ⟨w,e,hit⟩ := seen
  obtain rfl := List.append_cancel_left (eq.trans e.symm)
  obtain ⟨u,s,rfl,miss⟩ := last_mark hit
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  let p := (x m).dropLast
  have hp : p ≠ [] := by
    obtain ⟨n,z⟩ := c.seed
    have pre := c.trace.keep z (Nat.zero_le m)
    rw [z] at pre
    exact fun h => by change _ <+: p at pre;rw [h] at pre;simp at pre
  have form : x l = (p ++ u) ++ (a :: s) ++ [a+1] := by
    rw [List.append_assoc p u,show p ++ (u ++ a :: s) = (x l).dropLast from eq,← low]
    exact word_tip (c.critical l).toNode
  have high : ∀ y ∈ s, a < y := fun y h =>
    lt_of_le_of_ne (bound.2.2 y h) (by rintro rfl;contradiction)
  obtain ⟨k,lk,j,lt,root⟩ := c.copy_escape pos high form (f.later (by omega))
  obtain ⟨z,ez,bz⟩ := (f.later le).extend (show l ≤ k by omega)
  rw [← eq,← List.append_assoc] at ez
  have q : x k = (p ++ u) ++ a :: (s ++ z ++ [tip (x k)]) := by
    rw [← List.cons_append,← List.append_assoc,← List.cons_append,← List.append_assoc,ez]
    exact word_tip (c.critical k).toNode
  have g := (c.critical k).toNode
  rw [q] at root g
  have tail : ∀ y ∈ s ++ z ++ [tip (x k)], a ≤ y :=
    List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨bound.2.2,bz⟩,
      by simpa using (f k (by omega)).1.le⟩
  exact ⟨k,lk,j,root_gap pos bound.1 tail hp g root lt,by rwa [q]⟩

end Googology.Y.One.Spine
