import GoogologyProofs.Y.One.SpineDigit

namespace Googology.Y.One.Spine
open Prime (Single large)

/-- A new position and the upper endpoint of the chosen interval.
No generation or accessibility test is part of the instruction. -/
def machine : VM Word (ℕ × ℕ) where
  exec w i y := 0 < i.1 ∧ 2 < i.2 ∧ i.2 ≤ digit w i.1 ∧ y = read w i.1 ++ [i.2]

def High (w : Word) := 2 < (initial w).value (w.length-1)

structure Node (w : Word) : Prop where
  std : Standard w
  single : Single w
  high : High w

def Ready (w : Word) := ∃ a : Standard w, Acc program.Step (⟨w,a⟩ : Term)

variable {w v y : Word} {n b : ℕ}

theorem ready_iff (g : Standard w) : Ready w ↔ Acc program.Step (⟨w,g⟩ : Term) :=
  ⟨fun ⟨_,a⟩ => a,fun a => ⟨g,a⟩⟩

theorem ready_down (h : Ready w) (g : Standard v) (l : v < w) : Ready v := by
  obtain ⟨t,a⟩ := h
  exact ⟨g,accessible_of_path (by rw [paths];exact l) a⟩

theorem single_prefix {x y : Word} (s : Single x) (l : y ≠ []) (p : y <+: x) :
    Single y := by
  refine ⟨l,fun i k b => ?_⟩
  have t := s.2 i k (b.trans_le p.length_le)
  simp only [initial,List.prefix_iff_getElem?.mp p i b] at t
  simpa only [initial,List.getElem?_eq_getElem b] using t

theorem single_append (t : Single w) (h : 1 < b) : Single (w ++ [b]) := by
  refine ⟨by simp,fun i l u => ?_⟩
  simp at u
  by_cases e : i < w.length
  · simp only [initial,List.getElem?_append_left e]
    exact t.2 i l e
  · have : i = w.length := by omega
    simp [initial,this,h]

theorem high_append (h : 2 < b) : High (w ++ [b]) := by simp [High,initial,h]

theorem Node.active (g : Node w) : Active w := Nat.lt_trans (by decide : 1 < 2) g.high

theorem Node.single_read (g : Node w) (l : 0 < n) : Single (read w n) := by
  obtain ⟨z,e,p,len⟩ := observed g.std g.active n
  have ne : read w n ≠ [] := List.length_pos_iff.mp (by omega)
  have k := List.length_pos_iff.mpr g.single.1
  exact single_prefix (large (legal g.std) g.single (n := w.length-1) (by omega) g.high e) ne p

theorem Node.child (g : Node w) (e : machine.Step v w) : Node v := by
  obtain ⟨⟨n,b⟩,l,h,t,rfl⟩ := e
  exact ⟨contains g.std g.active (by omega) t,
    single_append (g.single_read l) (by omega),high_append h⟩

theorem Node.smaller (g : Node w) (e : machine.Step v w) : v < w := by
  obtain ⟨⟨n,b⟩,l,_,_,rfl⟩ := e
  exact below_source g.std g.active _ l _

theorem Node.longer (g : Node w) (e : machine.Step v w) : w.length < v.length := by
  obtain ⟨⟨n,b⟩,l,_,_,rfl⟩ := e
  change 0 < n at l
  rw [List.length_append,length g.std g.active]
  simp only [List.length_singleton];omega

theorem of_ready (g : Node w) (a : Ready w) : Acc machine.Step w := by
  suffices ∀ x : Term, Acc program.Step x → Node x.val → Acc machine.Step x.val from
    this ⟨_,g.std⟩ ((ready_iff g.std).mp a) g
  intro x b
  have c : Acc WordLt x := by rw [← paths];exact b.transGen
  clear b
  induction c with
  | intro x _ ih =>
    intro z
    constructor
    intro v e
    exact ih ⟨v,(z.child e).std⟩ (z.smaller e) (z.child e)

end Googology.Y.One.Spine
