import GoogologyProofs.Y.One.SpineWindowLift

namespace Googology.Y.One.Spine
open Googology.Y.One.Spine.Insert

variable {w p u s v : Word} {o : Output} {a b n j q k d r : ℕ}

theorem Node.digit_of_copy (g : Node w) (len : w.length = n+1)
    (e : resolve (initial w) n 1 = some o) (lt : j < n-o.root) :
    digit w j = o.value (n+j) := by
  have live := g.active
  rw [Active,len,Nat.add_sub_cancel] at live
  have out : instruction w 1 = some (emit n 1 o) := by
    unfold instruction
    rw [len,Nat.add_sub_cancel,ite_eq_right (show w[n]?.getD 1 ≠ 1 from ne_of_gt live),e]
    rfl
  have size : (emit n 1 o).length = n+(n-o.root) := by simp [emit]
  have fit : w.length-1+(j+1) ≤ (emit n 1 o).length := by omega
  rw [digit,agree g.std g.active out fit,len,Nat.add_sub_cancel,
    List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem (by omega)]
  simp [emit]

/-- For roots left of the insertion, the native output is still
indistinguishable up to the first source column in the inserted block. -/
theorem early_digit (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s))
    (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y) (hi : ∀ y ∈ s, a ≤ y)
    (hit : RowScan.root (p ++ a :: s) = some q) (lt : j < p.length-q) :
    digit (p ++ a :: s) j = digit (p ++ u ++ a :: s) j := by
  let w := p ++ a :: s
  let y := p ++ u ++ a :: s
  let n := w.length-1
  have len : w.length = n+1 := by simp [n,w];omega
  have le : p.length ≤ n := by simp [n,w]
  have len' : y.length = u.length+n+1 := by
    simp only [w,y,List.length_append,List.length_cons] at len ⊢
    omega
  have live : 1 < (initial y).value (u.length+n) := by
    have t : 1 < (initial y).value (y.length-1) := h.active
    rwa [len',Nat.add_sub_cancel] at t
  obtain ⟨o,e,_⟩ := resolve_ok 1 (anchored (legal g.std) len) g.active
  obtain ⟨v,f,_⟩ := resolve_ok 1 (anchored (legal h.std) len') live
  rw [RowScan.root_eq (legal g.std) 1,len,Nat.add_sub_cancel,e,Option.map_some] at hit
  obtain rfl := Option.some.inj hit
  obtain ⟨root,vals⟩ := early_resolve (weak_aligned p pos hi ins) le e f (by omega)
  have same := vals (n+j) (by omega)
  rw [after _ (by omega : p.length ≤ n+j),← Nat.add_assoc] at same
  rw [g.digit_of_copy len e (by omega),h.digit_of_copy len' f (by omega),same]

variable {x : ℕ → Word} {i t : ℕ → ℕ}

theorem Fault.distance (fault : Fault x i t p u a k j q d r)
    (long : Node (x k)) (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y) :
    p.length-q ≤ j ∧ j ≤ i k := by
  obtain ⟨s,v,eq,_,_,hi,mis⟩ := fault.mismatch
  have hit := fault.shortPlan.hit (legal fault.old.std)
  have short := fault.old
  rw [eq,eraseAt_eq] at hit short
  rw [eq] at long
  exact ⟨le_of_not_gt fun lt => mis.different (early_digit short long pos ins hi hit lt),
    mis.used.elim le_of_lt (fun e => e.1.le)⟩

end Googology.Y.One.Spine
