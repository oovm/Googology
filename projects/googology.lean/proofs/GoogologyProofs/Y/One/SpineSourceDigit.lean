import GoogologyProofs.Y.One.SpineSourceWindow

namespace Googology.Y.One.Spine
open Googology.Y.One.Spine.Insert

variable {p u v s t w : Word} {a b d y j q : ℕ}

/-- Read as far as the common source prefix, even when that prefix
continues beyond the point where the history was inserted. -/
theorem Node.source_digit (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (pos : 0 < a) (ins : ∀ x ∈ u, a ≤ x) (hi : ∀ x ∈ v, a ≤ x)
    (hit : RowScan.root (p ++ a :: v) = some q) (left : q < p.length)
    (pw : w <+: p ++ a :: v) (pv : w <+: p ++ u ++ a :: v)
    (endAt : w.length < (p ++ a :: v).length) (lt : j < w.length-q) :
    digit (p ++ a :: v) j = digit (p ++ u ++ a :: v) j := by
  let n := (p ++ a :: v).length-1
  have len : (p ++ a :: v).length = n+1 := by simp [n];omega
  have le : p.length ≤ n := by simp [n]
  have len' : (p ++ u ++ a :: v).length = u.length+n+1 := by
    simp only [List.length_append,List.length_cons] at len ⊢;omega
  have live : 1 < (initial (p ++ u ++ a :: v)).value (u.length+n) := by
    have h : 1 < (initial (p ++ u ++ a :: v)).value ((p ++ u ++ a :: v).length-1) := l.active
    rwa [len',Nat.add_sub_cancel] at h
  obtain ⟨o,e,_⟩ := resolve_ok 1 (anchored (legal g.std) len) g.active
  obtain ⟨z,f,_⟩ := resolve_ok 1 (anchored (legal l.std) len') live
  rw [RowScan.root_eq (legal g.std) 1,len,Nat.add_sub_cancel,e,Option.map_some] at hit
  obtain rfl := Option.some.inj hit
  obtain ⟨root,vals⟩ := source_resolve (weak_aligned p pos hi ins) (same_initial pw pv)
    le (by omega) e f left
  have same := vals (n+j) (by omega)
  rw [after _ (by omega : p.length ≤ n+j),← Nat.add_assoc] at same
  rw [g.digit_of_copy len e (by omega),l.digit_of_copy len' f (by omega),same]

theorem Node.source_distance (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (pos : 0 < a) (ins : ∀ x ∈ u, a ≤ x) (hi : ∀ x ∈ v, a ≤ x)
    (hit : RowScan.root (p ++ a :: v) = some q) (left : q < p.length)
    (form : v = s ++ [b+1]) (old : t ++ [y] <+: u) (low : t ++ [d] <+: (a :: s) ++ [b])
    (diff : digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j) :
    p.length-q+t.length ≤ j := by
  have len : t.length ≤ (a :: s).length := by simpa using low.length_le
  have short : t <+: a :: s := shorter_prefix
    ((show t <+: t ++ [d] from ⟨_,rfl⟩).trans low) ⟨_,rfl⟩ len
  have pw : p ++ t <+: p ++ a :: v := by
    obtain ⟨r,eq⟩ := short
    refine ⟨r ++ [b+1],?_⟩
    rw [List.append_assoc,← List.append_assoc t,eq,form,List.cons_append]
  have pv : p ++ t <+: p ++ u ++ a :: v := by
    obtain ⟨r,eq⟩ := old
    exact ⟨[y] ++ r ++ a :: v,by simp [← eq]⟩
  by_contra! lt
  apply diff
  exact g.source_digit l pos ins hi hit left pw pv (by simp [form] at len ⊢;omega)
    (by rw [List.length_append];omega)

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {k m h D row e : ℕ}

theorem IntervalFault.source_bound (event : IntervalFault x i r time tail p u a m e h j q D row)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a k p) (last : FinalChange i time tail k)
    (km : k ≤ m) (ins : ∀ y ∈ u, a ≤ y) :
    p.length-q+offset i time tail k ≤ j := by
  have pos : 0 < a := by
    have := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at this;omega
  have left := event.failure.left
  obtain ⟨g,_,plan,_,_,_,v,_,form,_,ne,hi,mis⟩ := event.failure
  obtain ⟨t,s,y,b,ev,size,_,sub,low,_⟩ := event.columns cut chain pos old last km form ne
  have big := (cut.critical h).toNode
  rw [form,eraseAt_eq] at g plan
  rw [form] at big
  have bound := g.source_distance big pos ins hi (plan.hit (legal g.std)) left ev sub low mis.different
  rwa [List.length_cons,size] at bound

end Googology.Y.One.Spine
