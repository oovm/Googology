import GoogologyProofs.Y.One.SpineChoiceStart

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m n h j q d row : ℕ} {p u s : Word}

/-- The first failure is on the actual clock between two successive
visits. Its entire common read is contained in the stable prefix. -/
structure IntervalFault (x : ℕ → Word) (i r time : ℕ → ℕ) (tail : ℕ → Word)
    (p u : Word) (a k l h j q d row : ℕ) : Prop where
  pair : Consecutive i time tail k l
  ctx : AtContext x time tail a (k+1) (p ++ u)
  after : time k < h
  before : h < time (k+1)
  previous : ∀ m, time k < m → m < h → Replays x i r p u m
  failure : Fault x i r p u a h j q d row
  used : j ≤ i h
  fits : offset i time tail k + ((x h).length - (x (time k+1)).length) + j ≤ offset i time tail l
  common : ∃ s : Word, StablePrefix tail s ∧ s <+: tail (k+1) ∧
    s.length < offset i time tail l ∧ read (x h) j = p ++ u ++ a :: s ∧
    read (eraseAt p u (x h)) j = p ++ a :: s

theorem Consecutive.deadline (pair : Consecutive i time tail k l)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (new : AtContext x time tail a (k+1) (p ++ u))
    (bad : ¬AdmitsChoice p a i r time tail l)
    (start : Node (eraseAt p u (x (time k+1))))
    (prev : ∀ m, time k < m → m < h → Replays x i r p u m) : h < time (k+1) := by
  by_contra! late
  have valid (m) (lo : time k+1 ≤ m) (hi : m ≤ h) : Node (eraseAt p u (x m)) := by
    induction lo with
    | refl => exact start
    | @step m lo ih => exact (ih (by omega)).child ⟨_,prev m lo hi⟩
  have std := (valid _ (chain.rises (Nat.lt_succ_self k)) late).std
  rw [show x (time (k+1)) = _ from new,List.append_assoc (p ++ u),eraseAt_eq,
    ← List.append_assoc] at std
  have lt := pair.short chain t seed pos bad (List.prefix_refl (tail (k+1)))
    (prefix_standard std ⟨_,rfl⟩)
  have small : offset i time tail (k+1) < (tail (k+1)).length+1 :=
    Nat.mod_lt _ (Nat.succ_pos _)
  exact (lt.trans_le (pair.minimum _ (Nat.lt_succ_self _))).not_ge (Nat.le_of_lt_succ small)

theorem Consecutive.locate (pair : Consecutive i time tail k l)
    (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (new : AtContext x time tail a (k+1) (p ++ u))
    (bad : ¬AdmitsChoice p a i r time tail l)
    (start : Node (eraseAt p u (x (time k+1))))
    (after : time k < h) (prev : ∀ m, time k < m → m < h → Replays x i r p u m)
    (f : Fault x i r p u a h j q d row) : IntervalFault x i r time tail p u a k l h j q d row := by
  have before := pair.deadline chain t seed pos new bad start prev
  obtain ⟨v,w,form,_,_,_,mis⟩ := f.mismatch
  have used : j ≤ i h := mis.used.elim le_of_lt (fun e => e.1.le)
  obtain ⟨s,left,right⟩ := mis.common
  have long : read (x h) j = p ++ u ++ a :: s := by rw [form];exact right
  have short : read (eraseAt p u (x h)) j = p ++ a :: s := by
    rw [form,eraseAt_eq];exact left
  have pre : read (x h) j <+: (x (time (k+1))).dropLast := by
    apply List.IsPrefix.trans _ (t.keep seed (show h+1 ≤ time (k+1) from before))
    rw [(t h).2.2.2,List.dropLast_concat]
    exact nested (t.node seed h).std (t.node seed h).active used
  rw [long,show x (time (k+1)) = _ from new,List.dropLast_concat] at pre
  obtain ⟨z,ez⟩ := pre
  rw [List.append_assoc,List.cons_append] at ez
  have sub : s <+: tail (k+1) := ⟨z,(List.cons.inj (List.append_cancel_left ez)).2⟩
  have ok := standard f.old.std f.old.active j
  rw [short] at ok
  have small := pair.short chain t seed pos bad sub ok
  have st : StablePrefix tail s := ⟨k+1,chain.keep_prefix t seed pos sub
    (fun m km => small.trans_le (pair.minimum m km))⟩
  refine ⟨pair,new,after,before,prev,f,used,?_,s,st,sub,small,long,short⟩
  obtain ⟨w,_,size,eq⟩ := new.outgoing chain t seed pos pair.first
  have len := length (t.node seed h).std (t.node seed h).active j
  have grow : (x (time k+1)).length ≤ (x h).length := (t.grows seed).monotone after
  rw [long] at len
  rw [eq] at grow ⊢
  simp only [List.length_append,List.length_cons] at grow len ⊢
  omega

end Googology.Y.One.Spine
