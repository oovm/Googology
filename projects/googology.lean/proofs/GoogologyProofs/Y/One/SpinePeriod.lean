import GoogologyProofs.Y.One.SpineEscape

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p u s v w : Word} {a b d n : ℕ}

/-- Isolate the copy containing the chosen column. The first whole
block is part of the settled prefix, not one of the new copies. -/
theorem locate_copy (pre : v ++ [b] <+: p ++ copies w d)
    (settled : (p ++ w).length ≤ v.length) :
    ∃ k : ℕ, ∃ t : Word, v = p ++ copies w k ++ t ∧ t ++ [b] <+: w := by
  induction d with
  | zero =>
    have := pre.length_le
    rw [show copies w 0 = w from rfl,List.length_append,List.length_singleton] at this
    omega
  | succ d ih =>
    rw [copies_succ,← List.append_assoc] at pre
    by_cases stay : (v ++ [b]).length ≤ (p ++ copies w d).length
    · exact ih (shorter_prefix pre ⟨_,rfl⟩ stay)
    have left : p ++ copies w d <+: v := by
      apply shorter_prefix (show p ++ copies w d <+: p ++ copies w d ++ w from ⟨_,rfl⟩)
        ((show v <+: v ++ [b] from ⟨_,rfl⟩).trans pre)
      rw [List.length_append,List.length_singleton] at stay
      omega
    obtain ⟨t,rfl⟩ := left
    obtain ⟨r,eq⟩ := pre
    refine ⟨d,t,rfl,r,?_⟩
    rw [List.append_assoc (p ++ copies w d) t,List.append_assoc (p ++ copies w d)] at eq
    exact List.append_cancel_left eq

theorem Plain.fragment (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (g : Node (p ++ (a :: s) ++ [a+1]))
    (run : machine.exec (p ++ (a :: s) ++ [a+1]) (n,b) v) (large : a < b) :
    ∃ k : ℕ, ∃ t : Word, v = p ++ copies (a :: s) k ++ a :: (t ++ [b]) ∧
      (∀ y ∈ t, a < y) ∧ Standard (p ++ a :: (t ++ [b])) ∧
      p ++ a :: (t ++ [b]) ≤ p ++ a :: s := by
  let w := p ++ (a :: s) ++ [a+1]
  obtain ⟨l,hb,bd,id⟩ := run
  change 0 < n at l
  change b ≤ digit w n at bd
  change v = read w n ++ [b] at id
  obtain ⟨z,e,pre,_⟩ := observed g.std g.active (n+1)
  have out := e.2
  rw [plain_output pos hi] at out
  obtain rfl := Option.some.inj out.symm
  rw [next g.std g.active] at pre
  have old : (p ++ (a :: s)).length ≤ (read w n).length := by
    rw [length g.std g.active];simp
  obtain ⟨k,t,eq,r,tail⟩ := locate_copy pre old
  change read w n = _ at eq
  change (t ++ [digit w n]) ++ r = a :: s at tail
  cases t with
  | nil =>
    have bad : digit w n = a := (List.cons.inj tail).1
    omega
  | cons c t =>
    obtain ⟨rfl,key⟩ := List.cons.inj tail
    have sub : p ++ (c :: t) ++ [digit w n] <+: p ++ c :: s := ⟨r,by simp [← key]⟩
    have src := prefix_standard g.std (sub.trans ⟨[c+1],rfl⟩)
    refine ⟨k,t,by rw [id,eq,List.append_assoc (p ++ copies (c :: s) k),List.cons_append],?_,?_,?_⟩
    · exact fun y m => hi y (by rw [← key];simp [m])
    · rw [← List.cons_append,← List.append_assoc]
      exact Fan.lower_to src (by omega) bd
    · rw [← List.cons_append,← List.append_assoc]
      apply le_trans _ (prefix_le sub)
      rcases bd.eq_or_lt with e|lt
      · rw [e]
      · exact le_of_lt (at_digit lt)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m : ℕ}

def AboveFrom (x : ℕ → Word) (a m : ℕ) : Prop :=
  ∀ k ≥ m, a < tip (x k) ∧
    ∃ t : Word, (x k).dropLast ++ t = (x (k+1)).dropLast ∧ ∀ y ∈ t, a ≤ y

theorem AboveFrom.extend (h : AboveFrom x a m) {k : ℕ} (le : m ≤ k) :
    ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ ∀ y ∈ t, a ≤ y := by
  induction le with
  | refl => exact ⟨[],by simp,by simp⟩
  | step le ih =>
    obtain ⟨u,e,l⟩ := ih
    obtain ⟨v,f,q⟩ := (h _ le).2
    exact ⟨u ++ v,by rw [← List.append_assoc,e,f],List.forall_mem_append.mpr ⟨l,q⟩⟩

theorem AboveFrom.band (h : AboveFrom x a m) (c : Cut x i r)
    (atStart : x m = p ++ a :: (s ++ [b])) (hi : ∀ y ∈ s, a ≤ y) :
    ∀ k ≥ m, ∃ v : Word, x k = p ++ a :: v ∧ v ≠ [] ∧ ∀ y ∈ v, a ≤ y := by
  intro k le
  obtain ⟨t,e,l⟩ := h.extend le
  rw [atStart,← List.cons_append,← List.append_assoc,List.dropLast_concat] at e
  have top := (h _ le).1
  have ne := (c.critical k).single.1
  generalize x k = w at e top ne ⊢
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton q d =>
    rw [tip_end] at top
    rw [List.dropLast_concat] at e
    refine ⟨s ++ t ++ [d],by rw [← e];simp,by simp,?_⟩
    exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨hi,l⟩,by simpa using top.le⟩

theorem Cut.copy_start (c : Cut x i r) (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (atStart : x m = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (m+1)) :
    ∃ d : ℕ, ∃ v : Word, x (m+1) = p ++ copies (a :: s) d ++ a :: v ∧
      (∀ y ∈ copies (a :: s) d, a ≤ y) ∧ Node (p ++ a :: v) ∧ Ready (p ++ a :: v) ∧
      ∀ k ≥ m+1, ∃ w : Word, x k = p ++ copies (a :: s) d ++ a :: w ∧
        w ≠ [] ∧ ∀ y ∈ w, a ≤ y := by
  have curr := c.critical m
  have run : machine.exec (x m) (i m,r m) (x (m+1)) := c.trace m
  rw [atStart] at curr run
  have high := (floor _ le_rfl).1
  rw [(c.trace m).2.2.2,tip_end] at high
  obtain ⟨k,t,eq,ht,std,le⟩ := Plain.fragment pos hi curr.toNode run high
  have ready := ready_le curr.left std le
  have above := curr.tip_large
  rw [tip_end] at above
  have one : Prime.Single (p ++ a :: (t ++ [r m])) := by
    have aux : Prime.Single (p ++ (a :: s)) := single_prefix curr.single (by simp) ⟨_,rfl⟩
    have sub : p ++ [a] <+: p ++ a :: s := ⟨s,by simp⟩
    rw [← List.cons_append,← List.append_assoc]
    apply single_append _ (by have := (c.trace m).2.1;omega)
    rw [show p ++ a :: t = p ++ [a] ++ t by simp]
    exact single_extend (single_prefix aux (by simp) sub) fun y hy => by have := ht y hy;omega
  have top : High (p ++ a :: (t ++ [r m])) := by
    rw [← List.cons_append,← List.append_assoc];exact high_append (c.trace m).2.1
  have ins : ∀ y ∈ copies (a :: s) k, a ≤ y := by
    have base : ∀ y ∈ a :: s, a-1 < y := List.forall_mem_cons.mpr
      ⟨by omega,fun y hy => by have := hi y hy;omega⟩
    exact fun y hy => by have := many_above base k y hy;omega
  exact ⟨k,_,eq,ins,⟨std,one,top⟩,ready,floor.band c eq fun y hy => (ht y hy).le⟩

theorem Cut.copy_escape (c : Cut x i r) (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (atStart : x m = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (m+1)) :
    ∃ k ≥ m+1, ∃ j < p.length, RowScan.root (x k) = some j := by
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨_,_,eq,ins,old,ready,band⟩ := c.copy_start pos hi atStart floor
  exact c.trace.escape seed pos ins old ready eq band

end Googology.Y.One.Spine
