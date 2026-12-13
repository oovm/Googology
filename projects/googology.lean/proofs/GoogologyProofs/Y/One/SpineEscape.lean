import GoogologyProofs.Y.One.SpineReplay

namespace Googology.Y.One.Spine

variable {p u s v : Word} {a n b : ℕ}

theorem Insert.replay_step (pos : 0 < a) (high : ∀ x ∈ s, a ≤ x) (ins : ∀ x ∈ u, a ≤ x)
    (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s)) (ne : s ≠ [])
    (safe : ∀ j, RowScan.root (p ++ u ++ a :: s) = some j → p.length ≤ j)
    (e : machine.exec (p ++ u ++ a :: s) (n,b) (p ++ u ++ a :: v)) :
    machine.exec (p ++ a :: s) (n,b) (p ++ a :: v) := by
  obtain ⟨t,short,long⟩ := replay pos high ins g h ne safe n
  obtain ⟨z,left,right⟩ := replay pos high ins g h ne safe (n+1)
  rw [next g.std g.active,short,List.append_assoc,List.cons_append] at left
  rw [next h.std h.active,long,List.append_assoc,List.cons_append] at right
  have dl := List.cons.inj (List.append_cancel_left left) |>.2
  have dr := List.cons.inj (List.append_cancel_left right) |>.2
  have eq := List.append_cancel_left (dl.trans dr.symm)
  obtain ⟨l,lo,bound,id⟩ := e
  change p ++ u ++ a :: v = read (p ++ u ++ a :: s) n ++ [b] at id
  rw [long,List.append_assoc (p ++ u) (a :: t),List.cons_append] at id
  have tail := (List.cons.inj (List.append_cancel_left id)).2
  refine ⟨l,lo,?_,?_⟩
  · change b ≤ digit (p ++ a :: s) n
    rw [List.cons.inj eq |>.1]
    exact bound
  · change p ++ a :: v = read (p ++ a :: s) n ++ [b]
    rw [short,List.append_assoc,List.cons_append,tail]

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m : ℕ}

/-- An infinite continuation in the same band must eventually use a root
strictly before the insertion. The protected entries may equal the floor. -/
theorem Trace.escape (t : Trace x i r) (seed : x 0 = [1,n+3])
    (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y)
    (g : Node (p ++ a :: s)) (ready : Ready (p ++ a :: s))
    (atStart : x m = p ++ u ++ a :: s)
    (band : ∀ k ≥ m, ∃ v : Word, x k = p ++ u ++ a :: v ∧ v ≠ [] ∧ ∀ y ∈ v, a ≤ y) :
    ∃ k ≥ m, ∃ j < p.length, RowScan.root (x k) = some j := by
  by_contra no
  suffices ∀ w : Word, Acc machine.Step w → Node w →
      ∀ k ≥ m, ∀ v : Word, w = p ++ a :: v → x k = p ++ u ++ a :: v → False from
    this _ (of_ready g ready) g m le_rfl s rfl atStart
  intro w acc
  induction acc with
  | intro w _ ih =>
    rintro node k lo v rfl eq
    obtain ⟨y,e,ne,high⟩ := band k lo
    have id : y = v := (List.cons.inj (List.append_cancel_left (e.symm.trans eq))).2
    subst y
    obtain ⟨z,out,_⟩ := band (k+1) (by omega)
    have curr := t.node seed k
    have run : machine.exec (x k) (i k,r k) (x (k+1)) := t k
    have keep : ∀ j, RowScan.root (x k) = some j → p.length ≤ j :=
      fun j h => le_of_not_gt fun lt => no ⟨k,lo,j,lt,h⟩
    rw [eq] at curr keep run
    rw [out] at run
    have edge : machine.Step (p ++ a :: z) (p ++ a :: v) :=
      ⟨_,Insert.replay_step pos high ins node curr ne keep run⟩
    exact ih _ edge (node.child edge) (k+1) (by omega) z rfl out

theorem Cut.escape (c : Cut x i r) (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y)
    (std : Standard (p ++ a :: s)) (lt : p ++ a :: s < x m)
    (atStart : x m = p ++ u ++ a :: s) (single : Prime.Single (p ++ a :: s))
    (top : High (p ++ a :: s))
    (band : ∀ k ≥ m, ∃ v : Word, x k = p ++ u ++ a :: v ∧ v ≠ [] ∧ ∀ y ∈ v, a ≤ y) :
    ∃ k ≥ m, ∃ j < p.length, RowScan.root (x k) = some j := by
  obtain ⟨n,seed⟩ := c.seed
  have ready := ((c.critical m).shorter std (by rw [atStart];simp)).mpr lt
  exact c.trace.escape seed pos ins ⟨std,single,top⟩ ready atStart band

end Googology.Y.One.Spine
