import GoogologyProofs.BM4.Height

noncomputable section
namespace Googology.BM4.OneRow
open Ordinal

/-- The parent's address plus one, with zero reserved for roots. -/
def Node (s : Tape) (i p : ℕ) : Prop :=
  match p with
  | 0 => (cell s i).height = 0
  | j+1 => (cell s i).height = 1 ∧ (cell s i).parent 0 = j

/-- Half-open interval [i,n), with the same external parent p for all roots. -/
inductive Forest (s : Tape) : ℕ → ℕ → ℕ → Ordinal.{0} → Prop where
  | nil {p i} : Forest s p i i 0
  | tree {p i j n a b} : Forest s p i j a → Node s j p →
      Forest s (j+1) (j+1) n b → Forest s p i n (a + ω ^ b)

theorem Forest.le {s p i n a} (h : Forest s p i n a) : i ≤ n := by
  induction h with
  | nil => exact le_rfl
  | tree _ _ _ l r => omega

def Same (s t : Tape) (n : ℕ) := ∀ i, i < n → cell t i = cell s i

theorem Forest.keep {s t p i n a} (h : Forest s p i n a) (eq : Same s t n) :
    Forest t p i n a := by
  induction h with
  | nil => exact .nil
  | @tree p i j n a b hp root hs left right =>
    have := hs.le
    apply Forest.tree (left (fun l hl => eq l (by omega))) _ (right eq)
    unfold Node at *
    rwa [eq j (by omega)]

private theorem relocate {s t : Tape} {p i n a j w} (h : Forest s p i n a)
    (lo : j < p) (start : p ≤ i)
    (copy : ∀ l, i ≤ l → l < n → cell t (l+w) = shift j w (cell s l)) :
    Forest t (p+w) (i+w) (n+w) a := by
  induction h with
  | nil => exact .nil
  | @tree p i k n a b hp root hs left right =>
    have := hp.le
    have := hs.le
    have head : Node t (k+w) (p+w) := by
      cases p with
      | zero => omega
      | succ p =>
        change (cell s k).height = 1 ∧ (cell s k).parent 0 = p at root
        rw [show p+1+w = p+w+1 by omega]
        simp only [Node,copy k (by omega) (by omega),shift,root.1,root.2,bump,
          ite_eq_right (show ¬p < j by omega),and_self]
    apply Forest.tree (left lo start (fun l h1 h2 => copy l h1 (by omega))) head
    rw [show k+w+1 = k+1+w by omega]
    exact right (by omega) le_rfl (fun l h1 h2 => copy l (by omega) h2)

private structure Copies (s : Tape) (p i : ℕ) (a b : Ordinal.{0}) (m : ℕ) : Prop where
  shape : ∃ j n, s.length = n+1 ∧ Forest s p i j (a + ω ^ b * m) ∧
    Node s j p ∧ Forest s (j+1) (j+1) n b ∧ Node s n (j+1)

private theorem duplicate {s p i a b m} (c : Copies s p i a b m) :
    Copies (grow s) p i a b (m+1) ∧ Same s (grow s) i := by
  obtain ⟨j,n,len,hp,root,hs,tip⟩ := c.shape
  have before := hp.le
  have after := hs.le
  let w := n-j
  have eq : grow s = insert s n j 0 := by
    simp only [Node] at tip
    simp only [grow,len,Nat.add_sub_cancel,tip.1,tip.2]
  rw [eq]
  let t := insert s n j 0
  have pre : Same s t n := by
    intro l hl
    unfold t insert
    rw [read_tab (by omega),ite_eq_left hl]
  have first : Node t n p := by
    have moved : cell t n = cell s j := by
      unfold t insert
      rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      simp [splice]
    unfold Node
    rw [moved]
    exact root
  have cp (l : ℕ) (l1 : j < l) (l2 : l ≤ n) : cell t (l+w) = shift j w (cell s l) := by
    unfold t insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    change shift j w (cell s (l+w-w)) = _
    rw [Nat.add_sub_cancel]
  have last : Node t (n+w) (n+1) := by
    simp only [Node] at tip
    simp [Node,cp n after le_rfl,shift,tip,bump,show j+w = n by omega]
  refine ⟨⟨n,n+w,by simp [insert,w],?_,first,?_,last⟩,fun l hl => pre l (by omega)⟩
  · simpa only [Nat.cast_succ,mul_add,mul_one,add_assoc] using (hp.tree root hs).keep pre
  · have child := relocate (t := t) (j := j) (w := w) hs (by omega) le_rfl
      (fun l l1 l2 => cp l l1 l2.le)
    rwa [show j+1+w = n+1 by omega] at child

private theorem drop_same (s : Tape) : Same s s.dropLast (s.length-1) := by
  intro i hi
  simp only [cell,List.getElem?_dropLast,ite_eq_left hi]

private theorem repeated {s p i a b} (c : Copies s p i a b 0) (m : ℕ) :
    Forest (expand s m) p i (expand s m).length (a + ω ^ b * ↑(m+1)) ∧
      Same s (expand s m) i := by
  have loop (r : ℕ) : Copies (grow^[r] s) p i a b r ∧ Same s (grow^[r] s) i := by
    induction r with
    | zero => exact ⟨c,fun _ _ => rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨v,e⟩ := duplicate ih.1
      exact ⟨v,fun l hl => (e l hl).trans (ih.2 l hl)⟩
  obtain ⟨v,e⟩ := loop m
  obtain ⟨j,n,len,hp,root,hs,_⟩ := v.shape
  have old := drop_same (grow^[m] s)
  rw [len,Nat.add_sub_cancel] at old
  have hi := (hp.tree root hs).le
  unfold expand
  rw [List.length_dropLast,len,Nat.add_sub_cancel]
  exact ⟨by simpa only [Nat.cast_succ,mul_add,mul_one,add_assoc] using (hp.tree root hs).keep old,
    fun l hl => (old l (by omega)).trans (e l hl)⟩

private def Limit (s : Tape) (p i : ℕ) (a : Ordinal.{0}) :=
  ∃ f : ℕ → Ordinal.{0}, (∀ m, f m < a) ∧ (⨆ m, f m) = a ∧
    ∀ m, Forest (expand s m) p i (expand s m).length (f m) ∧ Same s (expand s m) i

private theorem limit_copy {s p i a b} (c : Copies s p i a b 0) :
    Limit s p i (a + ω ^ (b+1)) := by
  have pow : ω ^ (b+1) = ω ^ b * ω := opow_add_one _ _
  let f (i : ℕ) : Ordinal.{0} := ↑(i+1)
  have sup : (⨆ i, f i) = ω := by
    apply le_antisymm (Ordinal.iSup_le fun i => (natCast_lt_omega0 (i+1)).le)
    rw [← iSup_natCast]
    apply Ordinal.iSup_le
    intro i
    exact le_trans (Nat.cast_le.mpr (Nat.le_succ i)) (Ordinal.le_iSup f i)
  refine ⟨fun i => a + ω ^ b * f i, ?_, ?_, ?_⟩
  · intro i
    rw [pow]
    exact (isNormal_add_right a).strictMono
      ((isNormal_mul_right (opow_pos b omega0_pos)).strictMono (natCast_lt_omega0 (i+1)))
  · rw [pow, ← Ordinal.add_iSup, ← Ordinal.mul_iSup, sup]
  · exact repeated c

private theorem classify {s : Tape} {p i n a} (h : Forest s p i n a) (len : n = s.length) :
    (i = n ∧ a = 0) ∨
    (∃ j b, n = j+1 ∧ a = b+1 ∧ Forest s p i j b ∧ Node s j p) ∨ Limit s p i a := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @tree p i j n a b hp root hs _ ih =>
    rcases ih len with ⟨e,rfl⟩ | ⟨l,c,e,rfl,prev,tip⟩ | ⟨f,lt,sup,steps⟩
    · exact .inr (.inl ⟨j,a,e.symm,by simp,hp,root⟩)
    · exact .inr (.inr (limit_copy ⟨j,l,len.symm.trans e,by simpa using hp,root,prev,tip⟩))
    · have normal := (isNormal_add_right a).comp (isNormal_opow one_lt_omega0)
      refine .inr (.inr ⟨fun m => a + ω ^ f m, fun m => normal.strictMono (lt m),
        (normal.leftOrdContinuous.map_ciSup (g := f) bddAbove_of_small).symm.trans (congrArg _ sup),?_⟩)
      intro m
      obtain ⟨v,eq⟩ := steps m
      have le := hp.le
      have r : Node (expand s m) j p := by unfold Node; rw [eq j (by omega)]; exact root
      exact ⟨(hp.keep (fun l hl => eq l (by omega))).tree r v, fun l hl => eq l (by omega)⟩

def Reads (s : Tape) (a : Ordinal.{0}) := Forest s 0 0 s.length a

private theorem branch {s : Tape} {a} (h : Reads s a) (live : s ≠ []) :
    ∃ f : ℕ → Ordinal.{0}, (⨆ i, Order.succ (f i)) = a ∧ ∀ i, Reads (expand s i) (f i) := by
  rcases classify h rfl with ⟨e,_⟩ | ⟨j,b,len,rfl,hp,z⟩ | ⟨f,lt,sup,steps⟩
  · exact (live (List.length_eq_zero_iff.mp e.symm)).elim
  · have fixed : grow s = s := by
      change (cell s j).height = 0 at z
      simp [grow,len,z]
    refine ⟨fun _ => b,by simp [Order.succ_eq_add_one],?_⟩
    intro m
    have old := drop_same s
    rw [len, Nat.add_sub_cancel] at old
    unfold Reads expand
    rw [Function.iterate_fixed fixed, List.length_dropLast,len,Nat.add_sub_cancel]
    exact hp.keep old
  · refine ⟨f,le_antisymm (Ordinal.iSup_le fun i => Order.succ_le_iff.mpr (lt i)) ?_,
      fun i => (steps i).1⟩
    rw [← sup]
    exact Ordinal.iSup_le fun i => (Order.le_succ (f i)).trans
      (Ordinal.le_iSup (fun n => Order.succ (f n)) i)

theorem value (x : State) {a} (h : Reads x.val a) : rank x = a := by
  induction x using terminates.induction generalizing a with
  | h x ih =>
    by_cases live : x.val ≠ []
    · obtain ⟨f,sup,steps⟩ := branch h live
      rw [rank_eq x live, ← sup]
      exact congrArg iSup (funext fun i => congrArg Order.succ
        (ih (next x i live) ⟨i,live,rfl⟩ (steps i)))
    · have empty := not_not.mp live
      have z : a = 0 := by
        rcases classify h rfl with ⟨_,e⟩ | ⟨j,b,len,_⟩ | lim
        · exact e
        · simp [empty] at len
        · unfold Reads at h
          rw [empty] at h
          generalize e : ([] : Tape).length = n at h
          cases h with
          | nil => rfl
          | tree _ _ r => have := r.le; simp at e; omega
      rw [z,rank,vm.rank_eq]
      apply le_antisymm _ zero_le
      exact Ordinal.iSup_le fun t => (t.property.choose_spec.1 empty).elim

private theorem tower (n : ℕ) :
    Reads (diagonal 1 n).val ((fun x : Ordinal.{0} => ω ^ x)^[n+1] 0) := by
  let s := (diagonal 1 n).val
  obtain ⟨len,z,links⟩ := diagonal_shape 1 n
  have chain (l i : ℕ) (e : i+l = n+1) :
      Forest s i i (n+1) ((fun x : Ordinal.{0} => ω ^ x)^[l] 0) := by
    induction l generalizing i with
    | zero => rw [Nat.add_zero] at e; rw [← e]; exact .nil
    | succ l ih =>
      have node : Node s i i := by
        cases i with
        | zero => exact z
        | succ i =>
          have hi := links i (by omega)
          exact ⟨hi.1,hi.2 0 (by decide)⟩
      rw [Function.iterate_succ_apply']
      simpa only [zero_add] using Forest.tree .nil node (ih (i+1) (by omega))
  unfold Reads
  rw [len]
  exact chain _ 0 (by omega)

theorem diagonal_rank (n : ℕ) :
    rank (diagonal 1 n) = (fun x : Ordinal.{0} => ω ^ x)^[n+1] 0 := value _ (tower n)

theorem reads_iff_rank (x : Rows 1) (a : Ordinal.{0}) : Reads x.val.val a ↔ rank x.val = a := by
  refine ⟨value _, ?_⟩
  intro eq
  have keep {y z : State} (e : vm.Step y z) (h : ∃ b, Reads z.val b) : ∃ b, Reads y.val b := by
    obtain ⟨i,live,raw⟩ := e
    obtain ⟨b,r⟩ := h
    obtain ⟨f,_,hs⟩ := branch r live
    rw [raw]
    exact ⟨f i,hs i⟩
  have start {y : State} (e : vm.Step y (seedAt 2)) : ∃ b, Reads y.val b := by
    obtain ⟨i,_,raw⟩ := e
    rw [show y = diagonal 1 i from Subtype.ext raw]
    exact ⟨_,tower _⟩
  have path {y z : State} (p : vm.Steps y z) (r : ∃ b, Reads z.val b) : ∃ b, Reads y.val b := by
    induction p with
    | single e => exact keep e r
    | tail _ e ih => exact ih (keep e r)
  have read : ∃ b, Reads x.val.val b := by
    cases x.property with
    | single e => exact start e
    | tail p e => exact path p (start e)
  obtain ⟨b,h⟩ := read
  rwa [← eq,value _ h]

theorem rowType_one : rowType 1 = ε₀ := by
  rw [rowType_diagonal]
  simp_rw [diagonal_rank]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n =>
      Order.succ_le_iff.mpr (iterate_omega0_opow_lt_epsilon_zero (n+1))
  · apply le_of_not_gt
    intro lt
    obtain ⟨n, small⟩ := lt_epsilon_zero.mp lt
    cases n with
    | zero => exact (not_lt_of_ge zero_le) small
    | succ n =>
      exact small.not_ge ((Order.le_succ _).trans
        (Ordinal.le_iSup (fun i => Order.succ ((fun x : Ordinal.{0} => ω ^ x)^[i+1] 0)) n))

end Googology.BM4.OneRow
