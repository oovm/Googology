import GoogologyProofs.BM4

namespace Googology.Y.Zero
open BM4

/-- Integrate a column upward from its last difference, using earlier columns only. -/
def read (s : Tape) (i r : ℕ) : ℕ :=
  if _h : r < (cell s i).height ∧ (cell s i).parent r < i then
    read s i (r+1) + read s ((cell s i).parent r) r
  else 1
termination_by (i, (cell s i).height - r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

def word (s : Tape) := (List.range s.length).map fun i => read s i 0

theorem positive (s i r) : 0 < read s i r := by
  rw [read]
  split
  next h => exact Nat.add_pos_left (positive s i (r+1)) _
  · decide
termination_by (cell s i).height - r
decreasing_by omega

theorem past {s : Tape} {i r : ℕ} (h : (cell s i).height ≤ r) : read s i r = 1 := by
  rw [read,dite_eq_right (by omega)]

theorem active {s f} (m : Marked s f) {i r} (hi : i < s.length)
    (h : r < (cell s i).height) :
    read s i r = read s i (r+1) + read s ((cell s i).parent r) r := by
  rw [read,dite_eq_left ⟨h,(m.back i hi r h).1⟩]

theorem prefix_read {s t : Tape} (p : s <+: t) {i} (hi : i < s.length) (r : ℕ) :
    read s i r = read t i r := by
  have e : cell t i = cell s i := by
    simp only [cell,List.prefix_iff_getElem?.mp p i hi,List.getElem?_eq_getElem hi]
  rw [read,read.eq_1 t i r,e]
  split
  next h => rw [prefix_read p hi (r+1),prefix_read p (h.2.trans hi) r]
  · rfl
termination_by (i, (cell s i).height - r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem seed_word (h : ℕ) : word (seed h) = [1,h+1] := by
  have z (k) : read (seed h) 0 k = 1 := past (show 0 ≤ k from Nat.zero_le _)
  have v (r) : read (seed h) 1 r = h-r+1 := by
    by_cases le : r ≤ h
    · induction le using Nat.decreasingInduction with
      | of_succ r hr ih =>
        rw [read, dite_eq_left ⟨show r < h from hr, show 0 < 1 by decide⟩]
        change read (seed h) 1 (r+1) + read (seed h) 0 r = _
        rw [z,ih]; omega
      | self => rw [past (show h ≤ h from le_rfl)]; omega
    · rw [past (show h ≤ r by omega)]; omega
  change [read (seed h) 0 0,read (seed h) 1 0] = _
  rw [z,v,Nat.sub_zero]

@[simp] theorem word_length (s : Tape) : (word s).length = s.length := by simp [word]

theorem word_get (s : Tape) (i) (h : i < (word s).length) :
    (word s)[i] = read s i 0 := by simp [word]

private theorem smaller_at {s t : Tape} {i : ℕ} (l : i ≤ s.length) (r : i < t.length)
    (pre : ∀ j, j < i → read s j 0 = read t j 0)
    (cut : i = s.length ∨ read s i 0 < read t i 0) :
    word s < word t := by
  have same : (word s).take i = (word t).take i := by
    apply List.ext_getElem
    · simp only [List.length_take, word_length]; omega
    · intro j hj hj'
      rw [List.getElem_take,List.getElem_take,word_get,word_get]
      apply pre
      simp only [List.length_take] at hj
      omega
  have rt : i < (word t).length := by simpa using r
  rw [← List.take_append_drop i (word s), ← List.take_append_drop i (word t),same]
  change List.Lex (· < ·) _ _
  apply List.Lex.append_left
  rw [List.drop_eq_getElem_cons rt]
  by_cases h : i = s.length
  · rw [List.drop_eq_nil_of_le (by simp [h])]
    exact .nil
  · have ls : i < (word s).length := by rw [word_length]; omega
    rw [List.drop_eq_getElem_cons ls,word_get,word_get]
    exact .rel (cut.resolve_left h)

theorem step_lt {s t : State} (e : vm.Step s t) : word s.val < word t.val := by
  obtain ⟨f,m⟩ := marked t
  obtain ⟨r,live,eq⟩ := e
  let n := t.val.length - 1
  have pos := List.length_pos_iff.mpr live
  have len : t.val.length = n+1 := by omega
  have empty : word t.val.dropLast < word t.val :=
    smaller_at (i := n) (by rw [List.length_dropLast]) (by omega)
      (fun _ hj => prefix_read (List.dropLast_prefix _) (by rwa [List.length_dropLast]) 0)
      (.inl List.length_dropLast.symm)
  rw [eq]
  cases r with
  | zero => exact empty
  | succ r =>
    cases a : (cell t.val n).height with
    | zero =>
      have g : grow t.val = t.val := by
        simp only [grow,show t.val.length-1 = n from rfl,a]
      rw [expand, Function.iterate_fixed g]
      exact empty
    | succ k =>
      let j := (cell t.val n).parent k
      have back : j < n := (m.back n (by omega) k (by omega)).1
      let d := (grow t.val).dropLast
      have g : grow t.val = BM4.insert t.val n j k := by
        simp only [grow,show t.val.length-1 = n from rfl,a]; rfl
      have lo : n < d.length := by simp only [d,g,BM4.insert,List.length_dropLast,tab_length];omega
      have before : t.val.dropLast <+: d := grow_prefix _
      have after : d <+: expand t.val (r+1) := by
        suffices ∀ q, d <+: expand t.val (q+1) from this r
        intro q
        induction q with
        | zero => exact List.prefix_rfl
        | succ q ih =>
          apply ih.trans
          unfold expand
          rw [Function.iterate_succ_apply' grow (q+1)]
          exact grow_prefix _
      have pre (l : ℕ) (hl : l < n) (u : ℕ) : read d l u = read t.val l u := by
        have h : l < t.val.dropLast.length := by rwa [List.length_dropLast]
        exact (prefix_read before h u).symm.trans (prefix_read (List.dropLast_prefix _) h u)
      have head : cell d n = splice k (cell t.val j) (cell t.val n) := by
        have drop : n < (grow t.val).length-1 := by simpa only [d,List.length_dropLast] using lo
        unfold d cell
        rw [List.getElem?_dropLast,ite_eq_left drop]
        change cell (grow t.val) n = _
        rw [g]
        unfold BM4.insert
        rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
        rfl
      refine smaller_at (lo.le.trans after.length_le) (by omega) (fun l hl =>
        (prefix_read after (hl.trans lo) 0).symm.trans (pre l hl 0)) (.inr ?_)
      rw [← prefix_read after lo]
      have up (u : ℕ) (hu : k ≤ u) : read d n u = read t.val j u := by
        by_cases top : u ≤ (cell t.val j).height
        case neg => rw [past (by rw [head]; simp only [splice];omega),past (by omega)]
        induction top using Nat.decreasingInduction with
        | of_succ u lt ih =>
          have p := (m.back j (by omega) u lt).1
          rw [read,head,active m (back.trans (by omega)) lt]
          simp only [splice,show ¬ u < k by omega,ite_false,lt_max_iff,lt,or_true,
            p.trans back,and_self,↓reduceDIte]
          rw [ih (by omega),pre _ (p.trans back)]
        | self =>
          rw [past (by rw [head]; simp [splice,hu]),past le_rfl]
      have down (u : ℕ) (hu : u ≤ k) : read d n u + 1 = read t.val n u := by
        induction hu using Nat.decreasingInduction with
        | self =>
          rw [up _ le_rfl,active (i := n) m (by omega) (by omega),past a.le]
          exact Nat.add_comm _ _
        | of_succ u lt ih =>
          have p := (m.back n (by omega) u (by omega)).1
          rw [read,head,active m (by omega) (by omega)]
          simp only [splice,lt,ite_true,lt_max_iff,true_or,p,and_self,↓reduceDIte]
          rw [pre _ p]
          omega
      exact Nat.lt_of_succ_le (down 0 (Nat.zero_le _)).le

theorem word_order {s t : State} : vm.Steps s t ↔ word s.val < word t.val := by
  have forward {a b : State} (p : vm.Steps a b) : word a.val < word b.val := by
    induction p with
    | single e => exact step_lt e
    | tail _ e ih => exact ih.trans (step_lt e)
  refine ⟨forward, fun lt => ?_⟩
  rcases comparable s t with rfl | h | h
  · exact (lt_irrefl _ lt).elim
  · exact h
  · exact (lt_asymm lt (forward h)).elim

def encode (s : State) := word s.val

theorem faithful : Function.Injective encode := by
  intro x y e
  change word x.val = word y.val at e
  rcases comparable x y with rfl | h | h
  · rfl
  · exact ((word_order.mp h).ne e).elim
  · exact ((word_order.mp h).ne e.symm).elim

abbrev Words := Set.range encode
abbrev EarlierWord (x y : Words) := x.val < y.val

noncomputable def iso : vm.Steps ≃r EarlierWord where
  toEquiv := Equiv.ofInjective encode faithful
  map_rel_iff' := word_order.symm

instance : IsWellOrder Words EarlierWord where
  wf := by
    apply Subrelation.wf (r := InvImage vm.Steps iso.symm) _ (InvImage.wf _ terminates.transGen)
    intro x y h
    exact iso.symm.map_rel_iff.mpr h
  trichotomous x y h k := Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h))

theorem limit : Ordinal.type EarlierWord = ⨆ h, rowType h :=
  (Ordinal.type_eq.mpr ⟨iso.symm⟩).trans full_eq_sup

end Googology.Y.Zero
