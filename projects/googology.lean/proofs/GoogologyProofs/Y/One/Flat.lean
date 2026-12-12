import GoogologyProofs.Y.One.Expand

namespace Googology.Y.One
open BM4

theorem copy_length {s : Tape} {n k j : ℕ} (len : s.length = n+1)
    (z : (cell s n).height = k+1) (p : (cell s n).parent k = j) (lt : j < n) (d : ℕ) :
    (BM4.expand s d).length = n+d*(n-j) := by
  induction d generalizing s n j with
  | zero => simp [BM4.expand,len]
  | succ d ih =>
    let w := n-j
    have g : grow s = BM4.insert s n j k := by simp [grow,len,z,p]
    have endCol : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have l : (grow s).length = n+w+1 := by simp [g,BM4.insert,w]
    have t : (cell (grow s) (n+w)).height = k+1 := by rw [endCol];exact z
    have a : (cell (grow s) (n+w)).parent k = n := by
      rw [endCol]
      simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    rw [BM4.expand,Function.iterate_succ_apply]
    change (BM4.expand (grow s) d).length = _
    rw [ih l t a (by omega),show n+w-n = w by omega,Nat.succ_mul]
    unfold w
    omega

theorem finish {m : Layer} {n k j : ℕ} (h : (m.col n).height = k+1)
    (p : (m.col n).parent k = j) (lt : j < n) (tops : ∀ i, i ≤ n → m.roof i = 1) (d : ℕ) :
    (resolve m n d).map (emit n d) = some (Zero.word (BM4.expand (m.diagram n) d)) := by
  rw [resolve,dite_eq_left (by omega),ite_eq_left (tops n le_rfl)]
  apply congrArg some
  have root : (terminal m n d).root = j := by simp [terminal,h,p]
  apply terminal_word (fun i hi => tops i hi.le) (root.trans_lt lt)
  rw [root]
  have e : cell (m.diagram n) n = m.col n := read_tab (Nat.lt_succ_self _)
  exact copy_length (k := k) (by simp [Layer.diagram]) (by rwa [e]) (by rwa [e]) lt d

private theorem first (x : State) (i) (hi : i < x.val.length) :
    (initial (Zero.word x.val)).value i = Zero.read x.val i 0 := by
  change (Zero.word x.val)[i]?.getD 1 = _
  rw [List.getElem?_eq_getElem (by simpa using hi),Zero.word_get]
  rfl

private theorem first_parent (x : State) (i) (hi : i < x.val.length) :
    (initial (Zero.word x.val)).parent i =
      if 0 < Zero.ht x.val i then some (Zero.par x.val i 0) else none := by
  apply Eq.trans (initial_parent _ _ i) (Zero.recover_parent x 0 i hi)
  intro j
  by_cases h : j < x.val.length
  · rw [first _ _ h]
    exact Zero.positive _ _ _
  · change 0 < (Zero.word x.val)[j]?.getD 1
    rw [List.getElem?_eq_none (by rw [Zero.word_length];omega)]
    decide

theorem peak_of_none {m : Layer} {i} (h : m.parent i = none) :
    m.climb i = ⟨blank,m.value i⟩ := by rw [Layer.climb,h]

theorem flat_column (x : Rows 1) (i) (hi : i < x.val.val.length) :
    let m := initial (Zero.word x.val.val)
    Zero.SameColumn (m.col i) (cell x.val.val i) ∧ m.roof i = 1 := by
  let m := initial (Zero.word x.val.val)
  have h := (below_seed_iff _ _).mp x.property i hi
  have p := first_parent x.val i hi
  have f : m.value i = Zero.read x.val.val i 0 := first _ _ hi
  obtain ⟨_,mark⟩ := marked x.val
  change Zero.SameColumn (m.climb i).tower (cell x.val.val i) ∧ (m.climb i).top = 1
  rcases (show (cell x.val.val i).height = 0 ∨ (cell x.val.val i).height = 1 by omega) with z | z
  · have e : m.parent i = none := by simpa [Zero.ht,z] using p
    rw [Layer.climb,e]
    exact ⟨⟨z.symm,fun r u => by omega⟩,f.trans (Zero.past z.le)⟩
  · let a := (cell x.val.val i).parent 0
    have e : m.parent i = some a := by simpa [Zero.ht,z] using p
    have b : a < i := (mark.back i hi 0 (by omega)).1
    have g : m.value a = Zero.read x.val.val a 0 := first _ _ (b.trans hi)
    have nxt : m.next.value i = 1 := by
      simp only [Layer.next,e,f,g,Zero.active mark hi (show 0 < _ by omega),Zero.past z.le]
      change 1 + Zero.read x.val.val a 0 - Zero.read x.val.val a 0 = _
      omega
    have stop : m.next.parent i = none := Layer.stop nxt.le
    rw [Layer.climb,e]
    simp only [peak_of_none stop]
    refine ⟨⟨z.symm,?_⟩,nxt⟩
    intro r u
    rw [show r = 0 by omega]
    rfl

theorem flat_instruction (x : Rows 1) (ne : x.val.val ≠ []) (d : ℕ) :
    instruction (Zero.word x.val.val) d = some (Flat.instruction (Zero.word x.val.val) d) := by
  let m := initial (Zero.word x.val.val)
  let n := x.val.val.length-1
  have pos := List.length_pos_iff.mpr ne
  have len : x.val.val.length = n+1 := by omega
  have hi : n < x.val.val.length := by omega
  have last := first x.val n hi
  have bound := (below_seed_iff _ _).mp x.property n hi
  have e : Zero.Same (m.diagram n) x.val.val := by
    refine ⟨by simp [Layer.diagram,len],?_⟩
    intro i l
    unfold Layer.diagram
    rw [read_tab (by omega)]
    exact (flat_column x i l).1
  obtain ⟨_,mark⟩ := marked x.val
  rw [Flat.commute x ne d]
  unfold instruction
  simp only [Zero.word_length]
  change (if (initial (Zero.word x.val.val)).value n = 1 then _ else _) = _
  rw [last]
  by_cases h : (cell x.val.val n).height = 0
  · have fixed : grow x.val.val = x.val.val := by
      simp only [grow,show x.val.val.length-1 = n from rfl,h]
    rw [Zero.past h.le,ite_eq_left rfl,BM4.expand,Function.iterate_fixed fixed,Flat.word_drop]
  · have z : (cell x.val.val n).height = 1 := by omega
    have lt := Zero.height_lt x.val hi
    unfold Zero.ht at lt
    rw [ite_eq_right (by omega)]
    have cp := (flat_column x n hi).1
    have b := (mark.back n hi 0 (by omega)).1
    exact (finish (m := m) (k := 0) (cp.height.trans z) (cp.parent 0 (by omega)) b
      (fun i l => (flat_column x i (by omega)).2) d).trans
        (congrArg some (e.expand mark ne d).words)

theorem flat_step {w v} (h : Flat.Standard w) (e : Flat.machine.Step v w) : raw.Step v w := by
  obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp h
  obtain ⟨d,ne,rfl⟩ := e
  exact ⟨d,ne,flat_instruction x ((Zero.Native.nonempty _).mp ne) d⟩

end Googology.Y.One
