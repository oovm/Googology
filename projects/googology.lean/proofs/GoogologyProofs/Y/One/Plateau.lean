import GoogologyProofs.Y.One.Unit

namespace Googology.Y.One.Triangle
open BM4

/-- Flatten the diagonal at j. Every copy reads the entire previous
column below row j and keeps the original boundary value at row j. -/
def plateauRead (f : ℕ → ℕ) (j i r : ℕ) : ℕ :=
  if r < min i j then plateauRead f j i (r+1) + plateauRead f j (i-1) r
  else f (min i j)
termination_by (i,min i j-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

def plateau (w : List ℕ) (d : ℕ) :=
  (List.range (w.length+d)).map fun i => plateauRead (initial w).value (w.length-1) i 0

@[simp] theorem plateau_length (w d) : (plateau w d).length = w.length+d := by
  simp [plateau]

variable {j n i r d : ℕ} {f : ℕ → ℕ}

theorem plateau_before {i : ℕ} (h : i ≤ j) (r : ℕ) :
    plateauRead f j i r = read f i r := by
  rw [plateauRead,min_eq_left h,read]
  split
  · rw [plateau_before h (r+1),plateau_before (i := i-1) (by omega : i-1 ≤ j) r]
  · rfl
termination_by (i,i-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem plateau_prefix (w : List ℕ) (d : ℕ) : encode w <+: plateau w d := by
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  rw [length] at hi
  simp only [plateau,encode,List.getElem?_map,
    List.getElem?_range (by omega : i < w.length+d),Option.map_some,List.getElem_map,
    List.getElem_range,plateau_before (by omega : i ≤ w.length-1)]

private structure Run (s : Tape) (j n : ℕ) : Prop where
  len : s.length = n+1
  bound : j < n
  front : ∀ i, i < n → (cell s i).height = min i j ∧
    ∀ r, r < min i j → (cell s i).parent r = i-1
  tip : (cell s n).height = j+1
  edge : ∀ r, r ≤ j → (cell s n).parent r = n-1

namespace Run
variable {s : Tape} (a : Run s j n)
include a

private theorem advance : Run (grow s) j (n+1) := by
  have b := a.bound
  have eq : grow s = BM4.insert s n (n-1) j := by
    simp only [grow,a.len,Nat.add_sub_cancel,a.tip,a.edge j le_rfl]
  have width : n-(n-1) = 1 := by omega
  have tip : cell (grow s) (n+1) = shift (n-1) 1 (cell s n) := by
    rw [eq]
    unfold BM4.insert
    rw [width,read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel]
  refine ⟨by simp [eq,BM4.insert,width],by omega,?_,by rw [tip];exact a.tip,?_⟩
  · intro i hi
    rw [eq]
    unfold BM4.insert
    rw [width,read_tab (by omega)]
    by_cases l : i < n
    · rw [ite_eq_left l]
      exact a.front i l
    have e : i = n := by omega
    subst i
    rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,min_eq_right b.le]
    refine ⟨?_,fun r u => ?_⟩
    · simp only [splice,(a.front (n-1) (by omega)).1];omega
    · simp only [splice,ite_eq_left u,a.edge _ u.le]
  · intro r hr
    rw [tip]
    simp only [shift,bump,a.edge _ hr,ite_eq_right (lt_irrefl _)]
    omega

private theorem finish (d : ℕ) (hi : i < n+d) :
    (cell (BM4.expand s d) i).height = min i j ∧
    ∀ r, r < min i j → (cell (BM4.expand s d) i).parent r = i-1 := by
  induction d generalizing s n with
  | zero =>
    have l := a.len
    change (cell s.dropLast i).height = min i j ∧
      ∀ r, r < min i j → (cell s.dropLast i).parent r = i-1
    have e : cell s.dropLast i = cell s i := by
      simp only [cell,List.getElem?_dropLast,ite_eq_left (by omega : i < s.length-1)]
    rw [e]
    exact a.front i (by omega)
  | succ d ih =>
    rw [BM4.expand,Function.iterate_succ_apply]
    exact ih a.advance (by omega)

end Run

theorem taper_expanded (h d : ℕ) :
    let s := BM4.expand (taper (h+1)) d
    s.length = h+1+d ∧ ∀ i, i < s.length → (cell s i).height = min i h ∧
      ∀ r, r < min i h → (cell s i).parent r = i-1 := by
  have run : Run (taper (h+1)) h (h+1) := by
    refine ⟨by simp [taper],by omega,?_,by rw [taper_at le_rfl],?_⟩
    · intro i hi
      rw [taper_at hi.le,min_eq_left (by omega)]
      exact ⟨rfl,fun _ _ => rfl⟩
    · intro r _
      rw [taper_at le_rfl]
  have len := copy_length run.len run.tip (run.edge h le_rfl) (by omega) d
  rw [show h+1-(h+1-1) = 1 by omega,mul_one] at len
  exact ⟨len,fun _ hi => run.finish d (hi.trans_eq len)⟩

namespace Input
variable {m : Layer} (h : Input m f (j+1))
include h

private theorem startRun : Run (m.diagram (j+1)) j (j+1) := by
  have e (a) (l : a ≤ j+1) : cell (m.diagram (j+1)) a = m.col a :=
    read_tab (Nat.lt_succ_of_le l)
  refine ⟨by simp [Layer.diagram],by omega,?_,?_,?_⟩
  · intro i hi
    rw [e _ hi.le,min_eq_left (by omega)]
    exact ⟨h.height hi.le,fun _ l => h.parent hi.le l⟩
  · rw [e _ le_rfl,h.height le_rfl]
  · intro r l
    rw [e _ le_rfl,h.parent le_rfl (by omega)]

theorem root (d : ℕ) : (terminal m (j+1) d).root = j := by
  simp only [terminal,h.height le_rfl,Nat.add_sub_cancel,h.parent le_rfl (Nat.lt_succ_self _)]

theorem terminal_value {i : ℕ} (hi : i < j+1+d) (r : ℕ) :
    (integrate (BM4.expand (m.diagram (j+1)) d)
      (fun l => m.roof (origin (j+1) j l)) i r) = plateauRead f j i r := by
  obtain ⟨height,par⟩ := h.startRun.finish d hi
  rw [integrate,height,plateauRead]
  by_cases l : r < min i j
  · rw [par r l,dite_eq_left ⟨l,by omega⟩,ite_eq_left l,
      terminal_value hi (r+1),terminal_value (i := i-1) (by omega) r]
  · rw [dite_eq_right (fun t => l t.1),ite_eq_right l]
    have e : origin (j+1) j i = min i j := by
      unfold origin
      split
      · omega
      · simp [Nat.mod_one];omega
    rw [e,h.roof (by omega)]
termination_by (i,min i j-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem output (hi : i < j+1+d) :
    (terminal m (j+1) d).value i = plateauRead f j i 0 := by
  change integrate _ (fun l => m.roof (origin _ (terminal m (j+1) d).root l)) i 0 = _
  rw [h.root]
  exact h.terminal_value hi 0

end Input

theorem unit_instruction {w : List ℕ} (g : Standard w) (live : w ≠ []) (d : ℕ) :
    instruction (encode (w ++ [1])) d = some (plateau w d) := by
  let j := w.length-1
  have l := List.length_pos_iff.mpr live
  have len : w.length = j+1 := by omega
  let m := initial (encode (w ++ [1]))
  have h : Input m (initial (w ++ [1])).value (j+1) :=
    input (One.legal (append_one g)) (by simp [len])
  have u : 0 < (m.col (j+1)).height := by rw [h.height le_rfl];omega
  have roof : m.roof (j+1) = 1 := by rw [h.roof le_rfl,← len];simp [initial]
  have large : m.value (j+1) ≠ 1 := by
    have e : m.roof (j+1) < m.value (j+1) := (m.climb_le _).2.1 u
    omega
  have size : (encode (w ++ [1])).length = j+1+1 := by simp [len]
  unfold instruction
  simp only [size,Nat.add_sub_cancel]
  change (if m.value (j+1) = 1 then _ else (resolve m (j+1) d).map _) = _
  rw [ite_eq_right large,resolve,dite_eq_left u,ite_eq_left roof,Option.map_some]
  apply congrArg some
  unfold emit plateau
  rw [h.root d,show j+1-j = 1 by omega,mul_one,← len]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [len,h.output (by omega)]
  have agree (a) (ha : a ≤ j) : (initial (w ++ [1])).value a = (initial w).value a := by
    simp only [initial,List.getElem?_append_left (show a < w.length by omega)]
  change plateauRead _ j i 0 = plateauRead _ j i 0
  suffices ∀ k r, plateauRead (initial (w ++ [1])).value j k r =
      plateauRead (initial w).value j k r from this i 0
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r
    by_cases hr : r ≤ min k j
    · induction hr using Nat.decreasingInduction with
      | self =>
        rw [plateauRead,plateauRead.eq_1 (initial w).value j k,ite_eq_right (lt_irrefl _),
          ite_eq_right (lt_irrefl _),agree _ (by omega)]
      | of_succ r hr up =>
        rw [plateauRead,plateauRead.eq_1 (initial w).value j k,ite_eq_left hr,ite_eq_left hr,
          up,ih (k-1) (by omega)]
    · rw [plateauRead,plateauRead.eq_1 (initial w).value j k,ite_eq_right (by omega),
        ite_eq_right (by omega),agree _ (by omega)]

end Googology.Y.One.Triangle
