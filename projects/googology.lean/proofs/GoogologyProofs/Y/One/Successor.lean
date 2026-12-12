import GoogologyProofs.Y.One.Extra

namespace Googology.Y.One

/-- At the end of any path a longer continuation is still available. -/
theorem extends_standard {w : List ℕ} (h : Standard w) :
    ∃ v : List ℕ, Standard v ∧ w <+: v ∧ w.length < v.length := by
  have helper {x y : List ℕ} (g : Standard x) (e : raw.Step y x) :
      ∃ v : List ℕ, Standard v ∧ y <+: v ∧ y.length < v.length := by
    obtain ⟨d,ne,eq⟩ := e
    have a := legal g
    let n := x.length-1
    have len : x.length = n+1 := by have := List.length_pos_iff.mpr ne;omega
    by_cases u : (initial x).value n = 1
    · have out : instruction x d = some x.dropLast := by unfold instruction;exact ite_eq_left u
      rw [out] at eq
      obtain rfl := Option.some.inj eq
      exact ⟨x,g,List.dropLast_prefix _,by rw [List.length_dropLast];omega⟩
    · have an := anchored a len
      have pos := an.pos n le_rfl
      have large : 1 < (initial x).value n := by omega
      obtain ⟨o,oe,ol⟩ := resolve_ok d an large
      obtain ⟨p,pe,_⟩ := resolve_ok (d+1) an large
      change x[x.length-1]?.getD 1 ≠ 1 at u
      have next : instruction x (d+1) = some (emit n (d+1) p) := by
        simp only [instruction,ite_eq_right u]
        rw [pe];rfl
      refine ⟨_,.next g ⟨d+1,ne,next⟩,branches (Nat.le_succ _) eq next,?_⟩
      have root := (resolve_agree (Nat.le_succ d) oe pe).1
      simp only [instruction,ite_eq_right u] at eq
      rw [oe,Option.map_some] at eq
      obtain rfl := Option.some.inj eq
      change (emit n d o).length < _
      simp only [emit,List.length_map,List.length_range,← root,Nat.succ_mul]
      omega
  cases h with
  | start e =>
    obtain ⟨k,rfl⟩ := e
    exact helper (.start ⟨k+1,rfl⟩) (seed_step k)
  | next g e => exact helper g e

theorem prefix_standard {w v : List ℕ} (h : Standard v) (p : w <+: v) : Standard w := by
  obtain ⟨n,path⟩ := generated_iff.mp h
  exact generated_iff.mpr ⟨n,(reach_prefix (legal h) p).trans path⟩

theorem lower_last {w : List ℕ} {k : ℕ} (g : Standard (w ++ [k+2])) :
    Standard (w ++ [k+1]) := by
  let x := w ++ [k+2]
  let n := w.length
  have len : x.length = n+1 := by simp [x,n]
  have a : Sequence.Legal x := legal g
  have an := anchored (n := n) a len
  have high : (initial x).value n = k+2 := by simp [x,n,initial]
  obtain ⟨o,e,lt⟩ := resolve_ok 1 an (by omega)
  have c := correct an (by omega) e
  have eq : instruction x 1 = some (emit n 1 o) := by
    unfold instruction
    simp only [len,Nat.add_sub_cancel]
    have ne : x[n]?.getD 1 ≠ 1 := (show (initial x).value n ≠ 1 by omega)
    rw [ite_eq_right ne,e];rfl
  have gen : Standard (emit n 1 o) := .next g ⟨1,by simp,eq⟩
  apply prefix_standard gen
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have b : i < n+1 := by simpa [n] using hi
  have l : i < n+1*(n-o.root) := by omega
  simp only [emit,List.getElem?_map,List.getElem?_range l,Option.map_some]
  rcases (Nat.le_of_lt_succ b).lt_or_eq with h | heq
  · rw [c.before i h]
    have hw : i < w.length := h
    simp [List.getElem_append_left hw,initial,x,List.getElem?_append_left hw,
      List.getElem?_eq_getElem hw]
  · subst i
    have down := c.down (by decide)
    rw [high] at down
    rw [show o.value n = k+1 by omega]
    simp [n]

theorem append_one {w : List ℕ} (h : Standard w) : Standard (w ++ [1]) := by
  obtain ⟨_,g,⟨s,rfl⟩,len⟩ := extends_standard h
  cases s with
  | nil => simp at len
  | cons a s =>
    have hb : Standard (w ++ [a]) := prefix_standard g ⟨s,by simp⟩
    have pos := (legal hb).1 a (by simp)
    cases a with
    | zero => omega
    | succ k =>
      clear len g pos
      induction k with
      | zero => exact hb
      | succ k ih => exact ih (lower_last hb)

def successor (x : Term) : Term := ⟨x.val ++ [1],append_one x.property⟩

theorem successor_step (x y : Term) : program.Step y (successor x) ↔ y = x := by
  have out (d) : instruction (x.val ++ [1]) d = some x.val := by
    unfold instruction
    simp
  constructor
  · rintro ⟨d,_,eq⟩
    exact Subtype.ext (Option.some.inj (eq.symm.trans (out d)))
  · rintro rfl
    exact ⟨0,by simp [successor],out 0⟩

theorem successor_acc (x : Term) : Acc program.Step (successor x) ↔ Acc program.Step x :=
  ⟨fun h => h.inv ((successor_step _ _).mpr rfl),
    fun h => Acc.intro _ fun y e => (successor_step x y).mp e ▸ h⟩

end Googology.Y.One
