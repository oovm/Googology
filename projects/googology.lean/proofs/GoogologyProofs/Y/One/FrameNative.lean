import GoogologyProofs.Y.One.FrameRestore

namespace Googology.Y.One.Level.Rebase
open Spine Graft BM4
variable {s v : Word} {d : ℕ} {p q : Output}

def Same (n d : ℕ) (p q : Output) :=
  q.root = 1+p.root ∧ ∀ i, i < n+d*(n-p.root) → q.value (1+i) = p.value i + 1

private theorem direct (h : Tail s) (active : 0 < ((src s).col (endAt s)).height)
    (lo : 0 < (terminal (src s) (endAt s) d).root)
    (base : (terminal (dst s) (1+endAt s) d).value 1 =
      (terminal (src s) (endAt s) d).value 0 + 1) :
    Same (endAt s) d (terminal (src s) (endAt s) d) (terminal (dst s) (1+endAt s) d) := by
  let n := endAt s
  let r := ((src s).col n).height - 1
  let j := ((src s).col n).parent r
  change 0 < j at lo
  have z : ((src s).col n).height = r+1 := by unfold r n;omega
  have lt : j < n := (src s).backward n r (by omega)
  have b := (summit h (lo.trans lt) le_rfl).2
  have root : ((dst s).col (1+n)).parent (((dst s).col (1+n)).height-1) = 1+j := by
    rw [b.ht];exact b.par _ (by omega)
  refine ⟨root,fun i hi => ?_⟩
  let a := (src s).diagram n
  let t := (dst s).diagram (1+n)
  have c (k) (u : k ≤ n) : cell a k = (src s).col k := read_tab (by omega)
  have size : a.length = n+1 := tab_length _ _
  have ht : (cell a n).height = r+1 := by rw [c n le_rfl,z]
  have par : (cell a n).parent r = j := by rw [c n le_rfl]
  have layout : Layout 1 (1+·) := ⟨fun _ _ lt => Nat.add_lt_add_left lt 1,fun _ _ => rfl⟩
  have cols : Layout.Maps (1+·) a t (n+1) := by
    intro k l u
    have e := (summit h l (Nat.le_of_lt_succ u)).2
    rw [c _ (by omega),show cell t (1+k) = (dst s).col (1+k) from read_tab (by omega)]
    exact ⟨e.ht,e.par⟩
  have map := layout.expanded cols size (tab_length _ _) ht par lo lt d
  have safe : Tower.ProtectedRows a := by
    intro k y u
    by_cases inside : k ≤ n
    · rw [c _ inside] at u ⊢
      exact protectedRow s k y u
    · simp [cell,blank,List.getElem?_eq_none (show a.length ≤ k by omega)] at u
  change i < n+d*(n-j) at hi
  simp only [terminal] at base ⊢
  refine read map ?_ base ?_ (fun k _ => Tower.protected_expand safe d k) hi 0 (fun _ => rfl)
  · intro k l _
    rw [root,Offset.source]
    have pos : 0 < origin n j k := by unfold origin;split <;> omega
    exact (summit h pos (origin_lt lt _).le).1
  · intro k l u
    exact within_expand size ht par lt lo.le (.inr lo)
      (fun x hx ub => by rw [c x ub];exact ground h hx ub) d l u

private theorem back (h : Tail s) (l : 0 < p.root) (lt : p.root < endAt s)
    (b : PairedResult 1 (endAt s) d p q)
    (base : (rebuild (dst s) (1+endAt s) d q).value 1 =
      (rebuild (src s) (endAt s) d p).value 0 + 1) :
    Same (endAt s) d (rebuild (src s) (endAt s) d p) (rebuild (dst s) (1+endAt s) d q) := by
  refine ⟨b.1,fun i hi => ?_⟩
  change i < endAt s + d * (endAt s - p.root) at hi
  simp only [rebuild,b.1,Nat.add_sub_add_left] at base ⊢
  refine read ?_ ?_ base ?_ ?_ hi 0 (fun _ => rfl)
  · intro k pos u
    have e := (lift h l lt pos).1
    rw [read_tab u,read_tab (by dsimp;omega)]
    exact ⟨e.ht,e.par⟩
  · intro k pos u
    simpa only [Graft.positive _ pos] using b.2 k u
  · intro k pos u
    rw [read_tab u];exact (ground h).lift l.le lt pos
  · intro k u
    rw [read_tab u]
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · rw [lifted,ite_eq_left (l.trans lt)];exact protectedRow s 0
    · exact (lift h l lt pos).2

theorem run (h : Tail s) (big : 2 < (src s).value (endAt s))
    (e : resolve (src s) (endAt s) d = some p) :
    ∃ q, resolve (dst s) (1+endAt s) d = some q ∧ Same (endAt s) d p q := by
  have len : (1 :: 2 :: s).length = endAt s+1 := by simp [endAt]
  have a : Anchored (src s) (endAt s) := anchored h.legal len
  have v : Tail (3 :: s.map Nat.succ) := by
    intro x u
    rcases List.mem_cons.mp u with rfl|u
    · decide
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp u
    have := h y mem;omega
  have t : Anchored (dst s) (1+endAt s) := anchored v.legal (by simp [endAt,Period.push];omega)
  have lo := h.root len big e
  have ok := correct a (by omega) e
  have lt := ok.root
  have base (q) (eq : resolve (dst s) (1+endAt s) d = some q) : q.value 1 = p.value 0 + 1 := by
    have g := correct t (by rw [value le_rfl];omega) eq
    rw [g.before _ (by omega),ok.before _ (by omega)];rfl
  have b := summit h (lo.trans lt) le_rfl
  have active := a.active le_rfl (by omega : 1 < (src s).value (endAt s))
  rw [resolve,dite_eq_left active] at e
  have step : resolve (dst s) (1+endAt s) d =
      if (src s).roof (endAt s) = 1 then some (terminal (dst s) (1+endAt s) d)
      else (resolve (dst s).extract (1+endAt s) d).map (rebuild (dst s) (1+endAt s) d) := by
    rw [resolve,dite_eq_left (by rw [b.2.ht];exact active),b.1]
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    rw [ite_eq_left one] at step
    exact ⟨_,step,direct h active lo (base _ step)⟩
  next ne =>
    obtain ⟨x,ex,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨y,ey,matchUp⟩ := pair_resolve (p := x) (extract h) a.extract ex lo lt
    rw [ite_eq_right ne,ey,Option.map_some] at step
    exact ⟨_,step,back h lo lt matchUp (base _ step)⟩

/-- Rebase the actual numeric program. The hypothesis about the tip is
needed here because the numeric instruction also acts on the prefix. -/
theorem instruction_up (h : Tail s) (big : 2 < tip (1 :: 2 :: s))
    (e : instruction (1 :: 2 :: s) d = some v) :
    instruction (Period.push [1] (1 :: 2 :: s)) d = some (Period.push [1] v) := by
  have len : (1 :: 2 :: s).length = endAt s+1 := by simp [endAt]
  have len' : (Period.push [1] (1 :: 2 :: s)).length = 1+endAt s+1 := by
    simp [Period.push,endAt];omega
  rw [tip,len,Nat.add_sub_cancel] at big
  change 2 < (src s).value (endAt s) at big
  simp only [instruction,len,len',Nat.add_sub_cancel] at e ⊢
  change (if (src s).value (endAt s) = 1 then _ else
    (resolve (src s) (endAt s) d).map _) = _ at e
  rw [ite_eq_right (by omega)] at e
  obtain ⟨o,r,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨q,b,same⟩ := run h big r
  have high : 1 < (dst s).value (1+endAt s) := by rw [value le_rfl];omega
  have good : Tail (3 :: s.map Nat.succ) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|m
    · decide
    obtain ⟨y,yh,rfl⟩ := List.mem_map.mp m
    have := h y yh;omega
  have anc : Anchored (dst s) (1+endAt s) := anchored good.legal len'
  change (if (dst s).value (1+endAt s) = 1 then _ else
    (resolve (dst s) (1+endAt s) d).map _) = _
  rw [ite_eq_right high.ne',b,Option.map_some]
  apply congrArg some
  change emit (1+endAt s) d q = 1 :: (emit (endAt s) d o).map Nat.succ
  apply List.ext_getElem
  · simp [emit,same.1,Nat.add_sub_add_left];omega
  intro i hi hu
  cases i with
  | zero =>
    simp only [emit,List.getElem_map,List.getElem_range,List.getElem_cons_zero]
    exact (correct anc high b).before 0 (by omega)
  | succ i =>
    simp only [emit,List.getElem_map,List.getElem_range,List.getElem_cons_succ]
    have l : i < endAt s+d*(endAt s-o.root) := by simp [emit] at hu;omega
    rw [show i+1 = 1+i by omega,same.2 i l]

end Googology.Y.One.Level.Rebase
