import GoogologyProofs.Y.One.TowerTerminal

namespace Googology.Y.One.Tower
open Prime Graft

variable {x : State} {n : ℕ}

theorem commute (b : Frame) (ctx : Context b.n b.p) (hw : Sequence.Legal (b.p ++ pack b.n b.v (word x))) (l : word x < [1,3])
    (len : (word x).length = n+1) (big : 2 < (src x).value n) (d : ℕ) :
    instruction (b.p ++ pack b.n b.v (word x)) d =
      (instruction (word x) d).map (fun w => b.p ++ pack b.n b.v w) := by
  let m := src x
  let t := dst b x
  let k := off b
  have pos : 0 < n := by
    by_contra! no
    have g : (src x).value 0 = 1 := first x
    rw [show n = 0 by omega,g] at big;omega
  have sz : (b.p ++ pack b.n b.v (word x)).length = k+n+1 := by rw [size_eq,len];unfold k;omega
  have a : Anchored m n := anchored (legal x.val.property) len
  have u : 0 < (m.col n).height := a.active le_rfl (lt_trans (by decide : 1 < 2) big)
  have top : m.roof n = 1 := roof l n (by omega)
  obtain ⟨o,colRef⟩ := summit b l pos (by omega)
  have last := value (x := x) b (by omega : n < (word x).length)
  rw [(layout b).pos _ pos] at o colRef last
  have high : t.value (k+n) ≠ 1 := by
    change (dst b x).value (off b+n) ≠ 1
    rw [last];omega
  have u' : 0 < (t.col (k+n)).height := by rw [colRef.ht];exact u
  have pre := (terminal_correct (d := d) (anchored hw sz) u' o).before
  obtain ⟨root,v⟩ := terminal_eq b ctx hw l len big d
  simp only [instruction,len,sz,Nat.add_sub_cancel]
  change (if t.value (k+n) = 1 then _ else (resolve t (k+n) d).map _) =
    (if m.value n = 1 then _ else (resolve m n d).map _).map _
  rw [ite_eq_right high,ite_eq_right (by change 2 < m.value n at big;omega),
    resolve,dite_eq_left u',ite_eq_left o,resolve,dite_eq_left u,ite_eq_left top]
  simp only [Option.map_some]
  apply congrArg some
  change (terminal t (k+n) d).root = k + (terminal m n d).root at root
  change ∀ i, i < n+d*(n-(terminal m n d).root) → (terminal t (k+n) d).value (atCol b i) = (terminal m n d).value i + (b.n+1) at v
  simp only [emit,root,Nat.add_sub_add_left,pack,← List.append_assoc]
  let q := b.p ++ b.v
  have pk : q.length = k+1 := span b
  apply List.ext_getElem
  · simp only [List.length_append,List.length_map,List.length_range,List.length_tail]
    change (b.p ++ b.v).length = k+1 at pk
    rw [List.length_append] at pk
    omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases f : i < q.length
  · rw [pre i (by omega),List.getElem_append_left f]
    simp only [initial,pack,← List.append_assoc]
    change (q ++ _)[i]?.getD 1 = q[i]
    rw [List.getElem?_append_left f,List.getElem?_eq_getElem f];rfl
  rw [List.getElem_append_right (le_of_not_gt f),List.getElem_map,List.getElem_tail,
    List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range] at hi
  have e := v (i-q.length+1) (by omega)
  rw [(layout b).pos _ (by omega),show k+(i-q.length+1) = i by omega] at e
  exact e

theorem rooted {v : List ℕ} {n : ℕ} (r : Batch.Rooted v (n+2)) (x : State) :
    Batch.Rooted (pack n v (word x)) (n+2) := by
  apply extend r
  intro i h
  rw [List.length_map] at h
  have b : i+1 < (word x).length := by rw [List.length_tail] at h;omega
  have a : 1 < (src x).value (i+1) := x.property.2 _ (by omega) b
  simp [src,Panel.src,initial,List.getElem?_eq_getElem b] at a
  rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_map,List.getElem_tail,Option.getD_some]
  omega

end Googology.Y.One.Tower
