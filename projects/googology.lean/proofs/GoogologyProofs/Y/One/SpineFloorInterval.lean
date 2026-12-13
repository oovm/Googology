import GoogologyProofs.Y.One.SpineFloorOffset

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a n m l : ℕ}
variable {p s v : Word}

/-- The intervening steps never settle another marker. Their entire
contribution survives in the next tail, including each pending column
after it is lowered. -/
theorem Trace.interval_tail (t : Trace x i r) (z : x 0 = [1,n+3])
    (start : (x m).dropLast = p ++ a :: s)
    (le : m ≤ l) (above : ∀ k, m ≤ k → k < l → a+1 < tip (x k)) :
    ∃ v : Word, (x l).dropLast = p ++ a :: (s ++ v) ∧ (∀ y ∈ v, a < y) ∧
      (x m).length + v.length = (x l).length ∧
      (m < l → [tip (x m)-1] <+: v) := by
  have add (k) (mk : m ≤ k) (kl : k ≤ l) :
      ∃ v : Word, (x m).dropLast ++ v = (x k).dropLast ∧ ∀ y ∈ v, a < y := by
    induction mk with
    | refl => exact ⟨[],by simp,by simp⟩
    | @step j mj ih =>
      obtain ⟨v,e,hv⟩ := ih (by omega)
      obtain ⟨w,hw⟩ := t.prefix z j
      have bound := ((t.node z j).block_floor (t.step j) hw).2
      have big := above j mj kl
      exact ⟨v ++ w,by rw [← List.append_assoc,e,hw],List.forall_mem_append.mpr
        ⟨hv,fun y hy => by have := bound y hy;omega⟩⟩
  obtain ⟨v,eq,hv⟩ := add l le le_rfl
  refine ⟨v,by rw [← eq,start,List.append_assoc,List.cons_append],hv,?_,?_⟩
  · have size := congrArg List.length eq
    have hm := List.length_pos_iff.mpr (t.node z m).single.1
    have hl := List.length_pos_iff.mpr (t.node z l).single.1
    rw [List.length_append,List.length_dropLast,List.length_dropLast] at size
    omega
  · intro lt
    obtain ⟨u,e⟩ := ((t.node z m).settle (t.step m)).trans (t.keep z lt)
    rw [List.append_assoc,← eq] at e
    exact ⟨u,List.append_cancel_left e⟩

/-- The remainder minus one is the exact common prefix length: the
next tail stops there or continues with a strictly smaller digit. -/
structure Pivot (s v : Word) (a index choice span : ℕ) : Prop where
  witness : ∃ u z : Word, ∃ y : ℕ,
    u ++ [y] <+: s ∧ choice ≤ y ∧
    index % (s.length+1) = u.length+1 ∧
    v = u ++ z ∧ z.length = span ∧ (∀ b ∈ z, a < b) ∧
    ((z = [] ∧ choice = a+1) ∨ ([choice-1] <+: z ∧ a+1 < choice))

theorem TailChain.pivot (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (h : ℕ) :
    let m := time h
    let l := time (h+1)
    Pivot (tail h) (tail (h+1)) a (i m) (r m) ((x l).length - (x (m+1)).length) := by
  let m := time h
  let l := time (h+1)
  have lt : m < l := chain.rises (Nat.lt_succ_self h)
  have last : tip (x l) = a+1 := (chain.visits (h+1)).tip_eq
  have above : ∀ k, m+1 ≤ k → k < l → a+1 < tip (x k) := chain.between h
  have val : tip (x (m+1)) = r m := by rw [(t m).2.2.2,tip_end]
  have large : a < r m := by
    rcases (show m+1 ≤ l from lt).eq_or_lt with e|u
    · rw [← val,e,last];omega
    · have := above _ le_rfl u;omega
  obtain ⟨p,form,hi⟩ := chain.visits h
  have run : machine.exec (x m) (i m,r m) (x (m+1)) := t m
  have node := t.node seed m
  change x m = _ at form
  rw [form] at run node
  obtain ⟨d,u,y,pre,le,_,rem,out⟩ := floor_offset pos hi node run large
  let q := p ++ Prime.copies (a :: tail h) d
  have head : (x (m+1)).dropLast = q ++ a :: u := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
  have hu : ∀ y ∈ u, a < y := fun b hb => hi b (pre.mem (by simp [hb]))
  obtain ⟨v,eq,hv,size,first⟩ := t.interval_tail seed head lt above
  have next : AtFloor (x l) a (u ++ v) :=
    ⟨q,by rw [← eq,← last];exact word_tip (t.node seed l),List.forall_mem_append.mpr ⟨hu,hv⟩⟩
  refine ⟨u,v,y,pre,le,rem,(chain.visits (h+1)).unique next,?_,hv,?_⟩
  · change v.length = (x l).length - (x (m+1)).length
    omega
  rcases (show m+1 ≤ l from lt).eq_or_lt with e|b
  · left
    rw [e] at size val
    exact ⟨List.length_eq_zero_iff.mp (by omega),val.symm.trans last⟩
  · right
    rw [val] at first
    exact ⟨first b,by rw [← val];exact above _ le_rfl b⟩

end Googology.Y.One.Spine
