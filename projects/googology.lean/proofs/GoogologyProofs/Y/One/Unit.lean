import GoogologyProofs.Y.One.Successor

namespace Googology.Y.One
open BM4

private theorem preserved (s : Tape) (d : ℕ) :
    BM4.expand s 0 <+: BM4.expand s d := by
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    apply ih.trans
    unfold BM4.expand
    rw [Function.iterate_succ_apply']
    exact grow_prefix _

private theorem trailing {s : Tape} {j : ℕ} (len : s.length = j+2)
    (zero : (cell s j).height = 0)
    (height : (cell s (j+1)).height = 1)
    (par : (cell s (j+1)).parent 0 = j) (d : ℕ) :
    ∀ i, j ≤ i → i < j+1+d → (cell (BM4.expand s d) i).height = 0 := by
  induction d generalizing s j with
  | zero =>
    intro i lo hi
    have eq : i = j := by omega
    subst i
    change (cell s.dropLast j).height = 0
    simpa only [cell,List.getElem?_dropLast,ite_eq_left (by omega : j < s.length-1)] using zero
  | succ d ih =>
    have g : grow s = BM4.insert s (j+1) j 0 := by simp [grow,len,height,par]
    have l : (grow s).length = j+1+2 := by simp [g,BM4.insert]
    have z : (cell (grow s) (j+1)).height = 0 := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega)]
      simp [splice,zero]
    have tip : cell (grow s) (j+1+1) = shift j 1 (cell s (j+1)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have hz : (cell (grow s) (j+1+1)).height = 1 := by rw [tip];exact height
    have hp : (cell (grow s) (j+1+1)).parent 0 = j+1 := by rw [tip];simp [shift,bump,par]
    intro i lo hi
    rw [BM4.expand,Function.iterate_succ_apply]
    rcases lo.eq_or_lt with eq | h
    · subst i
      have same := preserved (grow s) d
      have e := List.prefix_iff_getElem?.mp same j (by simp [BM4.expand,l])
      change (cell (BM4.expand (grow s) d) j).height = 0
      unfold cell
      rw [e]
      simp only [BM4.expand,Function.iterate_zero_apply,List.getElem_dropLast,Option.getD_some]
      have e0 : cell (grow s) j = cell s j := by
        rw [g]
        unfold BM4.insert
        rw [read_tab (by omega),ite_eq_left (by omega)]
      rw [← e0] at zero
      simpa only [cell,Option.getD_some,List.getElem?_eq_getElem (show j < (grow s).length by omega)] using zero
    · exact ih l z hz hp i h (by omega)

theorem unit_branch {w : List ℕ} (a : Sequence.Legal (w ++ [1,2])) (d : ℕ) :
    instruction (w ++ [1,2]) d = some (w ++ List.replicate (d+1) 1) := by
  let m := initial (w ++ [1,2])
  let j := w.length
  have len : (w ++ [1,2]).length = j+1+1 := by simp [j]
  have v : m.value j = 1 := by simp [m,initial,j]
  have z : m.value (j+1) = 2 := by simp [m,initial,j]
  have edge : m.parent (j+1) = some j := by
    have p : m.prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),v,z,ite_eq_left (by decide)]
  have stop := Layer.stop (m := m.next) (a := j+1) (by simp [Layer.next,edge,v,z])
  have zero : (m.col j).height = 0 := by
    unfold Layer.col
    rw [Layer.climb,Layer.stop v.le];rfl
  have ht : (m.col (j+1)).height = 1 ∧ (m.col (j+1)).parent 0 = j ∧ m.roof (j+1) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,edge]
    simp only
    rw [Layer.climb,stop]
    simp [blank,Layer.next,edge,v,z]
  have root : (terminal m (j+1) d).root = j := by simp [terminal,ht.1,ht.2.1]
  have t := terminal_correct (d := d) (m := m) (anchored a len) (by rw [ht.1];decide) ht.2.2
  have g := trailing (s := m.diagram (j+1)) (j := j) (by simp [Layer.diagram])
    (by unfold Layer.diagram;rw [read_tab (by omega)];exact zero)
    (by unfold Layer.diagram;rw [read_tab (by omega)];exact ht.1)
    (by unfold Layer.diagram;rw [read_tab (by omega)];exact ht.2.1) d
  have ne : (w ++ [1,2])[j+1]?.getD 1 ≠ 1 := z.trans_ne (by decide)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map _ = _
  rw [resolve,dite_eq_left (by rw [ht.1];decide),ite_eq_left ht.2.2,Option.map_some]
  apply congrArg some
  simp only [emit,root]
  apply List.ext_getElem
  · simp [j];omega
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  by_cases b : i < j
  · rw [t.before i (by omega),List.getElem_append_left b]
    simp [m,initial,List.getElem?_append_left b,List.getElem?_eq_getElem b]
  · rw [List.getElem_append_right (show w.length ≤ i by omega),List.getElem_replicate]
    have bound : i < j+1+d := by simpa using hi
    have cap : m.roof j = 1 := by
      unfold Layer.roof
      rw [Layer.climb,Layer.stop v.le];exact v
    simp only [terminal,ht.1,ht.2.1,show 1-1 = (0 : ℕ) from rfl]
    rw [integrate,dite_eq_right (by have := g i (by omega) bound;omega)]
    have orig : origin (j+1) j i = j := by
      unfold origin
      split
      · omega
      · simp [Nat.mod_one]
    rw [orig,cap]

namespace Beyond

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem start : Standard [1,3,1,2] := by
  have g : Standard [1,3,9] := .next (One.seed 2).property ⟨2,by decide,seed_instruction 2 2⟩
  have step (k) (a : Standard [1,3,k+2]) : Standard [1,3,k+1] :=
    lower_last (w := [1,3]) a
  have two := step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 g))))))
  let m := initial [1,3,2]
  have ht : (m.col 2).height = 1 := by decide +kernel
  have cap : m.roof 2 = 1 := by decide +kernel
  have rt : (terminal m 2 1).root = 0 := by
    have e : (m.col 2).parent 0 = 0 := by decide +kernel
    simp [terminal,ht,e]
  have c := terminal_correct (n := 2) (d := 1) (m := m) (anchored (n := 2) (w := [1,3,2]) (by simp [Sequence.Legal]) rfl)
    (by rw [ht];decide) cap
  have last : (terminal m 2 1).value 3 = 3 := by
    let t := BM4.expand (m.diagram 2) 1
    let f := fun i => m.roof (origin 2 (terminal m 2 1).root i)
    have h3 : (cell t 3).height = 1 := by decide +kernel
    have p3 : (cell t 3).parent 0 = 2 := by decide +kernel
    have h2 : (cell t 2).height = 0 := by decide +kernel
    change integrate t f 3 0 = 3
    rw [integrate,dite_eq_left (by omega),p3,integrate,dite_eq_right (by omega),
      integrate,dite_eq_right (by omega)]
    unfold f
    rw [rt]
    decide +kernel
  have rep : Standard [1,3,1,3] := by
    refine .next two ⟨1,by decide,?_⟩
    change (resolve m 2 1).map (emit 2 1) = _
    rw [resolve,dite_eq_left (by omega),ite_eq_left cap,Option.map_some]
    unfold emit
    rw [rt]
    let o := terminal m 2 1
    have one : o.value 0 = 1 := c.before _ (by decide)
    have three : o.value 1 = 3 := c.before _ (by decide)
    have down : o.value 2 + 1 = 2 := c.down (by decide)
    change some [o.value 0,o.value 1,o.value 2,o.value 3] = _
    rw [one,three,show o.value 2 = 1 by omega,show o.value 3 = 3 from last]
  exact lower_last (w := [1,3,1]) rep

def top : Term := ⟨[1,3,1,2],start⟩
def atNat : ℕ → Term
  | 0 => One.seed 1
  | n+1 => successor (atNat n)

theorem words (n : ℕ) : (atNat n).val = [1,3] ++ List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (atNat n).val ++ [1] = _
    rw [ih,List.append_assoc,List.replicate_succ']

theorem branch (d : ℕ) : program.exec top d (atNat (d+1)) := by
  refine ⟨by decide,?_⟩
  rw [words]
  exact unit_branch (w := [1,3]) (legal start) d

theorem accessible (n) : Acc program.Step (atNat n) := by
  induction n with
  | zero => exact three_accessible
  | succ n ih => exact (successor_acc _).mpr ih

theorem top_acc : Acc program.Step top := by
  constructor
  rintro y ⟨d,_,e⟩
  have id : y = atNat (d+1) := Subtype.ext (Option.some.inj (e.symm.trans (branch d).2))
  rw [id]
  exact accessible _

theorem through {x : Term} (h : x.val ≤ top.val) : Acc program.Step x := by
  rcases h.lt_or_eq with lt | eq
  · exact accessible_of_path (by rw [paths];exact lt) top_acc
  · rw [show x = top from Subtype.ext eq];exact top_acc

open Ordinal

theorem rising : StrictMono (fun n => (atNat n).val) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sound (a := atNat n) (b := atNat (n+1)) ((successor_step _ _).mpr rfl)

theorem under (n) : WordLt (atNat n) top :=
  lt_trans (rising (Nat.lt_succ_self n))
    (sound (a := atNat (n+1)) (b := top) ⟨n,branch n⟩)

theorem classify {x : Term} (h : WordLt x top) :
    WordLt x (One.seed 1) ∨ ∃ n, x = atNat n := by
  obtain ⟨z,⟨d,_,eq⟩,le⟩ := covers h
  have ez : z = atNat (d+1) := Subtype.ext (Option.some.inj (eq.symm.trans (branch d).2))
  suffices ∀ n, x.val ≤ (atNat n).val → WordLt x (One.seed 1) ∨ ∃ n, x = atNat n by
    apply this (d+1)
    rw [← ez]
    exact le.elim (fun e => by rw [e]) (fun lt => le_of_lt lt)
  intro n b
  induction n with
  | zero =>
    exact b.lt_or_eq.imp_right (fun e => ⟨0,Subtype.ext e⟩)
  | succ n ih =>
    rcases b.lt_or_eq with lt | e
    · obtain ⟨v,edge,sm⟩ := covers (a := x) (b := atNat (n+1)) lt
      have id := (successor_step (atNat n) v).mp edge
      apply ih
      rw [← id]
      exact sm.elim (fun e => by rw [e]) (fun g => le_of_lt g)
    · exact .inr ⟨_,Subtype.ext e⟩

abbrev Part := {x : Term // WordLt x top}
abbrev Earlier := Subrel WordLt (fun x => WordLt x top)
abbrev Index := Sum First.Segment ℕ
abbrev Before := Sum.Lex First.SegmentLt (fun i j : ℕ => i < j)

def display : Index → Part
  | .inl x => ⟨x.val,lt_trans x.property (under 0)⟩
  | .inr n => ⟨atNat n,under n⟩

theorem split_lt (x : First.Segment) (n : ℕ) : WordLt x.val (atNat n) :=
  lt_of_lt_of_le x.property (rising.monotone (Nat.zero_le n))

theorem reflects {x y : Index} : Earlier (display x) (display y) ↔ Before x y := by
  cases x <;> cases y
  · exact ⟨fun h => .inl h,fun h => by cases h;assumption⟩
  · exact ⟨fun _ => .sep _ _,fun _ => split_lt _ _⟩
  · exact ⟨fun h => (lt_asymm (split_lt _ _) h).elim,fun h => by cases h⟩
  · exact ⟨fun h => .inr (rising.lt_iff_lt.mp h),fun h => by cases h;apply rising;assumption⟩

theorem bijective : Function.Bijective display := by
  constructor
  · intro x y e
    have irr (a : Part) : ¬ Earlier a a := lt_irrefl a.val.val
    exact (inferInstance : IsWellOrder Index Before).trichotomous x y
      (fun h => irr _ (e ▸ reflects.mpr h)) (fun h => irr _ (e ▸ reflects.mpr h))
  · intro x
    rcases classify x.property with h | ⟨n,e⟩
    · exact ⟨.inl ⟨x.val,h⟩,rfl⟩
    · exact ⟨.inr n,Subtype.ext e.symm⟩

noncomputable def iso : Before ≃r Earlier where
  toEquiv := Equiv.ofBijective display bijective
  map_rel_iff' := reflects

instance : IsWellOrder Part Earlier where
  wf := by
    apply Subrelation.wf (r := InvImage Before iso.symm) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ Before).wf)
    exact fun h => iso.symm.map_rel_iff.mpr h
  trichotomous _ _ h k := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h)))

theorem initial_type : type Earlier = type Zero.Native.Earlier + ω := by
  rw [type_eq.mpr ⟨iso.symm⟩]
  unfold Before
  rw [type_sum_lex,First.initial_type,type_nat_lt]

end Beyond
end Googology.Y.One
