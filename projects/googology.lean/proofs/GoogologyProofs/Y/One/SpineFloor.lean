import GoogologyProofs.Y.One.SpineJump

namespace Googology.Y.One.Spine
open BM4

variable {s : Tape} {j n o i : ℕ} {m : Layer} {w : Word}

/-- Keep a fixed lower bound on row-zero parents while the last
row-one parent moves to the right on successive copies. -/
theorem floor_grow (len : s.length = n+1) (ht : (cell s n).height = 2)
    (root : (cell s n).parent 1 = j) (lt : j < n) (lo : o ≤ j)
    (floor : ∀ a, o < a → a ≤ n → o ≤ (cell s a).parent 0)
    (d : ℕ) (low : o < i) (hi : i < n+d*(n-j)) :
    o ≤ (cell (BM4.expand s d) i).parent 0 := by
  induction d generalizing s n j with
  | zero =>
    have eq : cell (BM4.expand s 0) i = cell s i := by
      simp only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
        ite_eq_left (show i < s.length-1 by omega)]
    rw [eq];exact floor i low (by omega)
  | succ d ih =>
    let v := n-j
    have g : grow s = BM4.insert s n j 1 := by simp [grow,len,ht,root]
    have last : cell (grow s) (n+v) = shift j v (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [v]
    have next (a : ℕ) (ha : o < a) (b : a ≤ n+v) : o ≤ (cell (grow s) a).parent 0 := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega)]
      split
      next l => exact floor _ ha l.le
      split
      next e => subst a;exact floor n ha le_rfl
      next ne =>
        have lb := floor (a-(n-j)) (by omega) (by omega)
        simp only [shift,bump]
        split <;> omega
    have z : (cell (grow s) (n+v)).height = 2 := by rw [last];exact ht
    have p : (cell (grow s) (n+v)).parent 1 = n := by
      rw [last];simp [shift,root,bump,v,Nat.add_sub_of_le lt.le]
    rw [BM4.expand,Function.iterate_succ_apply]
    apply ih (by simp [g,BM4.insert,v]) z p (by omega) (by omega) next
    rw [show n+v-n = n-j by omega]
    rw [Nat.succ_mul] at hi
    omega

theorem seek_floor (l : j < i) (a : 0 < (initial w).value j)
    {b : ℕ} (h : (initial w).value j < b) (e : (initial w).seek i b = some o) :
    j ≤ o := by
  induction i with
  | zero => omega
  | succ i ih =>
    have prev : (initial w).prior (i+1) = i := rfl
    rw [Layer.seek,prev,dite_eq_left (by omega)] at e
    split at e
    next => rw [← Option.some.inj e];omega
    next miss =>
      have ne : j ≠ i := by rintro rfl;exact miss ⟨a,h⟩
      exact ih (by omega) e

theorem terminal_floor (anc : Anchored m n)
    (edge : ∀ i, 0 < i → i ≤ n → Prime.Linked (m.col i) i)
    (ht : (m.col n).height = 2) (root : (m.col n).parent 1 = j)
    (pos : 0 < j) (floor : ∀ a, j < a → a ≤ n → j ≤ (m.col a).parent 0)
    (d : ℕ) (low : j < i) (hi : i < n+d*(n-j)) :
    2 < (terminal m n d).value i := by
  have l : j < n := root ▸ m.backward n 1 (by omega)
  let s := m.diagram n
  let cap := fun a => m.roof (origin n j a)
  have c (a) (h : a ≤ n) : cell s a = m.col a := read_tab (by omega)
  have len : s.length = n+1 := tab_length _ _
  have z : (cell s n).height = 1+1 := by rw [c n le_rfl,ht]
  have p : (cell s n).parent 1 = j := by rw [c n le_rfl,root]
  have bd := floor_grow len z p l le_rfl
    (fun a ha b => by rw [c _ b];exact floor a ha b) d low hi
  have le (a : ℕ) (u : 0 < a) (v : a < n+d*(n-j)) :
      Prime.Linked (cell (BM4.expand s d) a) a :=
    Prime.copied len z p l (.inr pos)
      (fun x hx b => by rw [c x b];exact edge x hx b) d a u v
  have up := le i (by omega) hi
  have pl := le _ (pos.trans_le bd) (up.2.trans hi)
  have hcap : ∀ a, a < (BM4.expand s d).length → 0 < cap a :=
    fun a _ => (m.climb_le _).2.2 (anc.pos _ (origin_lt l a).le)
  have b : i < (BM4.expand s d).length := by rw [copy_length len z p l d];exact hi
  have big := Prime.read_large hcap (up.2.trans b) pl
  have one := One.positive hcap b 1
  simp only [terminal,ht,show 2-1 = (1 : ℕ) from rfl,root]
  change 2 < integrate (BM4.expand s d) cap i 0
  unfold Prime.Linked at up
  rw [integrate,dite_eq_left up]
  exact Nat.add_le_add one big

theorem pair_four (e : m.parent n = some j) (two : m.value j = 2)
    (four : m.value n = 4) (low : m.next.value j = 1) :
    (m.col n).height = 2 ∧ (m.col n).parent 1 = j ∧ m.roof n = 1 := by
  have l := (Layer.hit e).1
  have v : m.next.value n = 2 := by simp [Layer.next,e,two,four]
  have p : m.next.prior n = j := by simp [Layer.next,e]
  have step : m.next.parent n = some j := by
    rw [Layer.parent,Layer.seek,p,v,low,dite_eq_left l,ite_eq_left (by decide)]
  obtain ⟨h,b,t⟩ := Period.tip step (by rw [v,low])
  unfold Layer.col Layer.roof at *
  rw [Layer.climb,e]
  exact ⟨congrArg Nat.succ h,b,t⟩

theorem seek_four (l : j < n) (a : (initial w).value j = 2)
    (high : ∀ i, j < i → i < n → 4 ≤ (initial w).value i) :
    (initial w).seek n 4 = some j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have u : (initial w).prior (n+1) = n := rfl
    rw [Layer.seek,u,dite_eq_left (by omega)]
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|lt
    · rw [a,ite_eq_left (by decide)]
    · have gt := high _ lt (Nat.lt_succ_self _)
      rw [ite_eq_right (by omega)]
      exact ih lt fun i g k => high i g (by omega)

theorem four_floor (g : Node w) (len : w.length = n+1) (l : j < n)
    (two : (initial w).value j = 2) (four : (initial w).value n = 4)
    (high : ∀ a, j < a → a < n → 4 ≤ (initial w).value a)
    {v : Word} {d : ℕ} (e : instruction w d = some v) (low : j < i) (hi : i < v.length) :
    2 < (initial v).value i := by
  let m := initial w
  have anc : Anchored m n := anchored (legal g.std) len
  have a : m.parent n = some j := by rw [Layer.parent,four];exact seek_four l two high
  obtain ⟨q,b⟩ := seek_hit anc l.le (by decide : 1 < 2) two.ge
  have c : m.parent j = some q := by rw [Layer.parent,two];exact b
  obtain ⟨pos,vq,lt⟩ := Layer.hit c
  have hv : m.next.value j = 1 := by
    change m.value q < (initial w).value j at lt
    simp only [Layer.next,c]
    change (initial w).value j - m.value q = 1
    rw [two]
    omega
  obtain ⟨ht,r,roof⟩ := pair_four a two four hv
  have edges (x) (hx : 0 < x) (u : x ≤ n) : Prime.Linked (m.col x) x := by
    have h := anc.active u (g.single.2 x hx (by omega))
    exact ⟨h,m.backward _ _ h⟩
  have floor (x) (lo : j < x) (u : x ≤ n) : j ≤ (m.col x).parent 0 := by
    have h := (edges x (by omega) u).1
    have hit : m.seek x (m.value x) = some ((m.col x).parent 0) := m.edge x 0 h
    apply seek_floor lo (by rw [two];decide) _ hit
    rcases u.eq_or_lt with rfl|ltx
    · rw [two,four];decide
    · exact two.trans_lt (lt_of_lt_of_le (by decide : 2 < 4) (high _ lo ltx))
  have out : instruction w d = some (emit n d (terminal m n d)) := by
    simp only [instruction,len,Nat.add_sub_cancel]
    change (if m.value n = 1 then _ else (resolve m n d).map _) = _
    rw [ite_eq_right (by rw [four];decide),resolve,dite_eq_left (by omega),
      ite_eq_left roof,Option.map_some]
  obtain rfl := Option.some.inj (e.symm.trans out)
  have root : (terminal m n d).root = j := by simp [terminal,ht,r]
  simp only [emit,List.length_map,List.length_range] at hi
  simp only [initial,emit,List.getElem?_map,List.getElem?_range hi,Option.map_some,
    Option.getD_some]
  rw [root] at hi
  exact terminal_floor anc edges ht r (by omega) floor d low hi

theorem four_suffix {p t v : Word} (g : Node (p ++ (2 :: t) ++ [4]))
    (large : ∀ a ∈ t, 3 < a) (e : machine.Step v (p ++ (2 :: t) ++ [4])) :
    ∃ u : Word, v = p ++ (2 :: t) ++ [3] ++ u ∧ ∀ a ∈ u, 2 < a := by
  let q := p ++ (2 :: t)
  let w := q ++ [4]
  let j := p.length
  let n := q.length
  have len : w.length = n+1 := by simp [w,n]
  have l : j < n := by simp [j,n,q]
  have last : (initial w).value n = 4 := by simp [initial,w,n]
  have get (i : ℕ) (lo : j ≤ i) (hi : i < n) :
      (initial w).value i = (2 :: t)[i-j]?.getD 1 := by
    simp only [initial,w,List.getElem?_append_left hi]
    exact congrArg (fun b : Option ℕ => b.getD 1) (List.getElem?_append_right lo)
  have two : (initial w).value j = 2 := by rw [get j le_rfl l,Nat.sub_self];rfl
  have high (i) (lo : j < i) (hi : i < n) : 4 ≤ (initial w).value i := by
    rw [get i lo.le hi,show i-j = (i-j-1)+1 by omega,List.getElem?_cons_succ]
    have k : i-j-1 < t.length := by simp only [n,q,j,List.length_append,List.length_cons] at lo hi ⊢;omega
    rw [List.getElem?_eq_getElem k,Option.getD_some]
    exact large _ (List.getElem_mem _)
  obtain ⟨⟨d,b⟩,pos,gt,_,rfl⟩ := e
  have pre : q ++ [3] <+: read w d := by
    rw [← one (a := 3) g.std (by decide)]
    exact nested g.std g.active pos
  obtain ⟨y,out,part,_⟩ := observed g.std g.active d
  obtain ⟨r,eq⟩ := pre
  refine ⟨r ++ [b],by change read w d ++ [b] = (q ++ [3]) ++ (r ++ [b]);rw [← List.append_assoc,← eq],?_⟩
  rw [List.forall_mem_append]
  refine ⟨?_,by simpa using (show 2 < b from gt)⟩
  intro a h
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
  change read w d <+: y at part
  rw [← eq] at part
  let i := (q ++ [3]).length + k
  have ik : i < (q ++ [3] ++ r).length := by simp [i];omega
  have bnd := four_floor g len l two last high out.2
    (i := i) (by simp [i];change j < n+1+k;omega) (ik.trans_le part.length_le)
  have same := List.prefix_iff_getElem?.mp part i ik
  change 2 < y[i]?.getD 1 at bnd
  rw [same,← List.getElem?_eq_getElem ik,List.getElem?_append_right (show (q ++ [3]).length ≤ i by unfold i;omega)] at bnd
  unfold i at bnd
  rw [Nat.add_sub_cancel_left,List.getElem?_eq_getElem hk,Option.getD_some] at bnd
  exact bnd

end Googology.Y.One.Spine
