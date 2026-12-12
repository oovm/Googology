import GoogologyProofs.Y.Stack

namespace Googology.Y.Zero
open BM4

/-- A copy has two representatives of the root: the original and the splice. -/
private structure Copy (s t : Tape) (n j k : ℕ) : Prop where
  len : s.length = n+1
  out : t.length = n+(n-j)+1
  tip : ht s n = k+1
  root : par s n k = j
  lt : j < n
  old : ∀ a, a < n → cell t a = cell s a
  head : cell t n = splice k (cell s j) (cell s n)
  moved : ∀ a, j < a → a ≤ n → cell t (a+(n-j)) = shift j (n-j) (cell s a)

private def Fits (n j a b : ℕ) := b = bump j (n-j) a ∨ (a = j ∧ b = j)

namespace Copy
variable {s t : Tape} {n j k r a b i : ℕ} {f : Room.Clock}
  (c : Copy s t n j k) (m : Marked s f) (st : Stacked s)
include c

private theorem keepChain (p : Chain s r a b) (hb : b < n) (m : Marked s f) :
    Chain t r a b := by
  induction p with
  | refl => exact .refl
  | @tail x y _ e ih =>
    obtain ⟨v,rfl⟩ := e
    have old := c.old y hb
    have len := c.len
    have p := (m.back y (by omega) r v).1
    exact (ih (p.trans hb)).tail ⟨by simpa only [ht,old] using v, by simp [par,old]⟩

include m st

private theorem across (low : r < k) : Chain t r j n := by
  have len := c.len
  have tip := c.tip
  have h := st.below m (i := n) (by omega) (k := k) (by omega) low.le
  rw [c.root] at h
  rcases h.cases_tail with eq | ⟨x,p,v,rfl⟩
  · exact (c.lt.ne eq.symm).elim
  have lt := (m.back n (by omega) r v).1
  exact (c.keepChain p lt m).tail
    ⟨by simp [ht,c.head,splice,lt_max_iff,low],by simp [par,c.head,splice,low]⟩

private theorem route (ha : a < n) (e : Fits n j a b) (u : r < ht s a) :
    ∃ d, Chain t r d b ∧ Fits n j a d ∧ r < ht t d ∧
      par t d r = bump j (n-j) (par s a r) := by
  have len := c.len
  have p : par s a r < a := (m.back a (by omega) r u).1
  have same (le : a ≤ j) : r < ht t a ∧ par t a r = bump j (n-j) (par s a r) := by
    rw [bump,ite_eq_left (p.trans_le le)]
    simp only [ht,par,c.old a ha]
    exact ⟨u,trivial⟩
  rcases lt_trichotomy a j with l | rfl | g
  · have eq : b = a := by simp [Fits,bump,l,l.ne] at e; exact e
    subst b
    exact ⟨a,.refl,e,same l.le⟩
  · have l := c.lt
    have cases' : b = n ∨ b = a := by
      simpa [Fits,bump,Nat.add_sub_of_le l.le] using e
    rcases cases' with eq | eq <;> subst b
    · by_cases low : r < k
      · exact ⟨a,c.across m st low,.inr ⟨rfl,rfl⟩,same le_rfl⟩
      · refine ⟨n,.refl,e,?_,?_⟩
        · simp only [ht,c.head,splice,lt_max_iff]
          exact .inr u
        · rw [bump,ite_eq_left p]
          simp [par,c.head,splice,low]
    · exact ⟨a,.refl,e,same le_rfl⟩
  · have eq : b = a+(n-j) := by simpa [Fits,bump,g.ne',not_lt.mpr g.le] using e
    subst b
    refine ⟨_,.refl,e,?_,?_⟩
    · simpa only [ht,c.moved a g ha.le,shift] using u
    · simp only [par,c.moved a g ha.le,shift]

private theorem movedAbove (v : Above s r i a) (lo : j < i) (hi : i ≤ n)
    (ha : a < n) (atB : Fits n j a b) : Above t r (i+(n-j)) b := by
  have len := c.len
  induction v generalizing b with
  | @top r i a z =>
    apply Above.top
    simpa only [ht,c.moved i lo hi,shift] using z
  | @peer r i a u w e _ ih =>
    obtain ⟨d,p,z,hd,g⟩ := c.route m st ha atB w
    apply Above.extend _ p
    refine .peer ?_ hd ?_ (ih lo hi ha z)
    · simpa only [ht,c.moved i lo hi,shift] using u
    · rw [g]
      simp only [par,c.moved i lo hi,shift]
      exact congrArg _ e
  | @skip r i a u _ ih =>
    obtain ⟨d,p,_,hd,g⟩ := c.route m st ha atB u
    apply Above.extend _ p
    apply Above.skip hd
    rw [g]
    exact ih lo hi ((m.back a (by omega) r u).1.trans ha) (.inl rfl)

private theorem copyStack (lo : j < i) (hi : i ≤ n) (u : r < ht t (i+(n-j))) :
    candidate t (i+(n-j)) r = par t (i+(n-j)) r ∨
    Above t r (i+(n-j)) (candidate t (i+(n-j)) r) := by
  have len := c.len
  have v : r < ht s i := by simpa only [ht,c.moved i lo hi,shift] using u
  have before : candidate s i r < n := by
    cases r with
    | zero => simp only [candidate];omega
    | succ r => exact lt_of_lt_of_le (m.back i (by omega) r (by unfold ht at v;omega)).1 hi
  have addr : candidate t (i+(n-j)) r = bump j (n-j) (candidate s i r) := by
    cases r with
    | zero =>
      change i+(n-j)-1 = bump j (n-j) (i-1)
      rw [bump,ite_eq_right (by omega)]
      omega
    | succ r => simp only [candidate,par,c.moved i lo hi,shift]
  rw [addr]
  rcases st i (by omega) r v with e | g
  · left;rw [e];simp only [par,c.moved i lo hi,shift]
  · exact .inr (c.movedAbove m st g lo hi before (.inl rfl))

omit m st in
private theorem high (h : k ≤ r) :
    (r < ht s j ↔ r < ht t n) ∧ (r < ht s j → par s j r = par t n r) := by
  simp [ht,par,c.head,splice,not_lt.mpr h,lt_max_iff]

omit m st in
private theorem atRoot (h : k ≤ r) : Above t r n j := by
  have old := c.old j c.lt
  by_cases z : r ≤ ht s j
  · induction z using Nat.decreasingInduction with
    | self => exact .top (le_of_not_gt fun g => (lt_irrefl _) ((c.high h).1.mpr g))
    | of_succ l u ih =>
      refine .peer ((c.high h).1.mp u) ?_ ?_ (ih (by omega))
      · simpa only [ht,old] using u
      · rw [← (c.high h).2 u]
        simp only [par,old]
  · exact .top (le_of_not_gt fun g => z ((c.high h).1.mpr g).le)

omit st in
private theorem front (v : Above s r n a) (ha : a < n) (le : r ≤ k) : Above t r n a := by
  have len := c.len
  have tip := c.tip
  induction le using Nat.decreasingInduction generalizing a with
  | self =>
    have p := v.chain (by omega)
    rw [c.root] at p
    exact (c.atRoot le_rfl).extend (c.keepChain p ha m)
  | of_succ r lt ih =>
    induction a using Nat.strongRecOn with
    | ind a go =>
      cases v with
      | top z => omega
      | peer u w e more =>
        refine .peer ?_ ?_ ?_ (ih more ha)
        · simp [ht,c.head,splice,lt_max_iff,lt]
        · simpa only [ht,c.old a ha] using w
        · simpa only [par,c.head,c.old a ha,splice,ite_eq_left lt] using e
      | skip w more =>
        have b : par s a r < a := (m.back a (by omega) r w).1
        apply Above.skip (by simpa only [ht,c.old a ha] using w)
        simp only [par,c.old a ha]
        exact go _ b more (b.trans ha)

private theorem headStack (u : r < ht t n) :
    candidate t n r = par t n r ∨ Above t r n (candidate t n r) := by
  have len := c.len
  have tip := c.tip
  have jn := c.lt
  by_cases low : r ≤ k
  · have same : candidate t n r = candidate s n r := by
      cases r with
      | zero => rfl
      | succ r => simp [candidate,par,c.head,splice,show r < k by omega]
    have before : candidate s n r < n := by
      cases r with
      | zero => simp only [candidate];omega
      | succ r => exact (m.back n (by omega) r (by unfold ht at tip;omega)).1
    rw [same]
    rcases st n (by omega) r (by omega) with e | v
    · rcases low.eq_or_lt with rfl | lt
      · right;rw [e,c.root];exact c.atRoot le_rfl
      · left;rw [e];simp [par,c.head,splice,lt]
    · exact .inr (c.front m v before low)
  · have same : candidate t n r = candidate s j r := by
      cases r with
      | zero => omega
      | succ r => simp [candidate,par,c.head,splice,show ¬ r < k by omega]
    have before : candidate s j r < j := by
      cases r with
      | zero => omega
      | succ r =>
        have := (c.high (show k ≤ r+1 by omega)).1.mpr u
        exact (m.back j (by omega) r (by unfold ht at this;omega)).1
    have old := (c.high (show k ≤ r by omega)).1.mpr u
    rw [same,← (c.high (by omega)).2 old]
    rcases st j (by omega) r old with e | v
    · exact .inl e
    · right
      apply v.transfer m (by omega) (fun l hl => c.high (by omega))
        (fun a ha => c.old a (by omega))
      simp [ht,par,c.old _ (before.trans jn)]

private theorem stacked : Stacked t := by
  intro i hi r u
  have len := c.len
  have out := c.out
  have lo := c.lt
  rcases lt_trichotomy i n with lt | rfl | gt
  · exact st.keep m (by omega) (fun a ha => c.old a (by omega)) u
  · exact c.headStack m st u
  · let a := i-(n-j)
    have e : a+(n-j) = i := by omega
    rw [← e] at u ⊢
    exact c.copyStack m st (by omega) (by omega) u

end Copy

theorem Stacked.grow {s : Tape} {f} (m : Marked s f) (h : Stacked s) (live : s ≠ []) :
    Stacked (BM4.grow s) := by
  let n := s.length-1
  have := List.length_pos_iff.mpr live
  have len : s.length = n+1 := by omega
  cases e : (cell s n).height with
  | zero =>
    have fix : BM4.grow s = s := by simp only [BM4.grow,show s.length-1 = n from rfl,e]
    rwa [fix]
  | succ k =>
    let j := par s n k
    have lt : j < n := (m.back n (by omega) k (by omega)).1
    have eq : BM4.grow s = BM4.insert s n j k := by
      simp only [BM4.grow,show s.length-1 = n from rfl,e];rfl
    rw [eq]
    have c : Copy s (BM4.insert s n j k) n j k := by
      refine ⟨len,by simp [BM4.insert],e,rfl,lt,?_,?_,?_⟩
      · intro a ha
        unfold BM4.insert
        rw [read_tab (by omega),ite_eq_left ha]
      · unfold BM4.insert
        rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      · intro a lo hi
        unfold BM4.insert
        rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        simp only [Nat.add_sub_cancel]
    exact c.stacked m h

theorem Stacked.expand {s : Tape} {f} (m : Marked s f) (h : Stacked s) (live : s ≠ [])
    (d : ℕ) : Stacked (BM4.expand s d) := by
  induction d generalizing s f with
  | zero =>
    intro i hi r u
    change i < s.dropLast.length at hi
    rw [List.length_dropLast] at hi
    apply h.keep m (by omega) _ u
    intro a ha
    change cell s.dropLast a = cell s a
    simp only [cell,List.getElem?_dropLast,ite_eq_left (show a < s.length-1 by omega)]
  | succ d ih =>
    rw [BM4.expand,Function.iterate_succ_apply]
    obtain ⟨_,g,l,_⟩ := grow_marked m live
    exact ih g (h.grow m live) l

theorem stacked (x : State) : Stacked x.val := by
  obtain ⟨h,p⟩ := x.property
  generalize x.val = v at *
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact seed_stacked _
  | @head a b e path ih =>
    obtain ⟨f,m⟩ := marked ⟨b,h,path⟩
    obtain ⟨d,l,rfl⟩ := e
    exact ih.expand m l d

end Googology.Y.Zero
