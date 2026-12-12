import Googology.VM.Descent
import GoogologyProofs.Y.Sum

namespace Googology.Y.Flat
open BM4 BM4.OneRow Googology.Y.Zero

/-- The last element remains pending until all copies have been made. -/
def Root (w : List ℕ) (j : ℕ) : Prop :=
  ∃ n, w.length = n+1 ∧ j < n ∧ w[j]?.getD 0 < w[n]?.getD 0 ∧
    ∀ l, j < l → l < n → w[n]?.getD 0 ≤ w[l]?.getD 0

theorem root_unique {w j k} (a : Root w j) (b : Root w k) : j = k := by
  obtain ⟨n,h,jl,lt,p⟩ := a
  obtain ⟨m,g,kl,sm,q⟩ := b
  have : m = n := by omega
  subst m
  exact le_antisymm (le_of_not_gt fun t => lt.not_ge (q j t jl))
    (le_of_not_gt fun t => sm.not_ge (p k t kl))

open Classical in
noncomputable def copy (w : List ℕ) : List ℕ :=
  if h : ∃ j, Root w j then w.dropLast ++ w.drop h.choose else w

noncomputable def instruction (w : List ℕ) (m : ℕ) := (copy^[m] w).dropLast

noncomputable def machine : VM (List ℕ) ℕ where
  exec w m v := w ≠ [] ∧ v = instruction w m

def stair (n : ℕ) := (List.range (n+1)).map Nat.succ
def Standard := machine.Generated (fun w => ∃ n, stair n = w)
abbrev Term := {w // Standard w}
abbrev Earlier (x y : Term) := x.val < y.val

private def Inside (s : Tape) (j n : ℕ) :=
  ∀ a, j < a → a ≤ n → (cell s a).height = 1 ∧ j ≤ (cell s a).parent 0

private theorem under {s : Tape} {p i n a} (v : Forest s (p+1) i n a) (base : p < i) :
    ∀ l, i ≤ l → l < n → (cell s l).height = 1 ∧ p ≤ (cell s l).parent 0 := by
  generalize e : p+1 = b at v
  induction v generalizing p with
  | nil => intros; omega
  | @tree b i j n a c left node right ih₁ ih₂ =>
    intro l lo hi
    have := left.le
    subst b
    change (cell s j).height = 1 ∧ (cell s j).parent 0 = p at node
    rcases lt_trichotomy l j with lt | rfl | gt
    · exact ih₁ base rfl _ lo lt
    · exact ⟨node.1,node.2.ge⟩
    · obtain ⟨h,t⟩ := ih₂ (p := j) (Nat.lt_succ_self _) rfl l gt hi
      exact ⟨h,by omega⟩

private theorem enclosed {s : Tape} {p i n a} (v : Forest s p i n a)
    (lo : p ≤ i) :
    ∀ l, i ≤ l → l < n → (cell s l).height = 0 ∨
      ((cell s l).height = 1 ∧
       ((cell s l).parent 0 + 1 = p ∨ Inside s ((cell s l).parent 0) l)) := by
  induction v with
  | nil => intros; omega
  | @tree p i j n a b left node right ih₁ ih₂ =>
    intro l il ln
    rcases lt_trichotomy l j with lt | rfl | gt
    · exact ih₁ lo l il lt
    · cases p with
      | zero => exact .inl node
      | succ p => exact .inr ⟨node.1,.inl (congrArg Nat.succ node.2)⟩
    · rcases ih₂ le_rfl l gt ln with z | ⟨h,e | e⟩
      · exact .inl z
      · right
        refine ⟨h,.inr ?_⟩
        rw [Nat.succ.inj e]
        exact fun a ha al => under right (Nat.lt_succ_self _) a ha (al.trans_lt ln)
      · exact .inr ⟨h,.inr e⟩

private def Ready (s : Tape) (n : ℕ) : Prop :=
  s.length = n+1 ∧ (∃ f, Marked s f) ∧
    ((cell s n).height = 0 ∨
    ((cell s n).height = 1 ∧ Inside s ((cell s n).parent 0) n))

private theorem ready {x : Rows 1} {n} (len : x.val.val.length = n+1) : Ready x.val.val n := by
  refine ⟨len, marked _, ?_⟩
  have forest := (reads_iff_rank x _).mpr rfl
  rcases enclosed forest le_rfl n (Nat.zero_le _) (by omega) with h | ⟨h,e | e⟩
  · exact .inl h
  · omega
  · exact .inr ⟨h,e⟩

private theorem at_zero {s f i} (m : Marked s f) (hi : i < s.length)
    (h : (cell s i).height = 1) : read s i 0 = 1 + read s ((cell s i).parent 0) 0 := by
  rw [active m hi (by omega),past h.le]

private theorem get_word {s : Tape} {i} (h : i < s.length) :
    (word s)[i]?.getD 0 = read s i 0 := by
  rw [List.getElem?_eq_getElem (by simpa using h),word_get]; rfl

private theorem root {s f n j} (m : Marked s f) (len : s.length = n+1)
    (tip : (cell s n).height = 1) (e : (cell s n).parent 0 = j)
    (inner : Inside s j n) : Root (word s) j := by
  have hn : n < s.length := by omega
  have jn := (m.back n hn 0 (by omega)).1
  rw [e] at jn
  have val := at_zero m hn tip
  rw [e] at val
  refine ⟨n,by rw [word_length,len],jn,?_,?_⟩
  · rw [get_word (jn.trans hn),get_word hn]; omega
  · intro l jl ln
    rw [get_word hn,get_word (ln.trans hn)]
    suffices ∀ a, j < a → a ≤ n → read s j 0 < read s a 0 by
      have := this l jl ln.le
      omega
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro ja an
      obtain ⟨one,le⟩ := inner a ja an
      have b := (m.back a (by omega) 0 (by omega)).1
      rw [at_zero m (by omega) one]
      rcases le.eq_or_lt with l | l
      · rw [← l]; omega
      · have := ih _ b l (by omega); omega

theorem word_drop (s : Tape) : word s.dropLast = (word s).dropLast := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_dropLast,word_get,word_get]
    exact prefix_read (List.dropLast_prefix _) (by simpa using h) _

private theorem copy_ready {s n} (v : Ready s n) :
    copy (word s) = word (grow s) ∧ ∃ k, Ready (grow s) k := by
  obtain ⟨len,⟨f,m⟩,tip⟩ := v
  have hn : n < s.length := by omega
  have live := List.length_pos_iff.mp (show 0 < s.length by omega)
  rcases tip with z | ⟨one,inner⟩
  · have fixed : grow s = s := by simp [grow,len,z]
    have no : ¬ ∃ j, Root (word s) j := by
      rintro ⟨j,t,l,jt,lt,_⟩
      rw [word_length] at l
      have : t = n := by omega
      subst t
      rw [get_word (jt.trans hn),get_word hn,past z.le] at lt
      have := positive s j 0
      omega
    rw [fixed,copy,dite_eq_right no]
    exact ⟨rfl,n,len,⟨f,m⟩,.inl z⟩
  let j := (cell s n).parent 0
  let w := n-j
  have jn : j < n := (m.back n hn 0 (by omega)).1
  have rt := root m len one (j := j) rfl inner
  have dup : copy (word s) = (word s).dropLast ++ (word s).drop j := by
    have ex := Exists.intro j rt
    rw [copy,dite_eq_left ex,root_unique ex.choose_spec rt]
  obtain ⟨u,mu,_,_⟩ := grow_marked m live
  have g : grow s = BM4.insert s n j 0 := by simp [grow,len,one,j]
  have gl : (grow s).length = n+w+1 := by simp [g,BM4.insert,w]
  have pre (a) (ha : a < n) (r) : read (grow s) a r = read s a r := by
    have lt : a < s.dropLast.length := by rw [List.length_dropLast];omega
    have mid : a < (grow s).dropLast.length := lt.trans_le (grow_prefix s).length_le
    exact (prefix_read (List.dropLast_prefix _) mid _).symm.trans
      ((prefix_read (grow_prefix s) lt _).symm.trans (prefix_read (List.dropLast_prefix _) lt _))
  have first : cell (grow s) n = cell s j := by
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    simp [splice]
  have moved (a) (lo : j < a) (hi : a ≤ n) :
      (cell (grow s) (a+w)).height = 1 ∧
      (cell (grow s) (a+w)).parent 0 = (cell s a).parent 0 + w := by
    obtain ⟨h,p⟩ := inner a lo hi
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    change j ≤ (cell s a).parent 0 at p
    simp [shift,h,bump,not_lt.mpr p,w]
  have same (a) (lo : j ≤ a) (hi : a ≤ n) : read (grow s) (a+w) 0 = read s a 0 := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      rcases lo.eq_or_lt with rfl | lt
      · rw [show j+w = n by omega]
        suffices ∀ k, read (grow s) n k = read s j k from this _
        intro k
        by_cases top : k ≤ (cell s j).height
        · induction top using Nat.decreasingInduction with
          | self => rw [past (by rw [first]),past le_rfl]
          | of_succ k hk hk' =>
            have b := (m.back j (by omega) k hk).1
            rw [active mu (i := n) (by omega) (by rwa [first]),first,
              active m (i := j) (by omega) hk,hk',pre _ (b.trans jn)]
        · rw [past (by rw [first];omega),past (by omega)]
      · obtain ⟨act,b⟩ := moved a lt hi
        obtain ⟨old,le⟩ := inner a lt hi
        have p := (m.back a (by omega) 0 (by omega)).1
        rw [at_zero mu (by omega) act,b,at_zero m (by omega) old,ih _ p le (by omega)]
  constructor
  · rw [dup]
    have front : (word s).dropLast.length = n := by simp [len]
    apply List.ext_getElem
    · simp only [List.length_append,front,List.length_drop,word_length];omega
    intro i h h'
    rw [word_get]
    rw [word_length] at h'
    by_cases lt : i < n
    · rw [List.getElem_append_left (lt.trans_eq front.symm),List.getElem_dropLast,word_get,pre _ lt]
    · rw [List.getElem_append_right (by omega),List.getElem_drop,word_get,front]
      exact (same (j+(i-n)) (by omega) (by omega)).symm.trans (by rw [show j+(i-n)+w = i by omega])
  · obtain ⟨act,b⟩ := moved n jn le_rfl
    refine ⟨n+w,gl,⟨u,mu⟩,.inr ⟨act,?_⟩⟩
    rw [b]
    change Inside _ (j+w) _
    intro a lo hi
    obtain ⟨h,e⟩ := moved (a-w) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : w ≤ a)] at h e
    have := (inner (a-w) (by omega) (by omega)).2
    exact ⟨h,by omega⟩

theorem commute (x : Rows 1) (live : x.val.val ≠ []) (m : ℕ) :
    instruction (word x.val.val) m = word (expand x.val.val m) := by
  have loop (i) : copy^[i] (word x.val.val) = word (grow^[i] x.val.val) ∧
      ∃ n, Ready (grow^[i] x.val.val) n := by
    induction i with
    | zero =>
      have := List.length_pos_iff.mpr live
      exact ⟨rfl, x.val.val.length-1,ready (x := x) (by omega)⟩
    | succ i ih =>
      obtain ⟨e,n,h⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' grow,e]
      exact copy_ready h
  rw [instruction,expand,(loop m).1,word_drop]

theorem stair_word (n : ℕ) : word (diagonal 1 n).val = stair n := by
  obtain ⟨len,z,h⟩ := diagonal_shape 1 n
  obtain ⟨f,m⟩ := marked (diagonal 1 n)
  apply List.ext_getElem
  · simp [len,stair]
  intro i hi _
  rw [word_get]
  simp only [stair,List.getElem_map,List.getElem_range]
  rw [word_length,len] at hi
  induction i with
  | zero => exact past z.le
  | succ i ih =>
    have b := h i (by omega)
    rw [at_zero m (by omega) b.1,b.2 0 (by decide),ih (by omega) (by omega),Nat.add_comm]

private theorem to_standard {s : State} (p : vm.Steps s (seedAt 2)) : Standard (word s.val) := by
  have aux {x y : State} (e : vm.Step x y) (low : vm.Steps y (seedAt 2))
      (v : Standard (word y.val)) : Standard (word x.val) := by
    obtain ⟨i,live,g⟩ := e
    apply VM.Generated.next v
    refine ⟨i,?_,?_⟩
    · exact List.length_pos_iff.mp (by rw [word_length];exact List.length_pos_iff.mpr live)
    · rw [g,commute ⟨y,low⟩ live i]
  induction p using Relation.TransGen.head_induction_on with
  | @single s e =>
    obtain ⟨i,_,g⟩ := e
    rw [show s = diagonal 1 i from Subtype.ext g,stair_word]
    exact .start ⟨i,rfl⟩
  | head e tail ih => exact aux e tail ih

theorem generated_iff (w : List ℕ) :
    Standard w ↔ ∃ x : Rows 1, word x.val.val = w := by
  constructor
  · intro h
    induction h with
    | start e =>
      obtain ⟨n,rfl⟩ := e
      exact ⟨⟨diagonal 1 n,.single ⟨n,by simp [seedAt,seed],rfl⟩⟩,stair_word n⟩
    | next _ e ih =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨i,live,g⟩ := e
      have h : x.val.val ≠ [] := by
        intro eq
        apply live
        rw [eq];rfl
      refine ⟨⟨BM4.next x.val i h, x.property.head ⟨i,h,rfl⟩⟩,?_⟩
      exact (commute x h i).symm.trans g.symm
  · rintro ⟨x,rfl⟩
    exact to_standard x.property

noncomputable def iso : RowLt 1 ≃r Earlier where
  toEquiv := Equiv.ofBijective (fun x => ⟨word x.val.val,to_standard x.property⟩)
    ⟨fun _ _ eq => Subtype.ext (faithful (congrArg Subtype.val eq)),by
      intro w
      obtain ⟨x,e⟩ := (generated_iff w.val).mp w.property
      exact ⟨x,Subtype.ext e⟩⟩
  map_rel_iff' := word_order.symm

instance : IsWellOrder Term Earlier where
  wf := by
    apply Subrelation.wf (r := InvImage (RowLt 1) iso.symm) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ (RowLt 1)).wf)
    intro x y h
    exact iso.symm.map_rel_iff.mpr h
  trichotomous x y h k := Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h))

noncomputable def program : VM Term ℕ := machine.generated (fun w => ∃ n, stair n = w)

theorem sound : program.Sound Earlier := by
  rintro x y ⟨i,live,g⟩
  obtain ⟨v,e⟩ := (generated_iff y.val).mp y.property
  have h : v.val.val ≠ [] := by
    intro k
    apply live
    rw [← e,k];rfl
  change x.val < y.val
  rw [g,← e,commute v h i]
  exact step_lt (s := BM4.next v.val i h) (t := v.val) ⟨i,h,rfl⟩

theorem terminates : program.Terminates :=
  Subrelation.wf (fun h => sound h) (inferInstance : IsWellOrder Term Earlier).wf

theorem limit : Ordinal.type Earlier = Ordinal.epsilon 0 :=
  (Ordinal.type_eq.mpr ⟨iso.symm⟩).trans rowType_one

end Googology.Y.Flat
