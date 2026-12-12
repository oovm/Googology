import GoogologyProofs.BM4.Height

namespace Googology.BM4

def digit (s : Tape) (i k : ℕ) : ℕ :=
  if h : k < (cell s i).height ∧ (cell s i).parent k < i then
    digit s ((cell s i).parent k) k + 1
  else 0
termination_by i

def matrix (s : Tape) (h : ℕ) : List (List ℕ) :=
  (List.range s.length).map fun i => (List.range h).map (digit s i)

theorem digit_agree {s t : Tape} {n : ℕ} (eq : ∀ i, i < n → cell s i = cell t i)
    (i k : ℕ) (hi : i < n) : digit s i k = digit t i k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [digit, digit.eq_1 t i k,eq i hi]
    split
    next h => rw [ih _ h.2 (h.2.trans hi)]
    · rfl

theorem marked (x : State) : ∃ f, Marked x.val f := by
  obtain ⟨h,p⟩ := x.property
  generalize x.val = v at *
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact seed_marked _
  | head e _ ih =>
    obtain ⟨_,m⟩ := ih
    obtain ⟨g,v,_⟩ := smaller m e
    exact ⟨g,v⟩

theorem digit_pos {s f} (m : Marked s f) {i k} (hi : i < s.length) :
    0 < digit s i k ↔ k < (cell s i).height := by
  rw [digit]
  split
  next h => exact iff_of_true (Nat.succ_pos _) h.1
  next h => exact iff_of_false (lt_irrefl _) fun e => h ⟨e,(m.back i hi k e).1⟩

def Earlier (s t : Tape) : Prop :=
  ∃ i, i ≤ s.length ∧ i < t.length ∧ (∀ j, j < i → digit s j = digit t j) ∧
    (i = s.length ∨ (i < s.length ∧ ∃ k, (∀ l, l < k → digit s i l = digit t i l) ∧
      digit s i k < digit t i k))

theorem Earlier.trans {s t u} (a : Earlier s t) (b : Earlier t u) : Earlier s u := by
  obtain ⟨i,is',it,l,v⟩ := a
  obtain ⟨j,jt,ju,r,w⟩ := b
  rcases lt_trichotomy i j with lt | rfl | gt
  · refine ⟨i,is',lt.trans ju, fun k hk => (l k hk).trans (r k (hk.trans lt)),?_⟩
    rwa [← r i lt]
  · refine ⟨i,is',ju, fun k hk => (l k hk).trans (r k hk),?_⟩
    rcases v with e | ⟨lt,k,ek,sk⟩
    · exact .inl e
    rcases w with e | ⟨_,h,eh,sh⟩
    · omega
    right
    refine ⟨lt,min k h,fun n hn => (ek n (by omega)).trans (eh n (by omega)),?_⟩
    rcases lt_trichotomy k h with a | rfl | a
    · rw [min_eq_left a.le, ← eh k a]; exact sk
    · rw [min_self]; exact sk.trans sh
    · rw [min_eq_right a.le, ek h a]; exact sh
  · refine ⟨j,by omega,ju,fun k hk => (l k (hk.trans gt)).trans (r k hk),?_⟩
    rcases w with e | ⟨_,h,eh,sh⟩
    · omega
    rw [l j gt]
    exact .inr ⟨by omega,h,eh,sh⟩

private theorem prefix_digit {s t : Tape} (h : s <+: t) {i} (hi : i < s.length) :
    digit s i = digit t i := by
  funext k
  apply digit_agree (n := s.length) _ _ _ hi
  intro j hj
  simp only [cell,List.prefix_iff_getElem?.mp h j hj,List.getElem?_eq_getElem hj]

theorem earlier_step {s t : State} (e : vm.Step s t) : Earlier s.val t.val := by
  obtain ⟨f,m⟩ := marked t
  obtain ⟨r,live,eq⟩ := e
  let n := t.val.length - 1
  have pos := List.length_pos_iff.mpr live
  have len : t.val.length = n+1 := by omega
  have empty : Earlier t.val.dropLast t.val :=
    ⟨n,by rw [List.length_dropLast],by omega,
      fun j hj => prefix_digit (List.dropLast_prefix _) (by rwa [List.length_dropLast]),
      .inl (List.length_dropLast.symm)⟩
  rw [eq]
  cases r with
  | zero => exact empty
  | succ r =>
    cases a : (cell t.val n).height with
    | zero =>
      have g : grow t.val = t.val := by
        simp only [grow,show t.val.length-1 = n from rfl,a]
      rw [expand, Function.iterate_fixed g]
      exact empty
    | succ k =>
      let j := (cell t.val n).parent k
      have back : j < n := (m.back n (by omega) k (by omega)).1
      let d := (grow t.val).dropLast
      have g : grow t.val = insert t.val n j k := by
        simp only [grow,show t.val.length-1 = n from rfl,a]; rfl
      have lo : n < d.length := by simp only [d,g,insert,List.length_dropLast,tab_length];omega
      have before : t.val.dropLast <+: d := grow_prefix _
      have after : d <+: expand t.val (r+1) := by
        suffices ∀ q, d <+: expand t.val (q+1) from this r
        intro q
        induction q with
        | zero => exact List.prefix_rfl
        | succ q ih =>
          apply ih.trans
          unfold expand
          rw [Function.iterate_succ_apply' grow (q+1)]
          exact grow_prefix _
      have pre (l : ℕ) (hl : l < n) : digit d l = digit t.val l := by
        have h : l < t.val.dropLast.length := by rwa [List.length_dropLast]
        exact (prefix_digit before h).symm.trans (prefix_digit (List.dropLast_prefix _) h)
      have head : cell d n = splice k (cell t.val j) (cell t.val n) := by
        have drop : n < (grow t.val).length-1 := by simpa only [d,List.length_dropLast] using lo
        unfold d cell
        rw [List.getElem?_dropLast,ite_eq_left drop]
        change cell (grow t.val) n = _
        rw [g]
        unfold insert
        rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
        rfl
      have live' := lo.trans_le after.length_le
      refine ⟨n,live'.le,by omega,fun l hl =>
        (prefix_digit after (hl.trans lo)).symm.trans (pre l hl),.inr ⟨live',k,?_,?_⟩⟩
      · intro l hl
        rw [← prefix_digit after lo,digit,digit.eq_1 t.val n l,head]
        have p := (m.back n (by omega) l (by omega)).1
        simp only [splice,ite_true,lt_max_iff,hl,true_or,p,and_self,↓reduceDIte,
          pre _ p,a,show l < k+1 by omega]
      · rw [← prefix_digit after lo,digit.eq_1 t.val n k, dite_eq_left ⟨by omega,back⟩]
        change digit d n k < digit t.val j k + 1
        rw [digit,head,digit.eq_1 t.val j k]
        simp only [splice,lt_max_iff,lt_self_iff_false,false_or,ite_false]
        by_cases act : k < (cell t.val j).height
        · have p := (m.back j (by omega) k act).1
          rw [dite_eq_left ⟨act,p.trans back⟩,dite_eq_left ⟨act,p⟩,pre _ (p.trans back)]
          exact Nat.lt_succ_self _
        · simp [act]

theorem earlier_path {s t : State} (p : vm.Steps s t) : Earlier s.val t.val := by
  induction p with
  | single e => exact earlier_step e
  | tail _ e ih => exact ih.trans (earlier_step e)

theorem read_injective {x y : State} (len : x.val.length = y.val.length)
    (eq : ∀ i, i < x.val.length → digit x.val i = digit y.val i) : x = y := by
  have no {x y : State} (l : x.val.length = y.val.length)
      (same : ∀ i, i < x.val.length → digit x.val i = digit y.val i) (p : vm.Steps x y) : False := by
    obtain ⟨i,_,hi,_,e | ⟨h,k,_,lt⟩⟩ := earlier_path p
    · omega
    · rw [same i h] at lt
      exact (lt_irrefl _) lt
  exact (comparable x y).resolve_right fun h => h.elim (no len eq)
    (no len.symm (fun i hi => (eq i (by omega)).symm))

theorem matrix_injective (h : ℕ) :
    Function.Injective (fun x : Rows h => matrix x.val.val h) := by
  intro x y e
  change matrix x.val.val h = matrix y.val.val h at e
  have len := congrArg List.length e
  simp only [matrix,List.length_map,List.length_range] at len
  apply Subtype.ext
  apply read_injective len
  intro i hi
  have hj := hi.trans_eq len
  funext k
  by_cases hk : k < h
  · have col := congrArg (fun l : List (List ℕ) => l[i]?) e
    simp [matrix,hi,hj] at col
    exact col k hk
  · have zero (a : Rows h) (ha : i < a.val.val.length) : digit a.val.val i k = 0 := by
      have bound := (below_seed_iff _ _).mp a.property i ha
      rw [digit,dite_eq_right (by omega)]
    rw [zero x hi,zero y hj]

theorem diagonal_digit (h n i k : ℕ) (hi : i ≤ n) (hk : k < h) :
    digit (diagonal h n).val i k = i := by
  obtain ⟨_,z,s⟩ := diagonal_shape h n
  induction i with
  | zero => simp [digit,z]
  | succ i ih =>
    have e := s i hi
    rw [digit, dite_eq_left ⟨by rw [e.1]; exact hk,by rw [e.2 k hk]; exact Nat.lt_succ_self i⟩,
      e.2 k hk]
    exact congrArg Nat.succ (ih (by omega))

theorem digit_order {s t : State} : vm.Steps s t ↔ Earlier s.val t.val := by
  have ir (x : Tape) : ¬ Earlier x x := by
    rintro ⟨i,_,l,_,eq | ⟨_,k,_,lt⟩⟩
    · omega
    · exact lt_irrefl _ lt
  refine ⟨earlier_path, fun e => ?_⟩
  rcases comparable s t with rfl | h | h
  · exact (ir _ e).elim
  · exact h
  · exact (ir _ (e.trans (earlier_path h))).elim

end Googology.BM4
