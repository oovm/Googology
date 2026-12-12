import GoogologyProofs.BM4.Rows

namespace Googology.BM4

def Bounded (h : ℕ) (s : Tape) := ∀ i, i < s.length → (cell s i).height ≤ h

private def Capped (h : ℕ) (s : Tape) :=
  (∀ i, i < s.length-1 → (cell s i).height ≤ h) ∧ (cell s (s.length-1)).height ≤ h+1

private theorem grow_cap {h s} (cap : Capped h s) : Capped h (grow s) := by
  simp only [grow]
  split
  · exact cap
  next k e =>
    let n := s.length-1
    let j := (cell s n).parent k
    have low (i : ℕ) (hi : i < n) : (cell s i).height ≤ h := cap.1 i hi
    have hk : k ≤ h := by have := cap.2; omega
    by_cases b : j < n
    · change Capped h (insert s n j k)
      unfold Capped
      simp only [insert,tab_length,Nat.add_sub_cancel]
      constructor
      · intro i hi
        rw [read_tab (by omega)]
        split
        · exact low i (by assumption)
        split
        · exact max_le hk (low j b)
        · exact low (i-(n-j)) (by omega)
      · rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        simp only [shift,Nat.add_sub_cancel]
        exact cap.2
    · change Capped h (insert s n j k)
      unfold Capped
      simp only [insert,tab_length,Nat.add_sub_cancel,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt b),Nat.add_zero]
      constructor
      · intro i hi
        rw [read_tab (by omega),ite_eq_left hi]
        exact low _ hi
      · rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_left rfl]
        apply max_le (by omega : k ≤ h+1)
        by_cases eq : j = n
        · rw [eq]; exact cap.2
        · have hj : s.length ≤ j := by omega
          simp [cell,List.getElem?_eq_none hj,blank]

private theorem finished {h s} (hs : Capped h s) (i : ℕ) : Bounded h (expand s i) := by
  induction i generalizing s with
  | zero =>
    intro j hj
    simp only [expand,Function.iterate_zero,id_eq,List.length_dropLast] at hj
    simpa only [expand,Function.iterate_zero,id_eq,cell,List.getElem?_dropLast,ite_eq_left hj]
      using hs.1 j hj
  | succ i ih => exact ih (grow_cap hs)

theorem bounded_step {h : ℕ} {x y : State} (e : vm.Step x y) (b : Bounded h y.val) :
    Bounded h x.val := by
  obtain ⟨i,live,eq⟩ := e
  have pos := List.length_pos_iff.mpr live
  rw [eq]
  exact finished ⟨fun j hj => b j (by omega), (b _ (by omega)).trans (Nat.le_succ _)⟩ i

theorem bounded_path {h : ℕ} {x y : State} (e : vm.Steps x y) (b : Bounded h y.val) :
    Bounded h x.val := by
  induction e with
  | single e => exact bounded_step e b
  | tail _ e ih => exact ih (bounded_step e b)

theorem below_seed_iff (x : State) (h : ℕ) :
    vm.Steps x (seedAt (h+1)) ↔ Bounded h x.val := by
  have first (y : State) (e : vm.Step y (seedAt (h+1))) : Bounded h y.val := by
    obtain ⟨i,_,eq⟩ := e
    rw [eq]
    apply finished
    refine ⟨?_,le_rfl⟩
    intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    exact Nat.zero_le _
  have bad : ¬ Bounded h (seedAt (h+1)).val := fun b => Nat.not_succ_le_self h (b 1 (by change 1 < 2; decide))
  constructor
  · intro p
    cases p with
    | single e => exact first _ e
    | tail r e => exact bounded_path r (first _ e)
  · intro b
    rcases comparable x (seedAt (h+1)) with rfl | lt | gt
    · exact (bad b).elim
    · exact lt
    · exact (bad (bounded_path gt b)).elim

/-- Only active parents carry information. -/
def At (s : Tape) (i h : ℕ) (p : ℕ → ℕ) : Prop :=
  (cell s i).height = h ∧ ∀ k, k < h → (cell s i).parent k = p k

private def Spine (h n : ℕ) (s : Tape) : Prop :=
  s.length = n+2 ∧ (cell s 0).height = 0 ∧
  (∀ i, i < n → At s (i+1) h (fun _ => i)) ∧ At s (n+1) (h+1) (fun _ => n)

private theorem spine (h n : ℕ) : Spine h n (grow^[n] (seed (h+1))) := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp, rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize grow^[n] (seed (h+1)) = s at *
    obtain ⟨len,z,all,t,p⟩ := ih
    have eq : grow s = insert s (n+1) n h := by
      simp only [grow,len,show n+2-1 = n+1 by omega,t,p h (Nat.lt_succ_self h)]
    rw [eq]
    have old (i : ℕ) (hi : i ≤ n) : cell (insert s (n+1) n h) i = cell s i := by
      unfold insert
      rw [read_tab (by omega),ite_eq_left (by omega)]
    refine ⟨by simp [insert, Nat.add_assoc],by rw [old _ (by omega),z],?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · unfold At
        rw [old _ (by omega)]
        exact all i l
      · have le : (cell s i).height ≤ h := by
          cases i with
          | zero => exact z.le.trans (Nat.zero_le _)
          | succ i => exact (all i (Nat.lt_succ_self _)).1.le
        unfold At insert
        rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_left rfl]
        exact ⟨max_eq_left le, fun k hk => by simp [splice,hk,p k (by omega)]⟩
    · unfold At insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp only [shift,show n+1+1-(n+1-n) = n+1 by omega,t,true_and]
      intro k hk
      rw [p k hk]
      simp [bump]

theorem diagonal_shape (h n : ℕ) :
    (diagonal h n).val.length = n+1 ∧ (cell (diagonal h n).val 0).height = 0 ∧
    ∀ i, i < n → At (diagonal h n).val (i+1) h (fun _ => i) := by
  obtain ⟨len,z,all,_⟩ := spine h n
  let s := grow^[n] (seed (h+1))
  have eq (i : ℕ) (hi : i ≤ n) : cell (diagonal h n).val i = cell s i := by
    change cell s.dropLast i = _
    simp only [cell,List.getElem?_dropLast,ite_eq_left (show i < s.length-1 by rw [show s.length = _ from len]; omega)]
  exact ⟨by change s.dropLast.length = _; rw [List.length_dropLast, show s.length = _ from len]; omega,
    by rw [eq 0 (Nat.zero_le _)]; exact z, fun i hi => by
      unfold At
      rw [eq (i+1) hi]
      exact all i hi⟩

end Googology.BM4
