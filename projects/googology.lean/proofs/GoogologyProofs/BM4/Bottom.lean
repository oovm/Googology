import GoogologyProofs.BM4.Cuts

noncomputable section
namespace Googology.BM4.Cuts
open Ordinal

private theorem copied {s : Tape} {f : Room.Clock} (m : Marked s f)
    {n j k l : ℕ} (len : s.length = n+1) (lt : j < n) (kl : k ≤ l)
    (a : ℕ) (ha : a ≤ n) :
    digit (insert s n j k) (bump j (n-j) a) l = digit s a l := by
  let w := n-j
  let t := insert s n j k
  have pre (b : ℕ) (hb : b < n) : digit t b l = digit s b l := by
    apply digit_agree (n := n) _ _ _ hb
    intro i hi
    unfold t insert
    rw [read_tab (by omega),ite_eq_left hi]
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases aj : a < j
    · rw [bump,ite_eq_left aj]
      exact pre a (by omega)
    have ref : l < (cell t (bump j w a)).height ↔ l < (cell s a).height := by
      unfold t insert
      rw [read_tab (by unfold bump; split <;> omega)]
      rw [bump,ite_eq_right aj,ite_eq_right (by omega)]
      by_cases eq : a = j
      · subst a
        rw [ite_eq_left (by omega)]
        simp [splice,lt_max_iff,not_lt.mpr kl]
      · rw [ite_eq_right (by omega),show a+w-(n-j) = a by omega]
        rfl
    change digit t (bump j w a) l = digit s a l
    rw [digit,digit.eq_1 s a l]
    by_cases act : l < (cell s a).height
    · have p := (m.back a (by omega) l act).1
      have remap : (cell t (bump j w a)).parent l = bump j w ((cell s a).parent l) := by
        unfold t insert
        rw [read_tab (by unfold bump; split <;> omega)]
        rw [bump,ite_eq_right aj,ite_eq_right (by omega)]
        by_cases eq : a = j
        · subst a
          rw [ite_eq_left (by omega)]
          simp [splice,not_lt.mpr kl,bump,p]
        · rw [ite_eq_right (by omega),show a+w-(n-j) = a by omega]
          rfl
      have b : (cell t (bump j w a)).parent l < bump j w a := by
        rw [remap]; unfold bump; split <;> omega
      rw [dite_eq_left ⟨ref.mpr act,b⟩,dite_eq_left ⟨act,p⟩,remap]
      exact congrArg Nat.succ (ih _ p (by omega))
    · rw [dite_eq_right (fun h => act (ref.mp h.1)),dite_eq_right (fun h => act h.1)]

def Under (s : Tape) (l n : ℕ) := ∀ i, i < s.length-1 → digit s i l < n

private theorem preserve {s f l n} (m : Marked s f) (live : s ≠ [])
    (b : Bounded (l+1) s) (u : Under s l n) :
    Bounded (l+1) (grow s) ∧ Under (grow s) l n := by
  let a := s.length-1
  have pos := List.length_pos_iff.mpr live
  have len : s.length = a+1 := by omega
  have hi := b a (by omega)
  simp only [grow]
  split
  · exact ⟨b,u⟩
  next k e =>
    let j := (cell s a).parent k
    change (cell s a).height = k+1 at e
    have kl : k ≤ l := by omega
    have lt : j < a := (m.back a (by omega) k (by omega)).1
    let w := a-j
    change Bounded (l+1) (insert s a j k) ∧ Under (insert s a j k) l n
    constructor
    · intro i h
      simp only [insert,tab_length] at h
      unfold insert
      rw [read_tab h]
      split
      · exact b i (by omega)
      split
      · exact max_le (by omega) (b j (by omega))
      · exact b _ (by omega)
    · intro i h
      simp only [insert,tab_length] at h
      by_cases pre : i < a
      · have eq : digit (insert s a j k) i l = digit s i l := by
          apply digit_agree (n := a) _ _ _ pre
          intro r hr
          unfold insert
          rw [read_tab (by omega),ite_eq_left hr]
        rw [eq]
        exact u i pre
      · have eq := copied m len lt kl (i-w) (by omega)
        rw [show bump j (a-j) (i-w) = i by unfold bump; split <;> omega] at eq
        rw [eq]
        exact u _ (by omega)

def fragment (l n : ℕ) (x : State) :=
  Bounded (l+1) x.val ∧ ∀ i, i < x.val.length → digit x.val i l < n

private theorem run {s f l n} (m : Marked s f) (live : s ≠ [])
    (b : Bounded (l+1) s) (u : Under s l n) (r : ℕ) :
    ∀ i, i < (expand s r).length → digit (expand s r) i l < n := by
  induction r generalizing s f with
  | zero =>
    intro i hi
    change i < s.dropLast.length at hi
    change digit s.dropLast i l < n
    rw [List.length_dropLast] at hi
    have eq := digit_agree (s := s.dropLast) (t := s) (n := s.length-1)
      (fun j hj => by simp only [cell,List.getElem?_dropLast,ite_eq_left hj]) i l hi
    exact eq.trans_lt (u i hi)
  | succ r ih =>
    obtain ⟨_,v,h,_⟩ := grow_marked m live
    obtain ⟨a,c⟩ := preserve m live b u
    exact ih v h a c

theorem fragment_iff (l n : ℕ) (x : State) :
    fragment l n x ↔ vm.Steps x (diagonal (l+1) n) := by
  let d := diagonal (l+1) n
  have len : d.val.length = n+1 := (diagonal_shape _ _).1
  have bad : ¬ fragment l n d := by
    intro p
    exact (p.2 n (by omega)).ne (diagonal_digit _ _ _ _ le_rfl (by omega))
  have step {y z : State} (e : vm.Step y z) (b : Bounded (l+1) z.val)
      (u : Under z.val l n) : fragment l n y := by
    obtain ⟨f,m⟩ := marked z
    refine ⟨bounded_step e b,?_⟩
    obtain ⟨i,live,eq⟩ := e
    rw [eq]
    exact run m live b u i
  have inherit {y z : State} (e : vm.Steps y z) (a : fragment l n z) : fragment l n y := by
    have one {v w : State} (p : vm.Step v w) (r : fragment l n w) : fragment l n v :=
      step p r.1 (fun i hi => r.2 i (by omega))
    induction e with
    | single p => exact one p a
    | tail _ p ih => exact ih (one p a)
  constructor
  · intro p
    rcases comparable x d with rfl | lt | gt
    · exact (bad p).elim
    · exact lt
    · exact (bad (inherit gt p)).elim
  · have b : Bounded (l+1) d.val := (below_seed_iff _ _).mp (.single ⟨n,by simp [seedAt,seed],rfl⟩)
    have u : Under d.val l n := by
      intro i hi
      rw [len] at hi
      exact (diagonal_digit (l+1) n i l (by omega) (by omega)).trans_lt (by omega)
    intro p
    cases p with
    | single e => exact step e b u
    | tail r e => exact inherit r (step e b u)

theorem fragment_type (l n : ℕ) :
    type (Subrel vm.Steps (fragment l n)) = boundary (l+1) n := by
  have eq : fragment l n = fun x => vm.Steps x (diagonal (l+1) n) :=
    funext fun x => propext (fragment_iff l n x)
  rw [eq,type_subrel,boundary,rank_exact]

end Googology.BM4.Cuts
