import GoogologyProofs.BM4.Tape

noncomputable section
namespace Googology.BM4
open Ordinal
abbrev Reach := Relation.ReflTransGen machine.Step

theorem prefix_run {s t : Tape} (p : s <+: t) : Reach s t := by
  obtain ⟨u,rfl⟩ := p
  induction u using List.reverseRecOn with
  | nil => simp; exact .refl
  | append_singleton l c ih =>
    rw [← List.append_assoc]
    exact ih.tail ⟨0, by simp, by simp [expand]⟩

theorem grow_prefix (s : Tape) : s.dropLast <+: (grow s).dropLast := by
  simp only [grow]
  split
  · exact List.prefix_rfl
  · apply List.prefix_iff_getElem?.mpr
    intro i hi
    have h := hi
    rw [List.length_dropLast] at h
    rw [List.getElem?_dropLast, ite_eq_left (by simp only [insert,tab_length]; omega)]
    simp only [insert,tab,List.getElem?_ofFn]
    rw [dite_eq_left (by omega)]
    simp only [ite_eq_left h,cell]
    have eq := List.getElem?_dropLast (xs := s) (i := i)
    rw [ite_eq_left h, List.getElem?_eq_getElem hi] at eq
    rw [← eq]
    rfl

theorem branches (s : Tape) {i j : ℕ} (le : i ≤ j) : Reach (expand s i) (expand s j) := by
  induction le with
  | refl => exact .refl
  | @step j _ ih =>
    apply ih.trans
    unfold expand
    rw [Function.iterate_succ_apply']
    exact prefix_run (grow_prefix _)

theorem compare_from {s : Tape} (acc : Acc machine.Step s) {a b : Tape}
    (ha : Reach a s) (hb : Reach b s) : Reach a b ∨ Reach b a := by
  induction acc generalizing a b with
  | intro s _ ih =>
    rcases ha.cases_tail with rfl | ⟨x,hx,ex⟩
    · exact .inr hb
    rcases hb.cases_tail with rfl | ⟨y,hy,ey⟩
    · exact .inl ha
    obtain ⟨i,live,rfl⟩ := ex
    obtain ⟨j,_,rfl⟩ := ey
    rcases le_total i j with h | h
    · exact ih _ ⟨j,live,rfl⟩ (hx.trans (branches s h)) hy
    · exact ih _ ⟨i,live,rfl⟩ hx (hy.trans (branches s h))

theorem seed_step (h : ℕ) : machine.Step (seed h) (seed (h+1)) := by
  refine ⟨1, by simp [seed], ?_⟩
  change [blank, ⟨h, fun _ => 0⟩] = [blank, splice h blank ⟨h+1, fun _ => 0⟩]
  simp [splice,blank]

theorem seed_run {h k : ℕ} (le : h ≤ k) : Reach (seed h) (seed k) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.tail (seed_step _)

def Generated (s : Tape) : Prop := ∃ h, Reach s (seed h)
abbrev State := {s : Tape // Generated s}
def seedAt (h : ℕ) : State := ⟨seed h, h, .refl⟩

theorem acc (x : State) : Acc machine.Step x.val := by
  obtain ⟨h,p⟩ := x.property
  obtain ⟨_,m⟩ := seed_marked h
  exact p.head_induction_on (accessible m) (fun e _ a => a.inv e)

def vm : VM State ℕ where
  exec s i t := machine.exec s.val i t.val

theorem terminates : vm.Terminates := by
  constructor
  intro s
  suffices ∀ a, Acc machine.Step a → ∀ x : State, x.val = a → Acc vm.Step x from
    this s.val (acc s) s rfl
  intro a h
  induction h with
  | intro a _ ih =>
    rintro x rfl
    exact .intro _ fun y e => ih y.val e y rfl

theorem next_valid {s t : Tape} (p : Generated s) (e : machine.Step t s) : Generated t := by
  obtain ⟨h,path⟩ := p
  exact ⟨h,path.head e⟩

def next (s : State) (i : ℕ) (h : s.val ≠ []) : State :=
  ⟨expand s.val i, next_valid s.property ⟨i,h,rfl⟩⟩

theorem lift_reach {s : Tape} {t : State} (p : Reach s t.val) :
    ∀ x : State, x.val = s → x = t ∨ vm.Steps x t := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ e => .inl (Subtype.ext e)
  | @head a c e path ih =>
    intro x eq
    let z : State := ⟨c, by
      obtain ⟨h,q⟩ := t.property
      exact ⟨h,path.trans q⟩⟩
    have step : vm.Step x z := show machine.Step x.val c from eq.symm ▸ e
    exact .inr ((ih z rfl).elim (fun h => .single (h ▸ step)) (fun h => h.head step))

theorem comparable (x y : State) : x = y ∨ vm.Steps x y ∨ vm.Steps y x := by
  obtain ⟨i,p⟩ := x.property
  obtain ⟨j,q⟩ := y.property
  obtain ⟨_,m⟩ := seed_marked (max i j)
  rcases compare_from (accessible m) (p.trans (seed_run (le_max_left i j)))
      (q.trans (seed_run (le_max_right i j))) with l | r
  · exact (lift_reach (t := y) l x rfl).imp_right Or.inl
  · exact (lift_reach (t := x) r y rfl).imp Eq.symm Or.inr

instance : IsWellOrder State vm.Steps where
  wf := terminates.transGen
  trichotomous x y h k := (comparable x y).resolve_right (fun p => p.elim h k)

def rank := vm.ordinalRank terminates

theorem rank_exact (x : State) : rank x = typein vm.Steps x := by
  have s : vm.Sound vm.Steps := fun _ _ e => .single e
  exact (vm.covers_iff_rank terminates vm.Steps s).mp
    ((vm.covers_iff_paths vm.Steps terminates s (fun a b => Relation.TransGen.trans a b)).mpr rfl) x

theorem rank_lt {x y : State} : rank x < rank y ↔ vm.Steps x y := by
  rw [rank_exact,rank_exact,typein_lt_typein]

abbrev Rows (h : ℕ) := {x : State // vm.Steps x (seedAt (h+1))}
abbrev RowLt (h : ℕ) := Subrel vm.Steps (fun x => vm.Steps x (seedAt (h+1)))
def rowType (h : ℕ) := type (RowLt h)

theorem rowType_rank (h : ℕ) : rowType h = rank (seedAt (h+1)) :=
  (type_subrel _ _).trans (rank_exact _).symm

theorem rowType_strict : StrictMono rowType := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [rowType_rank, rowType_rank, rank_lt]
  exact .single (seed_step _)

def diagonal (h i : ℕ) := next (seedAt (h+1)) i (by simp [seedAt,seed])

theorem rank_eq (s : State) (live : s.val ≠ []) :
    rank s = ⨆ i, Order.succ (rank (next s i live)) := by
  unfold rank
  rw [vm.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨t,i,_,eq⟩
    have e : t = next s i live := Subtype.ext eq
    subst t
    exact Ordinal.le_iSup (fun i => Order.succ (vm.ordinalRank terminates (next s i live))) i
  · apply Ordinal.iSup_le
    intro i
    exact Ordinal.le_iSup (fun t : {t // vm.Step t s} =>
      Order.succ (vm.ordinalRank terminates t.val)) ⟨_,i,live,rfl⟩

theorem rowType_diagonal (h : ℕ) :
    rowType h = ⨆ i, Order.succ (rank (diagonal h i)) :=
  (rowType_rank h).trans (rank_eq _ (by simp [seedAt,seed]))

theorem full_eq_sup : type vm.Steps = ⨆ h, rowType h := by
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    obtain ⟨x, eq⟩ := typein_surj vm.Steps lt
    obtain ⟨h,p⟩ := x.property
    have l : vm.Steps x (seedAt (h+1)) := by
      rcases lift_reach (t := seedAt h) p x rfl with rfl | path
      · exact .single (seed_step h)
      · exact path.tail (seed_step h)
    have r := (rank_lt.mpr l).trans_eq (rowType_rank h).symm
    rw [rank_exact,eq] at r
    exact r.not_ge (Ordinal.le_iSup rowType h)
  · apply Ordinal.iSup_le
    intro h
    rw [rowType_rank,rank_exact]
    exact (typein_lt_type _ _).le

end Googology.BM4
