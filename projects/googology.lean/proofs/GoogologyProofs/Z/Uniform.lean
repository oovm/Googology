import Googology.Z.Uniform
import GoogologyProofs.VM.Rank
import Mathlib.Computability.RE

namespace Googology.Z.Uniform
open Ordinal

/-- A natural instruction bounds a finite comparison. -/
def test (p y x n : Nat) : Bool :=
  Nat.Partrec.Code.evaln n (Denumerable.ofNat Nat.Partrec.Code p) (Nat.pair y x) ==
    some (Encodable.encode true)

def before (p y x : Nat) := ∃ n, test p y x n = true

theorem compile {r : Nat → Nat → Prop}
    (rec : ComputablePred (fun a : Nat × Nat => r a.1 a.2)) :
    ∃ p, before p = r := by
  obtain ⟨g,c,e⟩ := ComputablePred.computable_iff.mp rec
  have h := (Computable.encode.comp (c.comp Computable.unpair)).partrec
  obtain ⟨a,ha⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨Encodable.encode a,?_⟩
  funext y x
  apply propext
  have law : r y x ↔ g (y,x) = true := Iff.of_eq (congrFun e (y,x))
  simp only [before,test,Denumerable.ofNat_encode,beq_iff_eq,← Option.mem_def,
    ← Nat.Partrec.Code.evaln_complete,ha]
  change Encodable.encode true ∈ Part.some (Encodable.encode (g (Nat.unpair (Nat.pair y x)))) ↔ _
  rw [Nat.unpair_pair,Part.mem_some_iff,Encodable.encode_injective.eq_iff,eq_comm,law]

noncomputable section

abbrev O := Ordinal.{0}
structure Family where
  allow : Nat → Nat → Prop
  sound : ∀ i p, allow i p → IsWellOrder Nat (before p)

namespace Family
variable (F : Family)

def size (b : Bound) : O :=
  ⨆ j : {j : Nat × Nat // b.fits (j.1+1) ∧ F.allow j.1 j.2},
    @Ordinal.type Nat (before j.val.2) (F.sound _ _ j.property.2)

def rowRank (i p x : Nat) : O := by
  classical
  exact if h : F.allow i p then
    @Ordinal.typein Nat (before p) (F.sound _ _ h) x else 0

theorem read_rank {i p : Nat} (h : F.allow i p) (x : Nat) :
    F.rowRank i p x = @Ordinal.typein Nat (before p) (F.sound _ _ h) x := by
  simp [rowRank,h]

def weight (i : Nat) : Matrix → O
  | [] => 0
  | none :: xs => weight (i+1) xs
  | some (p,x) :: xs => max (F.rowRank i p x) (weight (i+1) xs)

theorem slot {m : Matrix} {j p x : Nat} (e : m[j]? = some (some (p,x))) (i : Nat) :
    F.rowRank (i+j) p x ≤ F.weight i m := by
  induction m generalizing j i with
  | nil => simp at e
  | cons a m ih =>
    cases j with
    | zero =>
      simp at e
      subst a; exact le_max_left _ _
    | succ j =>
      have h := ih (j := j) e (i+1)
      rw [show i+1+j = i+j.succ by omega] at h
      cases a with
      | none => exact h
      | some c => exact h.trans (le_max_right _ _)

theorem attained (m : Matrix) (h : live m) (i : Nat) :
    ∃ j p x, m[j]? = some (some (p,x)) ∧ F.weight i m = F.rowRank (i+j) p x := by
  induction m generalizing i with
  | nil => cases h
  | cons a m ih =>
    have tail (u : live m) : ∃ j p x, (a :: m)[j]? = some (some (p,x)) ∧
        F.weight (i+1) m = F.rowRank (i+j) p x := by
      obtain ⟨j,p,x,e,r⟩ := ih u (i+1)
      exact ⟨j+1,p,x,e,r.trans (congrArg (fun k => F.rowRank k p x) (by omega))⟩
    cases a with
    | none => exact tail h
    | some c =>
      obtain ⟨p,x⟩ := c
      rw [weight]
      rcases le_total (F.weight (i+1) m) (F.rowRank i p x) with l|l
      · exact ⟨0,p,x,rfl,max_eq_left l⟩
      · by_cases u : live m
        · rw [max_eq_right l]; exact tail u
        · have z : F.weight (i+1) m = 0 := by
            suffices ∀ t : Matrix, ¬live t → ∀ k, F.weight k t = 0 from this m u _
            intro t
            induction t with
            | nil => intros; rfl
            | cons a t it =>
              cases a with
              | none => exact fun g k => it g (k+1)
              | some => simp [live]
          rw [z,max_eq_left zero_le]
          exact ⟨0,p,x,rfl,rfl⟩

def measure : State → O
  | .inl b => F.size b
  | .inr x => F.weight 0 x

abbrev program := vm test F.allow

theorem drop {u v : State} (e : F.program.Step v u) : F.measure v < F.measure u := by
  obtain ⟨n,e⟩ := e
  cases v with
  | inl => cases u <;> cases e
  | inr y =>
    cases u with
    | inl b =>
      obtain ⟨f,h,g⟩ := e
      obtain ⟨i,p,x,a,r⟩ := F.attained y h 0
      rw [Nat.zero_add] at r
      have l := g i p x a
      let _ := F.sound _ _ l
      have fit : b.fits (i+1) := by
        have := (List.getElem?_eq_some_iff.mp a).choose
        cases b with
        | omega => trivial
        | finite k => exact Nat.le_trans this f
      rw [measure,measure,r,F.read_rank l]
      exact (typein_lt_type (before p) x).trans_le
        (Ordinal.le_iSup (fun j : {j : Nat × Nat // b.fits (j.1+1) ∧ F.allow j.1 j.2} =>
          @Ordinal.type Nat (before j.val.2) (F.sound _ _ j.property.2)) ⟨(i,p),fit,l⟩)
    | inr x =>
      obtain ⟨valid,h⟩ := e
      obtain ⟨liveY,lo⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨i,p,b,a,r⟩ := F.attained y liveY 0
      obtain ⟨c,t,d⟩ := lower_at lo a
      have l := valid i p c t
      let _ := F.sound _ _ l
      rw [measure,measure,r]
      apply lt_of_lt_of_le _ (F.slot t 0)
      rw [Nat.zero_add,F.read_rank l,F.read_rank l]
      exact (typein_lt_typein (before p)).mpr ⟨n,d⟩

theorem wf : F.program.Terminates :=
  F.program.terminates_of_rank wellFounded_lt F.measure (fun e => F.drop ⟨_,e⟩)

abbrev rank := F.program.ordinalRank F.wf

theorem lower_bound {m : Matrix} (valid : Valid F.allow m) {i p x : Nat}
    (e : m[i]? = some (some (p,x))) : F.rowRank i p x ≤ F.rank (.inr m) := by
  have v := valid i p x e
  let _ := F.sound _ _ v
  rw [F.read_rank v]
  induction x using (F.sound _ _ v).wf.induction generalizing m with
  | h x ih =>
    apply le_of_not_gt
    intro l
    obtain ⟨y,r⟩ := typein_surj (before p) (l.trans (typein_lt_type _ _))
    have g : before p y x := (typein_lt_typein _).mp (r.trans_lt l)
    obtain ⟨n,h⟩ := g
    let t := pad (m.length-(i+1)) (single i p y)
    have a : t[i]? = some (some (p,y)) := by
      unfold t
      rw [pad,List.getElem?_append,ite_eq_left (by simp)]
      simp [single]
    have b : F.program.Step (.inr t) (.inr m) := ⟨n,valid,erase_others e h⟩
    have d := ih y ⟨n,h⟩ ((valid_pad _).mpr (single_valid y v)) a
    exact (F.program.rank_lt F.wf b).not_ge (r.ge.trans d)

theorem matrix_rank (m : Matrix) (v : Valid F.allow m) (h : live m) :
    F.rank (.inr m) = F.weight 0 m := by
  refine le_antisymm (F.program.rank_le F.wf F.measure (fun _ _ e => F.drop e) _) ?_
  obtain ⟨i,p,x,e,r⟩ := F.attained m h 0
  rw [r,Nat.zero_add]
  exact F.lower_bound v e

theorem weight_pad (i k : Nat) (m : Matrix) : F.weight i (pad k m) = F.weight i m := by
  induction m generalizing i with
  | nil =>
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simpa [pad,List.replicate_succ,weight] using ih (i+1)
  | cons a m ih =>
    cases a with
    | none => exact ih (i+1)
    | some c =>
      obtain ⟨p,x⟩ := c
      change max (F.rowRank i p x) (F.weight (i+1) (pad k m)) = _
      rw [ih (i+1)]; rfl

theorem rank_pad (k : Nat) (m : Matrix) (v : Valid F.allow m) (h : live m) :
    F.rank (.inr (pad k m)) = F.rank (.inr m) := by
  rw [F.matrix_rank _ ((valid_pad k).mpr v) (by simpa using h),
    F.matrix_rank _ v h,F.weight_pad]

theorem seed_rank (b : Bound) : F.rank (.inl b) = F.size b := by
  refine le_antisymm (F.program.rank_le F.wf F.measure (fun _ _ e => F.drop e) _) ?_
  apply Ordinal.iSup_le
  rintro ⟨⟨i,p⟩,fit,v⟩
  change b.fits (i+1) at fit
  change F.allow i p at v
  let _ := F.sound _ _ v
  apply le_of_not_gt
  intro l
  obtain ⟨x,e⟩ := typein_surj (before p) l
  have step : F.program.Step (.inr (single i p x)) (.inl b) :=
    ⟨0,by rw [single_length];exact fit,single_live _ _ _,single_valid _ v⟩
  have low := F.lower_bound (single_valid x v)
    (i := i) (p := p) (x := x) (by simp [single])
  rw [F.read_rank v] at low
  exact (F.program.rank_lt F.wf step).not_ge (e.ge.trans low)

theorem omega_rank : F.rank (.inl .omega) = ⨆ k, F.rank (.inl (.finite k)) := by
  apply le_antisymm
  · rw [rank,F.program.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨x,n,e⟩
    cases x with
    | inl => cases e
    | inr m =>
      obtain ⟨k,h⟩ := (omega_iff _ _).mp e
      exact Order.succ_le_iff.mpr ((F.program.rank_lt F.wf
        (show F.program.Step (.inr m) (.inl (.finite k)) from ⟨n,h⟩)).trans_le
          (Ordinal.le_iSup (fun i => F.rank (.inl (.finite i))) k))
  · apply Ordinal.iSup_le
    intro k
    rw [rank,F.program.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨x,n,e⟩
    cases x with
    | inl => cases e
    | inr m =>
      exact Order.succ_le_iff.mpr (F.program.rank_lt F.wf
        ⟨n,(omega_iff _ _).mpr ⟨k,e⟩⟩)

abbrev sequence := words test F.allow

theorem word_wf : F.sequence.Terminates := by
  have acc (s : State) : Acc F.sequence.Step (encode s) := by
    induction s using F.wf.induction with
    | h s ih =>
      constructor
      rintro y ⟨n,e⟩
      obtain ⟨t,p,rfl⟩ := (word_exec _ _ _ _ _).mp e
      exact ih t ⟨n,p⟩
  constructor
  intro w
  cases h : decode w with
  | some s => rw [← encode_decode h]; exact acc s
  | none =>
    constructor
    rintro _ ⟨_,_,_,p,_⟩
    simp [h] at p

theorem word_rank (s : State) :
    F.sequence.ordinalRank F.word_wf (encode s) = F.rank s := by
  induction s using F.wf.induction with
  | h s ih =>
    apply le_antisymm
    · rw [F.sequence.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨w,n,e⟩
      obtain ⟨t,p,rfl⟩ := (word_exec _ _ _ _ _).mp e
      exact Order.succ_le_iff.mpr ((ih t ⟨n,p⟩).trans_lt (F.program.rank_lt F.wf ⟨n,p⟩))
    · rw [rank,F.program.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,n,p⟩
      exact Order.succ_le_iff.mpr ((ih t ⟨n,p⟩).symm.trans_lt
        (F.sequence.rank_lt F.word_wf ⟨n,(word_exec _ _ _ _ _).mpr ⟨t,p,rfl⟩⟩))

end Family
end
end Googology.Z.Uniform
