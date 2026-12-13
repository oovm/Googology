import GoogologyProofs.Y.NativeExact
import GoogologyProofs.Y.One.Flat

namespace Googology.Y.Zero.Native.Endpoint
open BM4 Ordinal

private theorem prefix_le {a b : List ℕ} (h : a <+: b) : a ≤ b := by
  obtain ⟨t,rfl⟩ := h
  cases t with
  | nil => simp
  | cons x t =>
    apply le_of_lt
    change List.Lex (· < ·) _ _
    have lt : List.Lex (· < ·) (a ++ []) (a ++ (x :: t)) := by
      apply List.Lex.append_left
      exact .nil
    simpa using lt

private theorem prefix_word {s t : Tape} (p : s <+: t) : word s <+: word t := by
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have lt : i < s.length := by simpa using hi
  have ht : i < (word t).length := by simpa using lt.trans_le p.length_le
  rw [List.getElem?_eq_getElem ht,word_get,word_get,prefix_read p lt]

theorem prefix_standard {v w} (g : Standard w) (p : v <+: w) : Standard v := by
  obtain ⟨x,rfl⟩ := (generated_iff _).mp g
  let s := x.val.take v.length
  have sub : s <+: x.val := List.take_prefix _ _
  obtain ⟨h,run⟩ := x.property
  refine (generated_iff _).mpr ⟨⟨s,h,(prefix_run sub).trans run⟩,?_⟩
  have le : v.length ≤ x.val.length := by simpa [encode] using p.length_le
  change word s = v
  have eq : (word s).length = v.length := by simp [s,le]
  apply List.ext_getElem eq
  intro i hi hv
  have left := List.prefix_iff_getElem?.mp (prefix_word sub) i hi
  have right := List.prefix_iff_getElem?.mp p i hv
  exact Option.some.inj (left.symm.trans right)

def Between (f : List ℕ → ℕ → List ℕ) : Prop :=
  ∀ w d, Standard w → w ≠ [] →
    instruction w d <+: f w d ∧ f w d <+: instruction w (d+1)

def rawCut (f : List ℕ → ℕ → List ℕ) : VM (List ℕ) ℕ where
  exec w d v := w ≠ [] ∧ v = f w d

def machine (f : List ℕ → ℕ → List ℕ) : VM Term ℕ where
  exec w d v := (rawCut f).exec w.val d v.val

def start (w : List ℕ) : Prop := ∃ h : ℕ, w = [1,h+2]

section
variable {f : List ℕ → ℕ → List ℕ} (ok : Between f)
include ok

theorem closed {w} (h : Standard w) {v} (step : (rawCut f).Step v w) : Standard v := by
  obtain ⟨d,live,rfl⟩ := step
  exact prefix_standard (.next h ⟨d+1,live,rfl⟩) (ok _ d h live).2

theorem sound_cut : (machine f).Sound Earlier := by
  rintro a b ⟨d,live,e⟩
  have lt := sound (a := ⟨_,.next b.property ⟨d+1,live,rfl⟩⟩) (b := b) ⟨d+1,live,rfl⟩
  change a.val = f b.val d at e
  change a.val < b.val
  rw [e]
  exact (prefix_le (ok _ d b.property live).2).trans_lt lt

theorem terminates_cut : (machine f).Terminates :=
  Subrelation.wf (fun h => sound_cut ok h) (inferInstance : IsWellOrder Term Earlier).wf

theorem paths_cut : (machine f).Steps = Earlier := by
  apply ((machine f).covers_iff_paths Earlier (terminates_cut ok) (sound_cut ok)
    (fun x y => lt_trans x y)).mp
  intro a b h
  have cover := (program.covers_iff_paths Earlier terminates sound
    (fun x y => lt_trans x y)).mpr paths
  obtain ⟨c,⟨d,live,e⟩,alt⟩ := cover h
  let z : Term := ⟨f b.val d,closed ok b.property ⟨d,live,rfl⟩⟩
  refine ⟨z,⟨d,live,rfl⟩,?_⟩
  have lower : a.val ≤ c.val := alt.elim (fun eq => le_of_eq (congrArg Subtype.val eq))
    (fun lt => le_of_lt lt)
  change c.val = instruction b.val d at e
  rw [e] at lower
  have le : a.val ≤ z.val := lower.trans (prefix_le (ok _ d b.property live).1)
  exact le.eq_or_lt.imp Subtype.ext id

private theorem descend {a b : Term} (h : Earlier a b) (startB : (rawCut f).Generated start b.val) :
    (rawCut f).Generated start a.val := by
  rw [← paths_cut ok] at h
  induction h with
  | single edge => exact .next startB edge
  | tail _ edge ih => exact ih (.next startB edge)

theorem standard_cut (w) : (rawCut f).Generated start w ↔ Standard w := by
  constructor
  · intro g
    induction g with
    | start e =>
      obtain ⟨h,rfl⟩ := e
      exact .start ⟨h+1,rfl⟩
    | next _ e ih => exact closed ok ih e
  · intro g
    induction g with
    | start e =>
      obtain ⟨h,rfl⟩ := e
      cases h with
      | zero =>
        have lt : Earlier (seedTerm 0) (seedTerm 1) := by
          change [1,1] < ([1,2] : List ℕ)
          decide
        exact descend ok lt (.start ⟨0,rfl⟩)
      | succ h => exact .start ⟨h,rfl⟩
    | @next u v hu e ih =>
      exact descend ok (sound (a := ⟨v,.next hu e⟩) (b := ⟨u,hu⟩) e) ih

end

/-- Index d means d copies after the first changed column. A unit
at the end has no changed column, so the result stops at the deletion. -/
def finite (w : List ℕ) (d : ℕ) :=
  (instruction w (d+1)).take ((instruction w d).length+1)

theorem between : Between finite := by
  intro w d _ _
  have pre : instruction w d <+: instruction w (d+1) := by
    apply prefix_word
    unfold BM4.expand
    rw [Function.iterate_succ_apply']
    exact grow_prefix _
  refine ⟨?_, List.take_prefix _ _⟩
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  rw [finite,List.getElem?_take,ite_eq_left (by omega)]
  exact List.prefix_iff_getElem?.mp pre i hi

theorem same_domain (w) : (rawCut finite).Generated start w ↔ Standard w :=
  standard_cut between w

theorem same_paths : (machine finite).Steps = program.Steps :=
  (paths_cut between).trans paths.symm

theorem rank (x : Term) :
    (machine finite).ordinalRank (terminates_cut between) x = typein Earlier x :=
  ((machine finite).covers_iff_rank (terminates_cut between) Earlier (sound_cut between)).mp
    (((machine finite).covers_iff_paths Earlier (terminates_cut between) (sound_cut between)
      (fun x y => lt_trans x y)).mpr (paths_cut between)) x

instance : IsWellOrder Term (machine finite).Steps := by
  rw [paths_cut between]
  infer_instance

theorem eq_bm4 : type (machine finite).Steps = type vm.Steps := by
  apply Eq.trans _ zero_eq_bm4
  apply Ordinal.type_eq.mpr
  exact ⟨⟨Equiv.refl _,by intro a b; rw [paths_cut between];rfl⟩⟩

theorem lengths {w : List ℕ} {n k j : ℕ} (len : w.length = n+1)
    (height : (cell (mountain w) n).height = k+1)
    (root : (cell (mountain w) n).parent k = j) (lt : j < n) (d : ℕ) :
    (finite w d).length = n+d*(n-j)+1 ∧
    (instruction w (d+1)).length = n+d*(n-j)+(n-j) := by
  have width (e : ℕ) : (instruction w e).length = n + e*(n-j) := by
    rw [instruction,word_length]
    exact One.copy_length (by simp [mountain,len]) height root lt e
  rw [finite,List.length_take,width,width,Nat.succ_mul]
  omega

theorem distinct (d : ℕ) :
    (finite [1,2,2] d).length = 2*d+3 ∧
    (instruction [1,2,2] (d+1)).length = 2*d+4 := by
  have p : (row [1,2,2] 0).parent 2 = some 0 := by
    rw [Row.parent,Row.scan,dite_eq_left (by decide),ite_eq_right (by decide),
      Row.scan,dite_eq_left (by decide),ite_eq_left (by decide)]
    rfl
  have q : (row [1,2,2] 1).parent 2 = none := by
    have a : (row [1,2,2] 1).val 2 = 1 := by
      rw [row]
      simp only [Row.diff,p]
      rfl
    rw [Row.parent,a]
    apply Row.no_hit
    intro i hi
    have c : i = 0 ∨ i = 1 := by omega
    rcases c with rfl | rfl
    · have z : (row [1,2,2] 0).parent 0 = none := by
        rw [Row.parent,Row.scan,dite_eq_right (by decide)]
      rw [row]
      simp [Row.diff,z]
    · have z : (row [1,2,2] 0).parent 1 = some 0 := by
        rw [Row.parent,Row.scan,dite_eq_left (by decide),ite_eq_left (by decide)]
        rfl
      rw [row]
      simp only [Row.diff,z]
      decide
  have e : (cell (mountain [1,2,2]) 2).height = 0+1 := by
    rw [mountain,read_tab (by decide)]
    change depth [1,2,2] 2 2 = 1
    simp [depth,q,p]
  have j : (cell (mountain [1,2,2]) 2).parent 0 = 0 := by
    rw [mountain,read_tab (by decide)]
    exact show ((row [1,2,2] 0).parent 2).getD 2 = 0 by rw [p];rfl
  have b := lengths (by rfl) e j (by decide) d
  change (finite [1,2,2] d).length = _ ∧ (instruction [1,2,2] (d+1)).length = _
  omega

end Googology.Y.Zero.Native.Endpoint
