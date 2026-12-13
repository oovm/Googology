import GoogologyProofs.Y.One.Grid

namespace Googology.Y.One.Grid
open Spine Countdown

/-- A rectangular array with powers of three across the top and
powers of two down the left. The two sizes are independent. -/
def pascal : ℕ → ℕ → ℕ
  | 0, j => 3^j
  | i+1, 0 => 2^(i+1)
  | i+1, j+1 => pascal i (j+1) + pascal (i+1) j

def rectangle (k d : ℕ) := flatten (k+1) d pascal
def source (k : ℕ) := geometric 3 k ++ [3]

variable {k d i j : ℕ}

theorem old (b : j ≤ k) : (initial (source k)).value j = 3^j := by
  have lt : j < (geometric 3 k).length := by simp [geometric];omega
  simp only [initial,source,List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some]
  simp [geometric]

theorem source_frame (k : ℕ) : Frame (initial (source k)) (k+1) := by
  apply frame (old (Nat.zero_le k))
  · have eq : k+1 = (geometric 3 k).length := by simp [geometric]
    rw [eq];simp [initial,source]
  intro j pos b
  rw [old (Nat.le_of_lt_succ b)]
  exact (show 2 < 3^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) pos)

theorem neighbor (b : j+1 ≤ k) : ((initial (source k)).col (j+1)).parent 0 = j := by
  let m := initial (source k)
  have ht := ((source_frame k).bottom (Nat.succ_pos j) (by omega)).1
  have e : m.parent (j+1) = some j := by
    have p : m.prior (j+1) = j := rfl
    have lt : 3^j < 3^(j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Layer.parent,Layer.seek,p,dite_eq_left (Nat.lt_succ_self _)]
    unfold m
    rw [old (by omega : j ≤ k),old b,ite_eq_left ⟨Nat.pow_pos (by decide),lt⟩]
  exact Option.some.inj ((m.edge (j+1) 0 ht).symm.trans e)

theorem pascal_eq (i : ℕ) (b : j ≤ k) :
    entry (initial (source k)) i j = pascal i j := by
  induction i generalizing j with
  | zero => rw [entry,pascal,old b]
  | succ i ih =>
    induction j with
    | zero => rw [entry,pascal]
    | succ j prev =>
      rw [entry_step (source_frame k) (Nat.succ_pos j) (by omega),
        neighbor b,ih b,prev (by omega),pascal]

theorem instruction_eq (k d : ℕ) :
    instruction (source k) d = some (rectangle k d) := by
  rw [expand (source_frame k) (by simp [source,geometric]) rfl d]
  apply congrArg some
  unfold rectangle flatten
  exact List.map_congr_left fun t _ => pascal_eq _ (Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos k)))

theorem route (k d : ℕ) : ∃ y, Round (Prime.seed 2) [k,d,0] y ∧ y.val.val = rectangle k d := by
  have h : 2 < top (Prime.seed 2) := by decide
  obtain ⟨v,f⟩ := Countdown.total h k
  obtain ⟨z,start,eq⟩ := Countdown.push h f
  have first : v.val.val = geometric 3 k := Option.some.inj (f.2.symm.trans (seed_instruction 2 k))
  have t : z.val.val = source k := by rw [eq,first];rfl
  have zt : top z = 3 := by rw [top,t,source,tip_end]
  have hz : 2 < top z := by omega
  obtain ⟨y,e⟩ := Countdown.total hz d
  have r := replay hz e
  rw [zt] at r
  have a : instruction z.val.val d = some y.val.val := e.2
  rw [t,instruction_eq] at a
  exact ⟨y,.push h start r,Option.some.inj a.symm⟩

noncomputable def point (k d : ℕ) := (route k d).choose

theorem point_eq (k d : ℕ) : (point k d).val.val = rectangle k d := (route k d).choose_spec.2

theorem point_run (k d : ℕ) : Round (Prime.seed 2) [k,d,0] (point k d) :=
  (route k d).choose_spec.1

theorem uniform_step (k : ℕ) : uniform.exec (Prime.seed 2) k (point (k+1) (k+1)) :=
  point_run _ _

theorem unique {x y z : Prime.State} {ds : List ℕ} (a : Round x ds y) (b : Round x ds z) :
    y = z := by
  have det {v s t : Prime.State} {i} (e : Countdown.machine.exec v i s) (f : Countdown.machine.exec v i t) : s = t := by
    apply Subtype.ext;apply Subtype.ext
    rcases e with ⟨u,_,eq⟩|⟨u,w,p,eq⟩ <;> rcases f with ⟨l,_,id⟩|⟨l,r,q,id⟩
    · exact eq.trans id.symm
    · omega
    · omega
    rw [eq,id,Option.some.inj (p.symm.trans q)]
  induction a generalizing z with
  | ret h e =>
    cases b with
    | ret _ f => exact det e f
    | push l _ _ => omega
  | push h e _ ih =>
    cases b with
    | ret l _ => omega
    | push _ f r =>
      obtain rfl := det e f
      exact ih r

theorem square_iff (y : Prime.State) :
    uniform.Step y (Prime.seed 2) ↔ ∃ k, y = point (k+1) (k+1) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,unique e (uniform_step k)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,uniform_step k⟩

theorem bounds (k d : ℕ) :
    geometric 3 k <+: rectangle k d ∧ rectangle k d < geometric 3 (k+1) := by
  have h : 2 < top (Prime.seed 2) := by decide
  obtain ⟨v,f⟩ := Countdown.total h k
  obtain ⟨u,g⟩ := Countdown.total h (k+1)
  have a := between h (point_run k d) f g
  change v.val.val <+: (point k d).val.val ∧ (point k d).val.val < u.val.val at a
  rwa [point_eq,Option.some.inj (f.2.symm.trans (seed_instruction 2 k)),
    Option.some.inj (g.2.symm.trans (seed_instruction 2 (k+1)))] at a

theorem rise {l e : ℕ} (b : k < l) : Prime.Earlier (point k d) (point l e) := by
  change (point k d).val.val < (point l e).val.val
  rw [point_eq,point_eq]
  exact (bounds k d).2.trans_le (prefix_le ((branches (Nat.succ_le_of_lt b)
    (seed_instruction 2 (k+1)) (seed_instruction 2 l)).trans (bounds l e).1))

theorem dominates (k d : ℕ) : geometric 3 k < rectangle (k+1) d := by
  have l : geometric 3 k < geometric 3 (k+1) := by
    rw [← seed_prefix 1 k,← seed_prefix 1 (k+1)]
    exact Spine.rise (seed_node 1).std (seed_node 1).active (Nat.lt_succ_self _)
  exact l.trans_le (prefix_le (bounds _ _).1)

theorem criterion (f : ℕ → ℕ) : Acc program.Step (One.seed 2) ↔
    ∀ k, Acc program.Step (point (k+1) (f k)).val := by
  constructor
  · intro a k
    exact accessible_of_path (by rw [paths];exact (point_run _ _).lt) a
  · intro all
    constructor
    rintro y ⟨k,e⟩
    apply accessible_of_path _ (all k)
    rw [paths]
    change y.val < (point (k+1) (f k)).val.val
    rw [point_eq,Option.some.inj (e.2.symm.trans (seed_instruction 2 k))]
    exact dominates _ _

noncomputable section
open Triangle Ordinal

theorem envelope (f : ℕ → ℕ) (a : Acc program.Step (One.seed 2)) :
    before a = ⨆ k, before ((criterion f).mp a k) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨k,e⟩
    apply (Offset.rank_lt _ ((criterion f).mp a k) _).trans_le
      (Ordinal.le_iSup (fun j => before ((criterion f).mp a j)) k)
    change y.val < (point (k+1) (f k)).val.val
    rw [point_eq,Option.some.inj (e.2.symm.trans (seed_instruction 2 k))]
    exact dominates _ _
  · exact Ordinal.iSup_le fun k => (Offset.rank_lt ((criterion f).mp a k) a
      (point_run (k+1) (f k)).lt).le

end

end Googology.Y.One.Grid
