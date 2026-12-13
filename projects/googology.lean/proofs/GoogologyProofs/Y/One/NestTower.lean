import GoogologyProofs.Y.One.Nest

noncomputable section
namespace Googology.Y.One.Nest
open Prime Graft Triangle Ordinal Batch Double Tower

variable {x : State} {n k : ℕ} {v : Word} {β : Ordinal.{0}}

theorem up_copies (s d v) : up s (copies v d) = copies (up s v) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [copies,copies];exact List.map_append.trans (by rw [← ih];rfl)

theorem up_pack (s k v w) : up s (pack k v w) = pack (k+s) (up s v) w := by
  simp only [up,pack,List.map_append,List.map_map,Function.comp_def]
  congr 2
  funext i;omega

theorem up_pair (s k v) : up s (v ++ [k+3,k+6]) = up s v ++ [k+s+3,k+s+6] := by
  simp [up];omega

variable (B : Base)

theorem iterate (f : level B k v β) (h : 1 < β) (r : Rooted v (k+2)) :
    level B k (v ++ [k+2+1]) (β ^ ω) := by
  rw [← omega_sup (zero_lt_one.trans h)]
  refine closed B k (extend r ?_) (j := v.length) (by simp) (by simp [initial]) (copies v) _
    ?_ (finite B f h r)
  · intro i l;change i < 1 at l;rw [show i = 0 by omega];exact Nat.lt_succ_self _
  intro s p _ _ d
  rw [up_copies]
  simpa only [up,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    show k+2+1+s = k+2+s+1 by omega] using Batch.repeat_eq (root_up r s) p d

theorem full (r : Rooted v (k+2)) (high : 1 < β) (f : level B k v β)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    level B k (pack k v (word x)) (β ^ before a) := by
  rw [power x a]
  have wf := (acc_iff x).mpr a
  induction wf with
  | intro x _ ih =>
    let n := gap x
    have len : (word x).length = n+1 := size x
    by_cases z : n = 0
    · have h : (word x).tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail,len,z])
      rw [Graft.base (by omega) a,opow_zero,opow_one]
      simpa only [pack,h,List.map_nil,List.append_nil] using f
    have pos := Nat.pos_of_ne_zero z
    have last : 1 < (src x).value n := x.property.2 n pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
    by_cases b : (src x).value n = 2
    · obtain ⟨u,s,_⟩ := chopped len pos
      rw [end_pack len pos b s,Panel.end_index a len pos b s,Order.succ_eq_add_one,
        opow_add_one,opow_mul]
      exact iterate B (ih u s (lt_trans (sound s) l) (a.inv s))
        (one_lt_opow.mpr ⟨high,(opow_pos _ omega0_pos).ne'⟩) (rooted r u)
    have big : 2 < (src x).value n := by omega
    choose y run using big_step len big
    let q d := index (y d) (a.inv ⟨d,run d⟩)
    have c : ω ^ (⨆ d, q d) = ⨆ d, ω ^ q d :=
      (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    have e : β ^ (⨆ d, ω ^ q d) = ⨆ d, β ^ (ω ^ q d) :=
      (isNormal_opow high).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [Panel.branch_index a len big y run,c,e]
    let t : Frame := ⟨k,[],v,r⟩
    have sz : (pack k v (word x)).length = off t+n+1 := by
      have h := size_eq t x
      rw [len,← Nat.add_assoc] at h;exact h
    have endAt : 2 < (initial (pack k v (word x))).value (off t+n) := by
      have h := value (x := x) t (by omega : n < (word x).length)
      rw [(layout t).pos _ pos] at h
      change 2 < (dst t x).value _
      rw [h];omega
    refine closed B k (rooted r x) sz endAt (fun d => pack k v (word (y d))) _ ?_ ?_
    · intro s p _ hw d
      have g : instruction (word x) d = some (word (y d)) := (run d).2
      rw [up_pack] at hw ⊢
      have z : Rooted (up s v) (k+s+2) := by rw [show k+s+2 = k+2+s by omega];exact root_up r s
      have h := Tower.commute (x := x) ⟨k+s,p,up s v,z⟩ hw l len big d
      rw [g] at h;rw [up_pack];exact h
    · intro d
      have s : machine.Step (y d) x := ⟨d,run d⟩
      exact ih _ s (lt_trans (sound s) l) (a.inv s)

theorem pair (k : ℕ) : level B k [k+2,k+5] H := by
  cases k with
  | zero => exact B.pair
  | succ k =>
    rw [level]
    intro v β r b f
    have eq : β ^ H = ⨆ d, β ^ BM4.rowType d := by
      rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType]
      exact (isNormal_opow b).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [eq]
    have ext : Rooted (v ++ [k+3,k+6]) (k+2) := by
      apply extend r
      intro i l
      change i < 2 at l
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    refine closed B k ext (j := v.length+1) (by simp) (by simp [initial])
      (fun d => pack k v (word (peak d))) _ ?_ ?_
    · intro s p _ hw d
      rw [up_pair] at hw ⊢
      rw [up_pack]
      exact double_step (k := k+s) (by rw [show k+s+2 = k+2+s by omega];exact root_up r s) p hw d
    · intro d
      rw [← First.power_type d]
      exact full B r b f (Return.below d) (First.power_acc (d+1))

end Googology.Y.One.Nest
