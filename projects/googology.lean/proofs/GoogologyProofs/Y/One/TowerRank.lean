import GoogologyProofs.Y.One.TowerStep

noncomputable section
namespace Googology.Y.One.Tower
open Prime Graft Triangle Ordinal Batch Double

variable {x u : State} {n k : ℕ} {v : List ℕ} {β : Ordinal.{0}}

theorem end_pack (len : (word x).length = n+1) (pos : 0 < n)
    (last : (src x).value n = 2) (s : machine.Step u x) :
    pack k v (word x) = pack k v (word u) ++ [k+2+1] := by
  have t : (word x).tail = (word u).tail ++ [2] := by
    have hi : n < (word x).length := by omega
    have f : (word x)[n] = 2 := by
      simp only [src,Panel.src,initial,List.getElem?_eq_getElem hi,Option.getD_some] at last
      exact last
    rw [end_two s len pos last]
    apply List.ext_getElem
    · simp [len];omega
    intro i l _
    rw [List.getElem_tail]
    rw [List.length_tail,len] at l
    by_cases b : i+1 < n
    · rw [List.getElem_append_left (by simp [len];omega),List.getElem_tail,List.getElem_dropLast]
    · rw [List.getElem_append_right (by simp [len];omega)]
      have e : i+1 = n := by omega
      simp [e,f]
  simp [pack,t,show 2+(k+1) = k+2+1 by omega]

theorem full (r : Rooted v (k+2)) (high : 1 < β) (f : Acts k v β)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Acts k (pack k v (word x)) (β ^ before a) := by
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
      exact Acts.iterate (ih u s (lt_trans (sound s) l) (a.inv s))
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
    refine Acts.limit sz endAt (fun d => pack k v (word (y d))) _ ?_ ?_
    · intro p ctx hw d
      have g : instruction (word x) d = some (word (y d)) := (run d).2
      have h := commute (x := x) ⟨k,p,v,r⟩ ctx hw l len big d
      rw [g] at h;exact h
    · intro d
      have s : machine.Step (y d) x := ⟨d,run d⟩
      exact ih _ s (lt_trans (sound s) l) (a.inv s)

theorem double_step (r : Rooted v (k+2)) (p : List ℕ)
    (hw : Sequence.Legal (p ++ (v ++ [k+3,k+6]))) (d : ℕ) :
    instruction (p ++ (v ++ [k+3,k+6])) d = some (p ++ pack k v (word (peak d))) := by
  let w := p ++ v
  let j := w.length
  let m := initial (w ++ [k+3,k+6])
  have a : m.value j = 2+(k+1) := by simp [m,j,initial];omega
  have b : m.value (j+1) = 5+(k+1) := by simp [m,j,initial];omega
  have h : m.parent j = some p.length := by
    rw [Layer.parent,a,show 2+(k+1) = k+2+1 by omega]
    exact find_root r p _
  have c : m.value p.length = 1+(k+1) := (root_value r p _).trans (by omega)
  have sh : Double.Shape m j (k+1) := Double.from_link a b rfl h c
  have eq : [k+3,k+6] = [2+(k+1),5+(k+1)] := by simp;omega
  rw [← List.append_assoc,eq] at hw ⊢
  unfold m at sh
  rw [eq] at sh
  rw [Double.instruction_at hw sh]
  change some (w ++ (Double.powers d).map (· + (k+1))) = some (p ++ pack k v (Lift.branch (d+1)))
  rw [pack,Lift.branch,List.range_succ_eq_map (n := d+1),List.map_cons,List.tail_cons,List.map_map]
  simp [Function.comp_def,Lift.double_eq,w,Double.powers]

theorem pair (k : ℕ) : Acts k [k+2,k+5] H := by
  cases k with
  | zero => exact initial_factor
  | succ k =>
    rw [Acts]
    intro v β r b f
    have eq : β ^ H = ⨆ d, β ^ BM4.rowType d := by
      rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType]
      exact (isNormal_opow b).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [eq]
    refine Acts.limit (j := v.length+1) (by simp) (by simp [initial])
      (fun d => pack k v (word (peak d))) _ (fun p _ hw d => double_step r p hw d) ?_
    intro d
    rw [← First.power_type d]
    exact full r b f (Return.below d) (First.power_acc (d+1))

end Googology.Y.One.Tower
