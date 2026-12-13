import GoogologyProofs.Y.One.SpineWriterInherit

namespace Googology.Y.One.Spine

variable {x T P S : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b c j n N m : ℕ}

theorem WrittenLimit.starts_late (law : WrittenLimit x T A) (full : FullLimit T) (c : ℕ) :
    ∃ m > c, A m := by
  obtain ⟨M,write⟩ := law c
  obtain ⟨v,sz,st⟩ := full M
  obtain ⟨f,h,_,late,g⟩ := write v sz.ge st
  exact ⟨_,by omega,g.starts⟩

theorem MarkerBlocks.interval (blocks : MarkerBlocks T b N P S)
    (late : (P (j+1)).length+1 < m) :
    ∃ k ≥ j, (P (k+1)).length+1 < m ∧ m ≤ (P (k+2)).length+1 := by
  classical
  have ex : ∃ k, m ≤ (P (k+2)).length+1 :=
    ⟨m,by have h : m+2 ≤ (P (m+2)).length := blocks.growth.id_le _;omega⟩
  let k := Nat.find ex
  have hi : m ≤ (P (k+2)).length+1 := Nat.find_spec ex
  have low : j ≤ k := by
    by_contra! lt
    have le : (P (k+2)).length ≤ (P (j+1)).length := blocks.growth.monotone (by omega)
    omega
  refine ⟨k,low,?_,hi⟩
  by_cases zero : k = 0
  · rwa [show k = j by omega]
  have prev : ¬m ≤ (P (k-1+2)).length+1 := Nat.find_min ex (show k-1 < k by omega)
  rw [show k-1+2 = k+1 by omega] at prev
  exact lt_of_not_ge prev

/-- A late start strictly after a marker and up to and including
the next marker forces a change of the intervening high block. -/
theorem WrittenLimit.change (law : WrittenLimit x T A)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (blocks : MarkerBlocks T b N P S) :
    ∃ M, ∀ j ≥ M, ∀ m, (P (j+1)).length+1 < m → m ≤ (P (j+2)).length+1 →
      A m → S (j+1) ≠ S j := by
  obtain ⟨M,write⟩ := law c
  refine ⟨M,fun j late m lo hi act same => ?_⟩
  have big : j+1 ≤ (P (j+1)).length := blocks.growth.id_le _
  obtain ⟨f,h,l,after,g⟩ := write _ (show M ≤ (P (j+1) ++ [b]).length by simp;omega)
    (blocks.stable (j+1))
  let d := m - ((P (j+1)).length+1)
  let v := (S j ++ [b]).take d
  have size : v.length = d := by
    rw [blocks.next (j+1),same,List.length_append,List.length_cons] at hi
    have le : d ≤ (S j ++ [b]).length := by simp [d];omega
    unfold v;rw [List.length_take,Nat.min_eq_left le]
  have st : StablePrefix T (P (j+1) ++ b :: v) := by
    have all := blocks.stable (j+2)
    rw [blocks.next (j+1),same] at all
    exact all.sub ⟨(S j ++ [b]).drop d,by simp [v]⟩
  have id : (P (j+1) ++ b :: v).length = m := by
    rw [List.length_append,List.length_cons,size];unfold d;omega
  have ne : v ≠ [] := List.length_pos_iff.mp (by rw [size];unfold d;omega)
  rw [blocks.next j] at st id g
  exact g.no_start t seed floor after (blocks.high j) st (List.take_prefix _ _) ne (id.symm ▸ act)

theorem WrittenLimit.drops (law : WrittenLimit x T A) (full : FullLimit T)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (blocks : MarkerBlocks T b N P S) (anti : Antitone S) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (S ∘ j) := by
  obtain ⟨M,change⟩ := law.change t seed floor blocks
  have later (j : ℕ) : ∃ k > j, S k < S j := by
    obtain ⟨m,late,act⟩ := law.starts_late full ((P (max j M+1)).length+1)
    obtain ⟨k,lower,lo,hi⟩ := blocks.interval late
    have lt := lt_of_le_of_ne (anti (Nat.le_succ k)) (change k (by omega) m lo hi act)
    exact ⟨k+1,by omega,lt.trans_le (anti (by omega))⟩
  choose f gt down using later
  let j := Nat.rec (motive := fun _ => ℕ) 0 (fun _ v => f v)
  exact ⟨j,strictMono_nat_of_lt_succ (fun k => gt (j k)),
    strictAnti_nat_of_succ_lt (fun k => down (j k))⟩

end Googology.Y.One.Spine
