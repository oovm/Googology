import GoogologyProofs.Y.One.SpineWriterShift

namespace Googology.Y.One.Spine

variable {x T P S : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b c j n N : ℕ} {v : Word}

def FullLimit (T : ℕ → Word) : Prop :=
  ∀ L, ∃ w : Word, w.length = L ∧ StablePrefix T w

theorem MarkerBlocks.growth (blocks : MarkerBlocks T b N P S) :
    StrictMono (fun j => (P j).length) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp [blocks.next j]

theorem StablePrefix.first_entry (st : StablePrefix S v) (anti : Antitone S)
    (long : (S j).length < v.length) :
    ∃ k ≥ j, v <+: S (k+1) ∧ ¬v <+: S k := by
  classical
  have ex : ∃ k, v <+: S k := by obtain ⟨k,h⟩ := st;exact ⟨k,h k le_rfl⟩
  have first := Nat.find_spec ex
  have late : j < Nat.find ex := lt_of_not_ge fun le =>
    long.not_ge (common_prefix first (st.below anti j) (anti le)).length_le
  cases eq : Nat.find ex with
  | zero => omega
  | succ k =>
    rw [eq] at first
    exact ⟨k,by omega,first,Nat.find_min ex (show k < Nat.find ex by omega)⟩

/-- The same native trace supplies the writers of the limit of the high
blocks. No claim of an independent critical trace for the blocks is needed. -/
theorem WrittenLimit.inherit_blocks (law : WrittenLimit x T A)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (blocks : MarkerBlocks T b N P S) (anti : Antitone S) (full : FullLimit S) :
    WrittenLimit x S (BlockStart A P S b) := by
  intro m
  obtain ⟨w,size,L,fix⟩ := full m
  obtain ⟨M,write⟩ := law c
  refine ⟨(S (max L M)).length+1,fun v long st => ?_⟩
  obtain ⟨j,late,here,diff⟩ := st.first_entry anti (j := max L M) long
  have enough : j+1 ≤ (P (j+1)).length := blocks.growth.id_le _
  let base := P (j+1) ++ [b]
  have low : M ≤ base.length := by simp [base];omega
  have marker := write _ low (blocks.stable (j+1))
  have parent : StablePrefix T (base ++ v) := by
    obtain ⟨z,eq⟩ := here
    exact (blocks.whole (j+1)).sub ⟨z,by rw [List.append_assoc,eq]⟩
  obtain ⟨f,h,l,after,g⟩ := write _ (show M ≤ (base ++ v).length by rw [List.length_append];omega) parent
  have le := (prefix_le here).trans (anti (Nat.le_succ j))
  have fresh : ∃ u : Word, u <+: v ∧ ¬u <+: S j ∧
      (f ++ base).length + u.length = (x h).dropLast.length+1 ∧ A (base.length + u.length) := by
    have eq : base ++ v = P j ++ (b :: S j) ++ b :: v := by simp [base,blocks.next j]
    rw [eq] at g parent
    unfold base at marker
    rw [blocks.next j] at marker
    obtain ⟨u,sub,miss,len,start⟩ := g.fresh_start t seed floor after parent (blocks.high j) le diff marker
    exact ⟨u,sub,miss,by simpa [base,blocks.next j] using len,
      by simpa [base,blocks.next j] using start⟩
  obtain ⟨u,sub,miss,len,start⟩ := fresh
  have beyond : m < u.length := by
    by_contra! sm
    exact miss ((shorter_prefix (sub.trans here) (fix (j+1) (by omega)) (by omega)).trans
      (fix j (by omega)))
  exact ⟨f ++ base,h,l,by omega,g.in_block blocks anti t seed st here sub miss len start⟩

end Googology.Y.One.Spine
