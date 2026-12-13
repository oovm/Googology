import GoogologyProofs.Y.One.SpineMarkerOrder

namespace Googology.Y.One.Spine

variable {tail : ℕ → Word} {b c N : ℕ} {p v : Word}

def RecursDigit (tail : ℕ → Word) (b : ℕ) : Prop :=
  Often (fun k => ∃ u : Word, k ≤ u.length ∧ StablePrefix tail (u ++ [b]))

def StableFloor (tail : ℕ → Word) (b c : ℕ) : Prop :=
  ∀ v, StablePrefix tail v → ∀ y ∈ v.drop c, b ≤ y

theorem RecursDigit.least {a : ℕ} (rep : RecursDigit tail a) :
    ∃ b ≤ a, RecursDigit tail b ∧ ∃ c, StableFloor tail b c := by
  classical
  have ex : ∃ b, RecursDigit tail b := ⟨a,rep⟩
  refine ⟨Nat.find ex,Nat.find_min' ex rep,Nat.find_spec ex,?_⟩
  by_contra no
  unfold StableFloor at no
  push Not at no
  have small : Often (fun c => ∃ y < Nat.find ex, ∃ u : Word, c ≤ u.length ∧
      StablePrefix tail (u ++ [y])) := by
    intro c
    obtain ⟨v,st,y,mem,lt⟩ := no c
    obtain ⟨z,t,eq⟩ := List.append_of_mem mem
    have form := List.take_append_drop c v
    rw [eq] at form
    have len : c ≤ v.length := by
      have ne : v.drop c ≠ [] := by rw [eq];simp
      have := List.length_pos_iff.mpr ne
      rw [List.length_drop] at this;omega
    refine ⟨c,le_rfl,y,lt,v.take c ++ z,by simp [Nat.min_eq_left len],st.sub ⟨t,?_⟩⟩
    simpa using form
  obtain ⟨y,lt,recurs⟩ := Often.finite_choice (P := fun c y =>
    ∃ u : Word, c ≤ u.length ∧ StablePrefix tail (u ++ [y])) small
  exact Nat.find_min ex lt recurs

theorem StablePrefix.compare (left : StablePrefix tail p) (right : StablePrefix tail v)
    (le : p.length ≤ v.length) : p <+: v := by
  obtain ⟨k,f⟩ := left
  obtain ⟨l,g⟩ := right
  exact shorter_prefix (f (max k l) (le_max_left _ _)) (g _ (le_max_right _ _)) le

theorem first_marker (hit : b ∈ v) : ∃ s t : Word, v = s ++ b :: t ∧ b ∉ s := by
  induction v with
  | nil => contradiction
  | cons y v ih =>
    by_cases eq : y = b
    · exact ⟨[],v,by simp [eq],by simp⟩
    obtain ⟨s,t,h,no⟩ := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
    exact ⟨y :: s,t,by simp [h],by simp [Ne.symm eq,no]⟩

theorem RecursDigit.next_block (rep : RecursDigit tail b) (floor : StableFloor tail b c)
    (past : c ≤ p.length) (start : StablePrefix tail (p ++ [b])) :
    ∃ s : Word, StablePrefix tail (p ++ (b :: s) ++ [b]) ∧ ∀ y ∈ s, b < y := by
  obtain ⟨k,big,u,ku,next⟩ := rep (p.length+1)
  have sub := start.compare (next.sub (show u <+: u ++ [b] from ⟨_,rfl⟩)) (by simp;omega)
  obtain ⟨w,eq⟩ := sub
  have part : StablePrefix tail (p ++ (b :: (w ++ [b]))) := by
    rw [← eq] at next;simpa using next
  obtain ⟨s,t,form,no⟩ := first_marker (show b ∈ w ++ [b] by simp)
  rw [form] at part
  refine ⟨s,part.sub ⟨t,by simp⟩,fun y hy => ?_⟩
  have ge := floor _ part y (by rw [List.drop_append_of_le_length past];simp [hy])
  exact lt_of_le_of_ne ge (by rintro rfl;contradiction)

/-- Consecutive cuts, not a subsequence of occurrences. -/
structure MarkerBlocks (tail : ℕ → Word) (b N : ℕ) (p s : ℕ → Word) : Prop where
  late : ∀ k, N ≤ (p k).length
  stable : ∀ k, StablePrefix tail (p k ++ [b])
  next : ∀ k, p (k+1) = p k ++ b :: s k
  high : ∀ k, ∀ y ∈ s k, b < y

theorem RecursDigit.blocks (rep : RecursDigit tail b) (floor : StableFloor tail b c)
    (past : c ≤ N) : ∃ p s, MarkerBlocks tail b N p s := by
  classical
  let A := {w : Word // N ≤ w.length ∧ StablePrefix tail (w ++ [b])}
  obtain ⟨k,nk,u,ku,first⟩ := rep N
  have step (w : A) := rep.next_block floor (past.trans w.property.1) w.property.2
  choose s ok high using step
  let advance (w : A) : A :=
    ⟨w.val ++ b :: s w,by simp;have := w.property.1;omega,ok w⟩
  let seq : ℕ → A := Nat.rec (motive := fun _ => A) ⟨u,nk.trans ku,first⟩ (fun _ w => advance w)
  exact ⟨fun j => (seq j).val,fun j => s (seq j),fun j => (seq j).property.1,
    fun j => (seq j).property.2,fun _ => rfl,fun j => high (seq j)⟩

end Googology.Y.One.Spine
