import GoogologyProofs.Y.One.SpineSubLimit

namespace Googology.Y.One.Spine

variable {x T S : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b n : ℕ} {v : Word}

structure NativeLimit (x T : ℕ → Word) : Prop where
  full : FullLimit T
  writers : ∃ A, WrittenLimit x T A

theorem NativeLimit.split (g : NativeLimit x T) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) :
    StableDrift T ∨ ∃ b S, SubLimit T S b ∧ NativeLimit x S := by
  rcases recurs_or_drift T with ⟨d,rep⟩|dr
  · obtain ⟨b,_,recurs,c,floor⟩ := rep.least
    obtain ⟨A,law⟩ := g.writers
    obtain ⟨S,B,sub,full,write⟩ := law.descend g.full t seed recurs floor
    exact .inr ⟨b,S,sub,full,B,write⟩
  exact .inl dr

theorem SubLimit.late_occurrence (sub : SubLimit T S b) (st : StablePrefix S v) (k : ℕ) :
    ∃ p : Word, k ≤ p.length ∧ StablePrefix T (p ++ b :: v) := by
  obtain ⟨_,_,P,_,_,blocks⟩ := sub.blocks
  obtain ⟨m,fix⟩ := st
  obtain ⟨w,eq⟩ := fix (max m k) (le_max_left _ _)
  exact ⟨P (max m k),(le_max_right _ _).trans (blocks.growth.id_le _),
    (blocks.whole (max m k)).sub ⟨w,by simp [← eq]⟩⟩

theorem StableDrift.high_run (dr : StableDrift T) (full : FullLimit T) (c B L : ℕ) :
    ∃ p v : Word, c ≤ p.length ∧ v.length = L ∧ StablePrefix T (p ++ v) ∧
      ∀ y ∈ v, B < y := by
  obtain ⟨k,late⟩ := dr B
  obtain ⟨w,size,st⟩ := full (max k c + L)
  let p := w.take (max k c)
  let v := w.drop (max k c)
  have id : p ++ v = w := List.take_append_drop _ _
  have len : p.length = max k c := by simp [p,size]
  refine ⟨p,v,by omega,by simp [v,size],by rwa [id],?_⟩
  intro y hy
  obtain ⟨u,z,eq⟩ := List.append_of_mem hy
  exact late (p ++ u) y (by rw [List.length_append];omega)
    (st.sub ⟨z,by rw [← id,eq];simp⟩)

/-- Increasing the depth inside a recurrent layer raises the floor.
A drifting layer gives the required run directly. -/
theorem NativeLimit.high_run (g : NativeLimit x T) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (c B L : ℕ) :
    ∃ p v : Word, c ≤ p.length ∧ v.length = L ∧ StablePrefix T (p ++ v) ∧
      ∀ y ∈ v, B < y := by
  suffices ∀ k d, B < d+k → ∀ U, NativeLimit x U →
      (∀ w, StablePrefix U w → ∀ y ∈ w, d ≤ y) →
      ∃ p v : Word, c ≤ p.length ∧ v.length = L ∧ StablePrefix U (p ++ v) ∧
        ∀ y ∈ v, B < y from
    this (B+1) 0 (by omega) T g (fun _ _ y _ => Nat.zero_le y)
  intro k
  induction k with
  | zero =>
    intro d bound U layer high
    obtain ⟨w,size,st⟩ := layer.full (c+L)
    refine ⟨w.take c,w.drop c,by simp [size],by simp [size],by simpa using st,fun y hy => ?_⟩
    exact lt_of_lt_of_le (by omega : B < d) (high w st y (List.mem_of_mem_drop hy))
  | succ k ih =>
    intro d bound U layer high
    rcases layer.split t seed with dr|⟨b,S,sub,next⟩
    · exact dr.high_run layer.full c B L
    obtain ⟨_,_,_,_,st⟩ := sub.recurrence 0
    have big := high _ st b (by simp)
    obtain ⟨p,v,_,len,fixed,above⟩ := ih (b+1) (by omega) S next (fun _ => sub.high)
    obtain ⟨q,late,part⟩ := sub.late_occurrence fixed c
    exact ⟨q ++ b :: p,v,by simp;omega,len,by simpa using part,above⟩

end Googology.Y.One.Spine
