import GoogologyProofs.Y.One.SpineBatchCross

namespace Googology.Y.One.Spine.Batch

variable {p q z W : Word} {n k y : ℕ}

/-- Successive visits in the same script. The parameter W is shared even
though each replay erases a different complete block. -/
def Series (W : Word) : ℕ → Word → Word → ℕ → Prop
  | 0,p,z,y => Crossing W p z y 0
  | n+1,p,z,y => Crossing W p z y (n+1) ∧
    Series W n (p ++ block z y) (z ++ [2*n+7+1]) (2*n+7)

theorem series (n : ℕ) (hi : ∀ a ∈ z, 5 ≤ a) (left : ∀ a ∈ q, 3 ≤ a)
    (g : Node ([1] ++ q ++ visit z y)) (cap : 2*n+7 ≤ y) :
    Series ([1] ++ q ++ block z y ++ finish n z) n ([1] ++ q) z y := by
  induction n generalizing z q y with
  | zero => exact crossing hi left g cap
  | succ n ih =>
    have now := crossing hi left g cap
    refine ⟨now,?_⟩
    let a := z ++ [2*n+7+1]
    let u := block z y
    have step := now.1
    have after := g.child ⟨_,step⟩
    have run := now.2.2.2.1
    rw [script,Run] at run
    obtain ⟨one,rest⟩ := run
    rw [Run] at rest
    have child := (after.child ⟨_,one⟩).child ⟨_,rest.1⟩
    have high : ∀ x ∈ a, 5 ≤ x := List.forall_mem_append.mpr ⟨hi,by simp⟩
    have more : ∀ x ∈ q ++ u, 3 ≤ x := by
      refine List.forall_mem_append.mpr ⟨left,List.forall_mem_cons.mpr ⟨by decide,?_⟩⟩
      exact List.forall_mem_append.mpr ⟨fun _ hx => by have := hi _ hx;omega,by simp;omega⟩
    have sub := ih high more (y := 2*n+7) (by simpa only [u,a,List.append_assoc] using child) le_rfl
    rw [finish]
    simpa only [u,a,List.append_assoc] using sub

/-- h = left context length, r = first offset. Each step adds r+1
columns to the context and one to the offset. -/
def index (h r : ℕ) : ℕ → ℕ
  | 0 => h+r
  | k+1 => index (h+r+1) (r+1) k

theorem increasing (h r : ℕ) : StrictMono (index h r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k generalizing h r with
  | zero => simp [index];omega
  | succ k ih => exact ih _ _

theorem Series.at_round (a : Series W n p z y) (le : k ≤ n) :
    ∃ f t : Word, ∃ b : ℕ, Crossing W f t b (n-k) ∧
      t.length+1 = z.length+1+k ∧
      f.length+(t.length+1) = index p.length (z.length+1) k := by
  induction k generalizing p z y n with
  | zero =>
    refine ⟨p,z,y,?_,rfl,rfl⟩
    cases n with
    | zero => exact a
    | succ n => exact a.1
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Series] at a
      obtain ⟨f,t,b,hit,len,id⟩ := ih a.2 (by omega)
      refine ⟨f,t,b,by simpa using hit,?_,?_⟩
      · simp only [List.length_append,List.length_singleton] at len
        omega
      · rw [id,index]
        simp [block,Nat.add_assoc]

theorem start (n : ℕ) :
    ∃ z : Word, ∃ y : ℕ, (∀ x ∈ z, 5 ≤ x) ∧ 2*n+7 ≤ y ∧
      machine.Step ([1] ++ visit z y) [1,4] := by
  let m := 2*n+7
  let z := (List.range m).map fun i => 3^(2+i)
  have high : ∀ x ∈ z, 5 ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact le_trans (by decide : 5 ≤ (3:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have pow (j : ℕ) : j+1 ≤ 3^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ];omega
  have eq : geometric 3 (m+2) = [1] ++ block z (3^(m+2)) := by
    unfold geometric
    rw [List.range_succ,List.map_append,Nat.add_comm m 2,List.range_add,List.map_append,
      List.map_map]
    simp [z,block,List.range_succ,Function.comp_def,Nat.add_comm 2 m]
  refine ⟨z,3^(m+2),high,by have := pow (m+2);unfold m at *;omega,?_⟩
  apply (seed_children 1 _).mpr
  refine ⟨m+2,4,by omega,by decide,?_,?_⟩
  · change 4 ≤ 3^(m+2+1)
    have := pow (m+2+1)
    omega
  rw [eq,visit,List.append_assoc]

/-- No uniform finite cap on simultaneous first mismatches, even with
strictly increasing offsets and choices at least seven, from [1,4]. -/
theorem unbounded (n : ℕ) :
    ∃ z : Word, ∃ y : ℕ, ∃ W : Word, machine.Step ([1] ++ visit z y) [1,4] ∧
      Series W n [1] z y ∧
      ∃ J : ℕ → ℕ, StrictMono J ∧ ∀ k ≤ n, ∃ f t : Word, ∃ b : ℕ,
        Crossing W f t b (n-k) ∧ t.length+1 = z.length+1+k ∧ f.length+(t.length+1) = J k := by
  obtain ⟨z,y,hi,cap,first⟩ := start n
  have a := series n hi (q := []) (by simp) ((seed_node 1).child first) cap
  exact ⟨z,y,_,first,a,_,increasing _ _,fun _ le => a.at_round le⟩

end Googology.Y.One.Spine.Batch
