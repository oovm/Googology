import GoogologyProofs.Y.One.SpineFloorResidue

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a n k l : ℕ} {u : Word}

def offset (i time : ℕ → ℕ) (tail : ℕ → Word) (k : ℕ) :=
  i (time k) % ((tail k).length+1)

def FinalChange (i time : ℕ → ℕ) (tail : ℕ → Word) (k : ℕ) : Prop :=
  ∀ l > k, offset i time tail k < offset i time tail l

theorem Residues.final_changes (h : Residues i time tail) : Often (FinalChange i time tail) := by
  classical
  intro m
  let f := offset i time tail
  have ex : ∃ b, ∃ j ≥ m, f j = b := ⟨_,m,le_rfl,rfl⟩
  obtain ⟨j,mj,eq⟩ := Nat.find_spec ex
  obtain ⟨p,big⟩ := h (Nat.find ex)
  have done : ∃ k, m ≤ k ∧ f k = Nat.find ex ∧ ∀ l > k, Nat.find ex < f l := by
    suffices ∀ b, (∀ l ≥ b, Nat.find ex < f l) → ∀ j ≥ m, f j = Nat.find ex →
        ∃ k, m ≤ k ∧ f k = Nat.find ex ∧ ∀ l > k, Nat.find ex < f l from
      this p big j mj eq
    intro b valid y my first
    have go : ∀ z ≤ b, (∀ l ≥ z, Nat.find ex < f l) →
        ∃ k, m ≤ k ∧ f k = Nat.find ex ∧ ∀ l > k, Nat.find ex < f l := by
      intro z zb
      induction z with
      | zero =>
        intro all
        exact ((all y (Nat.zero_le y)).ne first.symm).elim
      | succ z ih =>
        intro all
        have yz : y ≤ z := le_of_not_gt fun lt => (all y lt).ne first.symm
        have lo : Nat.find ex ≤ f z := Nat.find_min' ex ⟨z,my.trans yz,rfl⟩
        rcases lo.eq_or_lt with same|lt
        · exact ⟨z,my.trans yz,same.symm,all⟩
        · apply ih (by omega)
          intro q zq
          rcases zq.eq_or_lt with rfl|gt
          · exact lt
          exact all q gt
    exact go b le_rfl valid
  obtain ⟨k,mk,val,all⟩ := done
  exact ⟨k,mk,fun l kl => val.trans_lt (all l kl)⟩

theorem TailChain.persists (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (last : FinalChange i time tail k)
    (pre : u <+: tail (k+1)) (size : u.length ≤ offset i time tail k) :
    ∀ l > k, u <+: tail l := by
  intro l kl
  induction kl with
  | refl => exact pre
  | @step l kl ih =>
    obtain ⟨v,left,right,len⟩ := (chain.pivot t seed pos l).prefix
    have lt : u.length < i (time l) % ((tail l).length+1) := size.trans_lt (last l kl)
    exact (shorter_prefix ih left (by omega)).trans right

/-- The old digit y is replaced by the selected digit minus one.
The entire prefix through this replacement is now permanent. -/
theorem TailChain.final_digit (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (last : FinalChange i time tail k) :
    ∃ u : Word, ∃ y : ℕ, u.length+1 = offset i time tail k ∧ u ++ [y] <+: tail k ∧
      r (time k) ≤ y ∧ a+1 < r (time k) ∧ time k+1 < time (k+1) ∧
      ∀ l > k, u ++ [r (time k)-1] <+: tail l := by
  obtain ⟨u,z,y,pre,le,rem,eq,span,_,split⟩ := (chain.pivot t seed pos k).witness
  change offset i time tail k = u.length+1 at rem
  have next := last (k+1) (Nat.lt_succ_self _)
  have small : offset i time tail (k+1) < (tail (k+1)).length+1 :=
    Nat.mod_lt _ (Nat.succ_pos _)
  have len := congrArg List.length eq
  rw [List.length_append] at len
  rcases split with ⟨rfl,_⟩|⟨sub,big⟩
  · rw [List.length_nil] at len
    omega
  have late : time k+1 < time (k+1) := by
    rcases (show time k+1 ≤ time (k+1) from chain.rises (Nat.lt_succ_self _)).eq_or_lt with e|h
    · rw [e,Nat.sub_self] at span
      omega
    exact h
  refine ⟨u,y,rem.symm,pre,le,big,late,chain.persists t seed pos last ?_ (by simp [rem])⟩
  obtain ⟨v,ev⟩ := sub
  exact ⟨v,by rw [List.append_assoc,ev,eq]⟩

end Googology.Y.One.Spine
