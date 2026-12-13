import GoogologyProofs.Y.One.SpineNativeLimit

namespace Googology.Y.One.Spine

variable {x T S U : ℕ → Word} {i r time : ℕ → ℕ} {b n a : ℕ}

/-- Any finite number of successive cuts at recurrent minima. -/
inductive Inside (T : ℕ → Word) : (ℕ → Word) → Prop where
  | base : Inside T T
  | next {S U : ℕ → Word} {b : ℕ} : Inside T S → SubLimit S U b → Inside T U

theorem NativeLimit.inside (g : NativeLimit x T) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (path : Inside T S) : NativeLimit x S := by
  induction path with
  | base => exact g
  | next _ sub prev =>
    obtain ⟨A,law⟩ := prev.writers
    obtain ⟨_,_,_,_,floor,blocks⟩ := sub.blocks
    have full := full_of_drops sub.order sub.drops
    exact ⟨full,_,law.inherit_blocks t seed floor blocks sub.order full⟩

theorem SubLimit.grows (first : SubLimit T S a) (second : SubLimit S U b) : a < b := by
  obtain ⟨_,_,_,_,st⟩ := second.recurrence 0
  exact first.high st b (by simp)

def LimitTower (T : ℕ → Word) : Prop :=
  ∃ F : ℕ → ℕ → Word, ∃ b : ℕ → ℕ, F 0 = T ∧ StrictMono b ∧
    ∀ k, Inside T (F k) ∧ SubLimit (F k) (F (k+1)) (b k)

/-- If no finite descendant drifts, the witnesses can be chosen
coherently for an infinite tower rather than separately for each depth. -/
theorem NativeLimit.tower (g : NativeLimit x T) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) :
    (∃ S, Inside T S ∧ StableDrift S) ∨ LimitTower T := by
  by_cases found : ∃ S, Inside T S ∧ StableDrift S
  · exact .inl found
  right
  let L := {S // Inside T S}
  have step (p : L) : ∃ q : L, ∃ b, SubLimit p.val q.val b := by
    rcases (g.inside t seed p.property).split t seed with dr|⟨b,V,sub,_⟩
    · exact (found ⟨_,p.property,dr⟩).elim
    exact ⟨⟨V,.next p.property sub⟩,b,sub⟩
  choose next digit ok using step
  let chain := Nat.rec (motive := fun _ => L) ⟨T,.base⟩ (fun _ p => next p)
  exact ⟨fun k => (chain k).val,fun k => digit (chain k),rfl,
    strictMono_nat_of_lt_succ (fun k => (ok (chain k)).grows (ok (chain (k+1)))),
    fun k => ⟨(chain k).property,ok (chain k)⟩⟩

theorem TailChain.native_limit (chain : TailChain x a time T)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (pos : 0 < a) : NativeLimit x T := by
  refine ⟨fun L => ?_,_,chain.written_limit t seed pos⟩
  obtain ⟨w,sz,m,fix⟩ := stable_length chain.falls L
  exact ⟨w,sz,m,fix⟩

/-- All finite layers retain the writers of the same original run.
None can be eventually bounded, even on every window of a fixed length. -/
theorem Cut.layer_alternatives (cut : Cut x i r) :
    Drift x ∨ ∃ a ≥ 2, ∃ time T, TailChain x a time T ∧
      (∀ S, Inside T S → NativeLimit x S ∧ ∀ c B L : ℕ, ∃ p v : Word,
        c ≤ p.length ∧ v.length = L ∧ StablePrefix S (p ++ v) ∧ ∀ y ∈ v, B < y) ∧
      ((∃ S, Inside T S ∧ StableDrift S) ∨ LimitTower T) := by
  obtain ⟨n,seed⟩ := cut.seed
  rcases cut.drift_or_barriers with dr|⟨a,lo,time,T,_,chain,_⟩
  · exact .inl dr
  have g := chain.native_limit cut.trace seed (by omega)
  refine .inr ⟨a,lo,time,T,chain,fun S path => ?_,g.tower cut.trace seed⟩
  have layer := g.inside cut.trace seed path
  exact ⟨layer,layer.high_run cut.trace seed⟩

end Googology.Y.One.Spine
