import GoogologyProofs.Y.One.SpineReplayTest

namespace Googology.Y.One.Spine
open RootSearch

variable {w : Word} {m : Layer} {n i : ℕ}

/-- A single extraction ending on row zero has an ordinary periodic
top boundary. The lower diagram still has to be integrated. -/
structure ZeroLift (m : Layer) (n : ℕ) : Prop where
  live : 0 < (m.col n).height
  start : (m.col 0).height = 0
  base : m.roof 0 = 1
  peak : m.roof n = 2
  ht : (m.extract.col n).height = 1
  par : (m.extract.col n).parent 0 = 0
  cap : m.extract.roof n = 1

theorem Profile.zero_lift (g : Node w) (h : Profile w 0 1 0) :
    ZeroLift (initial w) (w.length-1) := by
  let m := initial w
  let n := w.length-1
  have one : m.value 0 = 1 := by
    have eq := (legal g.std).2.resolve_left g.single.1
    cases w with
    | nil => rfl
    | cons x xs => simpa [m,initial] using eq
  have ground : (m.col 0).height = 0 ∧ m.roof 0 = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,Layer.stop one.le]
    exact ⟨rfl,one⟩
  obtain ⟨t,e,id,depth,row⟩ := h
  change search m n = some t at e
  rw [search] at e
  split at e
  next live =>
    split at e
    · obtain rfl := Option.some.inj e
      simp [Plan.depth] at depth
    obtain ⟨v,inner,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [search] at inner
    split at inner
    next active =>
      split at inner
      next top =>
        obtain rfl := Option.some.inj inner
        change ((Diagonal.sparse m).col n).height-1 = 0 at row
        change ((Diagonal.sparse m).col n).parent (((Diagonal.sparse m).col n).height-1) = 0 at id
        rw [row] at id
        have ht : ((Diagonal.sparse m).col n).height = 1 := by omega
        have cols : (Diagonal.sparse m).col n = m.extract.col n :=
          congrArg Layer.Summit.tower (Diagonal.diagram m n)
        have roofs : (Diagonal.sparse m).roof n = m.extract.roof n :=
          congrArg Layer.Summit.top (Diagonal.diagram m n)
        rw [cols] at ht id
        rw [roofs] at top
        have val := m.extract.split_value n 0 (by omega)
        rw [Nat.zero_add,← ht,m.extract.cap,top,id] at val
        change m.roof n = 1 + m.roof 0 at val
        exact ⟨live,ground.1,ground.2,by rw [val,ground.2],ht,id,top⟩
      next =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp inner
        simp [Plan.depth] at depth
    · contradiction
  · contradiction

def liftedTop (m : Layer) (n : ℕ) : Output := One.terminal m.extract n 2

theorem ZeroLift.root (h : ZeroLift m n) : (liftedTop m n).root = 0 := by
  simp [liftedTop,One.terminal,h.ht,h.par]

theorem ZeroLift.run (h : ZeroLift m n) :
    resolve m n 2 = some (rebuild m n 2 (liftedTop m n)) := by
  rw [resolve,dite_eq_left h.live,ite_eq_right (by rw [h.peak];decide),
    resolve,dite_eq_left (by rw [h.ht];decide),ite_eq_left h.cap]
  rfl

theorem ZeroLift.period (h : ZeroLift m n) (inside : i ≤ n) :
    (liftedTop m n).value (n+i) = if i = n then 1 else m.roof i := by
  have lt : 0 < n := by
    by_contra! z
    have live := h.live
    rw [Nat.eq_zero_of_le_zero z,h.start] at live
    omega
  unfold liftedTop
  rw [Period.read lt h.ht h.par 2 _ (by omega)]
  rcases inside.eq_or_lt with rfl|sm
  · simp [origin,show m.extract.value 0 = 1 from h.base]
  simp [origin,Nat.mod_eq_of_lt sm,sm.ne]
  rfl

end Googology.Y.One.Spine
