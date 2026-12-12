import GoogologyProofs.Y.One.PrimeLimit

namespace Googology.Y.One.Prime
open BM4

/-- All columns except the initial unit have a bottom link. -/
def Solid (t : Tape) : Prop :=
  ∀ i, 0 < i → i < t.length → 0 < (cell t i).height

variable {s t u : Tape} {n k j o : ℕ}

theorem Solid.single (h : Solid t) (m : ∃ f, Marked t f) (live : 0 < t.length) :
    Single (Zero.word t) := by
  refine ⟨List.length_pos_iff.mp (by rwa [Zero.word_length]),fun i pos hi => ?_⟩
  change 1 < (Zero.word t)[i]?.getD 1
  rw [List.getElem?_eq_getElem hi,Option.getD_some,Zero.word_get]
  rw [Zero.word_length] at hi
  rw [Zero.active m.choose_spec hi (h i pos hi)]
  exact Nat.add_le_add (Zero.positive _ _ _) (Zero.positive _ _ _)

theorem Solid.prefix (h : Solid t) (p : u <+: t) : Solid u := by
  intro i pos hi
  have e : cell u i = cell t i := by
    simp only [cell,List.prefix_iff_getElem?.mp p i hi,List.getElem?_eq_getElem hi]
  rw [e]
  exact h i pos (hi.trans_le p.length_le)

theorem Solid.expose (h : Solid t) (pre : t.dropLast <+: u.dropLast)
    (len : u.length = n+1) (same : t.length = u.length)
    (high : 0 < (cell u n).height) : Solid u := by
  have e : t.dropLast = u.dropLast := pre.eq_of_length (by simp [same])
  have a : Solid u.dropLast := e ▸ h.prefix (List.dropLast_prefix _)
  intro i pos hi
  by_cases l : i < n
  · have b := a i pos (by simp [len,l])
    simpa only [cell,List.getElem?_dropLast,ite_eq_left (show i < u.length-1 by omega)] using b
  · rw [show i = n by omega]
    exact high

theorem Solid.expand (h : Solid t) (m : ∃ f, Marked t f) (len : t.length = n+1)
    (z : (cell t n).height = k+1) (p : (cell t n).parent k = j)
    (lt : j < n) (pos : 0 < j) (d) : Solid (BM4.expand t d) := by
  intro i pi hi
  rw [copy_length len z p lt] at hi
  have edges (a) (ha : 0 < a) (b : a ≤ n) : Linked (cell t a) a :=
    ⟨h a ha (by omega),(m.choose_spec.back a (by omega) 0 (h a ha (by omega))).1⟩
  exact (copied len z p lt (.inr pos) edges d i pi hi).1

/-- Avoid exposing a zero-height source column: its only output is the
prefix. Otherwise the translated root is strictly to the right of column 0. -/
theorem simulate (pad : Pads s t o) (pos : 0 < o) (h : Solid t)
    (m : ∃ f, Marked s f) (b : ∃ f, Marked t f) (e : BM4.machine.Step u s) :
    ∃ v, Relation.TransGen BM4.machine.Step v t ∧ Pads u v o ∧ Solid v := by
  obtain ⟨d,live,rfl⟩ := e
  let n := s.length-1
  have := List.length_pos_iff.mpr live
  have len : s.length = n+1 := by omega
  have sz := pad.len
  cases z : (cell s n).height with
  | zero =>
    have g : grow s = s := by simp [grow,len,z]
    rw [BM4.expand,Function.iterate_fixed g]
    exact ⟨t.dropLast,.single ⟨0,List.length_pos_iff.mp (by omega),rfl⟩,pad.drop live,
      h.prefix (List.dropLast_prefix _)⟩
  | succ k =>
    obtain ⟨a,path,pre,p,eq⟩ := pad.expose_keep b len
    have la : a.length = o+n+1 := by rw [p.len,len,Nat.add_assoc]
    have ma := Pads.marks_on_path b path
    have high := eq.trans z
    have solid := h.expose pre la (pad.len.trans p.len.symm) (by omega)
    have root := p.addr n (by omega) k (by omega)
    have back := (m.choose_spec.back n (by omega) k (by omega)).1
    refine ⟨BM4.expand a d,Relation.TransGen.head' ⟨d,List.length_pos_iff.mp (by omega),rfl⟩ path,
      p.sync m.choose_spec len z high d,?_⟩
    exact solid.expand ma la high root (by omega) (by omega) d

end Googology.Y.One.Prime
