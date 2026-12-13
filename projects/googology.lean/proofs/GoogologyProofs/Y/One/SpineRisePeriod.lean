import GoogologyProofs.Y.One.SpineRiseStable

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p q u v w : Word} {tail : ℕ → Word} {i d c b : ℕ}

theorem copies_front (w : Word) (d : ℕ) : copies w (d+1) = w ++ copies w d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [copies_succ,ih,List.append_assoc,← copies_succ,ih]

private theorem at_prefix (sub : u <+: v) (lt : i < u.length) : v[i]? = u[i]? := by
  rw [List.prefix_iff_getElem?.mp sub _ lt,List.getElem?_eq_getElem lt]

theorem copies_period (p w : Word) (d i : ℕ) (start : p.length ≤ i)
    (stop : i+w.length < (p ++ copies w d).length) :
    (p ++ copies w d)[i]? = (p ++ copies w d)[i+w.length]? := by
  have sub : p ++ copies w d <+: p ++ copies w (d+1) :=
    ⟨w,by rw [copies_succ,List.append_assoc]⟩
  rw [← at_prefix sub stop,copies_front,
    List.getElem?_append_right start,List.getElem?_append_right (by omega : p.length ≤ i+w.length),
    List.getElem?_append_right (by omega : w.length ≤ i+w.length-p.length),
    show i+w.length-p.length-w.length = i-p.length by omega]

/-- A fixed prefix may be added or removed to adjust the phase.
Every stable prefix would then lie in one periodic word. -/
def PeriodicLimit (tail : ℕ → Word) : Prop :=
  ∃ p q w : Word, w ≠ [] ∧ ∀ u, StablePrefix tail u → ∃ d, p ++ u <+: q ++ copies w d

theorem StableRises.aperiodic (h : StableRises tail) : ¬PeriodicLimit tail := by
  rintro ⟨p,q,w,ne,period⟩
  obtain ⟨z,y,t,st,le,len,high⟩ := h.segment q.length w.length
  obtain ⟨d,pre⟩ := period _ st
  rw [← List.append_assoc] at pre
  let i := (p ++ z).length
  have start : q.length ≤ i := by simp [i];omega
  have stop : i+w.length < (p ++ z ++ y :: t).length := by simp [i];omega
  have same := copies_period q w d i start (stop.trans_le pre.length_le)
  rw [at_prefix pre (by omega : i < (p ++ z ++ y :: t).length),
    at_prefix pre stop] at same
  have pos := List.length_pos_iff.mpr ne
  have lt : w.length-1 < t.length := by omega
  have hi := high _ (List.getElem_mem lt)
  have eq : y = t[w.length-1] := by
    rw [show i = (p ++ z).length from rfl,
      List.getElem?_append_right le_rfl,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,Nat.sub_self,
      show w.length = (w.length-1)+1 from by omega,List.getElem?_cons_succ] at same
    simpa [Nat.sub_add_cancel pos, List.getElem?_eq_getElem lt] using same
  exact hi.ne eq

theorem FollowsStream.periodic (f : FollowsStream p tail w)
    (std : Standard w) (active : Active w) (plain : Plain w) : PeriodicLimit tail := by
  obtain ⟨q,d,t,pos,high,rfl⟩ := plain
  refine ⟨p,q,d :: t,by simp,fun u stable => ?_⟩
  let j := (p ++ u).length
  obtain ⟨m,hm⟩ := f j
  obtain ⟨k,hk⟩ := stable
  obtain ⟨s,e⟩ := hk (max m k) (le_max_right _ _)
  have pre : p ++ u <+: p ++ tail (max m k) := ⟨s,by rw [List.append_assoc,e]⟩
  have short := shorter_prefix pre (hm _ (le_max_left _ _))
    (by rw [length std active];exact Nat.le_add_left _ _)
  obtain ⟨_,exec,part,_⟩ := observed std active j
  have out := exec.2
  rw [plain_output pos high] at out
  obtain rfl := Option.some.inj out.symm
  exact ⟨j,short.trans part⟩

theorem StableRises.nonplain (h : StableRises tail) (f : FollowsStream p tail w)
    (std : Standard w) (active : Active w) : ¬Plain w :=
  fun plain => h.aperiodic (f.periodic std active plain)

end Googology.Y.One.Spine
