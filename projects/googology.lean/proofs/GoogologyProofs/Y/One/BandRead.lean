import GoogologyProofs.Y.One.BandShape

namespace Googology.Y.One.Band
open BM4 Ladder Tower

variable {p : List ℕ} {k n : ℕ}

def result (p : List ℕ) (k n d : ℕ) :=
  terminal (input p k n) (p.length+(n+2)) d

theorem run (ctx : Context k p) (hw : Sequence.Legal (p ++ block k (n+1))) (d) :
    resolve (input p k n) (p.length+(n+2)) d = some (result p k n d) ∧
    (result p k n d).root = p.length ∧
    Correct (input p k n) (p.length+(n+2)) d (result p k n d) := by
  obtain ⟨fan,c⟩ := shape ctx hw
  have t := fan.2 (n+2) (by omega) le_rfl
  rw [Layer.diagram,read_tab (by omega)] at t
  have h := c (n+2) le_rfl
  rw [ite_eq_right (by omega)] at h
  have a : Anchored (input p k n) (p.length+(n+2)) := anchored hw (by rw [List.length_append,size];omega)
  have b : 0 < ((input p k n).col (p.length+(n+2))).height := by rw [t.1];decide
  rw [resolve,dite_eq_left b,ite_eq_left h]
  exact ⟨rfl,by simp [result,terminal,t.1,t.2 1 (by decide)],terminal_correct a b h⟩

theorem read (ctx : Context k p) (hw : Sequence.Legal (p ++ block k (n+1)))
    (d b i : ℕ) (l : b ≤ d) (hi : i < n+2) :
    (result p k n d).value (p.length+b*(n+2)+i) = (block (k+b) n)[i]?.getD 1 := by
  let j := p.length
  let w := n+2
  let m := input p k n
  let s := BM4.expand (m.diagram (j+w)) d
  let f := fun x => m.roof (origin (j+w) j x)
  obtain ⟨_,root,ok⟩ := run ctx hw d
  obtain ⟨fan,c⟩ := shape ctx hw
  have val (x) : (result p k n d).value x = integrate s f x 0 := by
    change integrate s (fun a => m.roof (origin (j+w) (result p k n d).root a)) x 0 = _
    rw [root]
  have caps (b i) (u : i < w) : f (j+(b+1)*w+i) = if i = 1 then 2 else 1 := by
    have o : origin (j+w) j (j+(b+1)*w+i) = j+i := by
      rw [origin,Nat.succ_mul,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        show j+(b*w+w)+i-(j+w) = i+b*w by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u]
    unfold f;rw [o];exact c i u.le
  have headCap (b) : f (j+(b+1)*w) = 1 := caps b 0 (by unfold w;omega)
  have heads (b) (l : b ≤ d) : integrate s f (j+b*w) 0 = k+b+2 := by
    induction b with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero,← val,ok.before _ (by unfold j;omega)]
      exact digit p k n 0 (by omega)
    | succ b ih =>
      obtain ⟨ht,par,_⟩ := copied (j := j) (w := w) (tab_length _ _) (by unfold w;omega) fan d b l
      change (cell s (j+(b+1)*w)).height = 1 at ht
      change (cell s (j+(b+1)*w)).parent 0 = j+b*w at par
      have lt : j+b*w < j+(b+1)*w := by rw [Nat.succ_mul];unfold w;omega
      rw [integrate,dite_eq_left ⟨by omega,by rw [par];exact lt⟩,par,ih (by omega),
        integrate,dite_eq_right (by intro t;omega),headCap b]
      omega
  rw [at_pos hi]
  cases b with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,ok.before _ (by omega),digit p k n i hi.le]
  | succ b =>
    let z := j+(b+1)*w
    change (result p k n d).value (z+i) = _
    rw [val]
    by_cases a : i = 0
    · subst i;exact heads _ l
    obtain ⟨ht,_,u⟩ := copied (j := j) (w := w) (tab_length _ _) (by unfold w;omega) fan d b l
    obtain ⟨height,par⟩ := u i (by omega) hi
    change (cell s z).height = 1 at ht
    change (cell s (z+i)).height = 2 at height
    change ∀ r, r < 2 → (cell s (z+i)).parent r = z at par
    have e := par 0 (by decide)
    have g := par 1 (by decide)
    rw [integrate,dite_eq_left (by constructor <;> omega),e,heads _ l,
      show 0+1 = (1 : ℕ) by rfl,integrate,dite_eq_left (by constructor <;> omega),g,
      integrate,dite_eq_right (by intro t;omega),integrate,dite_eq_right (by intro t;omega),
      caps b i hi,headCap b,ite_eq_right a]
    split_ifs <;> omega

end Googology.Y.One.Band
