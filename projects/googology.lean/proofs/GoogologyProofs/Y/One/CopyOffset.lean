import GoogologyProofs.Y.One.Offset

namespace Googology.Y.One.Offset
open BM4

variable {k n j r : ℕ} {s t : Tape}

theorem bump_eq (k j w p : ℕ) : bump (k+j) w (k+p) = k + bump j w p := by
  simp [bump,Nat.add_assoc];split <;> rfl

theorem shifted {c b : Column} (h : Moved k c b) (j w : ℕ) :
    Moved k (shift j w c) (shift (k+j) w b) := by
  refine ⟨h.ht,fun i u => ?_⟩
  simp only [shift,h.par _ u,bump_eq]

theorem copied {c b x y : Column} (hl : Moved k c b) (hr : Moved k x y)
    (z : x.height = r+1) : Moved k (splice r c x) (splice r b y) := by
  refine ⟨by simp [splice,hl.ht],fun i hi => ?_⟩
  simp only [splice] at hi ⊢
  split
  · exact hr.par _ (by omega)
  · exact hl.par _ (by omega)

/-- A copy acts locally on each pair of columns. The final column
must agree on every active row, but the root may have extra links. -/
structure CopyLaw (k : ℕ) (R : Column → Column → Prop) : Prop where
  active : ∀ {c b : Column}, R c b → 0 < c.height → Moved k c b
  relocate : ∀ {c b : Column}, R c b → ∀ j w, R (shift j w c) (shift (k+j) w b)
  join : ∀ {c b x y : Column} {r}, R c b → R x y → x.height = r+1 →
    R (splice r c x) (splice r b y)

def Paired (R : Column → Column → Prop) (k : ℕ) (s t : Tape) (n : ℕ) :=
  ∀ i, i < n → R (cell s i) (cell t (k+i))

namespace CopyLaw
variable {R : Column → Column → Prop} (law : CopyLaw k R)
include law

theorem inserted (a : Paired R k s t (n+1)) (z : (cell s n).height = r+1)
    (lt : j < n) :
    Paired R k (BM4.insert s n j r) (BM4.insert t (k+n) (k+j) r) (n+(n-j)+1) := by
  intro i hi
  unfold BM4.insert
  simp only [Nat.add_sub_add_left]
  rw [read_tab hi,read_tab (by omega)]
  by_cases b : i < n
  · rw [ite_eq_left b,ite_eq_left (by omega)]
    exact a _ (by omega)
  rw [ite_eq_right b,ite_eq_right (show ¬ k+i < k+n by omega)]
  by_cases e : i = n
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact law.join (a _ (by omega)) (a _ (by omega)) z
  rw [ite_eq_right e,ite_eq_right (by omega),show k+i-(n-j) = k+(i-(n-j)) by omega]
  exact law.relocate (a _ (by omega)) _ _

theorem expanded (a : Paired R k s t (n+1)) (l : s.length = n+1)
    (l' : t.length = k+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lt : j < n) (d : ℕ) :
    Paired R k (BM4.expand s d) (BM4.expand t d) (n+d*(n-j)) := by
  induction d generalizing s t n j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    intro i hi
    have h := a i (by omega)
    simpa only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
      ite_eq_left (show i < s.length-1 by omega),ite_eq_left (show k+i < t.length-1 by omega)] using h
  | succ d ih =>
    let w := n-j
    have b := law.active (a n (by omega)) (by omega)
    have z' := b.ht.trans z
    have p' := (b.par r (by omega)).trans (congrArg (k+·) p)
    have g : grow s = BM4.insert s n j r := by simp [grow,l,z,p]
    have f : grow t = BM4.insert t (k+n) (k+j) r := by simp [grow,l',z',p']
    have endCol : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have next : Paired R k (grow s) (grow t) (n+w+1) := by
      rw [g,f]
      exact law.inserted a z lt
    have hz : (cell (grow s) (n+w)).height = r+1 := by rw [endCol];exact z
    have hp : (cell (grow s) (n+w)).parent r = n := by
      rw [endCol];simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    have b' := ih next (by simp [g,BM4.insert,w]) (by simp [f,BM4.insert,w,Nat.add_assoc,Nat.add_sub_add_left]) hz hp (by omega)
    rw [show n+w-n = w by omega] at b'
    simp only [BM4.expand,Function.iterate_succ_apply,Nat.succ_mul]
    rw [show n+(d*(n-j)+(n-j)) = n+w+d*w by unfold w;omega]
    exact b'

end CopyLaw

abbrev Columns (k : ℕ) := Paired (Moved k) k

theorem moveLaw (k : ℕ) : CopyLaw k (Moved k) :=
  ⟨fun h _ => h,shifted,copied⟩

theorem expanded (a : Columns k s t (n+1)) (l : s.length = n+1)
    (l' : t.length = k+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lt : j < n) (d : ℕ) :
    Columns k (BM4.expand s d) (BM4.expand t d) (n+d*(n-j)) := by
  exact (moveLaw k).expanded a l l' z p lt d

theorem read_eq {f g : ℕ → ℕ} (a : Columns k s t n)
    (v : ∀ i, i < n → g (k+i) = f i) {i} (hi : i < n) (r) :
    integrate t g (k+i) r = integrate s f i r := by
  have b := a i hi
  rw [integrate,integrate.eq_1 s f i r]
  by_cases u : r < (cell s i).height
  · rw [b.ht,b.par _ u]
    by_cases l : (cell s i).parent r < i
    · rw [dite_eq_left (by omega),dite_eq_left (by omega),
        read_eq a v hi (r+1),read_eq a v (l.trans hi) r]
    · rw [dite_eq_right (by omega),dite_eq_right (by omega),v i hi]
  · rw [dite_eq_right (by rw [b.ht];omega),dite_eq_right (by omega),v i hi]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end Googology.Y.One.Offset
