import GoogologyProofs.Y.One.CellReturn

namespace Googology.Y.One.SumRow
open BM4

/-- Insert one row below the old diagram and one column on its left.
The new bottom row reads the immediate predecessor. -/
structure Over (i : ℕ) (c b : Column) : Prop where
  ht : b.height = c.height+1
  base : b.parent 0 = i
  par : ∀ r, r < c.height → b.parent (r+1) = 1 + c.parent r

def Diagram (s t : Tape) (l : ℕ) :=
  ∀ i, i < l → Over i (cell s i) (cell t (1+i))

variable {s t : Tape} {n j r i l : ℕ}

theorem inserted (a : Diagram s t (n+1)) (z : (cell s n).height = r+1) (lt : j < n) :
    Diagram (BM4.insert s n j r) (BM4.insert t (1+n) (1+j) (r+1)) (n+(n-j)+1) := by
  intro i hi
  unfold BM4.insert
  simp only [Nat.add_sub_add_left]
  rw [read_tab hi,read_tab (by omega)]
  by_cases b : i < n
  · rw [ite_eq_left b,ite_eq_left (by omega)]
    exact a _ (by omega)
  rw [ite_eq_right b,ite_eq_right (show ¬ 1+i < 1+n by omega)]
  by_cases e : i = n
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have h := a n (by omega)
    have g := a j (by omega)
    refine ⟨by simp only [splice,g.ht];omega,by simpa [splice] using h.base,?_⟩
    intro k hk
    simp only [splice,Nat.add_lt_add_iff_right] at hk ⊢
    split
    · exact h.par _ (by omega)
    · exact g.par _ (by omega)
  rw [ite_eq_right e,ite_eq_right (by omega),show 1+i-(n-j) = 1+(i-(n-j)) by omega]
  have h := a (i-(n-j)) (by omega)
  refine ⟨h.ht,?_,fun k u => ?_⟩
  · simp only [shift,h.base,bump];split <;> omega
  · simp only [shift,h.par _ u,Offset.bump_eq]

theorem expanded (a : Diagram s t (n+1)) (len : s.length = n+1)
    (len' : t.length = 1+n+1) (z : (cell s n).height = r+1)
    (p : (cell s n).parent r = j) (lt : j < n) (d : ℕ) :
    Diagram (BM4.expand s d) (BM4.expand t d) (n+d*(n-j)) := by
  induction d generalizing s t n j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    intro i hi
    simpa only [BM4.expand,Function.iterate_zero_apply,cell,List.getElem?_dropLast,
      ite_eq_left (show i < s.length-1 by omega),ite_eq_left (show 1+i < t.length-1 by omega)]
      using a i (by omega)
  | succ d ih =>
    let w := n-j
    have b := a n (by omega)
    have z' := b.ht.trans (congrArg Nat.succ z)
    have p' := (b.par r (by omega)).trans (congrArg (1+·) p)
    have g : grow s = BM4.insert s n j r := by simp [grow,len,z,p]
    have f : grow t = BM4.insert t (1+n) (1+j) (r+1) := by simp [grow,len',z',p']
    have endCol : cell (grow s) (n+w) = shift j w (cell s n) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [w]
    have next : Diagram (grow s) (grow t) (n+w+1) := by
      rw [g,f]
      exact inserted a z lt
    have hz : (cell (grow s) (n+w)).height = r+1 := by rw [endCol];exact z
    have hp : (cell (grow s) (n+w)).parent r = n := by
      rw [endCol];simp [shift,p,bump,w,Nat.add_sub_of_le lt.le]
    have b' := ih next (by simp [g,BM4.insert,w]) (by simp [f,BM4.insert,w,Nat.add_assoc,Nat.add_sub_add_left]) hz hp (by omega)
    rw [show n+w-n = w by omega] at b'
    simp only [BM4.expand,Function.iterate_succ_apply,Nat.succ_mul]
    rw [show n+(d*(n-j)+(n-j)) = n+w+d*w by unfold w;omega]
    exact b'

theorem read {i : ℕ} {f g : ℕ → ℕ} (a : Diagram s t l)
    (v : ∀ i, i < l → g (1+i) = f i) (hi : i < l) (r : ℕ) :
    integrate t g (1+i) (r+1) = integrate s f i r := by
  have b := a i hi
  rw [integrate,integrate.eq_1 s f i r]
  by_cases u : r < (cell s i).height
  · rw [b.ht,b.par _ u]
    by_cases q : (cell s i).parent r < i
    · rw [dite_eq_left (by omega),dite_eq_left (by omega),
        read a v hi (r+1),read a v (q.trans hi) r]
    · rw [dite_eq_right (by omega),dite_eq_right (by omega),v i hi]
  · rw [dite_eq_right (by rw [b.ht];omega),dite_eq_right (by omega),v i hi]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem sum {f g : ℕ → ℕ} (a : Diagram s t l)
    (v : ∀ i, i < l → g (1+i) = f i) (hi : i < l) :
    integrate t g (1+i) 0 = integrate s f i 0 + integrate t g i 0 := by
  have b := a i hi
  rw [integrate,dite_eq_left ⟨by rw [b.ht];omega,by rw [b.base];omega⟩,b.base,read a v hi 0]

end Googology.Y.One.SumRow
