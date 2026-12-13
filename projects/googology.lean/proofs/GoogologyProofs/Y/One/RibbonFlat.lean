import GoogologyProofs.Y.One.RibbonStep

namespace Googology.Y.One.Ribbon
open Period

def lift (v : List ℕ) (d : ℕ) := v.map (· + d)

variable {v : List ℕ} {n : ℕ}

theorem positive (g : Flat.Standard v) : Positive v := by
  obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp g
  intro i h
  simp only [initial,List.getElem?_eq_getElem h,Zero.word_get,Option.getD_some]
  exact Zero.positive _ _ _

theorem lift_step (a : Positive v) (len : v.length = n+1)
    (h : ((initial v).col n).height = 1) (r : (initial v).roof n = 1) (k) :
    Positive (lift v k) ∧ ((initial (lift v k)).col n).height = 1 ∧
      (initial (lift v k)).roof n = 1 := by
  induction k with
  | zero => simpa [lift] using And.intro a (And.intro h r)
  | succ k ih =>
    let w := lift v k
    have eq : lift v (k+1) = push [] w := by simp [push,w,lift,Function.comp_def,Nat.add_assoc]
    rw [eq]
    have sz : w.length = n+1 := by simp [w,lift,len]
    let m := initial w
    let j := (m.col n).parent 0
    have ht : (m.col n).height = 1 := ih.2.1
    have l : j < n := m.backward n _ (by rw [ht];decide)
    have edge : m.parent n = some j := m.edge n 0 (by rw [ht];decide)
    have val (i) (b : i < w.length) : (initial (push [] w)).value i = m.value i + 1 := by
      simpa only [List.length_nil,Nat.zero_add] using value [] w b
    have q : (initial (push [] w)).parent n = some j := by
      rw [Layer.parent,val _ (by omega)]
      simpa only [List.length_nil,Nat.zero_add] using seek [] w ih.1 (i := n) (j := j) (by omega) _ edge
    have e := m.split_value n 0 (by rw [ht];decide)
    rw [show 0+1 = (m.col n).height from ht.symm,m.cap,show m.roof n = 1 from ih.2.2] at e
    change m.value n = 1 + m.value j at e
    obtain ⟨t,_,u⟩ := tip q (by rw [val n (by omega),val j (by omega),e,Nat.add_assoc])
    refine ⟨fun i b => ?_,t,u⟩
    simp [push] at b
    rw [val i b];omega

theorem translate (g : Flat.Standard v) (len : v.length = n+1)
    (b : 1 < (initial v).value n) (k : ℕ) (p : List ℕ) (d : ℕ) :
    instruction (p ++ lift v (k+1)) d = some (p ++ lift (Flat.instruction v d) (k+1)) := by
  have ht : ((initial v).col n).height = 1 ∧ (initial v).roof n = 1 := by
    obtain ⟨x,rfl⟩ := (Flat.generated_iff _).mp g
    rw [Zero.word_length] at len
    obtain ⟨c,r⟩ := flat_column x n (by omega)
    refine ⟨?_,r⟩
    have h := (BM4.below_seed_iff _ _).mp x.property n (by omega)
    have t := c.height
    by_contra no
    have z : ((initial (Zero.word x.val.val)).col n).height = 0 := by omega
    have f := (initial (Zero.word x.val.val)).cap n
    rw [z,r] at f
    change (initial (Zero.word x.val.val)).value n = 1 at f
    omega
  induction k generalizing p with
  | zero => exact Period.flat g len b p d
  | succ k ih =>
    obtain ⟨a,t,u⟩ := lift_step (positive g) len ht.1 ht.2 (k+1)
    have f := shifted a (n := n) (by simp [lift,len]) t u p d
    have q := ih []
    simp only [List.nil_append] at q
    rw [q,Option.map_some] at f
    simpa [push,lift,Function.comp_def,Nat.add_assoc] using f

theorem commute (g : Flat.Standard v) (len : v.length = n+1)
    (b : 1 < (initial v).value n) (k : ℕ) (p : List ℕ) (d : ℕ) :
    instruction (p ++ block k v) d = some (p ++ block k (Flat.instruction v d)) := by
  simpa only [List.append_assoc,lift,block] using translate g len b (k+2) (p ++ [k+2,k+5]) d

end Googology.Y.One.Ribbon
