import GoogologyProofs.Y.One.SpineScore

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p t w : Word} {a b j n : ℕ}

/-- At the last position a nearest smaller entry exactly one unit below
the final value makes the output periodic from that entry onwards. -/
def Plain (w : Word) : Prop :=
  ∃ (p : Word) (a : ℕ) (t : Word), 0 < a ∧ (∀ x ∈ t, a < x) ∧
    w = p ++ (a :: t) ++ [a+1]

theorem seek_at (l : j < n) (h : (initial w).value j = a) (pos : 0 < a)
    (high : ∀ i, j < i → i < n → a < (initial w).value i) :
    (initial w).seek n (a+1) = some j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have u : (initial w).prior (n+1) = n := rfl
    rw [Layer.seek,u,dite_eq_left (by omega)]
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|lt
    · rw [h,ite_eq_left (by omega)]
    · have gt := high _ lt (Nat.lt_succ_self _)
      rw [ite_eq_right (by omega)]
      exact ih lt fun i g k => high i g (by omega)

theorem wrap_list (v : Word) (f : ℕ → ℕ) (l : j < n)
    (h : ∀ i, j ≤ i → i < n → f i = v[i-j]?.getD 1)
    (len : v.length = n-j) (d : ℕ) :
    (List.range (n+d*(n-j))).map (fun i => f (origin n j i)) =
      (List.range n).map f ++ List.flatten (List.replicate d v) := by
  induction d with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,List.replicate_zero,List.flatten_nil,List.append_nil]
    exact List.map_congr_left fun i e => by rw [origin,ite_eq_left (List.mem_range.mp e)]
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,ih,
      List.replicate_succ',List.flatten_append,List.flatten_singleton,List.append_assoc]
    congr 2
    apply List.ext_getElem
    · simp [len]
    intro i hi hv
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    have u : i < n-j := by omega
    have e : origin n j (n+d*(n-j)+i) = j+i := by
      rw [origin,ite_eq_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,
        Nat.mul_comm d,Nat.mul_add_mod,Nat.mod_eq_of_lt u]
    rw [e,h _ (by omega) (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hv]
    rfl

theorem plain_output (pos : 0 < a) (high : ∀ x ∈ t, a < x) (p : Word) (d : ℕ) :
    instruction (p ++ (a :: t) ++ [a+1]) d = some (p ++ copies (a :: t) d) := by
  let v := a :: t
  let u := p ++ v
  let w := u ++ [a+1]
  let n := u.length
  let j := p.length
  let m := initial w
  have len : v.length = n-j := by simp [n,j,u]
  have l : j < n := by simp [j,n,u,v]
  have within (i : ℕ) (g : i < n) : m.value i = u[i] :=
    by simp [m,w,initial,List.getElem?_append_left g,List.getElem?_eq_getElem g]
  have get (i : ℕ) (lo : j ≤ i) (hi : i < n) : m.value i = v[i-j]?.getD 1 := by
    rw [within i hi]
    simp [u,j,List.getElem_append_right lo,List.getElem?_eq_getElem (show i-j < v.length by omega)]
  have base : m.value j = a := by rw [get _ le_rfl l,Nat.sub_self];rfl
  have tip : m.value n = a+1 := by simp [w,m,n,initial]
  have above (i : ℕ) (lo : j < i) (hi : i < n) : a < m.value i := by
    rw [get i lo.le hi,show i-j = (i-j-1)+1 by omega,List.getElem?_cons_succ]
    have k : i-j-1 < t.length := by have : v.length = t.length+1 := rfl;omega
    rw [List.getElem?_eq_getElem k,Option.getD_some]
    exact high _ (List.getElem_mem _)
  have e : m.parent n = some j := by
    rw [Layer.parent,tip]
    exact seek_at l base pos above
  obtain ⟨ht,ref,roof⟩ := Period.tip e (by rw [base,tip,Nat.add_comm])
  have out := Period.output (v := w) (n := n) (by simp [w,n]) ht ref roof d
  rw [wrap_list v m.value l get len] at out
  have old : (List.range n).map m.value = u := by
    apply List.ext_getElem
    · simp [n]
    intro i _ hi
    rw [List.getElem_map,List.getElem_range,within i hi]
  have rep : u ++ (List.replicate d v).flatten = p ++ copies v d := by
    clear out
    induction d with
    | zero => simp [u,copies]
    | succ d ih =>
      rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,
        ← List.append_assoc,ih,List.append_assoc,copies_succ]
  rw [old,rep] at out
  exact out

end Googology.Y.One.Spine
