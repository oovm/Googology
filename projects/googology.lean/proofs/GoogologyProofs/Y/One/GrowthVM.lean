import GoogologyProofs.Y.One.PrimeLimit

namespace Googology.Y.One.Growth
open Triangle

/-- Height is measured on the actual word passed to the next call. -/
def tall (b : ℕ) (x : Term) : Prop :=
  ∃ i, i < x.val.length ∧ b < ((initial x.val).col i).height

def wrap : ℕ → Term → Term
  | 0, x => x
  | k+1, x => raise (wrap k x)

@[simp] theorem wrap_length (k : ℕ) (x : Term) : (wrap k x).val.length = x.val.length := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Triangle.length (wrap k x).val).trans ih

theorem wrap_seed (k n : ℕ) : wrap k (One.seed n) = One.seed (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wrap,ih,raise_seed,Nat.add_assoc]

/-- In each of the first k layers, the graph is completely determined
by length. The values on the diagonal are not part of this observation. -/
def fixed : ℕ → Layer → ℕ → Prop
  | 0, _, _ => True
  | k+1, m, n => (∀ i, i < n → (m.col i).height = i ∧
      ∀ r, r < i → (m.col i).parent r = i-1) ∧ fixed k m.extract n

theorem shape (k : ℕ) (x : Term) (m : Layer)
    (h : m.climb = (initial (wrap k x).val).climb) :
    fixed k m x.val.length ∧ (Layer.extract^[k] m).climb = (initial x.val).climb := by
  induction k generalizing m with
  | zero => exact ⟨trivial,h⟩
  | succ k ih =>
    let w := wrap k x
    have a : m.extract = (initial (encode w.val)).extract := by
      unfold Layer.extract
      rw [h];rfl
    have recov := ih m.extract (by rw [a];exact recover_climb (legal w.property))
    rw [Function.iterate_succ_apply]
    refine ⟨⟨?_,recov.1⟩,recov.2⟩
    intro i l
    have ll : i < w.val.length := by simpa [w] using l
    have p := input (n := w.val.length-1) (legal w.property) (by omega)
    have eq : m.col i = (initial (encode w.val)).col i := congrArg Layer.Summit.tower (congrFun h i)
    rw [eq]
    exact ⟨p.height (by omega),fun _ r => p.parent (by omega) r⟩

/-- Select a prefix, then execute once. Both the selected call and
the entire returned word have k+1 fixed layers. -/
def machine (k : ℕ) (B : Term → ℕ) : VM Term ℕ where
  exec x d y := ∃ a b : Term, (wrap (k+1) a).val <+: x.val ∧
    program.exec (wrap (k+1) a) d y ∧ y = wrap (k+1) b ∧ tall (B x) y

def code (k : ℕ) (x : Term) := wrap (k+1) (raise x)

variable {x y : Term} {d : ℕ} (k : ℕ) (B : Term → ℕ)

theorem path (e : (machine k B).Step y x) : program.Steps y x := by
  obtain ⟨_,a,_,p,h,_⟩ := e
  rcases lift_path (x := wrap (k+1) a) (y := x) (reach_prefix (legal x.property) p) with rfl|l
  · exact .single ⟨_,h⟩
  · exact l.head ⟨_,h⟩

theorem output (e : (machine k B).Step y x) :
    fixed (k+1) (initial y.val) y.val.length ∧ B x + 1 < y.val.length := by
  obtain ⟨_,_,b,_,_,rfl,i,l,lt⟩ := e
  have g := (shape (k+1) b _ rfl).1
  rw [wrap_length] at l ⊢
  rw [(g.1 _ l).1] at lt
  exact ⟨g,by omega⟩

private theorem prefix_encode {u v : List ℕ} (p : u <+: v) : encode u <+: encode v := by
  obtain ⟨t,rfl⟩ := p
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc]
    apply ih.trans
    have h := Triangle.drop (u ++ t ++ [a])
    rw [List.dropLast_concat] at h
    exact h.symm ▸ List.dropLast_prefix _

private theorem wrap_prefix (p : x.val <+: y.val) : (wrap k x).val <+: (wrap k y).val := by
  induction k with
  | zero => exact p
  | succ _ ih => exact prefix_encode ih

private theorem wrap_exec (h : 1 < x.val.length) (one : Prime.Single x.val)
    (e : program.exec x d y) : program.exec (wrap k x) d (wrap k y) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    have len := wrap_length k x
    have s : Prime.Single (wrap k x).val := by
      cases k with
      | zero => exact one
      | succ j => exact Prime.raised _ (List.length_pos_iff.mp (by rw [wrap_length];omega))
    let n := x.val.length-1
    have l : (wrap k x).val.length = n+1 := by unfold n;omega
    have hi : 1 < (initial (wrap k x).val).value n := s.2 _ (by omega) (by omega)
    refine ⟨List.length_pos_iff.mp (by rw [wrap_length];omega),?_⟩
    change instruction (encode (wrap k x).val) d = some (encode (wrap k y).val)
    rw [Triangle.commute (legal (wrap k x).property) l hi,ih.2];rfl

private theorem large (x : Term) (h : 1 < x.val.length) (k : ℕ) :
    ∃ z, program.exec (raise x) k z ∧ k ≤ z.val.length := by
  let s := raise x
  let n := s.val.length-1
  have l : s.val.length = x.val.length := Triangle.length _
  have len : s.val.length = n+1 := by unfold n;omega
  have single := Prime.raised x (List.length_pos_iff.mp (by omega))
  have hi : 1 < (initial s.val).value n := single.2 _ (by omega) (by change n < s.val.length;omega)
  obtain ⟨o,e,lt⟩ := resolve_ok k (anchored (legal s.property) len) hi
  have out : raw.exec s.val k (emit n k o) := by
    refine ⟨single.1,?_⟩
    change (if (initial s.val).value n = 1 then _ else
      (resolve (initial s.val) n k).map _) = _
    rw [ite_eq_right hi.ne',e];rfl
  have u : k ≤ k*(n-o.root) := Nat.le_mul_of_pos_right k (by omega)
  exact ⟨⟨_,.next s.property ⟨k,out⟩⟩,out,by simp only [emit,List.length_map,List.length_range];omega⟩

/-- Every non-final instruction has a single implementation with an
arbitrarily tall output. The source code is independent of B. -/
theorem simulate {u : Term} (pfx : (code k x).val <+: u.val)
    (e : program.Step y x) (ne : y.val ≠ []) :
    ∃ v, (machine k B).Step v u ∧ (code k y).val <+: v.val := by
  have hx : 1 < x.val.length := by
    by_contra! low
    obtain ⟨d,live,step⟩ := e
    have pos := List.length_pos_iff.mpr live
    have unit := (legal x.property).2.resolve_left live
    rw [List.head?_eq_getElem?] at unit
    have eq : instruction x.val d = some x.val.dropLast := by
      simp [instruction,show x.val.length-1 = 0 by omega,unit]
    have f := Option.some.inj (step.symm.trans eq)
    apply ne
    rw [f,List.dropLast_eq_nil_iff];omega
  obtain ⟨d,_,s⟩ := raise_step e
  let j := d + (B u+2)
  obtain ⟨z,t,wide⟩ := large x hx j
  have p := branches (show d ≤ j by unfold j;omega) s t.2
  have len : (raise x).val.length = x.val.length := Triangle.length _
  have live := wrap_exec (k+1) (by omega : 1 < (raise x).val.length)
    (Prime.raised x (List.length_pos_iff.mp (by omega))) t
  refine ⟨wrap (k+1) z,⟨j,raise x,z,pfx,live,rfl,?_⟩,wrap_prefix (k+1) (x := raise y) (y := z) p⟩
  have a := (shape (k+1) z _ rfl).1
  have l : B u+1 < z.val.length := by unfold j at wide;omega
  refine ⟨B u+1,by rw [wrap_length];exact l,?_⟩
  rw [(a.1 _ l).1];omega

/-- The reverse simulation follows nonempty official paths. -/
def forget : (machine k B).Descent program.Steps where
  holds u x := u = x
  lower := by
    rintro u v _ rfl h
    exact ⟨v,path k B h,rfl⟩

open Ordinal

theorem restore {u : Term} (b : Acc (machine k B).Step u) (p : (code k x).val <+: u.val) :
    ∃ a : Acc program.Step x, a.rank ≤ 1 + b.rank := by
  induction b generalizing x with
  | intro s prev ih =>
    have b : Acc (machine k B).Step s := .intro s prev
    have lower (y : Term) (e : program.Step y x) :
        ∃ a : Acc program.Step y, a.rank < 1 + b.rank := by
      by_cases ne : y.val = []
      · have dead : ∀ z, ¬program.Step z y := by rintro z ⟨_,l,_⟩;exact l ne
        have a : Acc program.Step y := .intro _ fun z h => (dead z h).elim
        refine ⟨a,lt_of_le_of_lt (b := 0) ?_ (lt_of_lt_of_le zero_lt_one le_self_add)⟩
        rw [Acc.rank_eq]
        exact Ordinal.iSup_le fun z => (dead z.val z.property).elim
      obtain ⟨v,h,r⟩ := simulate k B p e ne
      obtain ⟨a,t⟩ := ih v h (x := y) r
      exact ⟨a,t.trans_lt (add_lt_add_right (b.rank_lt_of_rel h) _)⟩
    refine ⟨.intro x (fun y e => (lower y e).choose),?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun y => Order.succ_le_iff.mpr (lower y.val y.property).choose_spec

theorem terminates : (machine k B).Terminates ↔ program.Terminates := by
  constructor
  · exact fun wf => ⟨fun x => (restore k B (x := x) (wf.apply (code k x)) List.prefix_rfl).choose⟩
  · exact fun wf => ⟨fun x => (forget k B).accessible (wf.transGen.apply x) rfl⟩

theorem upper (wf : program.Terminates) (x : Term) :
    (machine k B).ordinalRank ((terminates k B).mpr wf) x ≤ One.rank wf x := by
  refine (machine k B).rank_le _ (One.rank wf) ?_ x
  exact fun _ _ e => (One.rank_lt wf).mpr (path_lt (path k B e))

theorem lower (wf : program.Terminates) (n : ℕ) :
    One.rank wf (One.seed n) ≤ 1 + (machine k B).ordinalRank ((terminates k B).mpr wf) (One.seed (n+1+(k+1))) := by
  have eq : code k (One.seed n) = One.seed (n+1+(k+1)) := by rw [code,raise_seed,wrap_seed]
  have p : (code k (One.seed n)).val <+: (One.seed (n+1+(k+1))).val := by rw [eq]
  exact (restore k B (x := One.seed n) (((terminates k B).mpr wf).apply _) p).choose_spec

/-- No restriction on how the finite threshold depends on the current state. -/
theorem limit (wf : program.Terminates) :
    (⨆ n, (machine k B).ordinalRank ((terminates k B).mpr wf) (One.seed n)) = One.limit wf := by
  let H := ⨆ n, (machine k B).ordinalRank ((terminates k B).mpr wf) (One.seed n)
  have l : One.limit wf ≤ 1 + H := by
    rw [One.limit_eq]
    exact Ordinal.iSup_le fun n => (lower k B wf n).trans
      (add_le_add_right (Ordinal.le_iSup _ (n+1+(k+1))) _)
  have big : ω ≤ H := by
    by_contra! lt
    obtain ⟨m,e⟩ := lt_omega0.mp lt
    rw [e,← Nat.cast_one (R := Ordinal),← Nat.cast_add] at l
    exact (natCast_lt_omega0 _).not_ge ((omega0_le_of_isSuccLimit (One.isLimit wf)).trans l)
  rw [one_add_of_omega0_le big] at l
  refine le_antisymm ?_ l
  rw [One.limit_eq]
  exact Ordinal.iSup_le fun n => (upper k B wf _).trans (Ordinal.le_iSup _ n)

end Googology.Y.One.Growth
