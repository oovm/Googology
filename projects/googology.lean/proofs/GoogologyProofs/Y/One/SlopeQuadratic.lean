import GoogologyProofs.Y.One.SlopeFixed

noncomputable section
namespace Googology.Y.One.Slope
open Nest Pitch Triangle Ordinal

abbrev quad (d : ℕ) := Cascade.branch 2 0 d
abbrev term (d : ℕ) := Cascade.node 2 0 d
abbrev digit (d : ℕ) := Cascade.entry 2 d

theorem increment (d) : digit (d+1) = digit d + (d+3) := by
  have a (i) : Cascade.entry 1 i = i+2 := by
    induction i with
    | zero => rw [Cascade.start];decide
    | succ i ih => rw [Cascade.entry,Cascade.entry,ih];omega
  change Cascade.entry (1+1) (d+1) = Cascade.entry (1+1) d + (d+3)
  rw [Cascade.entry,a];omega

theorem start (d) : 4 ≤ digit d := by
  induction d with
  | zero => rw [digit,Cascade.start];decide
  | succ d ih => rw [increment];omega

theorem last (d) : ∃ p : Word, quad d = p ++ [digit d] := by
  cases d with
  | zero => exact ⟨[1,3,2,5],by rw [digit,Cascade.start];rfl⟩
  | succ d => exact ⟨quad d,Cascade.next 2 0 d⟩

theorem adjacent (p : Word) (a b : ℕ) (pos : 0 < a) (lt : a < b) (t : Word) :
    (initial (p ++ [a] ++ [b] ++ t)).next.value (p ++ [a]).length = b-a := by
  let m := initial (p ++ [a] ++ [b] ++ t)
  have x : m.value p.length = a := by simp [m,initial,List.append_assoc]
  have y : m.value (p.length+1) = b := by
    rw [show p.length+1 = (p ++ [a]).length by simp]
    simp only [m,initial,List.append_assoc (p ++ [a]),List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have f : m.parent (p.length+1) = some p.length := by
    have e : m.prior (p.length+1) = p.length := rfl
    rw [Layer.parent,Layer.seek,e,dite_eq_left (by omega),x,y,ite_eq_left ⟨pos,lt⟩]
  rw [List.length_append,List.length_singleton]
  change m.next.value (p.length+1) = _
  simp only [Layer.next,f,x,y]

def line (d r : ℕ) := quad d ++ chunks [digit (d+1)] (d+3) r

theorem linear (d r) : line d r = quad d ++
    (List.range (r+1)).map (fun i => digit (d+1)+i*(d+3)) := by
  unfold line
  congr 1
  induction r with
  | zero => simp [chunks]
  | succ r ih =>
    rw [chunks,ih]
    conv => rhs;rw [List.range_succ,List.map_append]
    rfl

theorem expand (d r) : instruction (quad (d+2)) r = some (line d r) := by
  have t : quad (d+2) = quad d ++ strip (digit (d+1)) (d+3) [] ++ [digit (d+1)+(d+3)+1] := by
    rw [show quad (d+2) = quad (d+1) ++ [digit (d+2)] from Cascade.next 2 0 (d+1),
      show quad (d+1) = quad d ++ [digit (d+1)] from Cascade.next 2 0 d,
      show digit (d+2) = digit (d+1)+(d+3)+1 by rw [increment (d+1)];omega];rfl
  have hw : Sequence.Legal (quad (d+2)) := legal (term (d+2)).property
  rw [t] at hw ⊢
  have b := start d
  have c := start (d+1)
  refine step (z := digit (d+1)) (a := d+3) (w := []) (p := quad d)
    (by omega) (by omega) (Scope.positive (Scope.nil 0)) ?_ hw r
  obtain ⟨p,e⟩ := last d
  rw [e]
  have l : digit d < digit (d+1) := by rw [increment];omega
  exact (adjacent p _ _ (by omega : 0 < digit d) l [digit (d+1)+(d+3)+1]).trans
    (by rw [increment];omega)

theorem execute (d r) : raw.exec (quad (d+2)) r (line d r) := by
  refine ⟨?_,expand d r⟩
  rw [quad,Cascade.next];simp

def point (d r : ℕ) : Term := ⟨_,.next (term (d+2)).property ⟨r,execute d r⟩⟩

theorem above (d r) : (term (d+1)).val ≤ (point d r).val := by
  change quad (d+1) ≤ line d r
  induction r with
  | zero => exact le_of_eq (Cascade.next 2 0 d)
  | succ r ih =>
    apply ih.trans
    rw [line,line,chunks,← List.append_assoc]
    apply le_of_lt
    induction quad d ++ chunks [digit (d+1)] (d+3) r with
    | nil => exact List.Lex.nil
    | cons _ _ g => exact List.Lex.cons g

theorem cofinal_lines (f : ℕ → ℕ) : Acc program.Step (Ray.node 2 1) ↔
    ∀ d, Acc program.Step (point d (f d)) := by
  refine ⟨fun a d => (a.inv ⟨_,Cascade.step 2 0 (d+2)⟩).inv ⟨f d,execute d (f d)⟩,?_⟩
  intro g
  refine (Cascade.criterion 2 0).mpr (fun d => ?_)
  have e := lt_of_lt_of_le (Cascade.rising 2 0 (d+1)) (above (d+1) (f (d+1)))
  exact accessible_of_path (by rw [paths];exact e) (g (d+1))

theorem envelope (f : ℕ → ℕ) (a : Acc program.Step (Ray.node 2 1)) :
    before a = ⨆ d, before ((cofinal_lines f).mp a d) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (Cascade.step 2 0 d)
    exact (Offset.rank_lt _ ((cofinal_lines f).mp a d)
      (lt_of_lt_of_le (Cascade.rising 2 0 d) (above d (f d)))).trans_le
        (Ordinal.le_iSup (fun i => before ((cofinal_lines f).mp a i)) d)
  · refine Ordinal.iSup_le fun d => (Offset.rank_lt _ a ?_).le
    exact lt_trans (One.sound (show program.Step (point d (f d)) (term (d+2)) from
      ⟨f d,execute d (f d)⟩)) (One.sound ⟨_,Cascade.step 2 0 (d+2)⟩)

end Googology.Y.One.Slope
