import GoogologyProofs.Y.One.GraftCopy

namespace Googology.Y.One.Graft
open BM4

variable {m t : Layer} {n k : ℕ}

theorem nonzero (hi : 2 < m.value n) (one : m.value 0 = 1)
    (u : 0 < (m.col n).height) (roof : m.roof n = 1) :
    0 < (m.col n).parent ((m.col n).height-1) := by
  let r := (m.col n).height-1
  have h : (m.col n).height = r+1 := by omega
  have g : r < (m.col n).height := by omega
  apply Nat.pos_of_ne_zero
  intro z
  have e : (m.col n).parent r = 0 := z
  have b := m.parent_height n r g
  rw [e] at b
  have a : (m.col 0).height = 0 := by
    unfold Layer.col
    rw [Layer.climb,Layer.stop one.le];rfl
  have l : r = 0 := by omega
  have eq := m.split_value n r g
  rw [← h,m.cap,roof,e,l] at eq
  change m.value n = 1 + m.value 0 at eq
  omega

theorem last (a : Pair k m t) (u : 0 < (m.col n).height)
    (lo : 0 < (m.col n).parent ((m.col n).height-1)) (d : ℕ) :
    let s := terminal m n d
    let v := terminal t (k+n) d
    v.root = k+s.root ∧ ∀ i, i < n+d*(n-s.root) → v.value (addr k i) = s.value i := by
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have hj : 0 < j := lo
  have lt : j < n := m.backward n _ (by omega)
  have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) lt
  have b := (a.summit n).2
  rw [positive k pos] at b
  have p : (t.col (k+n)).parent ((t.col (k+n)).height-1) = k+j := by
    rw [b.ht,b.par _ (by omega),positive _ lo]
  refine ⟨p,fun i hi => ?_⟩
  simp only [terminal,p]
  have same : Maps k (m.diagram n) (t.diagram (k+n)) (n+1) := by
    intro i h
    have le : addr k i ≤ k+i := by unfold addr;split <;> omega
    unfold Layer.diagram
    rw [read_tab h,read_tab (by omega)]
    exact (a.summit i).2
  have col : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have copy := expanded same (tab_length _ _) (tab_length _ _)
    (r := r) (by rw [col];omega) (by rw [col]) lo lt d
  apply read_eq copy _ hi
  intro i _
  have orig : origin (k+n) (k+j) (addr k i) = addr k (origin n j i) := by
    by_cases e : i = 0
    · subst i;simp [origin,pos,show 0 < k+n by omega]
    rw [positive _ (Nat.pos_of_ne_zero e),Offset.source,positive _ (by unfold origin;split <;> omega)]
  rw [orig];exact (a.summit _).1

variable {x y p : Prime.State}

theorem unit_roof {w : List ℕ} (h : Lift.FromSeed raw w) (l : w < [1,3]) :
    ∃ s, Chart s ∧ Zero.word s = w := by
  induction h with
  | start e => rw [show _ = [1,3] from e] at l;exact (lt_irrefl _ l).elim
  | @next v w h step ih =>
    obtain ⟨d,ne,e⟩ := step
    by_cases q : v = [1,3]
    · subst v
      rw [lifted_branch] at e
      exact ⟨_,taper_chart d,(taper_word d).trans (Option.some.inj e)⟩
    have le := (First.full_domain (First.asTerm ⟨v,h⟩)).mp h
    obtain ⟨s,c,rfl⟩ := ih (lt_of_le_of_ne le q)
    have live := (Zero.Native.nonempty _).mp ne
    rw [c.instruction_eq live] at e
    exact ⟨_,c.expand live d,Option.some.inj e⟩

theorem roof (l : word x < [1,3]) (i) (hi : i < (word x).length) :
    (initial (word x)).roof i = 1 := by
  obtain ⟨s,c,e⟩ := unit_roof ((First.full_domain x.val).mpr l.le) l
  change Zero.word s = word x at e
  rw [← e] at hi ⊢
  exact (c.column (by simpa using hi : i < s.length)).2

theorem second (l : word x < [1,3]) (hi : 1 < (word x).length) :
    (initial (word x)).value 1 = 2 := by
  have big := x.property.2 1 (by decide) hi
  have h := first x
  change 1 < (initial (word x)).value 1 at big
  generalize word x = w at *
  match w with
  | [] | [_] => simp at hi
  | a::b::w =>
    change a = 1 at h
    change 1 < b at big
    change b = 2
    subst a
    by_contra! ne
    have g : [1,3] ≤ 1::b::w := by
      rcases (show 3 ≤ b by omega).eq_or_lt with eq | lt
      · subst b
        cases w with
        | nil => exact le_rfl
        | cons => exact le_of_lt (List.Lex.cons (List.Lex.cons .nil))
      · exact le_of_lt (List.Lex.cons (.rel lt))
    exact l.not_ge g

end Googology.Y.One.Graft
