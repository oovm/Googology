import GoogologyProofs.BM4.Room
import GoogologyProofs.VM.Rank

namespace Googology.BM4
open Room

/-- A column has one backward link at each level below its height.
Indices are absolute. Row values are lengths of chains, not addresses. -/
structure Column where
  height : ℕ
  parent : ℕ → ℕ

def blank : Column := ⟨0, fun _ => 0⟩
abbrev Tape := List Column
def cell (s : Tape) (i : ℕ) : Column := s[i]?.getD blank
def tab (n : ℕ) (f : ℕ → Column) : Tape := List.ofFn fun i : Fin n => f i
@[simp] theorem tab_length (n f) : (tab n f).length = n := by simp [tab]
theorem read_tab {n i : ℕ} {f : ℕ → Column} (h : i < n) : cell (tab n f) i = f i := by
  simp [cell,tab,h]

def seed (h : ℕ) : Tape := [blank, ⟨h, fun _ => 0⟩]

def bump (j w p : ℕ) : ℕ := if p < j then p else p+w
def shift (j w : ℕ) (c : Column) : Column :=
  ⟨c.height, fun k => bump j w (c.parent k)⟩
def splice (k : ℕ) (root tip : Column) : Column :=
  ⟨max k root.height, fun l => if l < k then tip.parent l else root.parent l⟩

/-- Insert one copy, keeping the relocated call at the end for the
next iteration. Only the final drop commits a VM step. -/
def insert (s : Tape) (n j k : ℕ) : Tape :=
  let w := n-j
  tab (n+w+1) fun i =>
    if i < n then cell s i
    else if i = n then splice k (cell s j) (cell s n)
    else shift j w (cell s (i-w))

def grow (s : Tape) : Tape :=
  let n := s.length - 1
  let c := cell s n
  match c.height with
  | 0 => s
  | k+1 => insert s n (c.parent k) k

def expand (s : Tape) (i : ℕ) := (grow^[i] s).dropLast

def machine : VM Tape ℕ where
  exec s i t := s ≠ [] ∧ t = expand s i

structure Marked (s : Tape) (f : Clock) : Prop where
  inc : ∀ i j, i < j → j < s.length → f i < f j
  back : ∀ i, i < s.length → ∀ k, k < (cell s i).height →
    (cell s i).parent k < i ∧ link k (f ((cell s i).parent k)) (f i)

theorem seed_marked (h : ℕ) : ∃ f, Marked (seed h) f := by
  obtain ⟨a,b,lt,links⟩ := start
  refine ⟨fun i => if i = 0 then a else b, ?_, ?_⟩
  · intro i j ij hj
    change j < 2 at hj
    have : i = 0 := by omega
    subst i
    have : j = 1 := by omega
    subst j
    exact lt
  · intro i hi k hk
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (Nat.not_lt_zero k hk).elim
    · exact ⟨Nat.zero_lt_one, links k⟩

private theorem insert_marked {s : Tape} {f : Clock} {n j k : ℕ}
    (m : Marked s f) (len : s.length = n+1)
    (active : (cell s n).height = k+1) (atRoot : (cell s n).parent k = j) :
    ∃ u, Marked (insert s n j k) u ∧ u (n+(n-j)) = f n := by
  have hn : n < s.length := by omega
  obtain ⟨lt,edge⟩ := m.back n hn k (by omega)
  rw [atRoot] at lt edge
  obtain ⟨g,hg⟩ := move edge n f (fun i hi => m.inc i n hi hn)
  let w := n-j
  let u : Clock := fun i => if i < n then g i else f (i-w)
  have width : j+w = n := by omega
  have old (i : ℕ) (hi : i < n) : u i = g i := ite_eq_left hi
  have new (i : ℕ) (hi : n ≤ i) : u i = f (i-w) := ite_eq_right (by omega)
  have pin (i : ℕ) (hi : i < j) : u i = f i :=
    (old i (by omega)).trans (hg.pin i (by omega) (m.inc i j hi (by omega)))
  have remap (i : ℕ) : u (bump j w i) = f i := by
    unfold bump
    split
    · exact pin _ (by assumption)
    · rw [new _ (by omega), Nat.add_sub_cancel]
  have root : u n = f j := by rw [new _ le_rfl, show n-w = j by omega]
  refine ⟨u, ⟨?_,?_⟩, ?_⟩
  · intro i t it ht
    simp only [insert, tab_length] at ht
    by_cases small : t < n
    · rw [old _ (by omega), old _ small]
      exact hg.mono i t (by omega) small (m.inc i t it (by omega))
    rw [new t (by omega)]
    by_cases pre : i < n
    · rw [old _ pre]
      apply lt_of_lt_of_le (hg.small i pre)
      rcases (show j = t-w ∨ j < t-w by omega) with e | e
      · exact (congrArg f e).le
      · exact (m.inc _ _ e (by omega)).le
    · rw [new _ (by omega)]
      exact m.inc _ _ (by omega) (by omega)
  · intro i hi l hl
    simp only [insert, tab_length] at hi
    simp only [insert, read_tab hi] at hl ⊢
    by_cases pre : i < n
    · simp only [ite_eq_left pre] at hl ⊢
      obtain ⟨p,e⟩ := m.back i (by omega) l hl
      rw [old _ (p.trans pre), old _ pre]
      exact ⟨p,hg.edge _ _ (p.trans pre) pre l e⟩
    simp only [ite_eq_right pre] at hl ⊢
    by_cases eq : i = n
    · subst i
      simp only [ite_true, splice, root] at hl ⊢
      by_cases low : l < k
      · simp only [ite_eq_left low]
        obtain ⟨p,e⟩ := m.back n hn l (by omega)
        rw [old _ p]
        exact ⟨p,hg.port _ p l ⟨low,e⟩⟩
      · simp only [ite_eq_right low]
        obtain ⟨p,e⟩ := m.back j (by omega) l (by omega)
        rw [pin _ p]
        exact ⟨p.trans lt,e⟩
    · simp only [ite_eq_right eq, shift] at hl ⊢
      obtain ⟨p,e⟩ := m.back (i-w) (by omega) l hl
      change bump j w _ < i ∧ link _ (u (bump j w _)) (u i)
      rw [remap, new i (by omega)]
      refine ⟨?_,e⟩
      change bump j w ((cell s (i-w)).parent l) < i
      unfold bump
      split <;> omega
  · rw [new _ (by omega)]
    exact congrArg f (show n+(n-j)-w = n by omega)

theorem grow_marked {s : Tape} {f : Clock} (m : Marked s f) (live : s ≠ []) :
    ∃ u, Marked (grow s) u ∧ grow s ≠ [] ∧ u ((grow s).length-1) = f (s.length-1) := by
  let n := s.length - 1
  have len : s.length = n+1 := by have := List.length_pos_iff.mpr live; omega
  simp only [grow]
  cases e : (cell s (s.length - 1)).height with
  | zero => exact ⟨f,m,live,rfl⟩
  | succ k =>
    obtain ⟨u,mu,eq⟩ := insert_marked m len e rfl
    refine ⟨u,mu,List.length_pos_iff.mp ?_,?_⟩
    · simp [insert]
    · simpa only [insert, tab_length, Nat.add_sub_cancel] using eq

theorem smaller {s t : Tape} {f : Clock} (m : Marked s f) (e : machine.Step t s) :
    ∃ g, Marked t g ∧ ∀ i, i < t.length → g i < f (s.length-1) := by
  obtain ⟨i,live,rfl⟩ := e
  induction i generalizing s f with
  | zero =>
    refine ⟨f, ⟨?_,?_⟩,?_⟩
    · intro a b ab hb
      change b < s.dropLast.length at hb
      rw [List.length_dropLast] at hb
      exact m.inc a b ab (by omega)
    · intro a ha
      change a < s.dropLast.length at ha
      rw [List.length_dropLast] at ha
      have eq : cell (expand s 0) a = cell s a := by
        have hs : a < s.length := by omega
        simp [expand,cell,List.dropLast_eq_take,ha,hs]
      rw [eq]
      exact m.back a (by omega)
    · intro a ha
      change a < s.dropLast.length at ha
      rw [List.length_dropLast] at ha
      exact m.inc _ _ ha (by omega)
  | succ i ih =>
    obtain ⟨u,mu,ne,eq⟩ := grow_marked m live
    rw [expand, Function.iterate_succ_apply, ← eq]
    exact ih mu ne

theorem accessible {s : Tape} {f : Clock} (m : Marked s f) : Acc machine.Step s := by
  suffices ∀ b : O, ∀ t g, Marked t g → (∀ i, i < t.length → g i < b) →
      Acc machine.Step t by
    exact .intro _ fun _ e => by
      obtain ⟨g,mg,small⟩ := smaller m e
      exact this _ _ g mg small
  intro b
  induction b using (wellFounded_lt : WellFounded ((· < ·) : O → O → Prop)).induction with
  | h b ih =>
    intro t g mt small
    refine .intro _ fun r e => ?_
    obtain ⟨v,mv,l⟩ := smaller mt e
    have len := List.length_pos_iff.mpr e.choose_spec.1
    exact ih _ (small (t.length-1) (by omega)) r v mv l

end Googology.BM4
