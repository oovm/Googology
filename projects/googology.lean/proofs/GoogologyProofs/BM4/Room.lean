import Mathlib.SetTheory.Ordinal.Veblen

/-! Finite observations of ordinal clocks. An observation records ordering,
internal links and a finite number of input ports at the right boundary. -/
noncomputable section
namespace Googology.BM4.Room
abbrev O := Ordinal.{0}
abbrev End := WithTop O
abbrev Clock := ℕ → O
abbrev Links := ℕ → O → O → Prop
abbrev Ports := ℕ → O → Prop

structure Fits (n : ℕ) (f g : Clock) (a : O) (r : Links) (p q : Ports) : Prop where
  small : ∀ i, i < n → g i < a
  pin : ∀ i, i < n → f i < a → g i = f i
  mono : ∀ i j, i < n → j < n → f i < f j → g i < g j
  edge : ∀ i j, i < n → j < n → ∀ k, r k (f i) (f j) → r k (g i) (g j)
  port : ∀ i, i < n → ∀ k, p k (f i) → q k (g i)

def RoomFor (b : End) (a : O) (r : Links) (p q : Ports) :=
  ∀ n (f : Clock), (∀ i, i < n → ↑(f i) < b) → ∃ g, Fits n f g a r p q

local instance : WellFoundedRelation End := ⟨(· < ·), wellFounded_lt⟩

private def build (b : End) (k : ℕ) (a : O) : Prop :=
  ↑a < b ∧ RoomFor b a
    (fun l x y => ∃ _ : (↑y : End) < b, build y l x)
    (fun l x => ∃ _ : l < k, build b l x)
    (fun l x => ∃ _ : (↑a : End) < b, build a l x)
termination_by (b, k)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (by assumption) | exact Prod.Lex.right _ (by assumption)

def link (k : ℕ) (x y : O) := build y k x
private def inlet (b : End) (k l : ℕ) (x : O) := l < k ∧ build b l x

private theorem unfold_build (b : End) (k : ℕ) (a : O) :
    build b k a ↔ ↑a < b ∧ RoomFor b a link (inlet b k) (fun l x => link l x a) := by
  rw [build]
  simp only [exists_prop]
  constructor
  · rintro ⟨lt, h⟩
    refine ⟨lt, fun n f hf => ?_⟩
    obtain ⟨g, w⟩ := h n f hf
    exact ⟨g, w.small, w.pin, w.mono, fun i j hi hj l e =>
      (w.edge i j hi hj l ⟨hf j hj, e⟩).2, fun i hi l e => (w.port i hi l e).2⟩
  · rintro ⟨lt, h⟩
    refine ⟨lt, fun n f hf => ?_⟩
    obtain ⟨g, w⟩ := h n f hf
    exact ⟨g, w.small, w.pin, w.mono, fun i j hi hj l e =>
      ⟨lt_trans (WithTop.coe_lt_coe.mpr (w.small j hj)) lt, w.edge i j hi hj l e.2⟩,
      fun i hi l e => ⟨lt, w.port i hi l e⟩⟩

theorem move {k : ℕ} {a b : O} (h : link k a b) (n : ℕ) (f : Clock)
    (hf : ∀ i, i < n → f i < b) :
    ∃ g, Fits n f g a link (fun l x => l < k ∧ link l x b) (fun l x => link l x a) :=
  ((unfold_build b k a).mp h).2 n f (fun i hi => WithTop.coe_lt_coe.mpr (hf i hi))

private abbrev sky (k : ℕ) (x : O) := build ⊤ k x

/- A packet contains only natural-number relations and bounded constants.
Thus there is a set of packets at each stage, even though clocks range over
all small ordinals. -/
private abbrev Packet (u : O) :=
  ℕ × (ℕ → Set.Iic u) × (ℕ → ℕ → Prop) × (ℕ → ℕ → ℕ → Prop) × (ℕ → ℕ → Prop)

private def realizes {u : O} (d : Packet u) (f : Clock) :=
  (∀ i, i < d.1 → (d.2.1 i).val < u → f i = (d.2.1 i).val) ∧
  (∀ i j, i < d.1 → j < d.1 → d.2.2.1 i j → f i < f j) ∧
  (∀ i j, i < d.1 → j < d.1 → ∀ k, d.2.2.2.1 i j k → link k (f i) (f j)) ∧
  (∀ i, i < d.1 → ∀ k, d.2.2.2.2 i k → sky k (f i))

private def sample {u : O} (d : Packet u) : Clock := by
  classical
  exact if h : ∃ f, realizes d f then h.choose else fun _ => 0

private def widen (u : O) : O :=
  Order.succ (max u (⨆ d : Packet u, ⨆ i, sample d i))

private theorem rises (u : O) : u < widen u :=
  lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)

private def stage : ℕ → O := fun i => widen^[i] 0
private def cap : O := ⨆ i, stage i

private theorem closure : RoomFor ⊤ cap link sky sky := by
  classical
  intro n f _
  have inc : StrictMono stage := strictMono_nat_of_lt_succ fun i => by
    simpa [stage, Function.iterate_succ_apply'] using rises (stage i)
  have bound (m : ℕ) : ∃ j, ∀ i, i < m → f i < cap → f i < stage j := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨j, hj⟩ := ih
      by_cases sm : f m < cap
      · obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp sm
        refine ⟨max j k, ?_⟩
        intro i hi hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
        · exact (hj i l hl).trans_le (inc.monotone (le_max_left _ _))
        · exact hk.trans_le (inc.monotone (le_max_right _ _))
      · refine ⟨j, ?_⟩
        intro i hi hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
        · exact hj i l hl
        · exact (sm hl).elim
  obtain ⟨j, hj⟩ := bound n
  let d : Packet (stage j) := (n, (fun i => ⟨min (f i) (stage j), min_le_right (f i) (stage j)⟩),
    (fun i l => f i < f l), (fun i l k => link k (f i) (f l)), fun i k => sky k (f i))
  have ok : realizes d f := by
    refine ⟨?_, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
    intro i _ h
    change min (f i) (stage j) < stage j at h
    exact (min_eq_left (lt_of_not_ge (fun le => h.ne (min_eq_right le))).le).symm
  have sat : realizes d (sample d) := by
    unfold sample
    rw [dite_eq_left (show ∃ g, realizes d g from ⟨f, ok⟩)]
    exact Exists.choose_spec _
  refine ⟨sample d, ?_, ?_, sat.2.1, sat.2.2.1, sat.2.2.2⟩
  · intro i _
    have lt : sample d i < widen (stage j) := by
      apply lt_of_le_of_lt _ (Order.lt_succ _)
      apply le_trans _ (le_max_right _ _)
      exact (Ordinal.le_iSup (sample d) i).trans (Ordinal.le_iSup (fun d : Packet (stage j) =>
        ⨆ i, sample d i) d)
    have eq : widen (stage j) = stage (j+1) := (Function.iterate_succ_apply' _ _ _).symm
    exact lt.trans_le (eq.le.trans (Ordinal.le_iSup stage _))
  · intro i hi l
    have e : (d.2.1 i).val = f i := min_eq_left (hj i hi l).le
    exact (sat.1 i hi (e.trans_lt (hj i hi l))).trans e

private theorem agree (k : ℕ) (x : O) (hx : x < cap) :
    sky k x ↔ link k x cap := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    rw [sky, link, unfold_build, unfold_build]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨WithTop.coe_lt_coe.mpr hx, fun n f hf => ?_⟩
      obtain ⟨g,w⟩ := h n f (fun _ _ => WithTop.coe_lt_top _)
      exact ⟨g,w.small,w.pin,w.mono,w.edge,fun i hi l e => w.port i hi l
        ⟨e.1, (ih l e.1 _ (WithTop.coe_lt_coe.mp (hf i hi))).mpr e.2⟩⟩
    · rintro ⟨_, h⟩
      refine ⟨WithTop.coe_lt_top _, fun n f hf => ?_⟩
      obtain ⟨g,u⟩ := closure n f hf
      obtain ⟨v,w⟩ := h n g (fun i hi => WithTop.coe_lt_coe.mpr (u.small i hi))
      exact ⟨v,w.small,fun i hi l => (w.pin i hi (by rw [u.pin i hi (l.trans hx)]; exact l)).trans
        (u.pin i hi (l.trans hx)),fun i j a b e => w.mono i j a b (u.mono i j a b e),
        fun i j a b l e => w.edge i j a b l (u.edge i j a b l e),
        fun i hi l e => w.port i hi l ⟨e.1,(ih l e.1 _ (u.small i hi)).mp (u.port i hi l e.2)⟩⟩

theorem start : ∃ a b : O, a < b ∧ ∀ k, link k a b := by
  have top (k : ℕ) : sky k cap := by
    refine (unfold_build _ _ _).mpr ⟨WithTop.coe_lt_top _, fun n f hf => ?_⟩
    obtain ⟨g,w⟩ := closure n f hf
    exact ⟨g,w.small,w.pin,w.mono,w.edge,fun i hi l e =>
      (agree l _ (w.small i hi)).mp (w.port i hi l e.2)⟩
  obtain ⟨g,w⟩ := closure 1 (fun _ => cap) (fun _ _ => WithTop.coe_lt_top _)
  exact ⟨g 0,cap,w.small 0 (by decide),fun k =>
    (agree k _ (w.small 0 (by decide))).mp (w.port 0 (by decide) k (top k))⟩

end Googology.BM4.Room
