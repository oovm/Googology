module

public import GoogologyProofs.Fusible.Numbers
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Closedness via compact sets of input pairs. A limiting pair may have
separation exactly one, so passing the strict fusion condition to the limit
would be invalid. We handle that case by two legal self-fusions. -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {x y z : ℝ}

/-- Accumulation from below. No membership assumption is built in. -/
def Limit (z : ℝ) : Prop := ∀ t < z, ∃ u ∈ numbers, t < u ∧ u < z

theorem Limit.pos (h : Limit z) : 0 < z := by
  obtain ⟨_,hu,_,lt⟩ := h (z-1) (by linarith)
  exact (nonneg hu).trans_lt lt

private def pairs (z : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ numbers ∧ p.2 ∈ numbers ∧ p.1 < z ∧ p.2 < z ∧ fuse p.1 p.2 < z}

private theorem Limit.pair (h : Limit z) :
    ∃ a b : ℝ, (a,b) ∈ closure (pairs z) ∧ fuse a b = z := by
  let F := fun p : ℝ × ℝ => fuse p.1 p.2
  have box : pairs z ⊆ Set.Icc (0,0) (z,z) := by
    intro p hp
    exact ⟨⟨nonneg hp.1, nonneg hp.2.1⟩, hp.2.2.1.le, hp.2.2.2.1.le⟩
  have k : IsCompact (closure (pairs z)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal box isClosed_Icc)
  have cont : Continuous F := by unfold F fuse; fun_prop
  have mem : z ∈ F '' closure (pairs z) := by
    apply closure_minimal Set.Subset.rfl (k.image cont).isClosed
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨v, ⟨_, e⟩, lt, vz⟩ := h (max 0 (z-ε)) (max_lt h.pos (by linarith))
    obtain ⟨lv,rv⟩ := max_lt_iff.mp lt
    cases e with
    | leaf => exact (lt_irrefl _ lv).elim
    | @node a b i j l r leg =>
      obtain ⟨u,w⟩ := abs_lt.mp leg
      have ax : a < z := by unfold fuse at vz; linarith
      have bx : b < z := by unfold fuse at vz; linarith
      refine ⟨fuse a b, ⟨(a,b), subset_closure ?_, rfl⟩, ?_⟩
      · exact ⟨⟨i,l⟩, ⟨j,r⟩, ax, bx, vz⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr vz)]; linarith
  obtain ⟨⟨a,b⟩,ha,eq⟩ := mem
  exact ⟨a,b,ha,eq⟩

private theorem parent {p : ℝ × ℝ} (mem : p ∈ closure (pairs z))
    (f : ℝ × ℝ → ℝ) (cf : Continuous f)
    (ok : ∀ q ∈ pairs z, f q ∈ numbers ∧ f q < z) :
    f p ≤ z ∧ (f p ∈ numbers ∨ Limit (f p)) := by
  have bound := closure_minimal (t := {q | f q ≤ z})
    (fun q h => (ok q h).2.le) (isClosed_le cf continuous_const) mem
  refine ⟨bound, or_iff_not_imp_left.mpr fun miss t ht => ?_⟩
  have sp := successor_spec (f p)
  obtain ⟨q, ⟨lo,hi⟩, hq⟩ := mem_closure_iff.mp mem (f ⁻¹' Set.Ioo t (successor (f p)))
    (isOpen_Ioo.preimage cf) ⟨ht,sp.1.2⟩
  have fq := (ok q hq).1
  refine ⟨f q, fq, lo, ?_⟩
  rcases lt_trichotomy (f q) (f p) with lt | eq | gt
  · exact lt
  · exact (miss (eq ▸ fq)).elim
  exact (not_lt_of_ge (sp.2 ⟨fq,gt⟩) hi).elim

private theorem some_limit {a b : ℝ} (mem : (a,b) ∈ closure (pairs z))
    (eq : fuse a b = z) : Limit a ∨ Limit b := by
  by_contra! hn
  unfold Limit at hn
  push Not at hn
  obtain ⟨⟨t,ht,st⟩,⟨u,hu,su⟩⟩ := hn
  obtain ⟨⟨c,d⟩, ⟨tc,ud⟩, hc, hd, _, _, less⟩ := mem_closure_iff.mp mem
    (Set.Ioi t ×ˢ Set.Ioi u) (isOpen_Ioi.prod isOpen_Ioi) ⟨ht,hu⟩
  have ac : a ≤ c := st c hc tc
  have bd : b ≤ d := su d hd ud
  change fuse c d < z at less
  unfold fuse at eq less
  linarith

/-- Either we hit the boundary x+1, or a legal pair has a limiting parent. -/
private theorem Limit.split (h : Limit z) :
    ((z-1) ∈ numbers ∨ Limit (z-1)) ∨
    ∃ a b : ℝ, a < z ∧ b < z ∧ |a-b| < 1 ∧ fuse a b = z ∧
      (a ∈ numbers ∨ Limit a) ∧ (b ∈ numbers ∨ Limit b) ∧ (Limit a ∨ Limit b) := by
  obtain ⟨a,b,mem,eq⟩ := h.pair
  obtain ⟨az,ha⟩ := parent mem Prod.fst continuous_fst (fun _ e => ⟨e.1,e.2.2.1⟩)
  obtain ⟨bz,hb⟩ := parent mem Prod.snd continuous_snd (fun _ e => ⟨e.2.1,e.2.2.2.1⟩)
  change a ≤ z at az
  change b ≤ z at bz
  have val : (a+b+1)/2 = z := eq
  rcases az.eq_or_lt with e | lt
  · left; rw [show z-1 = b by linarith]; exact hb
  rcases bz.eq_or_lt with e | lt'
  · left; rw [show z-1 = a by linarith]; exact ha
  exact .inr ⟨a,b,lt,lt',abs_lt.mpr ⟨by linarith,by linarith⟩,eq,ha,hb,some_limit mem eq⟩

theorem plus_one (hx : x ∈ numbers) : x+1 ∈ numbers := by
  have u := fuse_mem hx hx (by simp)
  convert fuse_mem u u (by simp) using 1
  unfold fuse; ring

theorem Limit.mem (h : Limit z) : z ∈ numbers := by
  suffices ∀ x : ℝ, Limit x → x ∈ numbers from this z h
  apply rightInduction (P := fun x => Limit x → x ∈ numbers)
  · exact fun _ hx l => (hx.not_ge l.pos.le).elim
  intro x _ ih
  refine ⟨successor x, (successor_spec x).1.2, ?_⟩
  intro y xy ys l
  rcases xy.eq_or_lt with rfl | lt
  · rcases l.split with edge | ⟨a,b,ax,bx,leg,eq,ha,hb,_⟩
    · have p := plus_one (edge.elim id (ih _ (by linarith)))
      simpa using p
    rw [← eq]; exact fuse_mem (ha.elim id (ih _ ax)) (hb.elim id (ih _ bx)) leg
  obtain ⟨w,hw,xw,wy⟩ := l x lt
  exact ((wy.trans ys).not_ge ((successor_spec x).2 ⟨hw,xw⟩)).elim

theorem numbers_closed : IsClosed numbers := by
  apply isClosed_of_closure_subset
  intro x hx
  by_contra miss
  apply miss
  apply Limit.mem
  intro t ht
  obtain ⟨q, ⟨lo, hi⟩, hq⟩ := mem_closure_iff.mp hx (Set.Ioo t (successor x)) isOpen_Ioo
    ⟨ht, (successor_spec x).1.2⟩
  refine ⟨q,hq,lo,?_⟩
  rcases lt_trichotomy q x with lt | eq | gt
  · exact lt
  · exact (miss (eq ▸ hq)).elim
  exact (not_lt_of_ge ((successor_spec x).2 ⟨hq,gt⟩) hi).elim

/-- Every nonnegative input lies in a uniquely determined half-open gap. -/
theorem floor_exists (hx : 0 ≤ x) : ∃ y, IsGreatest (numbers ∩ Set.Iic x) y := by
  have ne : (numbers ∩ Set.Iic x).Nonempty := ⟨0, zero_mem, hx⟩
  have bd : BddAbove (numbers ∩ Set.Iic x) := ⟨x, fun _ hy => hy.2⟩
  exact ⟨_, (numbers_closed.inter isClosed_Iic).csSup_mem ne bd, fun _ h => le_csSup bd h⟩

theorem gap_interval (hx : x ≤ y) (hy : y < successor x) : gap y = gap x - (y-x) := by
  have s := successor_spec x
  have spec : IsLeast {z | z ∈ numbers ∧ y < z} (successor x) :=
    ⟨⟨s.1.1,hy⟩, fun _ hz => s.2 ⟨hz.1, hx.trans_lt hz.2⟩⟩
  rw [gap, (successor_spec y).unique spec, gap]; ring

theorem Limit.decompose (h : Limit z) :
    z-1 ∈ numbers ∨ ∃ a b, a ∈ numbers ∧ b ∈ numbers ∧ Limit b ∧ |a-b| < 1 ∧ fuse a b = z := by
  rcases h.split with edge | ⟨a,b,_,_,leg,eq,ha,hb,e⟩
  · exact .inl (edge.elim id Limit.mem)
  have l := ha.elim id Limit.mem
  have r := hb.elim id Limit.mem
  rcases e with u | u
  · exact .inr ⟨b,a,r,l,u,by rwa [abs_sub_comm],by rwa [fuse, add_comm b a]⟩
  exact .inr ⟨a,b,l,r,u,leg,eq⟩

end Googology.Fusible
