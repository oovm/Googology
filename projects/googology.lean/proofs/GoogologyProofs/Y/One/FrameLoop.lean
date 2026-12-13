import GoogologyProofs.Y.One.FrameFive

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Nest (up)

variable {s : Word} {n : ℕ} {ξ : O}

theorem repeat_step (n : ℕ) (p : Word) (d : ℕ) :
    (vm (n+1)).exec (p ++ [n+4,n+5]) d (p ++ List.replicate (d+1) (n+4)) := by
  have run := plain_output (a := n+4) (t := []) (by omega) (by simp) (pad (n+1) ++ p) d
  rw [SharedRoot.replicate] at run
  refine .inr ⟨?_,?_⟩
  · rw [show p ++ [n+4,n+5] = (p ++ [n+4]) ++ [n+5] by simp,tip_end];omega
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using run

theorem repeat_return (h : Above (n+1) s) :
    Acc (vm (n+1)).Step (s ++ [n+4,n+5]) ↔ Acc (vm (n+1)).Step (s ++ [n+4]) := by
  have big : n+1+2 < tip (s ++ [n+4,n+5]) := by
    rw [show s ++ [n+4,n+5] = (s ++ [n+4]) ++ [n+5] by simp,tip_end];omega
  constructor
  · exact fun a => a.inv ⟨0,repeat_step n s 0⟩
  · intro a
    constructor
    rintro t ⟨d,e⟩
    rw [unique big e (repeat_step n s d)]
    exact (repeat_iff h d).mpr a

theorem Uniform.loop (h : Above (n+2) s) (f : Uniform n s (epsilon ξ)) :
    Uniform n (s ++ [n+4,n+5]) (epsilon (ξ+ω)) := by
  intro i
  let p := up i s
  let m := n+i
  have g : Above (m+2) p := by
    unfold m p
    rw [show n+i+2 = n+2+i by omega];exact h.raise i
  have r : Uniform m p (epsilon ξ) := f.move i
  have big : m+1+2 < tip (p ++ [m+4,m+5]) := by
    rw [show p ++ [m+4,m+5] = (p ++ [m+4]) ++ [m+5] by simp,tip_end];omega
  let y d := p ++ List.replicate (d+1) (m+4)
  choose b e using fun d => (r.iterate g (d+1)).base
  have inc (d) : (b d).rank < (b (d+1)).rank := by
    rw [e,e]
    apply Prime.normal_epsilon.strictMono
    apply (isNormal_add_right ξ).strictMono
    rw [Nat.cast_add_one,← Order.succ_eq_add_one]
    exact Order.lt_succ _
  obtain ⟨c,eq⟩ := evaluate big y (repeat_step m p) b inc
  rw [show up i (s ++ [n+4,n+5]) = p ++ [m+4,m+5] by
    simp [p,m,up,show n+4+i = n+i+4 by omega,show n+5+i = n+i+5 by omega]]
  refine ⟨c,?_⟩
  have sup : (⨆ d : ℕ, epsilon (ξ+↑(d+1 : ℕ))) = epsilon (ξ+ω) := by
    rw [← cofinal,Ordinal.add_iSup]
    exact (Prime.normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small).symm
  exact eq.trans ((iSup_congr e).trans sup)

/-- false appends the return 4, true appends 4 followed by 5.
The order of the operations is also the order of ordinal addition. -/
def run : Word → List Bool → Word
  | w, [] => w
  | w, b :: bs => run (w ++ if b then [4,5] else [4]) bs

def index : O → List Bool → O
  | α, [] => α
  | α, b :: bs => index (α + if b then ω else 1) bs

theorem run_height (h : Above 2 s) (f : Uniform 0 s (epsilon ξ)) (bs : List Bool) :
    Uniform 0 (run s bs) (epsilon (index ξ bs)) := by
  induction bs generalizing s ξ with
  | nil => exact f
  | cons b bs ih =>
    cases b with
    | false =>
      have u := f.limit h
      rw [next] at u
      exact ih (s := s ++ [4]) (List.forall_mem_append.mpr ⟨h,by simp⟩) u
    | true => exact ih (s := s ++ [4,5]) (List.forall_mem_append.mpr ⟨h,by simp⟩) (f.loop h)

theorem from_five (bs : List Bool) :
    Uniform 0 (run [5] bs) (epsilon (index Prime.zeroIndex bs)) := by
  apply run_height (by simp [Above])
  rw [Prime.epsilon_zero_type]
  exact five

end Googology.Y.One.Level
end
