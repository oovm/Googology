module
public import GoogologyProofs.PFR.LinearMargin

@[expose] public section

namespace Googology.PFR

/-! ## All path endpoints, including a terminal two, under a bound on prime edges -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotDepthBound {n w g b d : ℕ} (hs : RootSlot n w g b) (ht : ¬ Tall d n) :
    ∃ k l : ℕ, k+l = d ∧ ¬ Tall l w ∧
      ∀ X : ℕ, 0 < X → g ∣ X*(n+6) → b+6 ≤ 6*(X+1)^k := by
  induction hs with
  | root => exact ⟨0,d,by omega,ht,fun _ _ _ => by simp⟩
  | @descend w g b p c hs hp hc he ih =>
    have hw' : 1 < w := by rw [he];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hc)
    obtain ⟨k,l,hkl,hl,hb⟩ := ih
    cases l with
    | zero => exact (hl hw').elim
    | succ l =>
      have ht' : ¬ Tall l (p-1) := fun h => hl ⟨p,hp,he ▸ dvd_mul_left p c,h⟩
      refine ⟨k+1,l,by omega,ht',?_⟩
      intro X hx hd
      have h0 := hb X hx ((dvd_mul_right g c).trans hd)
      have hn : n+6 = g*c*p+(b+6) := by
        rw [(slotIdentity hs).2,he,← Nat.mul_assoc,Nat.add_assoc]
      rw [hn,Nat.mul_add] at hd
      have hh : g*c ∣ X*(b+6) := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right (g*c) p) X)).mp hd
      have h1 := (Nat.le_of_dvd (Nat.mul_pos hx (Nat.succ_pos _)) hh).trans (Nat.mul_le_mul_left X h0)
      rw [pow_succ,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ X]
      omega

theorem shortMargin {n w g b u z d : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) (hd : 3^z ∣ g*w)
    (ht : ¬ Tall d n) : u < 2*(d+1)*(u-z) := by
  obtain ⟨hz,hgap⟩ := slotMargin h hn hw he hu hd
  have he' : n+6 = 3^z*(3^(u-z)*(2*u+6)) := by
    rw [he,← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hz.le]
  obtain ⟨X,_,hx,hxm,hX,_,hl,_⟩ := slotCofactor h hn hw he' hd
  obtain ⟨k,l,hkl,_,hb⟩ := slotDepthBound h ht
  have hd' : g ∣ X*(n+6) := by
    rw [he',← Nat.mul_assoc,Nat.mul_comm X,← hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact linearFromDepth hu hz hgap hxm (by omega : k ≤ d) hl (hb X hx hd')

end Googology.PFR
