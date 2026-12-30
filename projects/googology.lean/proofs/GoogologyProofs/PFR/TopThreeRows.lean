module
public import GoogologyProofs.PFR.TopEquation

@[expose] public section

namespace Googology.PFR

/-! ## The two powers of three and their effect on the fifth output -/

def ThreeRow (a b d u s : ℕ) : Prop :=
  d = 1 ∧ ((b = 1 ∧ a%486 = 221 ∧ u%162 = 114 ∧ s%54 = 42) ∨
    (b = 2 ∧ a%486 = 225 ∧ u%162 = 89 ∧ s%54 = 8))

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

set_option maxHeartbeats 750000 in
theorem topThreeRows {a b d u s : ℕ} (he : TopEquation a b d u s)
    (ht : (b = 1 ∧ 3^6 ∣ 5*2^a+2) ∨ (b = 2 ∧ 3^6 ∣ 5*2^a+32)) :
    ThreeRow a b d u s := by
  have hm := reduceTwoPeriod (by decide : 1 < 729) (by decide : 2^486%729 = 1) a
  have ha : ∀ i : Fin 486, (729 ∣ 5*2^i.val+2 → i.val = 221) ∧
      (729 ∣ 5*2^i.val+32 → i.val = 225) := by decide +kernel
  obtain ⟨ha1,ha2⟩ := ha ⟨_,Nat.mod_lt a (by decide)⟩
  change 729 ∣ 5*2^(a%486)+2 → a%486 = 221 at ha1
  change 729 ∣ 5*2^(a%486)+32 → a%486 = 225 at ha2
  have hv : (b = 1 ∧ a%486 = 221) ∨ (b = 2 ∧ a%486 = 225) := by
    rcases ht with ⟨hb,hd⟩|⟨hb,hd⟩
    · exact .inl ⟨hb,ha1 (by omega)⟩
    · exact .inr ⟨hb,ha2 (by omega)⟩
  clear ha1 ha2 ha hm ht
  obtain ⟨_,he,h⟩ := he
  have hu := reduceTwoPeriod (by decide : 1 < 243) (by decide : 2^162%243 = 1) u
  have h1 : ∀ i : Fin 162, (2^i.val%243 = 226 → i.val = 114) ∧
      (2^i.val%243 = 230 → i.val = 89) := by decide +kernel
  have hs := reduceTwoPeriod (by decide : 1 < 81) (by decide : 2^54%81 = 1) s
  have h2 : ∀ i : Fin 54, (2^i.val%81 = 37 → i.val = 42) ∧
      (2^i.val%81 = 13 → i.val = 8) := by decide +kernel
  obtain ⟨hu1,hu2⟩ := h1 ⟨_,Nat.mod_lt u (by decide)⟩
  obtain ⟨hs1,hs2⟩ := h2 ⟨_,Nat.mod_lt s (by decide)⟩
  change 2^(u%162)%243 = 226 → u%162 = 114 at hu1
  change 2^(u%162)%243 = 230 → u%162 = 89 at hu2
  change 2^(s%54)%81 = 37 → s%54 = 42 at hs1
  change 2^(s%54)%81 = 13 → s%54 = 8 at hs2
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · refine ⟨rfl,?_⟩
    rw [Nat.one_mul] at he
    rcases hv with ⟨rfl,ha⟩|⟨rfl,ha⟩
    · have hu' := hu1 (by omega)
      exact .inl ⟨rfl,ha,hu',hs1 (by omega)⟩
    · have hu' := hu2 (by omega)
      exact .inr ⟨rfl,ha,hu',hs2 (by omega)⟩
  · rcases hv with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;> omega

end Googology.PFR
