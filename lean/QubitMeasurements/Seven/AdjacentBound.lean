import QubitMeasurements.Seven.AdjacentLoss
import QubitMeasurements.Seven.AdjacentPay

/-! Strict benchmark comparison for every signed placement of (14,74), including equal smaller and larger deficits. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

open MarkedPair (ax body axSq bodySq eta eta_range coeff form scaled length_bound)

set_option maxHeartbeats 2600000

theorem Expansion.payment (h : Expansion x w) (ha : benchmark ≤ normSum x)
    {u : Fin 7 → V3} (hu : Directions x u) :
    142 * w 6 + 171 * w 7 ≤ 100 * penalty w (scaled u) := by
  have h6 := mul_le_mul_of_nonneg_left (Payment.bound pay6_valid hu) (h.pos 6)
  have h7 := mul_le_mul_of_nonneg_left (Payment.bound pay7_valid hu) (h.pos 7)
  push_cast at h6 h7
  unfold mainCost cost at h6 h7
  have hq (i : Fin 8) (hi : i.val < 6) :=
    mul_le_mul_of_nonneg_right (h.rich ha i hi) (sq_nonneg ‖combination (scaled u) i‖)
  rw [penalty,sum8]
  linarith only [h6,h7,hq 0 (by decide),hq 1 (by decide),hq 2 (by decide),
    hq 3 (by decide),hq 4 (by decide),hq 5 (by decide)]

theorem scalar {A B C D M p q P : ℝ}
    (ht : C + D + 2 * (M+p+q) = 1) (hh : 2 * (M-p) ≤ D)
    (hp : 0 < p) (hq : 0 ≤ q)
    (hf : (2 * A + √3 * B)^2 / 3 + P ≤ 4 * C + 3 * D + 10 * (M+p) + 11 * q)
    (hpay : 142 * p + 171 * q ≤ 100 * P) : MarkedPair.form A B C D < 1 := by
  have he : 0 < eta := by linarith only [eta_range.1]
  have h1 : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  have h2 : 0 < 4 - eta / 3 * (20 - 142 / 100) := by linarith only [eta_range.2]
  have h3 : 0 < 2 - eta / 3 * (11 - 171 / 100) := by linarith only [eta_range.2]
  unfold MarkedPair.form MarkedPair.coeff
  linarith only [ht,mul_le_mul_of_nonneg_left hf he.le,mul_le_mul_of_nonneg_left hpay he.le,
    mul_le_mul_of_nonneg_left hh h1,mul_pos h2 hp,mul_nonneg h3.le hq]

theorem Expansion.strict (h : Expansion x w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hs := scalar h.parts h.bodies h.positive (h.pos 7) (h.weighted hu) (h.payment ha hu)
  have hp : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hp.le ha 2
  have hlt := mul_lt_mul_of_pos_left hs (pow_pos hp 2)
  linarith only [length_bound x,hle,hlt]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem strict074 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 15698108743763))) :
    normSum x < benchmark := by
  obtain ⟨y,v,hl,h⟩ := place074 σ d hc he
  exact hl.symm.trans_lt h.strict

theorem ratio074 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 15698108743763))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict074 σ d hc ht)

end

end QubitSettings.Seven.Census.Fourteen.Adjacent
