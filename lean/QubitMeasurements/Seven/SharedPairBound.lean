import QubitMeasurements.Seven.SharedPairPayment

/-! Use each of the six main weights once to cover the three charged terms simultaneously. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


open MarkedPair (scaled ax body axSq bodySq scalar_strict length_bound)

theorem Expansion.allocate (h : Expansion x w) (hr : Rich w)
    {u : Fin 7 → V3} (hu : Directions x u) :
    441 * charge w ≤ 250 * penalty w (scaled u) := by
  have h1 := mul_le_mul_of_nonneg_left (Payment.bound pay1_valid hu) (h.pos 1)
  have h6 := mul_le_mul_of_nonneg_left (Payment.bound pay6_valid hu) (h.pos 6)
  have h7 := mul_le_mul_of_nonneg_left (Payment.bound pay7_valid hu) (h.pos 7)
  unfold mainCost cost at h1 h6 h7
  have hq (i : Fin 9) (e : 6 * charge w ≤ 5 * w i) :=
    mul_le_mul_of_nonneg_right e (sq_nonneg ‖combination (scaled u) i‖)
  have hp : 441 * charge w ≤ 250 * penalty w (scaled u) := by
    rw [penalty,sum9]
    have e0 := hq 0 hr.g0
    have e2 := hq 2 hr.g2
    have e3 := hq 3 hr.g3
    have e4 := hq 4 hr.g4
    have e5 := hq 5 hr.g5
    have e8 := hq 8 hr.g8
    unfold charge at e0 e2 e3 e4 e5 e8 ⊢
    linarith only [h1,h6,h7,e0,e2,e3,e4,e5,e8]
  exact hp

theorem Expansion.strict_score (h : Expansion x w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hd : 0 < charge w := add_pos (add_pos (h.strict 1) (h.strict 6)) (h.strict 7)
  have hs := scalar_strict h.parts h.bodies hd (h.weighted hu) (h.allocate (h.rich ha) hu)
  have hp : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hp.le ha 2
  have hlt := mul_lt_mul_of_pos_left hs (pow_pos hp 2)
  linarith only [length_bound x,hle,hlt]

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 :=
  h.strict_score.trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
