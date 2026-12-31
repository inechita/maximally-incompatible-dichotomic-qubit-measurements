import QubitMeasurements.Seven.ThirdPoleOrder

/-! A second test vector in the native west plane. The sign of the mixed entry 12 follows without a length assumption. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open SharedAxis (chord left right)
variable {w : Fin 11 → ℝ}

/-- Orthogonalize column 4 against column 6 without dividing. The two products
with columns 2 and 5 must have opposite signs by the rank-three identity. -/
theorem Expansion.cross24 (h : Expansion x w) : 0 < inner ℝ (x 2) (x 4) := by
  let n := chord x + x 3 + x 4
  have e := h.entries
  have hn : n ≠ 0 := by
    have hu : inner ℝ (x 0) n < 0 := by
      unfold n chord
      rw [inner_add_right,inner_add_right,inner_sub_right,e.g01,e.g03,e.g04,
        real_inner_self_eq_norm_sq]
      linarith only [h.component,h.pos 3,h.pos 10,sq_nonneg ‖x 0‖]
    intro hz
    rw [hz,inner_zero_right] at hu
    exact lt_irrefl _ hu
  have hc : inner ℝ (x 2) n = 0 := by
    unfold n chord
    rw [inner_add_right,inner_add_right,inner_sub_right,real_inner_comm (x 1) (x 2),
      real_inner_comm (x 0) (x 2),e.g12,e.g02,e.g23,e.g24]
    ring
  have hf : inner ℝ (x 5) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_add_left,inner_add_left,← right,e.cross.2,e.g35,e.g45]
    ring
  have hg : inner ℝ (x 6) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_add_left,inner_add_left,h.toInput.rectangle.2.1,e.g36,e.g46]
    ring
  let z := ‖x 6‖^2 • x 4 - east w • x 6
  have hz : inner ℝ (x 6) z = 0 := by
    unfold z
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm (x 4) (x 6),e.g46,east]
    ring
  have he := three_plane hn h.ends.1 hc hf hg
    (by rw [e.g25,west]; ring) (by rw [real_inner_comm,e.g26]; rfl)
    (by rw [real_inner_comm,e.g56]; rfl) hz
  have hv : 0 < east w * west w := mul_pos h.ends.2 h.ends.1
  have hfz : inner ℝ (x 5) z < 0 := by
    unfold z
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (x 4) (x 5),e.g56]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg h.toInput.last_pos h.side).trans hv)
  have hm := mul_neg_of_pos_of_neg (add_pos_of_nonneg_of_pos (sq_nonneg _) h.ends.1 :
    0 < ‖x 2‖^2 + west w) hfz
  have hp : 0 < inner ℝ (x 2) z := by
    apply pos_of_mul_pos_right _ (add_nonneg h.fifth.le h.ends.1.le)
    linarith only [he,hm]
  unfold z at hp
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,e.g26] at hp
  exact pos_of_mul_pos_right (hv.trans (sub_pos.mp hp)) h.toInput.last_pos.le

theorem Expansion.cross12 (h : Expansion x w) : inner ℝ (x 1) (x 2) < 0 := by
  have hp := h.cross24
  rw [h.entries.g24] at hp
  rw [h.entries.g12]
  linarith only [hp,h.pos 6,h.pos 8]

theorem Expansion.turn_le (h : Expansion x w) (ho : ‖x 2‖ ≤ ‖x 5‖) :
    left x + turn x w ≤ right x := by
  apply le_of_mul_le_mul_left _ (add_pos h.fifth h.ends.1)
  rw [← h.west_eq]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ho 2) le_rfl) h.cross_pos.2.le

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
