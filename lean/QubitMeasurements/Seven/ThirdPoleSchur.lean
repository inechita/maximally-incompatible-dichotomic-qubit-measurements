import QubitMeasurements.Seven.ThirdPoleMinor

/-! Keep the extra strictly positive side cost when eliminating the common projection. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open SharedAxis (N D chord left right bridge pole depth reach coupling payment
  tailTrace sideTrace tailSum sum_split)

variable {w : Fin 11 → ℝ}

theorem Expansion.chord_pos (h : Expansion x w) : 0 < ‖chord x‖^2 := by
  rw [chord,norm_sub_sq_real,real_inner_comm]
  linarith only [h.obtuse,sq_nonneg ‖x 0‖,sq_nonneg ‖x 1‖]

theorem Expansion.projections (h : Expansion x w) :
    ∃ Q : ℝ, Q*‖x 6‖^2 = cost x w ^ 2 ∧
      reach x ^ 2 ≤ ‖chord x‖^2*(1-(sideTrace x + 2*offset w)-Q) ∧
      Q*‖x 0‖^2*‖chord x‖^2 < ‖x 0‖^2*‖chord x‖^2-depth x ^ 2 := by
  have hh := h.toInput.last_pos
  have ha := SharedAxis.projection_sq hh h.toInput.rectangle.2.1 (x 0)
  have hd : inner ℝ (chord x) (x 0) = -depth x := by
    rw [chord,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm,depth]
    ring
  rw [hd,neg_sq,real_inner_comm (x 0) (x 6),h.entries.g06] at ha
  let Q := cost x w ^ 2 / ‖x 6‖^2
  have he : Q * ‖x 6‖^2 = cost x w ^ 2 := div_mul_cancel₀ _ hh.ne'
  have hw : 0 < offset w := h.axis_signs.2
  refine ⟨Q,he,SharedAxis.schur_cost hh h.chord_pos h.cost_pos h.depth_pos h.component
    (by unfold sideTrace; positivity) he ha ?_ h.minor⟩
  have hb := SharedAxis.projection_sq hh h.toInput.rectangle.2.1 (pole x)
  rw [real_inner_comm (pole x) (chord x),← reach,real_inner_comm (pole x) (x 6),
    h.pole_last,neg_sq,h.pole_sq] at hb
  linarith only [hb]

theorem Expansion.lengths (h : Expansion x w) : 0 < ‖x 0‖ ∧ 0 < ‖x 1‖ := by
  have ho := h.obtuse
  constructor
  · apply norm_pos_iff.mpr
    intro he
    rw [he,inner_zero_left] at ho
    exact lt_irrefl _ ho
  · apply norm_pos_iff.mpr
    intro he
    rw [he,inner_zero_right] at ho
    exact lt_irrefl _ ho

theorem Expansion.loss (h : Expansion x w)
    {l t k : ℝ} (el : l = ‖x 0‖+‖x 1‖) (hu : l < 1)
    (et : t*l = ‖x 1‖) (ek : k*(‖x 0‖*l) = coupling x)
    (em : ‖chord x‖^2 = l^2-2*coupling x) :
    0 < k ∧ 1 < tailTrace x + (left x + right x - l*offset w) +
      l - l*sideTrace x/2 - (l-t)*k := by
  obtain ⟨hc,hb⟩ := h.lengths
  have hl : 0 < l := el.symm ▸ add_pos hc hb
  have ht := pos_of_mul_pos_left (et.symm ▸ hb : 0 < t*l) hl.le
  have ed : depth x = ‖x 0‖*l - coupling x := by
    rw [el,depth,coupling,payment]
    ring
  obtain ⟨Q,hQ,hr,hcst⟩ := h.projections
  have hf := SharedAxis.cost_fraction hl hc h.chord_pos el ek et em ed hcst
  have hz : 0 < Q := by
    apply pos_of_mul_pos_left _ (sq_nonneg ‖x 6‖)
    rw [hQ]
    exact pow_pos h.cost_pos 2
  have hk : 0 < k := pos_of_mul_pos_right (pos_of_mul_pos_left (hz.trans hf) ht.le)
    (by norm_num : (0:ℝ) ≤ 2)
  have hp := SharedAxis.pole_budget hl hu h.chord_pos h.toInput.last_pos el ek et em
    (show cost x w = ‖x 6‖^2 + tax w from rfl) hQ hr hf
  exact ⟨hk,by linarith only [hp,h.balance]⟩

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
