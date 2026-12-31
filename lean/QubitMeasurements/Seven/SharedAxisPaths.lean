import QubitMeasurements.Seven.SharedAxisEntries

/-! The restricted frame has two paths to the negative of the last unit vector. Both costs survive simultaneously, with the original zero-weight boundaries. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Twin
open Rectangle (series series_bound series_nonneg row_add row_neg)

variable {w : Fin 10 → ℝ}

def spineMass (w : Fin 10 → ℝ) := w 2 + w 5 + w 9

def charge (w : Fin 10 → ℝ) :=
  series (spineMass w) (series (w 0+w 9) (w 4) + series (w 1) (w 8+w 9))

theorem Expansion.charge_nonneg (h : Expansion x w) : 0 ≤ charge w := by
  have p := h.pos
  exact series_nonneg (add_nonneg (add_nonneg (p _) (p _)) (p _))
    (add_nonneg (series_nonneg (add_nonneg (p _) (p _)) (p _))
      (series_nonneg (p _) (add_nonneg (p _) (p _))))

theorem paths66 (u : Fin 6 → V3) :
    image (forms 0) u + image (forms 4) u = image (forms 1) u + -image (forms 8) u ∧
    image (forms 2) u + (image (forms 0) u + image (forms 4) u) = -u 5 := by
  have he : forms 0 + forms 4 = forms 1 + -forms 8 := by funext i; revert i; decide +kernel
  have hf : forms 2 + (forms 0 + forms 4) = fun i => if i = 5 then -1 else 0 := by
    funext i; revert i; decide +kernel
  constructor
  · rw [← row_neg,row_add,row_add,he]
  · rw [row_add,row_add,hf]
    simp [image,ite_smul]

theorem Expansion.paths (h : Expansion x w) {u : Fin 6 → V3} (hu : Directions (merge x) u) :
    charge w ≤ ∑ i, reweight w i * ‖image (forms i) u‖^2 := by
  have p := h.pos
  have hz : 0 ≤ spineMass w := add_nonneg (add_nonneg (p _) (p _)) (p _)
  have hs := add_nonneg (p 0) (p 9)
  have hr := add_nonneg (p 8) (p 9)
  obtain ⟨he,hf⟩ := paths66 u
  have h1 := series_bound hs (p 4) (image (forms 0) u) (image (forms 4) u)
  have h2 := series_bound (p 1) hr (image (forms 1) u) (-image (forms 8) u)
  rw [← he,norm_neg] at h2
  have h3 := series_bound hz
    (add_nonneg (series_nonneg hs (p 4)) (series_nonneg (p 1) hr))
    (image (forms 2) u) (image (forms 0) u + image (forms 4) u)
  rw [hf,norm_neg,hu.unit,one_pow,mul_one] at h3
  have h5 : forms 5 = -forms 2 := by funext i; revert i; decide +kernel
  rw [Rectangle.sum10,h5,row_neg,norm_neg]
  simp (config := {decide := true}) [reweight]
  unfold charge spineMass
  unfold spineMass at h3
  linarith only [h1,h2,h3,mul_nonneg (p 3) (sq_nonneg ‖image (forms 3) u‖),
    mul_nonneg (p 6) (sq_nonneg ‖image (forms 6) u‖),
    mul_nonneg (p 7) (sq_nonneg ‖image (forms 7) u‖),
    mul_nonneg (p 9) (sq_nonneg ‖image (forms 9) u‖)]

theorem Expansion.budget (h : Expansion x w) :
    2 * charge w ≤ allowance (merge x) := by
  obtain ⟨u,hu⟩ := directions_exist (merge x)
  linarith only [h.frame hu,h.paths hu,error_nonneg (merge x) u]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
