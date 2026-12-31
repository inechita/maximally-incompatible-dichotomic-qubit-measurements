import QubitMeasurements.Seven.RectanglePaths

/-! The same two paths hold for every assignment of unit directions to the merged tuple, including zero columns. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open A4 Twin

theorem sum10 (f : Fin 10 → ℝ) :
    ∑ a, f a = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem row_add (u : Fin 6 → V3) (a b : Fin 6 → ℤ) :
    image a u + image b u = image (a+b) u := by
  simp [image,add_smul,Finset.sum_add_distrib]

theorem row_neg (u : Fin 6 → V3) (a : Fin 6 → ℤ) :
    image (-a) u = -image a u := by
  simp [image,Finset.sum_neg_distrib]

theorem paths_image (u : Fin 6 → V3) :
    image (merged59 3) u + image (merged59 5) u =
        image (merged59 6) u + image (merged59 8) u ∧
    image (merged59 0) u + (image (merged59 3) u + image (merged59 5) u) = -u 5 := by
  have ht : merged59 3 + merged59 5 = merged59 6 + merged59 8 := by
    funext i; revert i; decide +kernel
  have hu : merged59 0 + (merged59 3 + merged59 5) =
      fun i => if i = 5 then -1 else 0 := by
    funext i; revert i; decide +kernel
  constructor
  · rw [row_add,row_add,ht]
  · rw [row_add,row_add,hu]
    simp [image,ite_smul]

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.paths (h : Input x w) {u : Fin 6 → V3} (hu : Directions (merge x) u) :
    pathCharge w ≤ ∑ a, w a * ‖image (merged59 a) u‖^2 := by
  obtain ⟨ht,he⟩ := paths_image u
  have hp := two_paths h.pos (image (merged59 0) u) _ _ _ _ ht
    (by rw [he,norm_neg,hu.unit,one_pow])
  have h7 : merged59 7 = -merged59 5 := by funext i; revert i; decide +kernel
  have h1 : merged59 1 = -merged59 8 := by funext i; revert i; decide +kernel
  rw [sum10,h1,h7,row_neg,row_neg,norm_neg,norm_neg]
  linarith only [hp,mul_nonneg (h.pos 2) (sq_nonneg ‖image (merged59 2) u‖),
    mul_nonneg (h.pos 4) (sq_nonneg ‖image (merged59 4) u‖),
    mul_nonneg (h.pos 9) (sq_nonneg ‖image (merged59 9) u‖)]

theorem Input.compensation (h : Input x w) :
    2 * pathCharge w ≤ allowance (merge x) := by
  obtain ⟨u,hu⟩ := directions_exist (merge x)
  linarith only [h.charged hu,h.paths hu,error_nonneg (merge x) u]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
