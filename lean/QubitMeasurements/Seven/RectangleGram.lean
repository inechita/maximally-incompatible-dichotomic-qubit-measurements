import QubitMeasurements.Seven.RectangleFrame

/-! The Gram equations in the ordered coordinates A, B, D₁, D₂, C₀, C₁, C₂. The ten coefficients are in the order of the pinned chamber rays. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Twin

structure Gram (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  g01 : inner ℝ (x 0) (x 1) = -w 2 - w 4 - w 9
  g02 : inner ℝ (x 0) (x 2) = w 5
  g03 : inner ℝ (x 0) (x 3) = -w 5
  g04 : inner ℝ (x 0) (x 4) = w 8 + w 9
  g05 : inner ℝ (x 0) (x 5) = w 2 - w 8
  g06 : inner ℝ (x 0) (x 6) = w 4
  g12 : inner ℝ (x 1) (x 2) = -w 7
  g13 : inner ℝ (x 1) (x 3) = w 0 + w 7
  g14 : inner ℝ (x 1) (x 4) = -w 1 + w 9
  g15 : inner ℝ (x 1) (x 5) = w 0 + w 1 + w 2
  g16 : inner ℝ (x 1) (x 6) = w 4
  g23 : inner ℝ (x 2) (x 3) = w 5 + w 7
  g24 : inner ℝ (x 2) (x 4) = 0
  g25 : inner ℝ (x 2) (x 5) = -w 3
  g26 : inner ℝ (x 2) (x 6) = w 3
  g34 : inner ℝ (x 3) (x 4) = -w 6
  g35 : inner ℝ (x 3) (x 5) = -w 0
  g36 : inner ℝ (x 3) (x 6) = w 6
  g45 : inner ℝ (x 4) (x 5) = w 1 + w 8
  g46 : inner ℝ (x 4) (x 6) = w 6
  g56 : inner ℝ (x 5) (x 6) = w 3

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

set_option maxHeartbeats 3000000 in
theorem Input.gram (h : Input x w) : Gram x w := by
  have he01 : ∀ a, full59 a 0 * full59 a 1 = ![0,0,1,0,1,0,0,0,0,1] a := by decide +kernel
  have he02 : ∀ a, full59 a 0 * full59 a 2 = ![0,0,0,0,0,-1,0,0,0,0] a := by decide +kernel
  have he03 : ∀ a, full59 a 0 * full59 a 3 = ![0,0,0,0,0,1,0,0,0,0] a := by decide +kernel
  have he04 : ∀ a, full59 a 0 * full59 a 4 = ![0,0,0,0,0,0,0,0,-1,-1] a := by decide +kernel
  have he05 : ∀ a, full59 a 0 * full59 a 5 = ![0,0,-1,0,0,0,0,0,1,0] a := by decide +kernel
  have he06 : ∀ a, full59 a 0 * full59 a 6 = ![0,0,0,0,-1,0,0,0,0,0] a := by decide +kernel
  have he12 : ∀ a, full59 a 1 * full59 a 2 = ![0,0,0,0,0,0,0,1,0,0] a := by decide +kernel
  have he13 : ∀ a, full59 a 1 * full59 a 3 = ![-1,0,0,0,0,0,0,-1,0,0] a := by decide +kernel
  have he14 : ∀ a, full59 a 1 * full59 a 4 = ![0,1,0,0,0,0,0,0,0,-1] a := by decide +kernel
  have he15 : ∀ a, full59 a 1 * full59 a 5 = ![-1,-1,-1,0,0,0,0,0,0,0] a := by decide +kernel
  have he16 : ∀ a, full59 a 1 * full59 a 6 = ![0,0,0,0,-1,0,0,0,0,0] a := by decide +kernel
  have he23 : ∀ a, full59 a 2 * full59 a 3 = ![0,0,0,0,0,-1,0,-1,0,0] a := by decide +kernel
  have he24 : ∀ a, full59 a 2 * full59 a 4 = ![0,0,0,0,0,0,0,0,0,0] a := by decide +kernel
  have he25 : ∀ a, full59 a 2 * full59 a 5 = ![0,0,0,1,0,0,0,0,0,0] a := by decide +kernel
  have he26 : ∀ a, full59 a 2 * full59 a 6 = ![0,0,0,-1,0,0,0,0,0,0] a := by decide +kernel
  have he34 : ∀ a, full59 a 3 * full59 a 4 = ![0,0,0,0,0,0,1,0,0,0] a := by decide +kernel
  have he35 : ∀ a, full59 a 3 * full59 a 5 = ![1,0,0,0,0,0,0,0,0,0] a := by decide +kernel
  have he36 : ∀ a, full59 a 3 * full59 a 6 = ![0,0,0,0,0,0,-1,0,0,0] a := by decide +kernel
  have he45 : ∀ a, full59 a 4 * full59 a 5 = ![0,-1,0,0,0,0,0,0,-1,0] a := by decide +kernel
  have he46 : ∀ a, full59 a 4 * full59 a 6 = ![0,0,0,0,0,0,-1,0,0,0] a := by decide +kernel
  have he56 : ∀ a, full59 a 5 * full59 a 6 = ![0,0,0,-1,0,0,0,0,0,0] a := by decide +kernel
  constructor
  all_goals rw [h.off (by decide), corr]
  all_goals simp only [← Int.cast_mul,he01,he02,he03,he04,he05,he06,he12,he13,he14,he15,he16,he23,he24,he25,he26,he34,he35,he36,he45,he46,he56]
  all_goals norm_num [Fin.sum_univ_succ]
  all_goals ring!

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
