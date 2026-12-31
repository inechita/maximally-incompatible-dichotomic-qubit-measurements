import QubitMeasurements.Basic

/-!
# Closed-interval quartic certificates

The end coefficients must be strictly positive. Nonnegative interior
coefficients suffice. The homogeneous identity uses no variable
division, and the comparison also covers a singleton interval.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
noncomputable section
set_option maxHeartbeats 2400000

def Poly (a c₀ c₁ c₂ c₃ c₄ : ℝ) :=
  c₀ + c₁*a + c₂*a^2 + c₃*a^3 + c₄*a^4

/-- Four times the first interior Bernstein coefficient. Interchange
the two endpoints for the third interior coefficient. -/
def Wing (l h c₀ c₁ c₂ c₃ c₄ : ℝ) :=
  4*c₀ + (3*l+h)*c₁ + (2*l^2+2*l*h)*c₂ + (l^3+3*l^2*h)*c₃ + 4*l^3*h*c₄

/-- Six times the middle Bernstein coefficient. -/
def Middle (l h c₀ c₁ c₂ c₃ c₄ : ℝ) :=
  6*c₀ + 3*(l+h)*c₁ + (l^2+4*l*h+h^2)*c₂ + 3*l*h*(l+h)*c₃ + 6*l^2*h^2*c₄

def Bernstein (l h c₀ c₁ c₂ c₃ c₄ : ℝ) : Prop :=
  0 < Poly l c₀ c₁ c₂ c₃ c₄ ∧
  0 ≤ Wing l h c₀ c₁ c₂ c₃ c₄ ∧
  0 ≤ Middle l h c₀ c₁ c₂ c₃ c₄ ∧
  0 ≤ Wing h l c₀ c₁ c₂ c₃ c₄ ∧
  0 < Poly h c₀ c₁ c₂ c₃ c₄

/-- Use the values at fractions 0, 1/4, 1/2, 3/4 and 1 of the interval.
The three interior expressions are scaled by 12, 18 and 12. -/
def Samples (y₀ y₁ y₂ y₃ y₄ : ℝ) : Prop :=
  0 < y₀ ∧
  0 ≤ 48*y₁ - 36*y₂ + 16*y₃ - 13*y₀ - 3*y₄ ∧
  0 ≤ 120*y₂ - 64*(y₁+y₃) + 13*(y₀+y₄) ∧
  0 ≤ 16*y₁ - 36*y₂ + 48*y₃ - 3*y₀ - 13*y₄ ∧
  0 < y₄

variable {l h a c₀ c₁ c₂ c₃ c₄ : ℝ}

theorem poly_identity (l h a c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (h-l)^4 * Poly a c₀ c₁ c₂ c₃ c₄ =
      Poly l c₀ c₁ c₂ c₃ c₄*(h-a)^4 +
      Wing l h c₀ c₁ c₂ c₃ c₄*(h-a)^3*(a-l) +
      Middle l h c₀ c₁ c₂ c₃ c₄*(h-a)^2*(a-l)^2 +
      Wing h l c₀ c₁ c₂ c₃ c₄*(h-a)*(a-l)^3 +
      Poly h c₀ c₁ c₂ c₃ c₄*(a-l)^4 := by
  unfold Poly Wing Middle
  ring

theorem Bernstein.positive (hp : Bernstein l h c₀ c₁ c₂ c₃ c₄)
    (hl : l ≤ a) (hh : a ≤ h) : 0 < Poly a c₀ c₁ c₂ c₃ c₄ := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  rcases lt_or_eq_of_le hl with ha|ha
  · have hv := sub_pos.mpr ha
    have hu := sub_nonneg.mpr hh
    apply pos_of_mul_pos_right _ (pow_nonneg (sub_nonneg.mpr (hl.trans hh)) 4)
    rw [poly_identity]
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos h₄ (pow_pos hv 4))
  · exact ha ▸ h₀

/-- Exact change of basis from five equally spaced values. -/
theorem sampled_iff (l h c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Samples (Poly l c₀ c₁ c₂ c₃ c₄) (Poly ((3*l+h)/4) c₀ c₁ c₂ c₃ c₄)
      (Poly ((l+h)/2) c₀ c₁ c₂ c₃ c₄) (Poly ((l+3*h)/4) c₀ c₁ c₂ c₃ c₄)
      (Poly h c₀ c₁ c₂ c₃ c₄) ↔ Bernstein l h c₀ c₁ c₂ c₃ c₄ := by
  have aux (x y : ℝ) (he : x = 3*y) : 0 ≤ x ↔ 0 ≤ y := by
    rw [he]
    exact mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 3)
  unfold Samples Bernstein
  refine and_congr Iff.rfl (and_congr (aux _ _ ?_) (and_congr (aux _ _ ?_)
    (and_congr (aux _ _ ?_) Iff.rfl)))
  · unfold Poly Wing
    ring
  · unfold Poly Middle
    ring
  · unfold Poly Wing
    ring

theorem poly_samples (hl : l ≤ a) (hh : a ≤ h)
    (hs : Samples (Poly l c₀ c₁ c₂ c₃ c₄) (Poly ((3*l+h)/4) c₀ c₁ c₂ c₃ c₄)
      (Poly ((l+h)/2) c₀ c₁ c₂ c₃ c₄) (Poly ((l+3*h)/4) c₀ c₁ c₂ c₃ c₄)
      (Poly h c₀ c₁ c₂ c₃ c₄)) : 0 < Poly a c₀ c₁ c₂ c₃ c₄ :=
  ((sampled_iff l h c₀ c₁ c₂ c₃ c₄).mp hs).positive hl hh

/-- Zero interior coefficients are allowed for (1-a)^4+a^4. -/
theorem quartic_control (hl : 0 ≤ a) (hh : a ≤ 1) :
    0 < Poly a 1 (-4) 6 (-4) 2 :=
  poly_samples hl hh (by norm_num [Samples,Poly])

/-- Positive samples alone can miss a strict negative value. -/
theorem quartic_reject :
    (¬ Samples (3/4) (3/4) (35/4) (99/4) (195/4)) ∧
      Poly (1/8) (3/4) (-16) 64 0 0 < 0 := by
  norm_num [Samples,Poly]

/-- A zero at the right endpoint prevents a strict conclusion. -/
theorem quartic_endpoint : ¬ Samples 1 (3/4) (1/2) (1/4) 0 := by
  norm_num [Samples]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
