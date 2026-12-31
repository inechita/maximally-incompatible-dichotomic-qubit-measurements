import QubitMeasurements.Seven.MinorExpand
import QubitMeasurements.Seven.MinorRank

/-!
# A sign obstruction for two vectors perpendicular to the same pair

An auxiliary direction distinguishes the pair from opposite multiples.
No independence, normalization, or nonvanishing assumption is needed.
-/

namespace QubitSettings.Seven.Census.Minor

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The mixed determinant splits into a two-vector Gram determinant
and a factor whose strict sign follows from the three final pairings. -/
theorem mixed_block (a b u v w p : V3)
    (hab : inner ℝ a b < 0) (haw : 0 < inner ℝ a w) (hbw : 0 < inner ℝ b w)
    (hau : inner ℝ a u = 0) (hav : inner ℝ a v = 0)
    (hbu : inner ℝ b u = 0) (hbv : inner ℝ b v = 0)
    (huv : 0 < inner ℝ u v) (hup : inner ℝ u p < 0) (hvp : 0 < inner ℝ v p) :
    False := by
  have h := cross_minor_zero ![a, b, u, v] ![a, b, u, p]
  rw [expand] at h
  have hf : (inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ a b) *
      (inner ℝ u u * inner ℝ v p - inner ℝ u p * inner ℝ u v) = 0 := by
    simpa [two, real_inner_comm a b, real_inner_comm u v,
      real_inner_comm a u, real_inner_comm a v, real_inner_comm b u, real_inner_comm b v,
      hau, hav, hbu, hbv] using h
  have hp : 0 < inner ℝ u u * inner ℝ v p - inner ℝ u p * inner ℝ u v :=
    sub_pos.mpr ((mul_neg_of_neg_of_pos hup huv).trans_le
      (mul_nonneg real_inner_self_nonneg hvp.le))
  have hz := (mul_eq_zero.mp hf).resolve_right hp.ne'
  have hn : (inner ℝ a a) • b - (inner ℝ a b) • a = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    linear_combination inner ℝ a a * hz
  have hw := congrArg (fun t => inner ℝ t w) hn
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at hw
  exact (sub_pos.mpr ((mul_neg_of_neg_of_pos hab haw).trans_le
    (mul_nonneg real_inner_self_nonneg hbw.le))).ne' hw

end QubitSettings.Seven.Census.Minor
