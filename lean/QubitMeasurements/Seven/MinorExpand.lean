import QubitMeasurements.Seven.ConeNormalized

/-!
# A four-by-four minor in complementary column pairs

Group the Laplace expansion by the columns used by the first two rows.
This keeps the same six products for every direction certificate.
-/

namespace QubitSettings.Seven.Census.Minor

noncomputable def two (A : Matrix (Fin 4) (Fin 4) ℝ) (i j k l : Fin 4) : ℝ :=
  A i k * A j l - A i l * A j k

theorem expand (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = two A 0 1 0 1 * two A 2 3 2 3 - two A 0 1 0 2 * two A 2 3 1 3 +
      two A 0 1 0 3 * two A 2 3 1 2 + two A 0 1 1 2 * two A 2 3 0 3 -
      two A 0 1 1 3 * two A 2 3 0 2 + two A 0 1 2 3 * two A 2 3 0 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, two]
  ring!

end QubitSettings.Seven.Census.Minor
