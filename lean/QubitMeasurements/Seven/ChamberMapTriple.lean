import QubitMeasurements.Seven.ActiveRankEndpoint

/-! Triple products and a fixed perturbation direction. The leading coefficient of every distinct triple is a nonzero Vandermonde product. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

noncomputable def det (u v w : E) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

def Generic (x : Cols) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (x i) (x j) (x k) ≠ 0

noncomputable def moment (i : Fin 7) : E :=
  WithLp.toLp 2 ![1, (i.val : ℝ), (i.val : ℝ)^2]

theorem vandermonde (i j k : Fin 7) :
    det (moment i) (moment j) (moment k) =
      ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
  simp [det,moment]
  ring

theorem moment_generic : Generic moment := by
  have aux (i j : Fin 7) (h : i ≠ j) : (j.val : ℝ) - i.val ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show j.val ≠ i.val from fun e => h (Fin.ext e.symm))
  intro i j k hij hik hjk
  rw [vandermonde]
  exact mul_ne_zero (mul_ne_zero (aux i j hij) (aux i k hik)) (aux j k hjk)

theorem det_smul (a b c : ℝ) (x y z : E) :
    det (a • x) (b • y) (c • z) = a * b * c * det x y z := by
  simp [det]
  ring

theorem det_swap (x y z : E) : det x z y = -det x y z := by
  unfold det
  ring

theorem det_first (x y z : E) : det y x z = -det x y z := by
  unfold det
  ring

set_option maxHeartbeats 1200000 in
theorem cubic (x y z u v w : E) (t : ℝ) :
    det (x + t • u) (y + t • v) (z + t • w) =
      det x y z + t * ((det u y z + det x v z + det x y w) +
        t * ((det u v z + det u y w + det x v w) + t * det u v w)) := by
  simp [det]
  ring

end QubitSettings.Seven.Census.Arrangement
