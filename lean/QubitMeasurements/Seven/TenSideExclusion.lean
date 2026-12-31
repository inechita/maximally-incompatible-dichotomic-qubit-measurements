import QubitMeasurements.Seven.TenSideProjection
import QubitMeasurements.Seven.TenSideFrame

/-! Obtain the positive length floor before dividing by any of the two candidate lengths. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4

noncomputable section

variable {S : Finset (Fin 64)}

variable {x : Fin 7 → V3} {k : ℝ}

theorem reject_equality (hc : maxSignedSum x ≤ 1) (he : Rows x S)
    (hg : Geometry x k)
    (full : ∀ {u}, Directions x u →
      2 * errorSq x u + 2 * k * min (common fullMark u) (1 / 7) ≤ originalBudget x)
    (reduced : ∀ {v}, Directions (merged x) v →
      2 * errorSq (merged x) v + 2 * k * min (common shortMark v) 1 ≤ budget (merged x))
    (ho : normSum x = R 7) : False := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨v,hv⟩ := directions_exist (merged x)
  obtain ⟨p,hp⟩ := balanced hg hu hc he ho
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  have hk : 0 ≤ 2 * k := mul_nonneg (by norm_num) hg.positive.le
  have hb : 0 ≤ originalBudget x :=
    le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg _ _))
      (mul_nonneg hk (le_min (common_nonneg _ _) (by norm_num)))) (full hu)
  have hd := domain he hp hs hb
  have ht := third_positive hs hb
  obtain ⟨h6,h7⟩ := two_budgets hs hd
  let s := actual x k p
  have h6' : 2 * errorSq (merged x) v ≤ s.six - 2 * k * min (price6 s) 1 := by
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min ?_ le_rfl) hk)) ((reduced hv).trans h6)
    exact le_min (short_projection hc hg ht hv p false) (short_projection hc hg ht hv p true)
  have h7' : 2 * errorSq x u ≤ s.seven - 2 * k * min (price7 s) (1 / 7) := by
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min ?_ le_rfl) hk)) ((full hu).trans h7)
    exact le_min (full_projection hc he hg ht hu p false) (full_projection hc he hg ht hu p true)
  apply reject_one_sided hd
  apply eliminate_blend
  intro t ht
  have hh := blend x u v t
  rw [discrepancy_eq hp hv] at hh
  apply sub_nonneg.mpr
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left h6' (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h7' ht.1))

end

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
