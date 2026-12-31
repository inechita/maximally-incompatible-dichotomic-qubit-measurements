import QubitMeasurements.Seven.ConeTuple
import QubitMeasurements.Seven.ConeExtreme

/-!
# Directions for homogeneous Gram calculations

The numerator has the sign used in the clipping output, positive for
opposite signs of the word and negative for equal signs. Any strictly
positive common divisor for a ray can be absorbed into that ray's
coefficient. Diagonal entries are still the squared column lengths.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

def numerator (r : ZVec) (i j : Fin 7) : ℤ :=
  -∑ t, r t * feature t i j

theorem numerator_eq (r : ZVec) (i j : Fin 7) :
    (numerator r i j : ℝ) = 128 * off (liftZ r) i j := by
  simp [numerator, off, liftZ]
  ring

theorem liftZ_inj : Function.Injective liftZ := by
  intro r s h
  ext t
  have he := congrFun h t
  unfold liftZ at he
  exact_mod_cast he

/-- The recursive construction is exact as a set of directions.
Positive multiples of the same ray need not have identical integer codes. -/
theorem extreme_iff {a : Fin 11} {m : ℕ} {x : Vec} :
    Extreme (sectionSpace a m) Finset.univ x ↔
    ∃ r ∈ rays a m, ∃ c : ℝ, 0 < c ∧ x = c • liftZ r := by
  have h := complete a m
  rw [← ray_iff_extreme h.separates]
  constructor
  · intro hx
    obtain ⟨u, hu, hu'⟩ := h.covers _ hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨r, hr, hu'⟩
  · rintro ⟨r, hr, c, hc, rfl⟩
    have hray := h.rays _ (Finset.mem_image_of_mem liftZ hr)
    refine hray.transfer h.separates
      ⟨(sectionSpace a m).smul_mem c hray.1.1, fun j hj => mul_nonneg hc.le (hray.1.2 j hj)⟩
      (smul_ne_zero hc.ne' hray.2.1) ?_
    intro j _ hj
    rw [Pi.smul_apply, hj, smul_zero]

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Common strictly positive coefficients work on all off-diagonal entries.
The rescaling g may vary by ray. It does not depend on (i,j). -/
theorem directions {a : Fin 11} {m : ℕ} {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (hx : Transport.Exact x (retained a m))
    (g : ZVec → ℝ) (hg : ∀ r ∈ rays a m, 0 < g r) :
    ∃ d : ZVec → ℝ, (∀ r ∈ rays a m, 0 < d r) ∧
      ∀ i j, i ≠ j → inner ℝ (x i) (x j) =
        ∑ r ∈ rays a m, d r * ((numerator r i j : ℝ) / g r) := by
  obtain ⟨c, hp, he⟩ := tuple_exact hc hx
  refine ⟨fun r => c (liftZ r) * g r / 128, fun r hr => ?_, ?_⟩
  · exact div_pos (mul_pos (hp _ (Finset.mem_image_of_mem liftZ hr)) (hg r hr)) (by norm_num)
  intro i j hij
  rw [he.gram i j hij, lifted, Finset.sum_image liftZ_inj.injOn]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [numerator_eq]
  have hn := (hg r hr).ne'
  field_simp

end QubitSettings.Seven.Census.Cone
