import QubitMeasurements.Seven.CensusWalkComplete

/-! The same necessary conditions apply above the six-setting value, without assuming optimality. A parallel pair would merge into a feasible six-column tuple with unchanged score. An exact mask includes every tie. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes Realized contacts exact_contacts merge)
open Parallel (area)
open Transport (Exact)
open scoped RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V} {S : Finset W}

theorem gap_nonparallel (hf : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    {i j : Fin 7} (hij : i ≠ j) (r : ℝ) : x i ≠ r • x j := by
  intro h
  have bad (s : ℤˣ) (hs : ‖s • x i + x j‖ = ‖x i‖ + ‖x j‖) : False := by
    linarith only [merge hf hij s,hs,hg]
  have add (s : ℝ) : s • x j + x j = (s + 1) • x j := by rw [add_smul,one_smul]
  rcases le_total 0 r with hr | hr
  · apply bad 1
    rw [one_smul,h,add,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ r + 1),abs_of_nonneg hr]
    ring
  · apply bad (-1)
    rw [h]
    simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul]
    rw [← neg_smul,add,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ -r + 1),abs_of_nonpos hr]
    ring

theorem gap_nonzero (hf : maxSignedSum x ≤ 1) (hg : R 6 < normSum x) (i : Fin 7) :
    x i ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  simpa using gap_nonparallel hf hg hj.symm 0

theorem gap_area (hf : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    {i j : Fin 7} (hij : i ≠ j) : area (x i) (x j) ≠ 0 := by
  intro ha
  have h : ⟪x i,x i⟫ ≠ 0 := fun he => gap_nonzero hf hg i (inner_self_eq_zero.mp he)
  apply gap_nonparallel hf hg hij.symm (⟪x i,x i⟫⁻¹ * ⟪x i,x j⟫)
  rw [mul_smul,← Parallel.collapse ha,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem gap_filters (hf : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    (he : Exact x S) (hc : 12 ≤ S.card) : Passes S ∧ Realized S := by
  have h : S = contacts x := Finset.ext fun t => (he t).symm.trans (exact_contacts x t)
  subst S
  have hn := gap_nonzero hf hg
  refine ⟨⟨hc,fun _ ht => ContactRank.degree hf hn ht,?_,ContactRank.outside hf⟩,
    x,fun t ht => ⟨Parallel.probe x t,ContactRank.inward hf hn ht⟩⟩
  intro i j u v hij huv hiu hiv hju hjv
  have h := Parallel.mixed_zero (p := x v) (ContactRank.square_orthogonal hiu)
    (ContactRank.square_orthogonal hiv) (ContactRank.square_orthogonal hju)
    (ContactRank.square_orthogonal hjv)
  exact (mul_ne_zero (gap_area hf hg hij) (gap_area hf hg huv)) h

end QubitSettings.Seven.Census.Deletion
