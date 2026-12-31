import QubitMeasurements.Seven.ActiveRankDegree

/-! Necessary tests for the census. Every filter here is derived from the exact contact set. No classification of arrangements or coverage by a list of keys is used. The contact mask includes all ties. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Parallel (area)
open Interpolation (tope table interpolate_deficit)

theorem nonparallel (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    {i j : Fin 7} (hij : i ≠ j) (r : ℝ) : x i ≠ r • x j := by
  intro h
  have bad (σ : ℤˣ) (hs : ‖σ • x i + x j‖ = ‖x i‖ + ‖x j‖) : False := by
    linarith only [merge hf hij σ,hs,hl,deletion_gap]
  have hs (s : ℝ) : s • x j + x j = (s + 1) • x j := by rw [add_smul,one_smul]
  rcases le_total 0 r with hr | hr
  · apply bad 1
    rw [one_smul,h,hs,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ r + 1),abs_of_nonneg hr]
    ring
  · apply bad (-1)
    simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul]
    rw [h,← neg_smul,hs,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ -r + 1),abs_of_nonpos hr]
    ring

theorem pair_area (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    {i j : Fin 7} (hij : i ≠ j) : area (x i) (x j) ≠ 0 := by
  intro ha
  have h : ⟪x i,x i⟫ ≠ 0 := fun he => nonzero_of_optimal hf hl i (inner_self_eq_zero.mp he)
  apply nonparallel hf hl hij.symm (⟪x i,x i⟫⁻¹ * ⟪x i,x j⟫)
  rw [mul_smul,← Parallel.collapse ha,smul_smul,inv_mul_cancel₀ h,one_smul]

def NoRectangle (S : Finset (Fin 64)) : Prop :=
  ∀ i j u v : Fin 7, i ≠ j → u ≠ v → SquareOn S i u → SquareOn S i v →
    SquareOn S j u → SquareOn S j v → False

theorem no_rectangle (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) :
    NoRectangle (contacts x) := by
  intro i j u v hij huv hiu hiv hju hjv
  have h := Parallel.mixed_zero (p := x v) (square_orthogonal hiu) (square_orthogonal hiv)
    (square_orthogonal hju) (square_orthogonal hjv)
  exact (mul_ne_zero (pair_area hf hl hij) (pair_area hf hl huv)) h

def Outside (S : Finset (Fin 64)) : Prop :=
  ∀ (a : Fin 11) (t : Fin 64), t ∉ S →
    ∃ k : Fin 22, 0 < table a t k ∧ tope a k ∉ S

theorem outside (hf : maxSignedSum x ≤ 1) : Outside (contacts x) := by
  intro a t ht
  have hs := (Transport.exact_iff_strict hf _).mp (exact_contacts x)
  have he := hs.2 t ht
  rw [interpolate_deficit a x t] at he
  by_contra! h
  refine (not_le_of_gt he) (Finset.sum_nonpos fun k _ => ?_)
  by_cases hc : tope a k ∈ contacts x
  · rw [hs.1 _ hc,mul_zero]
  · have hn : table a t k ≤ 0 := le_of_not_gt (fun hp => hc (h k hp))
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (hs.2 _ hc).le

/-- Every quantity here is a finite predicate on a set of antipodal pairs. -/
def Passes (S : Finset (Fin 64)) : Prop :=
  12 ≤ S.card ∧ (∀ t ∈ S, (neighbors S t).card ≤ 3) ∧ NoRectangle S ∧ Outside S

instance (S : Finset (Fin 64)) (i j : Fin 7) : Decidable (SquareOn S i j) := by
  unfold SquareOn
  infer_instance

instance (S : Finset (Fin 64)) : Decidable (Outside S) := by
  unfold Outside
  infer_instance

instance (S : Finset (Fin 64)) : Decidable (NoRectangle S) := by
  unfold NoRectangle
  infer_instance

instance (S : Finset (Fin 64)) : Decidable (Passes S) := by
  unfold Passes
  infer_instance

theorem passes (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (hc : 12 ≤ (contacts x).card) : Passes (contacts x) :=
  ⟨hc,fun _ ht => degree hf (nonzero_of_optimal hf hl) ht,no_rectangle hf hl,outside hf⟩

end QubitSettings.Seven.Census.ContactRank
