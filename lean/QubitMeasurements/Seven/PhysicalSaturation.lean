import QubitMeasurements.Seven.PhysicalParent

/-!
# Recovering the full vector orbit from the measurement lines

The positive probabilities of the explicit parent force every cube contact
to be tight for any optimizer whose directions are those of the cube.
This avoids assuming that identifying a line determines a column length.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Physical

open Companion (dir V Sign)
open Parent (prob point)
local notation "Word" => Sign 7

private theorem positive_price (s : Word) (he : energy s = 27) : 0 < prob s := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have lo : 0 < Parent.mix := div_pos (by nlinarith) (by positivity)
  have hi : Parent.mix < 1 := by
    rw [Parent.mix, div_lt_iff₀ (by positivity)]
    nlinarith
  have ha : 0 < Parent.a := div_pos (sub_pos.mpr hi) (by norm_num)
  have hb : 0 < Parent.b := div_pos lo (by norm_num)
  by_cases e : (s 3 : ℤ) + s 4 + s 5 + s 6 = 0
  · simpa [prob,Parent.mark,he,e] using ha
  · simpa [prob,Parent.mark,he,e] using hb

variable {x : Fin 7 → V}

private theorem parent_pairing (h : dir ∘ x = dir ∘ witness) :
    (3 / (4 + √3)) * normSum x =
      ∑ s : Word, ⟪prob s • point s, ∑ i, s i • x i⟫ := by
  have he (i : Fin 7) : ⟪Bloch.direction witness i,x i⟫ = ‖x i‖ := by
    change ⟪(dir ∘ witness) i,x i⟫ = ‖x i‖
    rw [← h,Function.comp_apply,Companion.dir_inner]
  unfold normSum
  rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [← he i,← real_inner_smul_left,← Parent.marginal i,sum_inner]
  rw [Finset.sum_comm]
  simp only [inner_sum,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,
    real_inner_smul_left,real_inner_smul_right]

theorem aligned_tight (hf : maxSignedSum x ≤ 1) (hl : benchmark ≤ normSum x)
    (h : dir ∘ x = dir ∘ witness) (s : Word) (he : energy s = 27) :
    ‖∑ i, s i • x i‖ = 1 := by
  let f (t : Word) := ⟪prob t • point t, ∑ i, t i • x i⟫
  have bound (t : Word) : f t ≤ prob t * ‖∑ i, t i • x i‖ := by
    unfold f
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Parent.nonneg t)]
    exact mul_le_of_le_one_right (Parent.nonneg t) (maxSignedSum_le_iff.mp witness_cap.le t)
  have upper (t : Word) : f t ≤ prob t :=
    (bound t).trans (mul_le_of_le_one_right (Parent.nonneg t) (maxSignedSum_le_iff.mp hf t))
  have eq : (∑ t, (prob t - f t)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun t _ => sub_nonneg.mpr (upper t))
    rw [Finset.sum_sub_distrib, Parent.total,sub_nonpos]
    change 1 ≤ ∑ t : Word, ⟪prob t • point t, ∑ i, t i • x i⟫
    rw [← parent_pairing h,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold benchmark at hl
    linarith
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ => sub_nonneg.mpr (upper t))).mp eq s (Finset.mem_univ s)
  refine le_antisymm (maxSignedSum_le_iff.mp hf s) (le_of_mul_le_mul_left ?_ (positive_price s he))
  rw [mul_one]
  exact (sub_eq_zero.mp e).trans_le (bound s)

theorem aligned_cube (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (h : dir ∘ x = dir ∘ witness) : Rotated x witness := by
  refine (Census.CubeWinner.winning_optimizer hf hl ?_).2
  obtain ⟨σ,d,ht⟩ := Census.CubeWinner.witness_carries
  refine ⟨σ,d,fun t hm => ?_⟩
  have he : energy (Slack.word t) = 27 := by
    apply (contact_iff _).mp
    have hh := ht t hm
    unfold Slack.deficit at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [one_pow]; exact (sub_eq_zero.mp hh).symm)
  unfold Slack.deficit
  rw [aligned_tight hf (benchmark_le_R.trans_eq hl.symm) h _ he,one_pow,sub_self]

theorem directions_rigid (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (hr : Rotated (dir ∘ x) (dir ∘ witness)) : Rotated x witness := by
  have rev : Companion.Related (dir ∘ witness) (dir ∘ x) :=
    (related_iff_rotated.mpr hr).symm
  obtain ⟨y,hy,he⟩ := Companion.lift_directions rev
  have rel : Related y x := hy
  have hv := aligned_cube (rel.cap.trans_le hf) (rel.length.trans hl) he
  exact related_iff_rotated.mp (Census.CubeWinner.compose rel.symm (related_iff_rotated.mpr hv))

end QubitSettings.Seven.Physical
