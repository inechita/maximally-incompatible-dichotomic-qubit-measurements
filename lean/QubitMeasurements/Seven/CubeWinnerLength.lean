import QubitMeasurements.Seven.CubeWinnerScalar

/-! Equality fixes the axis lengths and the total body energy. No division by individual lengths is needed. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open MarkedPair (ax body axSq bodySq base norm_parts)

theorem totals {A B : ℝ} (hs : A+B = benchmark) (he : 4 * √3 * A = 3 * B) :
    A = √3 / 3 ∧ B = 4/3 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold benchmark at hs
  have hz : (4 * √3 + 3) * (A - √3/3) = 0 := by linarith only [hs,he,hr]
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))
  exact ⟨ha,by linarith only [ha,hs]⟩

theorem equal_axes {a b c : ℝ} (hs : a+b+c = √3/3)
    (ht : a^2+b^2+c^2 = 1/9) : a^2 = 1/27 ∧ b^2 = 1/27 ∧ c^2 = 1/27 := by
  have he := congrArg (fun z : ℝ => z^2) hs
  change (a+b+c)^2 = (√3/3)^2 at he
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
  have hab : a=b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [he,ht,sq_nonneg (b-c),sq_nonneg (a-c),sq_nonneg (a-b)]))
  have hac : a=c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [he,ht,sq_nonneg (b-c),sq_nonneg (a-c),sq_nonneg (a-b)]))
  subst b; subst c
  exact ⟨by linarith only [ht],by linarith only [ht],by linarith only [ht]⟩

structure Lengths (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop where
  a : ‖x 1‖^2 = 1/27
  b : ‖x 3‖^2 = 1/27
  c : ‖x 5‖^2 = 1/27
  bodies : bodySq x = 4/9
  sum : base w = 2/9

theorem Expansion.lengths (h : Expansion x w) (he : normSum x = benchmark) :
    Lengths x w := by
  rw [norm_parts] at he
  obtain ⟨hz,hC,hD⟩ := equality_terms he h.form_le (axis_variance x) (body_variance x)
  obtain ⟨hA,hB⟩ := totals he hz
  rw [hA,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hC
  rw [hB] at hD
  have hx : axSq x = 1/9 := by linarith only [hC]
  have hy : bodySq x = 4/9 := by linarith only [hD]
  unfold ax at hA
  obtain ⟨a,b,c⟩ := equal_axes hA hx
  exact ⟨a,b,c,hy,by linarith only [h.parts,h.charge_zero,hx,hy]⟩

end

end QubitSettings.Seven.Census.CubeWinner
