import QubitMeasurements.Seven.Ten471Matched

/-!
# Three consecutive equal sides

Both endpoint tests matter. The one at B alone permits a spurious
large-angle interval, excluded by the test at A.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem equal_arc {A B C D : V} {K : ℝ}
    (hK : 0 < K) (ha : 0 < ‖A‖)
    (hp : Balance A B (A-B-C+D)) (hq : Balance B C (A+B-C+D))
    (hk₁ : ‖A-B-C+D‖^2 = K^2) (hk₂ : ‖A+B-C+D‖^2 = K^2)
    (ha₁ : ‖A‖^2 ≤ inner ℝ (A+B+C) A)
    (hb₁ : ‖B‖^2 ≤ inner ℝ (A+B+C) B) :
    ‖A‖ / K ≤ 1 / 2 ∧
    ‖A+B+C‖ = K * (3*(‖A‖ / K) - 4*(‖A‖ / K)^3) := by
  let s := ‖A‖ / K
  have hs : K*s = ‖A‖ := mul_div_cancel₀ _ hK.ne'
  have hs₂ : K^2 * s^2 = ‖A‖^2 := by rw [← mul_pow,hs]
  have lin (v : V) : inner ℝ (A+B+C) v = (3-4*s^2) * inner ℝ B v := by
    have p := congrArg (fun z : V => inner ℝ z v) hp.axial
    have q := congrArg (fun z : V => inner ℝ z v) hq.axial
    simp only [hk₁,real_inner_smul_left,inner_add_left,inner_sub_left] at p
    simp only [hk₂,real_inner_smul_left,inner_add_left,inner_sub_left,← hp.same] at q
    apply mul_left_cancel₀ (pow_ne_zero 2 hK.ne')
    rw [inner_add_left, inner_add_left]
    have ht : K^2 * s^2 * inner ℝ B v = ‖A‖^2 * inner ℝ B v := by rw [hs₂]
    linarith only [p,q,ht]
  have hAB : inner ℝ A B = (1-2*s^2) * ‖A‖^2 := by
    have p := hp.gram
    rw [hk₁,norm_sub_sq_real,← hp.same] at p
    apply mul_left_cancel₀ (pow_ne_zero 2 hK.ne')
    have ht : K^2 * s^2 * ‖A‖^2 = ‖A‖^2 * ‖A‖^2 := by rw [hs₂]
    linarith only [p,ht]
  have hb : 1 ≤ 3-4*s^2 := by
    rw [lin B,real_inner_self_eq_norm_sq,← hp.same] at hb₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    rwa [one_mul]
  have hprod : 1 ≤ (3-4*s^2) * (1-2*s^2) := by
    rw [lin A,real_inner_comm A B,hAB] at ha₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    rwa [one_mul,mul_assoc]
  constructor
  · change s ≤ 1/2
    by_contra! hh
    have h₁ : 0 < 1-s^2 := by linarith only [hb]
    have h₂ : 1-4*s^2 < 0 := by linarith only [hh,sq_nonneg (s-1/2)]
    linarith only [hprod,mul_neg_of_pos_of_neg h₁ h₂]
  · have hw : A+B+C = (3-4*s^2) • B := by
      let v := (A+B+C) - (3-4*s^2) • B
      have e := sub_eq_zero.mpr (lin v)
      rw [← real_inner_smul_left,← inner_sub_left] at e
      change inner ℝ v v = 0 at e
      rw [real_inner_self_eq_norm_sq] at e
      exact sub_eq_zero.mp (show v = 0 from norm_eq_zero.mp (sq_eq_zero_iff.mp e))
    have hm : 0 ≤ 3-4*s^2 := by linarith only [hb]
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,← hp.same]
    change (3-4*s^2) * ‖A‖ = K * (3*s - 4*s^3)
    calc
      _ = (3-4*s^2) * (K*s) := by rw [hs]
      _ = _ := by ring

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
