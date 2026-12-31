import QubitMeasurements.Seven.TwinPull

/-! Two exceptional rows and three tight replacements force the A4 geometry. The strict slack at word 16 rules out singular endpoints. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

theorem corners {x : Fin 7 → V3} (he : Transport.Exact x (localMask)) :
    ‖center x + x 3‖ ^ 2 = 1 ∧ ‖center x - x 3‖ ^ 2 = 1 ∧
    ‖center x + x 3 - (2 : ℝ) • x 0‖ ^ 2 = 1 ∧
    ‖center x - x 3 - (2 : ℝ) • x 0‖ ^ 2 = 1 ∧
    ‖center x - x 3 - (2 : ℝ) • x 1‖ ^ 2 = 1 := by
  have ht (t : Fin 64) (h : t ∈ localMask) : ‖row x t‖ ^ 2 = 1 :=
    (sub_eq_zero.mp ((he t).mpr h)).symm
  have hr (a b : ℤˣ) (h : liftWord (flip a b) ∈ localMask) :
      ‖a • (x 0 - x 1) + b • x 3 + rest x‖ ^ 2 = 1 := by
    rw [replacement]
    symm
    rw [← sub_eq_zero, merged_slack]
    exact (he _).mpr h
  refine ⟨by rw [← plus_row]; exact ht _ (by decide +kernel),
    by rw [← minus_row]; exact ht _ (by decide +kernel), ?_, ?_, ?_⟩
  · convert hr (-1) 1 (by decide +kernel) using 3
    simp [center, two_smul, Units.smul_def]
    abel
  · convert hr (-1) (-1) (by decide +kernel) using 3
    simp [center, two_smul, Units.smul_def]
    abel
  · convert hr 1 (-1) (by decide +kernel) using 3
    simp [center, two_smul, Units.smul_def]
    abel

theorem derive_geometry {x : Fin 7 → V3} {k : ℝ} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (localMask)) (hk : 0 < k)
    (hy : inner ℝ (x 0 - x 1) (x 3) = -k) (hm : 1 - ‖omitted x‖ ^ 2 = 8 * k) :
    Geometry x k := by
  obtain ⟨ep, em, ap, am, bm⟩ := corners he
  have hp := flip_inner ep ap
  have hq := flip_inner em am
  have hb := flip_inner em bm
  rw [inner_add_right] at hp
  rw [inner_sub_right] at hq hb
  rw [norm_add_sq_real] at ep
  rw [norm_sub_sq_real] at em
  have had : inner ℝ (x 0) (x 3) = 0 := by linarith
  have hbd : inner ℝ (x 1) (x 3) = k := by rw [inner_sub_left] at hy; linarith
  have hbn : inner ℝ (x 1) (center x) = ‖x 1‖ ^ 2 + k := by linarith
  have hr : ‖center x‖ ^ 2 = 1 - ‖x 3‖ ^ 2 := by linarith
  have ht : ‖(2 : ℝ) • (x 0 + x 3) - omitted x‖ ^ 2 < 1 := by
    rw [← extra_row]
    exact sub_pos.mp (((Transport.exact_iff_strict hc _).mp he).2 16 (by decide +kernel))
  have hf : ‖(2 : ℝ) • x 3 - omitted x‖ ^ 2 = 1 := by
    rw [show (2 : ℝ) • x 3 - omitted x = -(center x - x 3 - (2 : ℝ) • x 1) by
      unfold omitted center; rw [two_smul, two_smul]; abel, norm_neg]
    exact bm
  have ha : x 0 ≠ 0 := by
    intro hz
    rw [hz, zero_add, hf] at ht
    exact lt_irrefl _ ht
  have hn : center x ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hbn
    nlinarith [sq_nonneg ‖x 1‖]
  refine ⟨hk, by linarith, hr, by linarith, had, hbn, hbd, norm_pos_iff.mpr ha,
    norm_pos_iff.mpr ?_, norm_pos_iff.mpr ?_, ?_, norm_pos_iff.mpr ?_, by linarith, ?_⟩
  · intro hz
    rw [hz, inner_zero_left] at hbd
    exact hk.ne hbd
  · intro hz
    rw [hz, inner_zero_right] at hbd
    exact hk.ne hbd
  · rw [← hr]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  · intro hz
    rw [hz, inner_zero_left] at hy
    linarith
  · have ho : omitted x ≠ 0 := by
      intro hz
      rw [hz, sub_zero, norm_smul] at ht
      rw [hz, sub_zero, norm_smul] at hf
      norm_num [mul_pow, norm_add_sq_real, had] at hf ht
      nlinarith [sq_nonneg ‖x 0‖]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr ho)]


theorem Input.geometry {x : Fin 7 → V3} {w : Fin 12 → ℝ} (h : Input x w) :
    Geometry x (w 5) := by
  apply derive_geometry h.cap h.pattern h.paid _ h.missing
  have hh := corners h.pattern
  have hf := flip_inner hh.1 hh.2.2.1
  have hg := flip_inner hh.2.1 hh.2.2.2.1
  have hb := flip_inner hh.2.1 hh.2.2.2.2
  have hr := h.missing
  have he : omitted x = center x + x 3 - (2 : ℝ) • x 1 := by
    unfold omitted center
    rw [two_smul]
    abel
  rw [he,norm_sub_sq_real,hh.1,norm_smul,mul_pow,real_inner_smul_right,
    real_inner_comm (x 1),inner_add_right] at hr
  norm_num at hr
  rw [inner_add_right] at hf
  rw [inner_sub_right] at hg hb
  rw [inner_sub_left]
  linarith

end

end QubitSettings.Seven.Census.Thirteen.Twin
