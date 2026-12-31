import QubitMeasurements.Seven.TenA4Stationary

/-! The two marked projections use the same price. Apply the already proved closed chart bound. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4
open Thirteen.Twin (image long short compare_image)

noncomputable section

variable {S : Finset (Fin 64)}

variable {x u : Fin 7 → V3} {k p : ℝ} {v : Fin 6 → V3}

theorem restrict_flip (he : Rows x S)
    {i : Fin 6} (hi : Marked i) :
    ‖omitted x - (2 : ℝ) • merged x i‖ ^ 2 = 1 := by
  have ha : (∑ j, (1 : Fin 6 → ℤˣ) j • merged x j) = omitted x := by
    simp [merged, omitted, rest, Fin.sum_univ_succ]
    abel
  have hb := (he.pattern _).mpr (he.motif.marked i hi)
  rw [← merged_slack] at hb
  rw [turn_sum, ha, Pi.one_apply, one_smul, two_smul] at hb
  rw [two_smul]
  exact (sub_eq_zero.mp hb).symm

theorem full_flips (he : Rows x S) :
    ‖omitted x - (2 : ℝ) • (-x 1)‖ ^ 2 = 1 ∧
    ‖omitted x - (2 : ℝ) • x 3‖ ^ 2 = 1 ∧ ‖omitted x - (2 : ℝ) • (-x 4)‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show omitted x - (2 : ℝ) • (-x 1) = center x + x 3 by
      unfold omitted center; rw [two_smul]; abel]
    exact (corners he).1
  · simpa [merged] using restrict_flip he (i := 1) (Or.inr (Or.inl rfl))
  · simpa [merged] using restrict_flip he (i := 4) (Or.inr (Or.inr rfl))

theorem project_full (hu : Directions x u) (he : Rows x S)
    (hg : Geometry x k) :
    inner ℝ (image (long 5) u) (omitted x) = -originalBracket x k := by
  obtain ⟨h1,h3,h4⟩ := full_flips he
  have hn (i : Fin 7) : -x i = ‖-x i‖ • (-u i) := by rw [norm_neg, smul_neg, ← hu.along]
  have ha := tight_projection hg (hn 1) h1
  have hb := tight_projection hg (hu.along 3) h3
  have hd := tight_projection hg (hn 4) h4
  rw [inner_neg_left, norm_neg] at ha hd
  have ht : image (long 5) u = u 1 - u 3 + u 4 := by
    simp [image, long, Fin.sum_univ_succ]
    abel
  rw [ht, inner_add_left, inner_sub_left, originalBracket]
  linarith

theorem project_short (he : Rows x S) (hg : Geometry x k)
    (hv : Directions (merged x) v) :
    inner ℝ (image (short 5) v) (omitted x) = -bracket x k := by
  have ht : image (short 5) v = -(v 0 + v 1 + v 4) := by
    simp [image,short,Fin.sum_univ_succ]
    abel
  have proj {i : Fin 6} (hi : Marked i) :=
    tight_projection hg (hv.along i) (restrict_flip he hi)
  rw [ht,inner_neg_left,neg_inj]
  rw [inner_add_left, inner_add_left,
    proj (i := 0) (Or.inl rfl),
    proj (i := 1) (Or.inr (Or.inl rfl)),
    proj (i := 4) (Or.inr (Or.inr rfl))]
  simp [merged, bracket]
  unfold charge
  have hp := hg.g_pos
  have hd := hg.d_pos
  field_simp
  ring

theorem Input.full_cost (h : Input x S k) (hu : Directions x u) :
    2 * errorSq x u + 2 * k * (originalBracket x k ^ 2 / (1 - 8*k)) ≤
      originalBudget x := by
  apply le_trans _ (h.full hu)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (compare_image h.geometry (project_full hu h.pattern h.geometry)) (mul_nonneg (by norm_num) h.paid.le))

theorem Input.short_cost (h : Input x S k) (hv : Directions (merged x) v) :
    2 * errorSq (merged x) v + 2 * k * (bracket x k ^ 2 / (1 - 8*k)) ≤
      budget (merged x) := by
  apply le_trans _ (h.reduced hv)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (compare_image h.geometry (project_short h.pattern h.geometry hv)) (mul_nonneg (by norm_num) h.paid.le))

theorem Input.coupled (h : Input x S k) (hs : Stationary x u k p)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ testValue x k p t := by
  obtain ⟨v,hv⟩ := directions_exist (merged x)
  have hm := h.short_cost hv
  have ho := h.full_cost hs.unit
  have hh := blend x u v t
  rw [discrepancy_eq hs hv] at hh
  apply sub_nonneg.mpr
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hm) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ho) ht.1))

theorem radius_floor (he : Rows x S) (hg : Geometry x k)
    (hd : ‖x 3‖ < 47 / 100) : 9 / 2500 < 1 - 8 * k := by
  have hn := (full_flips he).2.1
  have hv : ‖omitted x - (2 : ℝ) • x 3‖ = 1 := by
    nlinarith [norm_nonneg (omitted x - (2 : ℝ) • x 3)]
  have ha : inner ℝ (x 3) (omitted x) = ‖x 3‖ ^ 2 - 2 * k := by
    rw [norm_sub_sq_real, hg.missing_sq, real_inner_smul_right, real_inner_comm, norm_smul,
      mul_pow] at hn
    norm_num at hn
    linarith
  have hb := real_inner_le_norm (-x 3) (omitted x - (2 : ℝ) • x 3)
  rw [inner_neg_left, inner_sub_right, real_inner_smul_right, ha, real_inner_self_eq_norm_sq,
    hv, norm_neg] at hb
  nlinarith only [hb, hd, sq_nonneg (‖x 3‖ - 47 / 100)]

theorem domain (he : Rows x S) (h : Stationary x u k p)
    (hs : benchmark ≤ normSum x) (hb : 0 ≤ originalBudget x) : (params x k p).Domain := by
  obtain ⟨hl, hf⟩ := length_box hs hb
  refine ⟨?_, hf, h.g_pos, h.r_pos, ⟨h.p_pos, h.lengths.2.2⟩, h.positive,
    radius_floor he h.toGeometry (hl 3).2, h.price, h.bound, h.lengths.1, h.contrast⟩
  intro l hmem
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hl 0
  · exact hl 1
  · exact hl 3
  · exact hl 4


theorem Input.exclude (h : Input x S k) (ho : normSum x = R 7) : False := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨p,hp⟩ := balanced h.geometry hu h.cap h.pattern ho
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  have hb : 0 ≤ originalBudget x :=
    le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg _ _))
      (mul_nonneg (mul_nonneg (by norm_num) h.paid.le)
        (div_nonneg (sq_nonneg _) h.geometry.missing_pos.le))) (h.full_cost hu)
  have hd := domain h.pattern hp hs hb
  have ht := Parameters.passes (s:=params x k p) fun t hi =>
    scalar_test hs hd hi (h.coupled hp hi)
  exact Boxes.no_chart _ _ _ (Parameters.chart_ok hd ht)

end

end QubitSettings.Seven.Census.Deletion.Ten.Paired
