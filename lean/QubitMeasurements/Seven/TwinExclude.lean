import QubitMeasurements.Seven.TwinCost

/-! Exclude equality to the upstream vector optimum for the full signed orbit of (13,432). -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {x u : Fin 7 → V3} {w : Fin 12 → ℝ} {p k : ℝ}

theorem radius_floor (he : Transport.Exact x (localMask)) (hg : Geometry x k)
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

theorem domain432 (he : Transport.Exact x (localMask)) (h : Stationary x u k p)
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


theorem Input.exclude (h : Input x w) (ho : normSum x = R 7) : False := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨p,hp⟩ := balanced h.geometry hu h.cap h.pattern ho
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  have hb : 0 ≤ originalBudget x :=
    le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg _ _))
      (mul_nonneg (mul_nonneg (by norm_num) h.paid.le)
        (div_nonneg (sq_nonneg _) h.geometry.missing_pos.le))) (h.full_cost hu)
  have hd := domain432 h.pattern hp hs hb
  have ht := Parameters.passes (s:=params x (w 5) p) fun t hi =>
    scalar_test hs hd hi (h.coupled hp hi)
  exact Boxes.no_chart _ _ _ (Parameters.chart_ok hd ht)

theorem strict432 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack 246780231221331))) :
    normSum x < R 7 := by
  have hu : normSum x ≤ R 7 := (isGreatest_R 7).2 ⟨x,hc,rfl⟩
  obtain ⟨z,w,hz,hi⟩ := place432 σ d hc he
  exact lt_of_le_of_ne hu fun ho => hi.exclude (hz.trans ho)

theorem ratio432 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : SixContacts.AtMax x (Transport.mask σ d (unpack 246780231221331))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨y,hc,ht,hl⟩ := SixContacts.rescale hx he
  rw [← hl]
  exact strict432 σ d hc ht

end

end QubitSettings.Seven.Census.Thirteen.Twin
