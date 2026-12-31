import QubitMeasurements.Seven.TwinStationary

/-! Both marked images project onto the same omitted word. The marked normal has negative orientation on the six-column side. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {x u : Fin 7 → V3} {k : ℝ} {v : Fin 6 → V3}

theorem marked_rows : ∀ i, Marked i → liftWord (turn 1 i) ∈ localMask := by
  unfold Marked
  decide +kernel

theorem restrict_flip (he : Transport.Exact x (localMask))
    {i : Fin 6} (hi : Marked i) :
    ‖omitted x - (2 : ℝ) • merged x i‖ ^ 2 = 1 := by
  have ha : (∑ j, (1 : Fin 6 → ℤˣ) j • merged x j) = omitted x := by
    simp [merged, omitted, rest, Fin.sum_univ_succ]
    abel
  have hb := (he _).mpr (marked_rows i hi)
  rw [← merged_slack] at hb
  rw [turn_sum, ha, Pi.one_apply, one_smul, two_smul] at hb
  rw [two_smul]
  exact (sub_eq_zero.mp hb).symm

theorem full_flips (he : Transport.Exact x (localMask)) :
    ‖omitted x - (2 : ℝ) • (-x 1)‖ ^ 2 = 1 ∧
    ‖omitted x - (2 : ℝ) • x 3‖ ^ 2 = 1 ∧ ‖omitted x - (2 : ℝ) • (-x 4)‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show omitted x - (2 : ℝ) • (-x 1) = center x + x 3 by
      unfold omitted center; rw [two_smul]; abel]
    exact (corners he).1
  · simpa [merged] using restrict_flip he (i := 1) (Or.inr (Or.inl rfl))
  · simpa [merged] using restrict_flip he (i := 4) (Or.inr (Or.inr rfl))

theorem project_full (hu : Directions x u) (he : Transport.Exact x (localMask))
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

theorem project_short (he : Transport.Exact x (localMask)) (hg : Geometry x k)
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

end

end QubitSettings.Seven.Census.Thirteen.Twin
