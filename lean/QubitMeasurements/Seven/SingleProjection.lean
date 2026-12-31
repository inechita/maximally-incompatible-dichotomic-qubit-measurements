import QubitMeasurements.Seven.SingleVariation

/-! Project the sum of directions onto the unit row and compare the loss under merging. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {x u : Fin 7 → V3} {s : Finset (Fin 64)} {r : Fin 64}

theorem Scene.component (z : Scene x s r) (hu : Directions x u)
    (i : Fin 7) (hi : 0 < ‖x i‖) (he : Slack.word r i = 1)
    (ht : Transport.encode (SixContacts.flip (Slack.word r) i) ∈ s) :
    inner ℝ (u i) (row x r) = ‖x i‖ := by
  have h := (sub_eq_zero.mp ((z.pattern _).mpr ht)).symm
  simp only [Transport.word_encode, mul_smul, ← Finset.smul_sum, norm_units_zsmul,
    SixContacts.change_sum,he,one_smul,two_smul] at h
  have hv : ‖row x r - (2 : ℝ) • x i‖ ^ 2 = 1 := by
    rw [two_smul]
    exact h
  apply mul_left_cancel₀ hi.ne'
  rw [← real_inner_smul_left, ← hu.along i, flip_inner z.unit hv,sq]

theorem projection {v n : V3} (h : InwardTest v n 0) (hn : ‖n‖ ^ 2 = 1) :
    ‖v‖ ^ 2 ≤ inner ℝ v n ^ 2 := by
  have ht : inner ℝ n (v - inner ℝ v n • n) = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,mul_one,
      real_inner_comm,sub_self]
  have ha := closed_test h (by simp) (by rw [hn]; norm_num) (v - inner ℝ v n • n)
    (by simp [ht]) (by simp [ht])
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at ha
  rw [sq (inner ℝ v n)]
  exact sub_nonpos.mp ha

theorem Scene.difference (z : Scene x s r) (hu : Directions x u)
    (ho : normSum x = R 7) (hp : ∀ i, 0 < ‖x i‖) :
    pairLength x ^ 2 - pairLength x ^ 4 / 4 ≤ ‖x 0 - x 1‖ ^ 2 := by
  obtain ⟨_,h0,h1,_,hf,hg⟩ := z.mark
  have h := projection (z.normal hu ho) z.unit
  rw [inner_add_left,z.component hu 0 (hp _) h0 hf,z.component hu 1 (hp _) h1 hg,
    norm_add_sq_real,hu.unit,hu.unit] at h
  have he : inner ℝ (x 0) (x 1) = ‖x 0‖ * (‖x 1‖ * inner ℝ (u 0) (u 1)) := by
    conv_lhs => rw [hu.along 0,hu.along 1,real_inner_smul_left,real_inner_smul_right]
  rw [pairLength,norm_sub_sq_real,he]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1))),
    mul_nonneg (sq_nonneg (‖x 0‖ + ‖x 1‖)) (sq_nonneg (‖x 0‖ - ‖x 1‖))]

end

end QubitSettings.Seven.Census.Thirteen.Single
