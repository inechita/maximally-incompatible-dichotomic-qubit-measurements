import QubitMeasurements.Seven.Ten471Arc
import QubitMeasurements.Seven.Ten471Rows

/-!
# Reduction of the exact twelve-contact octagon to two split lengths

The local identity is derived only at an optimizer. The contacts in the
mask are exact, and every other row is still subject to the signed cap.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row directions_exist)
open Thirteen.CrossPair (unit_cost)

variable {x : Fin 7 → V}

theorem contact (he : Transport.Exact x localSet)
    (p : Fin 64) (hp : p ∈ localSet) : ‖row x p‖^2 = 1 :=
  (sub_eq_zero.mp ((he p).mpr hp)).symm

theorem capped (hc : maxSignedSum x ≤ 1) (p : Fin 64) : ‖row x p‖^2 ≤ 1 := by
  have h : ‖row x p‖ ≤ 1 := maxSignedSum_le_iff.mp hc _
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [one_pow] at e

theorem sphere {n d : V} (hp : ‖n+d‖^2 = 1) (hm : ‖n-d‖^2 = 1) :
    ‖n‖^2 + ‖d‖^2 = 1 := by
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp,hm]

/-- Two opposite test rows already give the averaged bound. -/
theorem centre_charge (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x localSet)
    {i : Fin 7} (hi : 0 < ‖x i‖) (h₀ : Slack.word 0 i = 1)
    (h₁ : Slack.word 15 i = 1) :
    ‖x i‖^2 ≤ inner ℝ (x 0+x 1+x 2) (x i) := by
  obtain ⟨u,hu⟩ := directions_exist x
  have act (p : Fin 64) (hp : p ∈ localSet) (hs : Slack.word p i = 1) :
      ‖x i‖^2 ≤ inner ℝ (row x p) (x i) := by
    have h := unit_cost hu hc he hp hi
    rw [hs,one_smul] at h
    have hv := mul_le_mul_of_nonneg_left h hi.le
    rw [← real_inner_smul_right, ← hu.along i] at hv
    simpa only [sq] using hv
  have ha := act 0 (by decide) h₀
  have hb := act 15 (by decide) h₁
  rw [row0,inner_add_left,inner_add_left] at ha
  rw [row15,inner_sub_left,inner_sub_left] at hb
  linarith only [ha,hb]

set_option maxHeartbeats 4000000 in
theorem calibrated (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x localSet)
    (ho : normSum x = R 7) :
    ∃ K a l W D d e f g : ℝ,
      0 < K ∧ 0 ≤ a ∧ 0 ≤ l ∧ 0 ≤ W ∧ 0 ≤ D ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧
      K^2 + a^2 = 1 ∧ l/K ≤ 1/2 ∧ W = K * (3*(l/K) - 4*(l/K)^3) ∧
      W^2 + D^2 = K^2 ∧ D^2 = d^2 + 2*d*a ∧ f^2 = D^2 + d^2 ∧
      a^2 = e^2 + 2*e*W ∧ g^2 = a^2 + e^2 ∧ normSum x = 3*l + f + g := by
  have hp (i : Fin 7) : 0 < ‖x i‖ := norm_pos_iff.mpr (nonzero_of_optimal hc ho i)
  have ab := balance_of_two_rows hc he ho hp both01 (centre01 x)
  have bc := balance_of_two_rows hc he ho hp both12 (centre12 x)
  have split₁ := balance_of_two_rows hc he ho hp both56 (centre56 x)
  have split₂ := balance_of_two_rows hc he ho hp both34 (centre34 x)
  have h0 := contact he 0 (by decide)
  rw [row0] at h0
  have h3 := contact he 3 (by decide)
  rw [row3] at h3
  have h12 := contact he 12 (by decide)
  rw [row12] at h12
  have h15 := contact he 15 (by decide)
  rw [row15] at h15
  have h48 := contact he 48 (by decide)
  rw [row48] at h48
  have h60 := contact he 60 (by decide)
  rw [row60] at h60
  have h16 := contact he 16 (by decide)
  rw [row16] at h16
  have h28 := contact he 28 (by decide)
  rw [row28] at h28
  have h1 := contact he 1 (by decide)
  rw [row1] at h1
  have h14 := contact he 14 (by decide)
  rw [row14,norm_neg] at h14
  have h4 := contact he 4 (by decide)
  rw [row4] at h4
  have h7 := contact he 7 (by decide)
  rw [row7] at h7
  have h2 := capped hc 2
  rw [row2] at h2
  have h13 := capped hc 13
  rw [row13,norm_neg] at h13
  have h8 := capped hc 8
  rw [row8] at h8
  have h11 := capped hc 11
  rw [row11] at h11
  have hcircle := sphere h48 h60
  have heq : ‖x 0+x 1-x 2+(x 5+x 6)‖^2 = ‖x 0-x 1-x 2+(x 5+x 6)‖^2 := by
    linarith only [hcircle,sphere h16 h28]
  have hbase : ‖x 0+x 1+x 2‖^2 + ‖x 5+x 6‖^2 =
      ‖x 0-x 1-x 2+(x 5+x 6)‖^2 := by
    have ha := sphere h0 h12
    have hb := sphere h3 h15
    rw [norm_add_sq_real] at ha
    rw [norm_sub_sq_real] at hb
    linarith only [ha,hb,hcircle]
  obtain ⟨hs,hw⟩ := equal_arc ab.positive (hp 0) ab bc rfl heq
    (centre_charge hc he (hp 0) (by decide) (by decide))
    (centre_charge hc he (hp 1) (by decide) (by decide))
  obtain ⟨hD,hf⟩ := split_pair split₁ (sphere h1 h14) h2 h13
  obtain ⟨ha,hg⟩ := split_pair split₂ (sphere h4 h7) h8 h11
  refine ⟨‖x 0-x 1-x 2+(x 5+x 6)‖, ‖x 3+x 4‖, ‖x 0‖, ‖x 0+x 1+x 2‖,
    ‖x 5+x 6‖, ‖x 5-x 6‖, ‖x 3-x 4‖, ‖x 5‖ + ‖x 6‖, ‖x 3‖ + ‖x 4‖,
    ab.positive, norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _,
    norm_nonneg _, norm_nonneg _, add_nonneg (norm_nonneg _) (norm_nonneg _),
    add_nonneg (norm_nonneg _) (norm_nonneg _), hcircle,hs,hw,hbase,hD,hf,ha,hg,?_⟩
  simp only [normSum, Fin.sum_univ_seven]
  linarith only [ab.same,bc.same]

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
