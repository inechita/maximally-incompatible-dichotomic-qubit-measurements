import QubitMeasurements.Seven.A4Frame

/-!
# The two exceptional words and three tight flips

In the chamber for (13,6), N is the midpoint of tight words 7 and 15.
The unlisted word 16 both rules out a zero first column and prevents
a singular missing-word denominator.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation

def center (x : Fin 7 → V3) : V3 := x 0 + x 1 + rest x

def omitted (x : Fin 7 → V3) : V3 := (x 0 - x 1) + x 3 + rest x

def row (x : Fin 7 → V3) (t : Fin 64) : V3 := ∑ i, Slack.word t i • x i

theorem plus_row (x : Fin 7 → V3) : row x 7 = center x + x 3 := by
  have e : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide +kernel
  rw [row, e]
  simp [Fin.sum_univ_succ, center, rest, Units.smul_def]
  abel

theorem minus_row (x : Fin 7 → V3) : row x 15 = center x - x 3 := by
  have e : Slack.word 15 = ![1,1,1,-1,-1,-1,-1] := by decide +kernel
  rw [row, e]
  simp [Fin.sum_univ_succ, center, rest, Units.smul_def]
  abel

theorem extra_row (x : Fin 7 → V3) : row x 16 = (2 : ℝ) • (x 0 + x 3) - omitted x := by
  have e : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide +kernel
  rw [row, e]
  simp [Fin.sum_univ_succ, omitted, rest, two_smul]
  abel

theorem tight_flips {x : Fin 7 → V3} (he : Transport.Exact x (retained 1 606823)) :
    ‖center x + x 3‖ ^ 2 = 1 ∧ ‖center x - x 3‖ ^ 2 = 1 ∧
    ‖center x + x 3 - (2 : ℝ) • x 0‖ ^ 2 = 1 ∧
    ‖center x - x 3 - (2 : ℝ) • x 0‖ ^ 2 = 1 ∧
    ‖center x - x 3 - (2 : ℝ) • x 1‖ ^ 2 = 1 := by
  have ht (t : Fin 64) (h : t ∈ retained 1 606823) : ‖row x t‖ ^ 2 = 1 :=
    (sub_eq_zero.mp ((he t).mpr h)).symm
  have hr (a b : ℤˣ) (h : liftWord (flip a b) ∈ tight) :
      ‖a • (x 0 - x 1) + b • x 3 + rest x‖ ^ 2 = 1 := by
    rw [replacement]
    exact (sub_eq_zero.mp ((restricted_exact he _).mpr h)).symm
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

theorem flip_inner {m a : V3} (hm : ‖m‖ ^ 2 = 1)
    (hf : ‖m - (2 : ℝ) • a‖ ^ 2 = 1) : inner ℝ a m = ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul] at hf
  norm_num at hf
  linarith

structure Geometry (x : Fin 7 → V3) (k : ℝ) : Prop where
  positive : 0 < k
  orth : inner ℝ (center x) (x 3) = 0
  radius : ‖center x‖ ^ 2 = 1 - ‖x 3‖ ^ 2
  an : inner ℝ (x 0) (center x) = ‖x 0‖ ^ 2
  ad : inner ℝ (x 0) (x 3) = 0
  bn : inner ℝ (x 1) (center x) = ‖x 1‖ ^ 2 + k
  bd : inner ℝ (x 1) (x 3) = k
  a_pos : 0 < ‖x 0‖
  b_pos : 0 < ‖x 1‖
  d_pos : 0 < ‖x 3‖
  r_pos : 0 < 1 - ‖x 3‖ ^ 2
  g_pos : 0 < ‖x 0 - x 1‖
  missing_sq : ‖omitted x‖ ^ 2 = 1 - 8 * k
  missing_pos : 0 < 1 - 8 * k

theorem geometry {x : Fin 7 → V3} {k : ℝ} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) (hk : 0 < k)
    (hy : inner ℝ (x 0 - x 1) (x 3) = -k) (hm : 1 - ‖omitted x‖ ^ 2 = 8 * k) :
    Geometry x k := by
  obtain ⟨ep, em, ap, am, bm⟩ := tight_flips he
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

end

end QubitSettings.Seven.Census.Thirteen.A4
