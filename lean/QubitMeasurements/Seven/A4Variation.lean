import QubitMeasurements.Seven.A4Tight

/-!
# A feasible variation supported on the two marked columns

Moving both columns by the same vector fixes every tight word except
7 and 15. The other rows have strict slack. This gives a necessary
first-order inequality from the upstream maximum directly.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation Filter
open scoped Topology

def move (x : Fin 7 → V3) (v : V3) : Fin 7 → V3 :=
  ![x 0 + v, x 1 + v, x 2, x 3, x 4, x 5, x 6]

theorem move_row (x : Fin 7 → V3) (v : V3) (q : Fin 64) :
    row (move x v) q = row x q +
      (Slack.word q 0 • v + Slack.word q 1 • v) := by
  simp [row, move, Fin.sum_univ_succ, smul_add]
  abel

theorem fixed_signs : ∀ q ∈ tight, Slack.word q 1 = -Slack.word q 0 := by decide +kernel

theorem cap_of_rows {x : Fin 7 → V3} (hx : ∀ q, ‖row x q‖ ≤ 1) : maxSignedSum x ≤ 1 := by
  refine maxSignedSum_le_iff.mpr fun s => ?_
  have h := hx (Transport.encode s)
  simp only [row, Transport.word_encode, mul_smul, ← Finset.smul_sum, norm_units_zsmul] at h
  exact h

theorem inward {z h : V3} (hz : ‖z‖ ^ 2 = 1) (hh : inner ℝ z h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖z + (t • h + t • h)‖ ≤ 1 := by
  have ht : Tendsto (fun t : ℝ => t * ‖h‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t * ‖h‖ ^ 2) (𝓝 0) (𝓝 (0 * ‖h‖ ^ 2)) from
        (continuous_id.mul continuous_const).tendsto 0) (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (neg_pos.mpr hh))] with
    t (htp : 0 < t) (hc : t * ‖h‖ ^ 2 < -inner ℝ z h)
  rw [← add_smul]
  have he := norm_add_sq_real z ((t + t) • h)
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (add_pos htp htp), hz] at he
  nlinarith only [he, mul_lt_mul_of_pos_left hc htp, sq_nonneg
    (‖z + (t + t) • h‖ - 1)]

theorem feasible_move {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) {h : V3}
    (hp : inner ℝ (center x + x 3) h < 0) (hm : inner ℝ (center x - x 3) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (move x (t • h)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (move x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ retained 1 606823
  · rw [contact_table, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · have hs : Slack.word 7 0 = 1 ∧ Slack.word 7 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, plus_row, one_smul]
      exact inward (tight_flips he).1 hp
    · have hs : Slack.word 15 0 = 1 ∧ Slack.word 15 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, minus_row, one_smul]
      exact inward (tight_flips he).2.1 hm
    · filter_upwards with t
      simpa [fixed_signs q ht, Units.smul_def] using hr
  have hs : ‖row x q‖ < 1 := lt_of_le_of_ne hr fun hq => ht ((he q).mp (by
    change 1 - ‖row x q‖ ^ 2 = 0
    rw [hq, one_pow, sub_self]))
  let f (t : ℝ) := ‖row x q + (Slack.word q 0 • (t • h) + Slack.word q 1 • (t • h))‖
  have hf : Continuous f := by
    unfold f
    simp only [Units.smul_def]
    fun_prop
  have h0 : f 0 < 1 := by simpa [f] using hs
  exact ((hf.continuousWithinAt (s := Set.Ioi 0)).eventually
    (gt_mem_nhds h0)).mono fun _ ht => le_of_lt ht

theorem unit_support {a u : V3} (hu : ‖u‖ = 1) (ha : a = ‖a‖ • u) (v : V3) :
    ‖a‖ + inner ℝ u v ≤ ‖a + v‖ := by
  have e : inner ℝ u a = ‖a‖ := by
    conv_lhs => rw [ha, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  simpa only [inner_add_right, e, hu, one_mul] using real_inner_le_norm u (a + v)

theorem variation {x u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained 1 606823))
    (ho : normSum x = R 7) {h : V3}
    (hp : inner ℝ (center x + x 3) h < 0) (hm : inner ℝ (center x - x 3) h < 0) :
    inner ℝ (u 0 + u 1) h ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((feasible_move hc he hp hm).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hb : normSum (move x (t • h)) ≤ R 7 := (isGreatest_R 7).2 ⟨_, hf, rfl⟩
  rw [← ho] at hb
  simp [normSum, Fin.sum_univ_succ, move] at hb
  have ha := unit_support (hu.unit 0) (hu.along 0) (t • h)
  have hc' := unit_support (hu.unit 1) (hu.along 1) (t • h)
  rw [real_inner_smul_right] at ha hc'
  rw [inner_add_left]
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha, hc', hb]

end

end QubitSettings.Seven.Census.Thirteen.A4
