import QubitMeasurements.Seven.TwinGeometry

/-! Stationarity uses the full local list. Exactly two of the active words change under the common variation. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

open Filter
open scoped Topology

theorem local_words (t : Fin 64) : t ∈ localMask ↔ t ∈ 7 :: 15 :: other := by
  simp [localMask]

theorem move_feasible {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (localMask)) {h : V3}
    (hp : inner ℝ (center x + x 3) h < 0) (hm : inner ℝ (center x - x 3) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (move x (t • h)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (move x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ localMask
  · rw [local_words, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · have hs : Slack.word 7 0 = 1 ∧ Slack.word 7 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, plus_row, one_smul]
      exact inward (corners he).1 hp
    · have hs : Slack.word 15 0 = 1 ∧ Slack.word 15 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, minus_row, one_smul]
      exact inward (corners he).2.1 hm
    · filter_upwards with t
      simpa [other_fixed q ht, Units.smul_def] using hr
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

theorem move_test {x u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (localMask))
    (ho : normSum x = R 7) {h : V3}
    (hp : inner ℝ (center x + x 3) h < 0) (hm : inner ℝ (center x - x 3) h < 0) :
    inner ℝ (u 0 + u 1) h ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((move_feasible hc he hp hm).and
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

theorem balanced {x u : Fin 7 → V3} {k : ℝ} (h : Geometry x k)
    (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (localMask)) (ho : normSum x = R 7) :
    ∃ p, Stationary x u k p := by
  let p := k / (‖x 1‖ * ‖x 3‖)
  have hb := mul_pos h.b_pos h.d_pos
  have hp : 0 < p := div_pos h.positive hb
  have hk : k = ‖x 1‖ * ‖x 3‖ * p := (mul_div_cancel₀ _ hb.ne').symm
  have hij (i : Fin 7) (v : V3) :
      ‖x i‖ * inner ℝ (u i) v = inner ℝ (x i) v := by
    rw [← real_inner_smul_left, ← hu.along i]
  have ha : inner ℝ (u 0) (center x) = ‖x 0‖ := by
    apply mul_left_cancel₀ h.a_pos.ne'
    rw [hij, h.an, sq]
  have hda : inner ℝ (u 0) (x 3) = 0 := by
    apply mul_left_cancel₀ h.a_pos.ne'
    rw [hij, h.ad, mul_zero]
  have hnb : inner ℝ (u 1) (center x) = ‖x 1‖ + ‖x 3‖ * p := by
    apply mul_left_cancel₀ h.b_pos.ne'
    rw [hij, h.bn, hk]
    ring
  have hdb : inner ℝ (u 1) (x 3) = ‖x 3‖ * p := by
    apply mul_left_cancel₀ h.b_pos.ne'
    rw [hij, h.bd, hk, mul_assoc]
  have hv : InwardTest (u 0 + u 1) (center x) (x 3) :=
    fun _ hp' hm => move_test hu hc he ho hp' hm
  obtain ⟨eq, le⟩ := two_normals (g := A4.total x p) (p := p) hv h.orth h.radius h.r_pos h.d_pos
    (by rw [inner_add_left, ha, hnb, A4.total, add_assoc]) (by rw [inner_add_left, hda, hdb, zero_add])
  exact ⟨p, h, hu, hp, hk, ha, hda, hnb, hdb, eq, le⟩

end

end QubitSettings.Seven.Census.Thirteen.Twin
