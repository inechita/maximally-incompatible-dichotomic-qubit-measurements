import QubitMeasurements.Seven.TenthFrameRank

/-! A joint variation of columns 0 and 1. Only four tight representatives move. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}


open Filter
open scoped Topology

def moving : Finset (Fin 64) := {0,1,7,15}

theorem active_word : ∀ q ∈ local1344,
    (q ∈ moving ∧ Slack.word q 0 = 1 ∧ Slack.word q 1 = 1) ∨
    Slack.word q 1 = -Slack.word q 0 := by decide +kernel

theorem Input.feasible (h : Input x) {v : V3}
    (hd : ∀ q ∈ moving, inner ℝ (row x q) v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (A4.move x (t • v)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (A4.move x (t • v)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [A4.move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp h.cap (Slack.word q)
  by_cases ht : q ∈ local1344
  · rcases active_word q ht with ⟨hq,h0,h1⟩ | hn
    · simpa only [h0,h1,one_smul] using inward (h.hit ht) (hd q hq)
    filter_upwards with t
    simpa [hn,Units.smul_def] using hr
  have hs : ‖row x q‖ < 1 := lt_of_le_of_ne hr fun hq => by
    have hh := h.miss ht
    rw [hq,one_pow] at hh
    exact lt_irrefl _ hh
  let f (t : ℝ) := ‖row x q + (Slack.word q 0 • (t • v) + Slack.word q 1 • (t • v))‖
  have hf : Continuous f := by
    unfold f
    simp only [Units.smul_def]
    fun_prop
  have ht0 : f 0 < 1 := by simpa [f] using hs
  exact ((hf.continuousWithinAt (s := Set.Ioi 0)).eventually
    (gt_mem_nhds ht0)).mono fun _ ha => le_of_lt ha

theorem Input.test (h : Input x) (ho : normSum x = R 7) {u : Fin 7 → V3}
    (hu : Directions x u) {v : V3} (hd : ∀ q ∈ moving, inner ℝ (row x q) v < 0) :
    inner ℝ (u 0 + u 1) v ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((h.feasible hd).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hb : normSum (A4.move x (t • v)) ≤ R 7 := (isGreatest_R 7).2 ⟨_,hf,rfl⟩
  rw [← ho] at hb
  simp [normSum, Fin.sum_univ_succ, A4.move] at hb
  have ha := unit_support (hu.unit 0) (hu.along 0) (t • v)
  have hc := unit_support (hu.unit 1) (hu.along 1) (t • v)
  rw [real_inner_smul_right] at ha hc
  rw [inner_add_left]
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha,hc,hb]

theorem Input.closed (h : Input x) (ho : normSum x = R 7) {u : Fin 7 → V3}
    (hu : Directions x u) (hm : ∀ q ∈ moving, 0 < inner ℝ (row x q) (x 1))
    {v : V3} (hd : ∀ q ∈ moving, inner ℝ (row x q) v ≤ 0) :
    inner ℝ (u 0 + u 1) v ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => inner ℝ (u 0 + u 1) (v - t • x 1))
      (𝓝[>] 0) (𝓝 (inner ℝ (u 0 + u 1) v)) := by
    have hc : Continuous (fun t : ℝ => inner ℝ (u 0 + u 1) (v - t • x 1)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  apply h.test ho hu
  intro q hq
  rw [inner_sub_right,real_inner_smul_right]
  exact sub_neg.mpr ((hd q hq).trans_lt (mul_pos htp (hm q hq)))

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
