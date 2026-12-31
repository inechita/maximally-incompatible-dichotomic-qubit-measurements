import QubitMeasurements.Seven.ThirdPoleCap

/-! Directional optimality for the native three active rows of the common perturbation. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Filter
open scoped Topology
open SharedAxis (N D north south grad coupling payment)

def ordinary : List (Fin 64) := [34,35,39,42,44,46,47,60,61,63]

theorem fixed : ∀ q ∈ ordinary, Slack.word q 1 = -Slack.word q 0 := by decide +kernel

theorem local_words (q : Fin 64) : q ∈ local108 ↔ q ∈ 0 :: 24 :: 2 :: ordinary := by
  revert q
  decide +kernel

theorem move_feasible {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x local108) {h : V3}
    (hp : inner ℝ (N x + D x) h < 0) (hm : inner ℝ (N x - D x) h < 0)
    (he2 : inner ℝ (row x 2) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (move x (t • h)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (move x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ local108
  · rw [local_words, List.mem_cons, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht
    · have hs : Slack.word 0 0 = 1 ∧ Slack.word 0 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, north, one_smul]
      exact inward (Input.poles ⟨hc,he⟩).1 hp
    · have hs : Slack.word 24 0 = 1 ∧ Slack.word 24 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, south, one_smul]
      exact inward (Input.poles ⟨hc,he⟩).2 hm
    · have hs : Slack.word 2 0 = 1 ∧ Slack.word 2 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, one_smul]
      exact inward (Input.hit ⟨hc,he⟩ (q := 2) (by decide +kernel)) he2
    · filter_upwards with t
      simpa [fixed q ht, Units.smul_def] using hr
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
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x local108)
    (ho : normSum x = R 7) {h : V3}
    (hp : inner ℝ (N x + D x) h < 0) (hm : inner ℝ (N x - D x) h < 0)
    (he2 : inner ℝ (row x 2) h < 0) :
    inner ℝ (u 0 + u 1) h ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((move_feasible hc he hp hm he2).and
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

theorem row2 (x : Fin 7 → V3) : row x 2 = N x + D x - x 5 - x 5 := by
  have h : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide +kernel
  rw [row,h]
  simp [Fin.sum_univ_succ,N,D,Units.smul_def]
  abel

variable {w : Fin 11 → ℝ}

theorem Expansion.third (h : Expansion x w) :
    inner ℝ (row x 2) (x 0) = ‖x 0‖^2 ∧
    inner ℝ (row x 2) (x 1) = ‖x 1‖^2 ∧
    inner ℝ (row x 2) (x 5) = -‖x 5‖^2 := by
  have hp := h.toInput.hit (q := 2) (by decide +kernel)
  have hm := h.toInput.hit (q := 34) (by decide +kernel)
  have hn := h.toInput.hit (q := 0) (by decide +kernel)
  have hs : row x 34 = row x 2 - x 1 - x 1 := by
    have p : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide +kernel
    have q : Slack.word 34 = ![1,-1,1,1,1,-1,1] := by decide +kernel
    rw [row,row,p,q]
    simp [Fin.sum_univ_succ,Units.smul_def]
    abel
  rw [hs,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq] at hm
  rw [show row x 0 = row x 2 + x 5 + x 5 by rw [north,row2]; abel,
    norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq] at hn
  refine ⟨?_,by linarith only [hp,hm],by linarith only [hp,hn]⟩
  rw [row2,inner_sub_left,inner_sub_left,h.toInput.projections.1,
    real_inner_comm (x 0) (x 5),h.entries.g05,sub_zero,sub_zero]

theorem Expansion.inward (h : Expansion x w) (ho : normSum x = R 7) {v : V3}
    (hp : inner ℝ (N x + D x) v < 0) (hm : inner ℝ (N x - D x) v < 0)
    (he : inner ℝ (row x 2) v < 0) : inner ℝ (grad x) v ≤ 0 := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hw := mul_nonpos_of_nonneg_of_nonpos (mul_pos h.lengths.1 h.lengths.2).le
    (move_test hu h.toInput.cap h.toInput.pattern ho hp hm he)
  have e (i : Fin 7) : inner ℝ (x i) v = ‖x i‖ * inner ℝ (u i) v := by
    rw [← real_inner_smul_left,← hu.along i]
  rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,e 0,e 1]
  rw [inner_add_left] at hw
  linarith only [hw]

/-- The extra active constraint is retained at equality by a strictly inward limit. -/
theorem Expansion.closed (h : Expansion x w) (ho : normSum x = R 7) {v : V3}
    (hp : inner ℝ (N x + D x) v ≤ 0) (hm : inner ℝ (N x - D x) v ≤ 0)
    (he : inner ℝ (row x 2) v ≤ 0) : inner ℝ (grad x) v ≤ 0 := by
  let f := fun t : ℝ => v - t • x 0
  have ev (a : V3) (ha : inner ℝ a v ≤ 0) (hz : inner ℝ a (x 0) = ‖x 0‖^2)
      (t : ℝ) (ht : 0 < t) : inner ℝ a (f t) < 0 := by
    unfold f
    rw [inner_sub_right,real_inner_smul_right,hz]
    exact sub_neg.mpr (ha.trans_lt (mul_pos ht (pow_pos h.lengths.1 2)))
  have hc : Continuous (fun t : ℝ => inner ℝ (grad x) (f t)) := by unfold f; fun_prop
  by_contra! hpos
  have hp0 : 0 < inner ℝ (grad x) (f 0) := by simpa [f] using hpos
  obtain ⟨t,hu,ht⟩ := (((hc.continuousWithinAt (s := Set.Ioi 0)).eventually
    (lt_mem_nhds hp0)).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  exact hu.not_ge (h.inward ho (ev _ hp h.toInput.projections.1 t ht)
    (ev _ hm h.toInput.projections.2.1 t ht) (ev _ he h.third.1 t ht))

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
