import QubitMeasurements.Seven.SharedAxisData

/-! Only contacts 0 and 24 see a common perturbation of the first two columns. Inactive rows have strict slack. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open A4 Filter
open scoped Topology

def N (x : Fin 7 → V3) := x 0+x 1+x 4+x 5+x 6
def D (x : Fin 7 → V3) := x 2+x 3

theorem north (x : Fin 7 → V3) : row x 0 = N x + D x := by
  have e : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
  rw [row,e]
  simp [Fin.sum_univ_succ,N,D,Units.smul_def]
  abel

theorem south (x : Fin 7 → V3) : row x 24 = N x - D x := by
  have e : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide +kernel
  rw [row,e]
  simp [Fin.sum_univ_succ,N,D,Units.smul_def]
  abel

theorem poles {x : Fin 7 → V3} (he : Transport.Exact x local66) :
    ‖N x + D x‖^2 = 1 ∧ ‖N x - D x‖^2 = 1 := by
  rw [← north,← south]
  exact ⟨(sub_eq_zero.mp ((he 0).mpr (by decide +kernel))).symm,
    (sub_eq_zero.mp ((he 24).mpr (by decide +kernel))).symm⟩

def ordinary : List (Fin 64) := [34,35,39,40,42,44,46,47,60,61,63]

theorem fixed : ∀ q ∈ ordinary, Slack.word q 1 = -Slack.word q 0 := by decide +kernel

theorem local_words (q : Fin 64) : q ∈ local66 ↔ q ∈ 0 :: 24 :: ordinary := by
  revert q
  decide +kernel

theorem move_feasible {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x local66) {h : V3}
    (hp : inner ℝ (N x + D x) h < 0) (hm : inner ℝ (N x - D x) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (move x (t • h)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (move x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ local66
  · rw [local_words, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · have hs : Slack.word 0 0 = 1 ∧ Slack.word 0 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, north, one_smul]
      exact inward (poles he).1 hp
    · have hs : Slack.word 24 0 = 1 ∧ Slack.word 24 1 = 1 := by decide +kernel
      simp only [hs.1, hs.2, south, one_smul]
      exact inward (poles he).2 hm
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
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x local66)
    (ho : normSum x = R 7) {h : V3}
    (hp : inner ℝ (N x + D x) h < 0) (hm : inner ℝ (N x - D x) h < 0) :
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

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
