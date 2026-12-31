import QubitMeasurements.Seven.ThirdPolePlanes

/-! Joint motion of columns 2 and 5. The third moving normal is the negative of row 63. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Filter
open scoped Topology

def slide (x : Fin 7 → V3) (v : V3) : Fin 7 → V3 :=
  ![x 0,x 1,x 2+v,x 3,x 4,x 5+v,x 6]

theorem slide_row (x : Fin 7 → V3) (v : V3) (q : Fin 64) :
    row (slide x v) q = row x q +
      (Slack.word q 2 • v + Slack.word q 5 • v) := by
  simp [row,slide,Fin.sum_univ_succ,smul_add]
  abel

def still : List (Fin 64) := [2,24,34,35,39,42,46,47,60,61]

theorem fixed25 : ∀ q ∈ still, Slack.word q 5 = -Slack.word q 2 := by decide +kernel

theorem local25 (q : Fin 64) : q ∈ local108 ↔ q ∈ 0 :: 44 :: 63 :: still := by
  revert q
  decide +kernel

theorem slide_feasible {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x local108) {h : V3}
    (hp : inner ℝ (row x 0) h < 0) (hm : inner ℝ (row x 44) h < 0)
    (he2 : inner ℝ (-row x 63) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (slide x (t • h)) ≤ 1 := by
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (slide x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [slide_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ local108
  · rw [local25, List.mem_cons, List.mem_cons, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht
    · have hs : Slack.word 0 2 = 1 ∧ Slack.word 0 5 = 1 := by decide +kernel
      simp only [hs.1, hs.2, one_smul]
      exact inward (Input.hit ⟨hc,he⟩ (q := 0) (by decide +kernel)) hp
    · have hs : Slack.word 44 2 = 1 ∧ Slack.word 44 5 = 1 := by decide +kernel
      simp only [hs.1, hs.2, one_smul]
      exact inward (Input.hit ⟨hc,he⟩ (q := 44) (by decide +kernel)) hm
    · have hs : Slack.word 63 2 = -1 ∧ Slack.word 63 5 = -1 := by decide +kernel
      have hv : inner ℝ (row x 63) (-h) < 0 := by
        rw [inner_neg_right,← inner_neg_left]
        exact he2
      simpa [hs.1,hs.2,Units.smul_def] using
        inward (Input.hit ⟨hc,he⟩ (q := 63) (by decide +kernel)) hv
    · filter_upwards with t
      simpa [fixed25 q ht, Units.smul_def] using hr
  have hs : ‖row x q‖ < 1 := lt_of_le_of_ne hr fun hq => ht ((he q).mp (by
    change 1 - ‖row x q‖ ^ 2 = 0
    rw [hq, one_pow, sub_self]))
  let f (t : ℝ) := ‖row x q + (Slack.word q 2 • (t • h) + Slack.word q 5 • (t • h))‖
  have hf : Continuous f := by
    unfold f
    simp only [Units.smul_def]
    fun_prop
  have h0 : f 0 < 1 := by simpa [f] using hs
  exact ((hf.continuousWithinAt (s := Set.Ioi 0)).eventually
    (gt_mem_nhds h0)).mono fun _ ht => le_of_lt ht

theorem slide_test {x u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x local108)
    (ho : normSum x = R 7) {h : V3}
    (hp : inner ℝ (row x 0) h < 0) (hm : inner ℝ (row x 44) h < 0)
    (he2 : inner ℝ (-row x 63) h < 0) :
    inner ℝ (u 2 + u 5) h ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((slide_feasible hc he hp hm he2).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hb : normSum (slide x (t • h)) ≤ R 7 := (isGreatest_R 7).2 ⟨_, hf, rfl⟩
  rw [← ho] at hb
  simp [normSum, Fin.sum_univ_succ, slide] at hb
  have ha := unit_support (hu.unit 2) (hu.along 2) (t • h)
  have hc' := unit_support (hu.unit 5) (hu.along 5) (t • h)
  rw [real_inner_smul_right] at ha hc'
  rw [inner_add_left]
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha, hc', hb]


theorem strict_test25 {u : Fin 7 → V3} (hu : Directions x u) (h : Input x)
    (ho : normSum x = R 7) (hu' : u 2 + u 5 ≠ 0) {v : V3}
    (hp : inner ℝ (row x 0) v < 0) (hm : inner ℝ (row x 44) v < 0)
    (he : inner ℝ (-row x 63) v < 0) : inner ℝ (u 2 + u 5) v < 0 := by
  let f (t : ℝ) := v + t • (u 2 + u 5)
  have ev (a : V3) (ha : inner ℝ a v < 0) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, inner ℝ a (f t) < 0 := by
    have hc : Continuous (fun t : ℝ => inner ℝ a (f t)) := by unfold f; fun_prop
    have h0 : inner ℝ a (f 0) < 0 := by simpa [f] using ha
    exact (hc.continuousWithinAt (s := Set.Ioi 0)).eventually (gt_mem_nhds h0)
  obtain ⟨t,⟨⟨h1,h2⟩,h3⟩,ht⟩ := ((((ev _ hp).and (ev _ hm)).and (ev _ he)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hn := slide_test hu h.cap h.pattern ho h1 h2 h3
  unfold f at hn
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn
  linarith only [hn,mul_pos ht (pow_pos (norm_pos_iff.mpr hu') 2)]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
