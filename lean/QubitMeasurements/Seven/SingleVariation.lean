import QubitMeasurements.Seven.SingleBounds

/-! One agreeing row suffices when both single flips are tight. All other contacts cancel the common motion. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

open Filter
open scoped Topology

def Mark (s : Finset (Fin 64)) (r : Fin 64) : Prop :=
  r ∈ s ∧ Slack.word r 0 = 1 ∧ Slack.word r 1 = 1 ∧
  (∀ q ∈ s, q ≠ r → Slack.word q 1 = -Slack.word q 0) ∧
  Transport.encode (SixContacts.flip (Slack.word r) 0) ∈ s ∧
  Transport.encode (SixContacts.flip (Slack.word r) 1) ∈ s

instance (s : Finset (Fin 64)) (r : Fin 64) : Decidable (Mark s r) := by
  unfold Mark
  infer_instance

structure Scene (x : Fin 7 → V3) (s : Finset (Fin 64)) (r : Fin 64) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x s
  mark : Mark s r
  full : 0 ≤ originalBudget x
  short : 0 ≤ Twin.allowance (SixContacts.merge x)

variable {x u : Fin 7 → V3} {s : Finset (Fin 64)} {r : Fin 64}

theorem Scene.unit (h : Scene x s r) : ‖row x r‖ ^ 2 = 1 :=
  (sub_eq_zero.mp ((h.pattern r).mpr h.mark.1)).symm

theorem Scene.interior (z : Scene x s r) {h : V3} (hp : inner ℝ (row x r) h < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, maxSignedSum (move x (t • h)) ≤ 1 := by
  have hc := z.cap
  have he := z.pattern
  obtain ⟨_,h0,h1,ho,_⟩ := z.mark
  suffices ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ q, ‖row (move x (t • h)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [move_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ s
  · by_cases hq : q = r
    · subst q
      simp only [h0,h1,one_smul]
      exact inward z.unit hp
    · filter_upwards with t
      simpa [ho q ht hq, Units.smul_def] using hr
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

theorem Scene.normal (z : Scene x s r) (hu : Directions x u)
    (ho : normSum x = R 7) : InwardTest (u 0 + u 1) (row x r) 0 := by
  intro h hp _
  rw [add_zero] at hp
  obtain ⟨t, hf, ht⟩ := ((z.interior hp).and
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

end QubitSettings.Seven.Census.Thirteen.Single
