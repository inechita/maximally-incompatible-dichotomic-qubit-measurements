import QubitMeasurements.Seven.SplitPairWeighted

/-! A common bound for a second flip that can have positive slack. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Filter
open scoped Topology
open CrossPair (exchange exchange_row exchange_gain flip_unit unit_cost comm_unit)

variable {L : Finset (Fin 64)} {i j : Fin 7}

theorem flexible_feasible (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    {v : V3}
    (hd : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, maxSignedSum (exchange x i j (r • v)) ≤ 1 := by
  suffices ha : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q, ‖row (exchange x i j (r • v)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [exchange_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ L
  · have alt : ∀ a b : ℤˣ, a = b ∨ a = -b := by decide
    rcases alt (Slack.word q j) (Slack.word q i) with hs | hs
    · filter_upwards with r
      simpa [hs] using hr
    have hh : ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((he q).mpr ht)).symm
    have neg (a : ℤˣ) (y : V3) : (-a) • y = -(a • y) := by simp [Units.smul_def]
    simpa only [hs,neg,comm_unit,sub_neg_eq_add,smul_neg] using inward hh (hd q ht hs)
  have hs : ‖row x q‖ < 1 := lt_of_le_of_ne hr fun hq => ht ((he q).mp (by
    change 1 - ‖row x q‖ ^ 2 = 0
    rw [hq, one_pow, sub_self]))
  let f (r : ℝ) := ‖row x q + (Slack.word q i • (r • v) - Slack.word q j • (r • v))‖
  have hf : Continuous f := by
    unfold f
    simp only [Units.smul_def]
    fun_prop
  have he0 : f 0 < 1 := by simpa [f] using hs
  exact ((hf.continuousWithinAt (s := Set.Ioi 0)).eventually
    (gt_mem_nhds he0)).mono fun _ ht => le_of_lt ht

theorem flexible_test {u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    (ho : normSum x = R 7) {v : V3}
    (hd : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0) :
    inner ℝ (u i - u j) v ≤ 0 := by
  obtain ⟨r, hf, hr⟩ := ((flexible_feasible hc he hd).and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  have hb : normSum (exchange x i j (r • v)) ≤ R 7 := (isGreatest_R 7).2 ⟨_,hf,rfl⟩
  have ht := (exchange_gain hu i j (r • v)).trans hb
  rw [← ho,real_inner_smul_right] at ht
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht]

theorem bounded_cost {u : Fin 7 → V3} (hu : Directions x u) (he : Transport.Exact x L)
    {q : Fin 64} (hq : q ∈ L) (hj : 0 < ‖x j‖) {K : ℝ}
    (hh : 1 - ‖row x (Transport.encode (SixContacts.flip (Slack.word q) j))‖^2 ≤ 8*K) :
    inner ℝ (row x q) (Slack.word q j • u j) ≤ (‖x j‖^2 + 2*K)/‖x j‖ := by
  have ht : ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((he q).mpr hq)).symm
  rw [flip_unit,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_units_zsmul] at hh
  apply (le_div_iff₀ hj).mpr
  rw [mul_comm,← real_inner_smul_right,← comm_unit,← hu.along j]
  linarith only [ht,hh]

/-- A loose second flip with deficit at most 8K costs at most 2K in the length product. -/
theorem order_of_bounded (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    (ho : normSum x = R 7) {K : ℝ} (hk : 0 < K)
    (hb : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      1 - ‖row x (Transport.encode (SixContacts.flip (Slack.word q) j))‖^2 ≤ 8*K)
    (hw : ∃ q ∈ L, Slack.word q j = -Slack.word q i)
    (hi : 0 < ‖x i‖) (hj : 0 < ‖x j‖) :
    ‖x i‖ * ‖x j‖ ≤ ‖x j‖^2 + 2*K := by
  obtain ⟨u,hu⟩ := directions_exist x
  have neg (a : ℤˣ) (y : V3) : (-a) • y = -(a • y) := by simp [Units.smul_def]
  have hn : u i ≠ u j := by
    obtain ⟨q,hq,hs⟩ := hw
    have ha := unit_cost hu hc he hq hi
    have hc' := unit_cost hu hc he hq hj
    rw [hs,neg,inner_neg_right] at hc'
    intro heq
    rw [heq] at ha
    linarith only [hi,hj,ha,hc']
  have hd : 0 < 1 - inner ℝ (u i) (u j) := by
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2
    rw [norm_sub_sq_real,hu.unit,hu.unit] at hp
    linarith only [hp]
  apply (le_div_iff₀ hj).mp
  let p := (‖x j‖^2 + 2*K)/‖x j‖
  have hp : 0 < p := by unfold p; positivity
  change ‖x i‖ ≤ p
  by_contra! hlt
  let r := (‖x i‖ + p)/2
  have hr : p < r := by unfold r; linarith only [hlt]
  have hs : r < ‖x i‖ := by unfold r; linarith only [hlt]
  let v := -(p • u i + r • u j)
  have hv : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0 := by
    intro q hq hsg
    have h1 := unit_cost hu hc he hq hi
    have h2 := bounded_cost hu he hq hj (hb q hq hsg)
    rw [hsg,neg,inner_neg_right] at h2
    change -inner ℝ (row x q) (Slack.word q i • u j) ≤ p at h2
    unfold v
    rw [smul_neg,smul_add,comm_unit,comm_unit,inner_neg_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_lt_mul_of_pos_left (hs.trans_le h1) hp,
      mul_le_mul_of_nonneg_left h2 (hp.trans hr).le]
  have hh := flexible_test hu hc he ho hv
  unfold v at hh
  rw [inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hu.unit,hu.unit,real_inner_comm (u i) (u j)] at hh
  linarith only [hh,mul_pos (sub_pos.mpr hr) hd]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
