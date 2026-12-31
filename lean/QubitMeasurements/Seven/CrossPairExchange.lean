import QubitMeasurements.Seven.CrossPairRank

/-! A two-column perturbation on a complete contact mask. Every stationary test refers to the actual tuple. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Filter
open scoped Topology

def exchange (x : Fin 7 → V3) (i j : Fin 7) (v : V3) (k : Fin 7) : V3 :=
  x k + ((if k = i then v else 0) - (if k = j then v else 0))

variable {i j : Fin 7} {L : Finset (Fin 64)}

/-- At moving rows, the flip in the second column stays tight. -/
def matched (L : Finset (Fin 64)) (i j : Fin 7) : Prop :=
  ∀ q ∈ L, Slack.word q j = Slack.word q i ∨
    (Slack.word q j = -Slack.word q i ∧
      Transport.encode (SixContacts.flip (Slack.word q) j) ∈ L)

theorem exchange_row (x : Fin 7 → V3) (i j : Fin 7) (v : V3) (q : Fin 64) :
    row (exchange x i j v) q = row x q +
      (Slack.word q i • v - Slack.word q j • v) := by
  have e (k : Fin 7) : Slack.word q k • exchange x i j v k =
      Slack.word q k • x k + ((if k = i then Slack.word q k • v else 0) -
        (if k = j then Slack.word q k • v else 0)) := by
    unfold exchange
    split_ifs <;> simp [smul_add]
  simp only [row,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem exchange_gain {u : Fin 7 → V3} (hu : Directions x u) (i j : Fin 7) (v : V3) :
    normSum x + inner ℝ (u i - u j) v ≤ normSum (exchange x i j v) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    unit_support (hu.unit k) (hu.along k) ((if k = i then v else 0) - (if k = j then v else 0)))
  have e (k : Fin 7) : inner ℝ (u k) ((if k = i then v else 0) - (if k = j then v else 0)) =
      (if k = i then inner ℝ (u k) v else 0) - (if k = j then inner ℝ (u k) v else 0) := by
    split_ifs <;> simp
  simpa only [normSum,exchange,inner_sub_left,e,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hb

theorem comm_unit (a : ℤˣ) (r : ℝ) (v : V3) : a • (r • v) = r • (a • v) := by
  simp only [Units.smul_def]
  exact smul_comm _ _ _

theorem exchange_feasible (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    (hm : matched L i j) {v : V3}
    (hd : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, maxSignedSum (exchange x i j (r • v)) ≤ 1 := by
  suffices ha : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q, ‖row (exchange x i j (r • v)) q‖ ≤ 1 from
    ha.mono fun _ ht => cap_of_rows ht
  refine eventually_all.mpr fun q => ?_
  simp only [exchange_row]
  have hr : ‖row x q‖ ≤ 1 := maxSignedSum_le_iff.mp hc (Slack.word q)
  by_cases ht : q ∈ L
  · rcases hm q ht with hs | ⟨hs,_⟩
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

theorem exchange_test {u : Fin 7 → V3} (hu : Directions x u)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x L)
    (ho : normSum x = R 7) (hm : matched L i j) {v : V3}
    (hd : ∀ q ∈ L, Slack.word q j = -Slack.word q i →
      inner ℝ (row x q) (Slack.word q i • v) < 0) :
    inner ℝ (u i - u j) v ≤ 0 := by
  obtain ⟨r, hf, hr⟩ := ((exchange_feasible hc he hm hd).and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  have hb : normSum (exchange x i j (r • v)) ≤ R 7 := (isGreatest_R 7).2 ⟨_,hf,rfl⟩
  have ht := (exchange_gain hu i j (r • v)).trans hb
  rw [← ho,real_inner_smul_right] at ht
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht]

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
