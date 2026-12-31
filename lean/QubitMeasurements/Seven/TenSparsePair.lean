import QubitMeasurements.Seven.TenComparison
import QubitMeasurements.Seven.CrossPairOrder
import QubitMeasurements.Seven.SixThreshold

/-! A two-row first-order proof of the sparse-pair height identity.
After a sign switch, vary the two columns in opposite directions.
The two flipped neighbours at each moving row force equal lengths.
The only remaining projection of their difference is onto the common
centre of the two normalized moving rows. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Sparse

open Thirteen.A4
open Thirteen.CrossPair

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 7
local notation "J" => Fin 64

def Mark (S : Finset J) (i j : I) (p : J) : Prop :=
  p ∈ S ∧ Slack.word p j = -Slack.word p i ∧ Slack.word p 6 = Slack.word p i ∧
    Transport.encode (Thirteen.SixContacts.flip (Slack.word p) i) ∈ S ∧
    Transport.encode (Thirteen.SixContacts.flip (Slack.word p) j) ∈ S

def Pattern (S : Finset J) (i j : I) (p q : J) : Prop :=
  Mark S i j p ∧ Mark S i j q ∧ matched S i j ∧ matched S j i ∧
    ∀ r ∈ S, Slack.word r j = -Slack.word r i → r = p ∨ r = q

instance (S : Finset J) (i j : I) (p q : J) : Decidable (Pattern S i j p q) := by
  unfold Pattern Mark matched
  infer_instance

noncomputable def normal (x : I → V) (i : I) (p : J) := Slack.word p i • row x p

theorem normal_inner (s : ℤˣ) (v w : V) :
    inner ℝ (s • v) w = inner ℝ v (s • w) := by
  rcases Int.units_eq_one_or s with h | h <;> rw [h] <;> simp [Units.smul_def]

variable {x u : I → V} {S : Finset J} {i j : I} {p q : J}

theorem charges (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x S) (h : Mark S i j p) (hp : ∀ r, 0 < ‖x r‖) :
    ‖normal x i p‖ ^ 2 = 1 ∧
    inner ℝ (normal x i p) (x i-x j) = ‖x i‖^2 + ‖x j‖^2 ∧
    ‖x 6‖^2 ≤ inner ℝ (normal x i p) (x 6) := by
  obtain ⟨ht,hs,hc',hi,hj⟩ := h
  have ai := exact_cost hu he ht (hp i) hi
  have aj := exact_cost hu he ht (hp j) hj
  have ak := unit_cost hu hc he ht (hp 6)
  have neg (s : ℤˣ) (v : V) : (-s) • v = -(s • v) := by simp [Units.smul_def]
  rw [hs, neg, inner_neg_right] at aj
  rw [hc'] at ak
  have act (r : I) : inner ℝ (normal x i p) (x r) =
      ‖x r‖ * inner ℝ (row x p) (Slack.word p i • u r) := by
    unfold normal
    rw [← normal_inner, ← real_inner_smul_right, ← hu.along r]
  refine ⟨?_,?_,?_⟩
  · rw [normal,norm_units_zsmul]
    exact (sub_eq_zero.mp ((he p).mpr ht)).symm
  · rw [inner_sub_right,act,act,ai,neg_eq_iff_eq_neg.mp aj]
    ring
  · rw [act,sq]
    exact mul_le_mul_of_nonneg_left ak (norm_nonneg _)

theorem aligned {z c d : V}
    (hs : InwardTest z (z+c) d)
    (ha : ‖(z+c)+d‖^2 = 1) (hb : ‖(z+c)-d‖^2 = 1)
    (hz : inner ℝ ((z+c)+d) z = inner ℝ ((z+c)-d) z)
    (hc : ‖c‖^2 ≤ inner ℝ (z+c) c) (hn : 0 < ‖c‖) :
    inner ℝ z c = ‖z‖ * ‖c‖ := by
  let n := z+c
  have hp : 0 < ‖n‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h
    change ‖c‖^2 ≤ inner ℝ n c at hc
    rw [h, inner_zero_left] at hc
    exact (sq_pos_of_pos hn).not_ge hc
  have ho : inner ℝ n d = 0 := by
    unfold n
    rw [norm_add_sq_real] at ha
    rw [norm_sub_sq_real] at hb
    linarith only [ha,hb]
  have hd : inner ℝ d z = 0 := by
    rw [inner_add_left,inner_sub_left] at hz
    linarith only [hz]
  let w := ‖n‖^2 • z - inner ℝ n z • n
  have hw : inner ℝ n w = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have hw' : inner ℝ d w = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      hd,real_inner_comm n d,ho,mul_zero,mul_zero,sub_zero]
  have he := closed_test hs ho hp w
    (by rw [inner_add_left,hw,hw']; norm_num)
    (by rw [inner_sub_left,hw,hw']; norm_num)
  unfold w at he
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm z n] at he
  unfold n at he
  rw [norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq] at he
  rw [inner_add_left,real_inner_self_eq_norm_sq] at hc
  apply le_antisymm ((le_abs_self _).trans (abs_real_inner_le_norm z c))
  exact le_of_sq_le_sq (by linarith only [he]) (by linarith only [hc])

theorem sparse_pair (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x S) (ho : normSum x = R 7) (hp : ∀ r, 0 < ‖x r‖)
    (h : Pattern S i j p q)
    (hm : normal x i p + normal x i q =
      (x i - x j + x 6) + (x i - x j + x 6)) :
    inner ℝ (x i-x j) (x 6) = ‖x i-x j‖ * ‖x 6‖ ∧
    (‖x i‖ + ‖x j‖)^2 = 2 * ‖x i-x j‖ * (‖x i-x j‖ + ‖x 6‖) := by
  obtain ⟨h₁,h₂,hi,hj,hr⟩ := h
  have eq : ‖x i‖ = ‖x j‖ := by
    apply le_antisymm
    · exact order_of_matched hc he ho hi ⟨p,h₁.1,h₁.2.1⟩ (hp _) (hp _)
    · have hs : Slack.word p i = - Slack.word p j := by rw [h₁.2.1,neg_neg]
      exact order_of_matched hc he ho hj ⟨p,h₁.1,hs⟩ (hp _) (hp _)
  obtain ⟨u,hu⟩ := directions_exist x
  let n := x i-x j+x 6
  let d := normal x i p - n
  have ha : n + d = normal x i p := by unfold d; abel
  have hb : n - d = normal x i q := by
    suffices normal x i p + (n-d) = normal x i p + normal x i q from add_left_cancel this
    rw [hm]
    change normal x i p + (n-d) = n+n
    unfold d; abel
  obtain ⟨hA,hz,hcA⟩ := charges hu hc he h₁ hp
  obtain ⟨hB,hw,hcB⟩ := charges hu hc he h₂ hp
  rw [← ha] at hA hz hcA
  rw [← hb] at hB hw hcB
  have hd : InwardTest (x i-x j) n d := by
    intro v hA' hB'
    rw [ha] at hA'
    rw [hb] at hB'
    have hn := exchange_test hu hc he ho hi (v := v) (by
      intro r hR hs
      rw [← normal_inner]
      rcases hr r hR hs with rfl|rfl
      · exact hA'
      · exact hB')
    have heq : x i - x j = ‖x i‖ • (u i-u j) := by
      rw [smul_sub, ← hu.along i, eq, ← hu.along j]
    rw [heq,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (hp i).le hn
  have hl := aligned hd hA hB (hz.trans hw.symm) (by
      rw [inner_add_left] at hcA
      rw [inner_sub_left] at hcB
      linarith only [hcA,hcB]) (hp 6)
  refine ⟨hl,?_⟩
  rw [inner_add_left] at hz
  rw [inner_sub_left] at hw
  unfold n at hz hw
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (x i-x j) (x 6),hl,eq] at hz hw
  rw [eq]
  linarith only [hz,hw]

end QubitSettings.Seven.Census.Deletion.Ten.Sparse
