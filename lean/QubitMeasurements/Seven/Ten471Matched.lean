import QubitMeasurements.Seven.TenSparsePair

/-!
# Two moving rows with arbitrary midpoint

Both single-column flips are active at each of the moving rows. The
closed first-order test gives a vector identity, including when the two
oriented rows coincide. No distinguished column or positive centre length
is required.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

open Thirteen.A4 Thirteen.CrossPair
open Sparse (normal normal_inner)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 7
local notation "J" => Fin 64

def Moving (S : Finset J) (i j : I) (p : J) : Prop :=
  p ∈ S ∧ Slack.word p j = -Slack.word p i ∧
    Transport.encode (Thirteen.SixContacts.flip (Slack.word p) i) ∈ S ∧
    Transport.encode (Thirteen.SixContacts.flip (Slack.word p) j) ∈ S

def TwoRows (S : Finset J) (i j : I) (p q : J) : Prop :=
  Moving S i j p ∧ Moving S i j q ∧ matched S i j ∧ matched S j i ∧
    ∀ r ∈ S, Slack.word r j = -Slack.word r i → r = p ∨ r = q

instance (S : Finset J) (i j : I) (p q : J) : Decidable (TwoRows S i j p q) := by
  unfold TwoRows Moving matched
  infer_instance

structure Balance (a b n : V) : Prop where
  same : ‖a‖ = ‖b‖
  positive : 0 < ‖n‖
  product : inner ℝ n (a-b) = 2 * ‖a‖^2
  axial : ‖n‖^2 • (a-b) = (2 * ‖a‖^2) • n

variable {x u : I → V} {S : Finset J} {i j : I} {p q : J}

theorem moving_cost (hu : Directions x u)
    (he : Transport.Exact x S) (h : Moving S i j p) (hp : ∀ r, 0 < ‖x r‖) :
    ‖normal x i p‖ ^ 2 = 1 ∧
    inner ℝ (normal x i p) (x i-x j) = ‖x i‖^2 + ‖x j‖^2 := by
  obtain ⟨ht,hs,hi,hj⟩ := h
  have ai := exact_cost hu he ht (hp i) hi
  have aj := exact_cost hu he ht (hp j) hj
  have neg (s : ℤˣ) (v : V) : (-s) • v = -(s • v) := by simp [Units.smul_def]
  rw [hs, neg, inner_neg_right] at aj
  have act (r : I) : inner ℝ (normal x i p) (x r) =
      ‖x r‖ * inner ℝ (row x p) (Slack.word p i • u r) := by
    unfold normal
    rw [← normal_inner, ← real_inner_smul_right, ← hu.along r]
  constructor
  · rw [normal,norm_units_zsmul]
    exact (sub_eq_zero.mp ((he p).mpr ht)).symm
  · rw [inner_sub_right,act,act,ai,neg_eq_iff_eq_neg.mp aj]
    ring

theorem axis_of_inward {z n d : V} {r : ℝ} (hs : InwardTest z n d)
    (ha : ‖n+d‖^2 = 1) (hb : ‖n-d‖^2 = 1)
    (h₁ : inner ℝ (n+d) z = r) (h₂ : inner ℝ (n-d) z = r) (hr : 0 < r) :
    0 < ‖n‖ ∧ inner ℝ n z = r ∧ ‖n‖^2 • z = r • n := by
  rw [inner_add_left] at h₁
  rw [inner_sub_left] at h₂
  have hz : inner ℝ n z = r := by linarith only [h₁,h₂]
  have hd : inner ℝ d z = 0 := by linarith only [h₁,h₂]
  have hn : 0 < ‖n‖ := by
    apply norm_pos_iff.mpr
    intro e
    rw [e,inner_zero_left] at hz
    exact hr.ne hz
  refine ⟨hn,hz,?_⟩
  have ho : inner ℝ n d = 0 := by
    rw [norm_add_sq_real] at ha
    rw [norm_sub_sq_real] at hb
    linarith only [ha,hb]
  let w := ‖n‖^2 • z - r • n
  have hw : inner ℝ n w = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hz,
      real_inner_self_eq_norm_sq]
    ring
  have hw' : inner ℝ d w = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      hd,real_inner_comm n d,ho,mul_zero,mul_zero,sub_zero]
  have h := closed_test hs ho (sq_pos_of_pos hn) w
    (by rw [inner_add_left,hw,hw']; norm_num)
    (by rw [inner_sub_left,hw,hw']; norm_num)
  have hww : inner ℝ w w ≤ 0 := by
    change inner ℝ (‖n‖^2 • z - r • n) w ≤ 0
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hw,mul_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
  rw [real_inner_self_eq_norm_sq] at hww
  have zw : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hww (sq_nonneg _)))
  exact sub_eq_zero.mp zw

theorem balance_of_two_rows (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x S) (ho : normSum x = R 7) (hp : ∀ r, 0 < ‖x r‖)
    (h : TwoRows S i j p q) {n : V}
    (hm : normal x i p + normal x i q = n + n) :
    Balance (x i) (x j) n := by
  obtain ⟨h₁,h₂,hi,hj,hr⟩ := h
  have eq : ‖x i‖ = ‖x j‖ := by
    apply le_antisymm
    · exact order_of_matched hc he ho hi ⟨p,h₁.1,h₁.2.1⟩ (hp _) (hp _)
    · have hs : Slack.word p i = - Slack.word p j := by rw [h₁.2.1,neg_neg]
      exact order_of_matched hc he ho hj ⟨p,h₁.1,hs⟩ (hp _) (hp _)
  obtain ⟨u,hu⟩ := directions_exist x
  let d := normal x i p - n
  have ha : n + d = normal x i p := by unfold d; abel
  have hb : n - d = normal x i q := by
    suffices normal x i p + (n-d) = normal x i p + normal x i q from add_left_cancel this
    rw [hm]
    unfold d; abel
  obtain ⟨hA,hz⟩ := moving_cost hu he h₁ hp
  obtain ⟨hB,hw⟩ := moving_cost hu he h₂ hp
  rw [← ha] at hA hz
  rw [← hb] at hB hw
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
  rw [← eq, ← two_mul] at hz hw
  obtain ⟨hn,hp',hv⟩ := axis_of_inward hd hA hB hz hw
    (mul_pos (by norm_num) (sq_pos_of_pos (hp i)))
  exact ⟨eq,hn,hp',hv⟩

theorem Balance.gram {a b n : V} (h : Balance a b n) :
    ‖n‖^2 * ‖a-b‖^2 = (2 * ‖a‖^2)^2 := by
  have e := congrArg (fun v : V => inner ℝ v (a-b)) h.axial
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,h.product] at e
  exact e.trans (sq _).symm

/-- Cap both simultaneous flips before choosing the nonnegative angle.
The centre is allowed to vanish. -/
theorem split_pair {a b c d : V} (h : Balance a b (a-b+c))
    (hs : ‖a-b+c‖^2 + ‖d‖^2 = 1)
    (h₁ : ‖c-(a-b)+d‖^2 ≤ 1) (h₂ : ‖c-(a-b)-d‖^2 ≤ 1) :
    ‖a+b‖^2 = ‖a-b‖^2 + 2 * ‖a-b‖ * ‖c‖ ∧
    (‖a‖ + ‖b‖)^2 = ‖a+b‖^2 + ‖a-b‖^2 := by
  have hsign : 0 ≤ inner ℝ (a-b) c := by
    rw [norm_add_sq_real] at hs
    rw [norm_add_sq_real,norm_sub_sq_real c (a-b),real_inner_comm (a-b) c] at h₁
    rw [norm_sub_sq_real,norm_sub_sq_real c (a-b),real_inner_comm (a-b) c] at h₂
    linarith only [hs,h₁,h₂]
  have hg := h.gram
  rw [← h.product,norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_comm (a-b) c] at hg
  have align : inner ℝ (a-b) c = ‖a-b‖ * ‖c‖ := by
    apply le_antisymm ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    exact le_of_sq_le_sq (by linarith only [hg]) hsign
  have hp := h.product
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (a-b) c,align] at hp
  have hpar : ‖a+b‖^2 + ‖a-b‖^2 = 4 * ‖a‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,← h.same]
    ring
  constructor
  · linarith only [hp,hpar]
  · rw [← h.same]
    linarith only [hpar]

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
