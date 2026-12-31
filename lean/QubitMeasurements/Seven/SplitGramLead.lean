import QubitMeasurements.Seven.SplitGramLinear

/-! Positivity of the leading coefficient despite the potentially signed linear parts. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def tilt (X Y J K : ℝ) := (X*Y-J*K)*(X+Y+J)-K*X*Y
def cost0 (X Y J K V U : ℝ) :=
  X*U*(V+K) + Y*V*(U+K) + J*(U+K)*(V+K) + K*V*U
def cost1 (X Y J K V U : ℝ) :=
  ((X+J)*(V+K)+Y*V)*((Y+J)*(U+K)+X*U)

variable {X Y J K V U p q : ℝ}

theorem balance_iff :
    margin X Y J K p = q * charge X Y J K V U p ↔
    Balance (X*Y-J*K) (tilt X Y J K) (cost0 X Y J K V U) (cost1 X Y J K V U) p q := by
  unfold margin charge Balance tilt cost0 cost1
  constructor <;> intro h <;> linarith only [h]

theorem costs_pos (hx : 0 < X) (hy : 0 < Y) (hj : 0 < J) (hk : 0 < K)
    (hv : 0 < V) (hu : 0 < U) :
    0 < cost0 X Y J K V U ∧ 0 < cost1 X Y J K V U := by
  unfold cost0 cost1
  constructor <;> positivity

set_option maxHeartbeats 1500000 in
theorem leading_pos (hx : 0 < X) (hy : 0 < Y) (hj : 0 < J) (hk : 0 < K)
    (hv : 0 < V) (hu : 0 < U) (ha : J*K < X*Y) :
    0 < tilt X Y J K * cost1 V U K J Y X + cost1 X Y J K V U * cost0 V U K J Y X := by
  let d := cost1 X Y J K V U
  let D := cost1 V U K J Y X
  let C := cost0 V U K J Y X
  let P := V*(Y+J)
  let Q := U*(X+J)
  have hd : 0 < d := (costs_pos hx hy hj hk hv hu).2
  have hD : 0 < D := (costs_pos hv hu hk hj hy hx).2
  have hP : 0 < P := by unfold P; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have he : D - d = (P-Q)*(X*(V+K)-Y*(U+K)) := by
    unfold D d P Q cost1
    ring
  have hc : C = K*X*Y + X*P + Y*Q + K*J*(X+Y+J) + J*X*Y := by
    unfold C P Q cost0
    ring
  have hm : 0 < d - K*X*Y*(V+K) := by
    unfold d cost1
    have a : X*(V+K) < (X+J)*(V+K)+Y*V := by
      linarith only [mul_pos hj (add_pos hv hk), mul_pos hy hv]
    have b : Y*K < (Y+J)*(U+K)+X*U := by
      linarith only [mul_pos hj hk, mul_pos (add_pos (add_pos hy hj) hx) hu]
    linarith only [mul_lt_mul_of_pos_right a (mul_pos hy hk),
      mul_lt_mul_of_pos_left b (show 0 < (X+J)*(V+K)+Y*V by positivity)]
  have hn : 0 < d - K*X*Y*(U+K) := by
    unfold d cost1
    have a : Y*(U+K) < (Y+J)*(U+K)+X*U := by
      linarith only [mul_pos hj (add_pos hu hk), mul_pos hx hu]
    have b : X*K < (X+J)*(V+K)+Y*V := by
      linarith only [mul_pos hj hk, mul_pos (add_pos (add_pos hx hj) hy) hv]
    linarith only [mul_lt_mul_of_pos_right a (mul_pos hx hk),
      mul_lt_mul_of_pos_left b (show 0 < (Y+J)*(U+K)+X*U by positivity)]
  change 0 < tilt X Y J K * D + d * C
  have hs : 0 < X*Y-J*K := sub_pos.mpr ha
  rw [hc,show D = d+(P-Q)*(X*(V+K)-Y*(U+K)) by linarith only [he]]
  have h₁ := mul_pos (mul_pos hx hP) hm
  have h₂ := mul_pos (mul_pos hy hQ) hn
  have h₃ : 0 < K*X*Y*(P*Y*(U+K)+Q*X*(V+K)) := by positivity
  have h₄ : 0 < d*(K*J*(X+Y+J)+J*X*Y) := by positivity
  have h₅ := mul_pos (mul_pos hs (add_pos (add_pos hx hy) hj)) hD
  rw [show D = d+(P-Q)*(X*(V+K)-Y*(U+K)) by linarith only [he]] at h₅
  unfold tilt
  linarith only [h₁,h₂,h₃,h₄,h₅]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
