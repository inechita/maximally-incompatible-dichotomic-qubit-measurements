import QubitMeasurements.Seven.RectangleAxes

/-! Resolve the two exceptional lengths from stationarity without taking a difference of square roots. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem undo_prices {a b H k l m : ℝ} (ha : 0 < a)
    (hN : l*(1-H) = a*(b*(a+b)+k)) (hD : m*H = a*k)
    (hr : l*b*(a-b) = (l+m)*k) :
    H*b^2*(a^2-b^2-2*k) = k^2 := by
  apply mul_left_cancel₀ ha.ne'
  linear_combination H*(1-H)*hr - H*(b*(a-b)-k)*hN + (1-H)*k*hD

theorem Input.hinge_sq (h : Input x w) :
    ‖D x‖^2 = baseSq x+‖x 3‖^2+2*slope w := by
  rw [D,norm_add_sq_real,h.gram.g23,baseSq,slope]
  ring

theorem Input.price_system (h : Input x w) {l m : ℝ} (b : Balance x l m) :
    l*(1-‖D x‖^2) = ‖x 0‖*(‖x 1‖*pairSum x+w 0) ∧
    m*‖D x‖^2 = ‖x 0‖*w 0 ∧
    gap x^2 = pairSum x^2-2*‖x 0‖*l := by
  have e := h.project
  have hn := congrArg (fun v => inner ℝ v (N x)) b.equation
  have hd := congrArg (fun v => inner ℝ v (D x)) b.equation
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.an,e.bn,real_inner_comm (N x) (D x),e.orth] at hn
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.ad,e.bd,e.orth] at hd
  unfold pairSum
  refine ⟨?_,by linarith only [hd],?_⟩
  · linarith only [hn,congrArg (fun t => l*t) e.radius]
  · rw [gap,norm_sub_sq_real,h.gram.g01]
    linarith only [(h.prices b).1]

theorem Input.length_equation (h : Input x w) {l m : ℝ} (b : Balance x l m) :
    ‖D x‖^2 * ‖x 1‖^2 * (‖x 0‖^2-‖x 1‖^2-2*w 0) = (w 0)^2 :=
  undo_prices h.nondegenerate.1 (h.price_system b).1 (h.price_system b).2.1
    (h.prices b).2.1

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
