import QubitMeasurements.Seven.RectangleTriad

/-! Bilinear resolution along the three orthogonal contact axes. The polynomial identity is valid even for singular axes. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem resolve_three {a b c : V3} (hab : inner ℝ a b = 0)
    (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) (u v : V3) :
    ‖a‖^2*‖b‖^2*‖c‖^2*inner ℝ u v =
      ‖b‖^2*‖c‖^2*inner ℝ a u*inner ℝ a v +
      ‖a‖^2*‖c‖^2*inner ℝ b u*inner ℝ b v +
      ‖a‖^2*‖b‖^2*inner ℝ c u*inner ℝ c v := by
  have h := cross_minor_zero ![a,b,c,u] ![a,b,c,v]
  rw [Minor.expand] at h
  simp [Minor.two,real_inner_comm a b,real_inner_comm a c,real_inner_comm b c,
    real_inner_comm a u,real_inner_comm b u,real_inner_comm c u,hab,hac,hbc] at h
  linarith only [h]

theorem Input.radial_eq (h : Input x w) :
    widthSq x * poleSq x * ‖x 4‖^2 =
      poleSq x * splitMass w^2 + widthSq x * arm x w^2 := by
  have e := h.triad
  have he := resolve_three e.da e.dp e.ap (x 4) (x 4)
  rw [e.dc,e.ac,e.pc,real_inner_self_eq_norm_sq] at he
  apply mul_left_cancel₀ h.d_sq.ne'
  unfold widthSq poleSq
  linarith only [he]

theorem Input.radial_swing (h : Input x w) :
    widthSq x * arm x w * reach x w =
      widthSq x * poleSq x * alpha w + poleSq x * splitMass w * shift w := by
  have e := h.triad
  have he := resolve_three e.da e.dp e.ap (swing x) (x 4)
  rw [e.dc,e.ac,e.pc,e.yc,e.dy,e.ay,e.py] at he
  apply mul_left_cancel₀ h.d_sq.ne'
  unfold widthSq poleSq
  linarith only [he]

theorem Input.swing_sq (h : Input x w) :
    baseSq x * widthSq x * poleSq x * gap x^2 =
      widthSq x * poleSq x * slope w^2 +
      baseSq x * poleSq x * shift w^2 +
      baseSq x * widthSq x * reach x w^2 := by
  have e := h.triad
  have he := resolve_three e.da e.dp e.ap (swing x) (swing x)
  rw [e.dy,e.ay,e.py,real_inner_self_eq_norm_sq,e.yy] at he
  unfold baseSq widthSq poleSq
  linarith only [he]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
