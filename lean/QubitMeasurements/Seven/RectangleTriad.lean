import QubitMeasurements.Seven.RectangleInterval

/-! The signed contact frame D₁, C₁+C₂, B−A+D₂−C₀. All three axes are nonzero on the exact mask. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def axis (x : Fin 7 → V3) := x 5+x 6
def pole (x : Fin 7 → V3) := x 1-x 0+x 3-x 4
def swing (x : Fin 7 → V3) := x 1-x 0

def widthSq (x : Fin 7 → V3) := ‖axis x‖^2
def poleSq (x : Fin 7 → V3) := ‖pole x‖^2
def baseSq (x : Fin 7 → V3) := ‖x 2‖^2
def shift (w : Fin 10 → ℝ) := alpha w+w 0
def arm (x : Fin 7 → V3) (w : Fin 10 → ℝ) := ‖x 4‖^2+splitMass w
def reach (x : Fin 7 → V3) (w : Fin 10 → ℝ) := gap x^2+slope w+shift w

structure Triad (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  da : inner ℝ (x 2) (axis x) = 0
  dp : inner ℝ (x 2) (pole x) = 0
  ap : inner ℝ (axis x) (pole x) = 0
  dc : inner ℝ (x 2) (x 4) = 0
  ac : inner ℝ (axis x) (x 4) = splitMass w
  pc : inner ℝ (pole x) (x 4) = -arm x w
  dy : inner ℝ (x 2) (swing x) = -slope w
  ay : inner ℝ (axis x) (swing x) = shift w
  py : inner ℝ (pole x) (swing x) = reach x w
  yc : inner ℝ (swing x) (x 4) = -alpha w
  yy : ‖swing x‖ = gap x

theorem Input.triad (h : Input x w) : Triad x w := by
  have g := h.gram
  have yy : ‖swing x‖ = gap x := norm_sub_rev _ _
  have yc : inner ℝ (swing x) (x 4) = -alpha w := by
    rw [swing,inner_sub_left,g.g14,g.g04,alpha]
    ring
  refine ⟨?_,?_,?_,g.g24,?_,?_,?_,?_,?_,yc,yy⟩
  · rw [axis,inner_add_right,g.g25,g.g26,neg_add_cancel]
  · simp only [pole,inner_sub_right,inner_add_right,real_inner_comm (x 1) (x 2),
      real_inner_comm (x 0) (x 2),g.g02,g.g12,g.g23,g.g24]
    ring
  · rw [real_inner_comm]
    simp only [axis,pole,inner_sub_left,inner_add_left,inner_add_right,g.g15,g.g05,
      g.g35,g.g45,g.g16,g.g06,g.g36,g.g46]
    ring
  · rw [real_inner_comm,axis,inner_add_right,g.g45,g.g46]
    rfl
  · change inner ℝ (swing x+x 3-x 4) (x 4) = _
    rw [inner_sub_left,inner_add_left,yc,g.g34,real_inner_self_eq_norm_sq,arm,
      splitMass,alpha]
    ring
  · rw [real_inner_comm,swing,inner_sub_left,g.g12,g.g02,slope]
    ring
  · rw [real_inner_comm]
    simp only [axis,swing,inner_add_right,inner_sub_left,g.g15,g.g05,g.g16,g.g06,shift,alpha]
    ring
  · rw [real_inner_comm]
    change inner ℝ (swing x) (swing x+x 3-x 4) = _
    rw [inner_sub_right,inner_add_right,yc,real_inner_self_eq_norm_sq,yy,reach,
      shift,slope,swing,inner_sub_left,g.g13,g.g03]
    ring

theorem Input.mass_pos (h : Input x w) : 0 < splitMass w :=
  add_pos h.alpha_pos h.positive.2.2.2.2.1

theorem Input.arm_gt (h : Input x w) : alpha w < arm x w :=
  lt_of_lt_of_le (lt_add_of_pos_right (alpha w) h.positive.2.2.2.2.1)
    (le_add_of_nonneg_left (sq_nonneg _))

theorem Input.shift_pos (h : Input x w) : 0 < shift w :=
  add_pos h.alpha_pos h.positive.1

theorem Input.axis_pos (h : Input x w) : 0 < widthSq x := by
  have hn : axis x ≠ 0 := by
    intro he
    have hc := h.triad.ac
    rw [he,inner_zero_left] at hc
    exact h.mass_pos.ne hc
  exact pow_pos (norm_pos_iff.mpr hn) 2

theorem Input.pole_pos (h : Input x w) : 0 < poleSq x := by
  have hn : pole x ≠ 0 := by
    intro he
    have hc := h.triad.pc
    rw [he,inner_zero_left] at hc
    linarith only [hc,h.arm_gt,h.alpha_pos]
  exact pow_pos (norm_pos_iff.mpr hn) 2

theorem Input.triad_unit (h : Input x w) : baseSq x + widthSq x + poleSq x = 1 := by
  have hb : Slack.word 40 = ![1,-1,1,-1,1,1,1] := by decide +kernel
  have hp := (sub_eq_zero.mp ((h.pattern 40).mpr (by decide +kernel))).symm
  have he : ∑ i, (Slack.word 40 i) • x i = x 2+axis x-pole x := by
    rw [hb]
    simp [Fin.sum_univ_succ,Units.smul_def,axis,pole]
    abel
  have ht := h.triad
  change ‖∑ i, (Slack.word 40 i) • x i‖^2 = 1 at hp
  rw [he,norm_sub_sq_real,norm_add_sq_real,inner_add_left,ht.da,ht.dp,ht.ap] at hp
  unfold baseSq widthSq poleSq
  linarith only [hp]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
