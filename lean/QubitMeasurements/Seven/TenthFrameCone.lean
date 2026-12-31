import QubitMeasurements.Seven.TenthFrameProjection

/-! A polynomial contact test. No axis sign, quotient or preferred square root is assumed. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {r : Fin 7 → ℝ}

def left (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) := r 3 + 2 * (w 3 + w 4 + w 9)
def right (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) := r 6 + 2 * (w 5 + w 7 + w 9)

def delta (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) := left r w * right r w - r 3 * r 6

def west (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  right r w * (r 1 + 2 * (w 0 + w 9)) + r 6 * (r 1 + 2 * (w 1 + w 9))

def east (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  left r w * (r 1 + 2 * (w 1 + w 9)) + r 3 * (r 1 + 2 * (w 0 + w 9))

def gain (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  delta r w * r 1 + west r w * (w 1 + w 9) + east r w * (w 0 + w 9)

def cost (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) :=
  delta r w * (w 2 - w 9) + west r w * (w 3 + w 9) + east r w * (w 5 + w 9)

def Screen (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) : Prop :=
  0 < cost r w ∧ r 0 * gain r w ^ 2 ≤ r 1 * cost r w ^ 2

def squares (x : Fin 7 → V3) (i : Fin 7) := ‖x i‖ ^ 2

theorem Expansion.nonzero (h : Expansion x w) : 0 < ‖x 0‖ ∧ 0 < ‖x 1‖ := by
  constructor
  · apply norm_pos_iff.mpr
    intro hz
    have he := h.entries.g03
    rw [hz,inner_zero_left] at he
    exact h.strict.p56.ne he
  · apply norm_pos_iff.mpr
    intro hz
    have he := h.entries.g16
    rw [hz,inner_zero_left] at he
    exact h.strict.p32.ne he

theorem Expansion.positive (h : Expansion x w) :
    0 < delta (squares x) w ∧ 0 < west (squares x) w ∧ 0 < east (squares x) w ∧
    0 < gain (squares x) w := by
  have ha : 0 < squares x 1 := pow_pos h.nonzero.2 _
  have hb : 0 ≤ squares x 3 := sq_nonneg _
  have hc : 0 ≤ squares x 6 := sq_nonneg _
  have hp := h.strict.p32
  have hq := h.strict.p47
  have hl : squares x 3 < left (squares x) w := by
    unfold left
    linarith only [h.strict.p56,h.strict.p55]
  have hr : squares x 6 < right (squares x) w := by
    unfold right
    linarith only [h.strict.p62,h.strict.p49]
  have hd : 0 < delta (squares x) w :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right hl.le hc).trans_lt (mul_lt_mul_of_pos_left hr (hb.trans_lt hl)))
  have hl' := hb.trans_lt hl
  have hr' := hc.trans_lt hr
  have hw : 0 < west (squares x) w := by unfold west; positivity
  have he : 0 < east (squares x) w := by unfold east; positivity
  exact ⟨hd,hw,he,by unfold gain; positivity⟩

def motion (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  delta (squares x) w • x 1 - west (squares x) w • x 3 + east (squares x) w • x 6

theorem Expansion.crossing (h : Expansion x w) :
    ∀ q ∈ moving, inner ℝ (row x q) (x 1) > 0 ∧ inner ℝ (row x q) (motion x w) ≤ 0 := by
  have hp := h.projections
  have ha := h.nonzero.2
  have hb := h.strict.p32
  have hc := h.strict.p47
  obtain ⟨hd,hw,he,_⟩ := h.positive
  have f0 : inner ℝ (row x 0) (motion x w) = 0 := by
    rw [motion,inner_add_right,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,hp.g0_1,hp.g0_3,hp.g0_6]
    unfold delta west east left right squares
    ring
  have f15 : inner ℝ (row x 15) (motion x w) = 0 := by
    rw [motion,inner_add_right,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,hp.g15_1,hp.g15_3,hp.g15_6]
    unfold delta west east left right squares
    ring
  intro q hq
  simp only [moving,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨by rw [hp.g0_1]; linarith only [sq_nonneg ‖x 1‖,hb],f0.le⟩
  · refine ⟨by rw [hp.g1_1]; positivity,?_⟩
    rw [← f0,← sub_nonneg,← inner_sub_left,motion,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
    simp only [inner_sub_left,hp.g0_1,hp.g0_3,hp.g0_6,hp.g1_1,hp.g1_3,hp.g1_6]
    linarith only [mul_pos hd hb,mul_nonneg he.le (sq_nonneg ‖x 6‖)]
  · refine ⟨by rw [hp.g7_1]; positivity,?_⟩
    rw [← f15,← sub_nonneg,← inner_sub_left,motion,inner_add_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
    simp only [inner_sub_left,hp.g15_1,hp.g15_3,hp.g15_6,hp.g7_1,hp.g7_3,hp.g7_6]
    linarith only [mul_pos hd hc,mul_nonneg hw.le (sq_nonneg ‖x 3‖)]
  exact ⟨by rw [hp.g15_1]; linarith only [sq_nonneg ‖x 1‖,hc],f15.le⟩

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
