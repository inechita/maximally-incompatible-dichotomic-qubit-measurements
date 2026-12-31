import QubitMeasurements.Seven.SharedAxisPaths

/-! A second orthogonal frame and the two signed coordinates of its normal. All signs follow from the ten weights and strict misses. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

/-- The last row uses a rational sum of squares with denominator 74247007560.
Its two end diagonal entries are 11/6 and the other five are 5/3. -/
def originalForms : Fin 10 → SixContacts.Form 7 :=
  ![⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨74247007560, [(1124954660,![11,6,-6,6,-6,-6,6]),
      (60808360,![0,37,18,-18,-15,-15,15]),
      (7040968,![0,0,95,-21,-36,75,-75]),
      (1122913,![0,0,0,232,-213,135,150]),
      (1198615,![0,0,0,0,89,-27,-30]),
      (8970280,![0,0,0,0,0,31,-15]),
      (13971211100,![0,0,0,0,0,0,1])]⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem original_fits : ∀ a, SixContacts.Fits (originalForms a) (rays a) := by
  decide +kernel

theorem Expansion.original (h : Expansion x w) : SixContacts.Bound x := by
  refine SixContacts.from_slack x originalForms rays (fun a => 8 * w a)
    original_fits (fun a => mul_nonneg (by norm_num) (h.pos a)) ?_
  intro s
  rw [h.slack,Finset.mul_sum]
  simp only [mul_assoc]

def pole (x : Fin 7 → V3) := chord x - x 2 + x 3 - x 6
def reach (x : Fin 7 → V3) := inner ℝ (pole x) (chord x)
def depth (x : Fin 7 → V3) := ‖x 0‖^2 - inner ℝ (x 0) (x 1)
def mass (x : Fin 7 → V3) (w : Fin 10 → ℝ) := ‖x 6‖^2 + (w 8+w 9) + (w 0+w 9)

theorem Entries.cross (h : Entries x w) : left x = w 1 ∧ right x = w 4 := by
  rw [left,right,chord,inner_sub_left,inner_sub_left,h.g14,h.g15,h.g04,h.g05]
  constructor <;> ring

theorem Entries.axes (h : Entries x w) :
    inner ℝ (x 4) (pole x) = 0 ∧ inner ℝ (x 5) (pole x) = 0 := by
  rw [real_inner_comm (pole x) (x 4),real_inner_comm (pole x) (x 5)]
  have hu := h.cross
  unfold left right at hu
  simp only [pole,inner_add_left,inner_sub_left,hu.1,hu.2,
    h.g24,h.g25,h.g34,h.g35,real_inner_comm (x 4) (x 6),real_inner_comm (x 5) (x 6),
    h.g46,h.g56]
  constructor <;> ring

theorem Expansion.pole_last (h : Expansion x w) :
    inner ℝ (pole x) (x 6) = -mass x w := by
  rw [pole,inner_sub_left,inner_add_left,inner_sub_left,h.toInput.rectangle.2.1,
    h.entries.g26,h.entries.g36,real_inner_self_eq_norm_sq,mass]
  ring

theorem Entries.reach_eq (h : Entries x w) :
    reach x = ‖chord x‖^2 + (w 1+w 4) + 2*spineMass w := by
  rw [reach,real_inner_comm,pole,inner_sub_right,inner_add_right,inner_sub_right,
    real_inner_self_eq_norm_sq]
  simp only [chord,inner_sub_left,h.g02,h.g03,h.g06,h.g12,h.g13,h.g16,spineMass]
  ring

theorem Expansion.reach_pos (h : Expansion x w) : 0 < reach x := by
  rw [h.entries.reach_eq,← h.entries.cross.1,← h.entries.cross.2]
  have ht := h.toInput.cross_pos
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (add_pos ht.1 ht.2))
    (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (h.pos _) (h.pos _)) (h.pos _)))

theorem Input.last_pos (h : Input x) : 0 < ‖x 6‖^2 := by
  have e : row x 1 = row x 0 - x 6 - x 6 := by
    have p : Slack.word 1 = ![1,1,1,1,1,1,-1] := by decide +kernel
    have q : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide +kernel
    rw [row,row,p,q]
    simp [Fin.sum_univ_succ,Units.smul_def]
    abel
  apply pow_pos
  apply norm_pos_iff.mpr
  intro he
  have hm := h.miss (q := 1) (by decide +kernel)
  rw [e,he,sub_zero,sub_zero,h.hit (q := 0) (by decide +kernel)] at hm
  exact lt_irrefl _ hm

theorem Expansion.mass_pos (h : Expansion x w) : 0 < mass x w :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg h.toInput.last_pos (add_nonneg (h.pos _) (h.pos _)))
    (add_nonneg (h.pos _) (h.pos _))

theorem Input.depth_pos (h : Input x) : 0 < depth x :=
  sub_pos.mpr (h.obtuse.trans_le (sq_nonneg _))

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
