import QubitMeasurements.Seven.AxialPairTrace

/-! The native projections and a sufficient linear trace bound. The offset at row 51 is strictly positive. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

open SplitPair (z hsum height)

theorem Entries.frame (e : Entries x w) :
    inner ℝ (z x) (x 6) = 0 ∧ inner ℝ (z x) (hsum x) = 0 ∧
    inner ℝ (x 6) (hsum x) = 0 ∧ inner ℝ (hsum x) (SplitPair.total x) = 0 := by
  rw [real_inner_comm (hsum x) (x 6),real_inner_comm (SplitPair.total x) (hsum x)]
  simp only [z,hsum,SplitPair.total,inner_sub_left,inner_add_left,inner_add_right,e.g06,e.g16,
    e.g02,e.g03,e.g04,e.g05,e.g12,e.g13,e.g14,e.g15,e.g26,e.g36,e.g46,e.g56]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Entries.chord (e : Entries x w) :
    inner ℝ (z x) (x 2) = -(left w + gap w) ∧ inner ℝ (z x) (x 5) = -right w ∧
    inner ℝ (z x) (x 3) = left w ∧ inner ℝ (z x) (x 4) = right w + gap w := by
  simp only [z,inner_sub_left,e.g02,e.g12,e.g05,e.g15,e.g03,e.g13,e.g04,e.g14,
    left,right,gap]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Entries.last (e : Entries x w) :
    inner ℝ (x 6) (x 2) = -(west w+offset w) ∧ inner ℝ (x 6) (x 5) = west w+corner w ∧
    inner ℝ (x 6) (x 3) = -(east w+corner w) ∧ inner ℝ (x 6) (x 4) = east w+offset w := by
  rw [real_inner_comm (x 2) (x 6),real_inner_comm (x 5) (x 6),
    real_inner_comm (x 3) (x 6),real_inner_comm (x 4) (x 6),e.g26,e.g56,e.g36,e.g46,
    west,east,corner,offset]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Expansion.axes (h : Expansion x w) :
    0 < ‖z x‖^2 ∧ 0 < ‖x 6‖^2 ∧ 0 < ‖hsum x‖^2 := by
  have hz : z x ≠ 0 := by
    intro he
    have hf := h.entries.chord.2.2.1
    rw [he,inner_zero_left] at hf
    exact h.left_pos.ne hf
  have hg : x 6 ≠ 0 := by
    intro he
    have hf := h.entries.last.2.2.2
    rw [he,inner_zero_left] at hf
    exact h.east_offset_pos.ne hf
  have hu : hsum x ≠ 0 := by
    have hp : 0 < inner ℝ (x 2) (hsum x) := by
      rw [hsum,inner_add_right,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
        h.entries.g23,h.entries.g24,h.entries.g25]
      have hx := h.left_pos
      have ho := h.gap_pos
      have hv := h.west_offset_pos
      unfold left at hx
      unfold gap at ho
      unfold west offset at hv
      linarith only [hx,ho,hv,sq_nonneg ‖x 2‖]
    intro he
    rw [he,inner_zero_right] at hp
    exact lt_irrefl _ hp
  exact ⟨pow_pos (norm_pos_iff.mpr hz) 2,pow_pos (norm_pos_iff.mpr hg) 2,
    pow_pos (norm_pos_iff.mpr hu) 2⟩

def mass (w : Fin 11 → ℝ) :=
  2 * w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 + 2 * w 4 + 2 * w 5 + 4 * w 6 + 2 * w 7 + 2 * w 8 + 2 * w 9 + 8 * w 10

theorem sign32 (x : Fin 7 → V3) : row x 32 = z x + hsum x + x 6 := by
  have ht : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide +kernel
  rw [row,ht]
  simp [Fin.sum_univ_succ,Units.smul_def,z,hsum]
  abel

theorem Expansion.radial (h : Expansion x w) : ‖z x‖^2 + ‖hsum x‖^2 + ‖x 6‖^2 = 1 := by
  have hr := h.toInput.hit (q := 32) (by decide +kernel)
  obtain ⟨a,b,c,_⟩ := h.entries.frame
  rw [sign32,norm_add_sq_real,norm_add_sq_real,inner_add_left,a,b,
    real_inner_comm (x 6) (hsum x),c] at hr
  linarith only [hr]

theorem Expansion.total_trace (h : Expansion x w) :
    (∑ i, ‖x i‖^2) + mass w = 1 := by
  have hr := h.radial
  have e := h.entries
  simp only [z,hsum,norm_add_sq_real,norm_sub_sq_real,inner_add_left,
    e.g01,e.g23,e.g24,e.g25,e.g34,e.g35,e.g45] at hr
  simp [Fin.sum_univ_succ]
  unfold mass
  linarith only [hr]

theorem Expansion.trace_strict (h : Expansion x w)
    (he : 13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2)) :
    normSum x < R 7 := by
  have hb := h.budget
  unfold originalBudget at hb
  apply lt_of_lt_of_le _ benchmark_le_R
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs]

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
