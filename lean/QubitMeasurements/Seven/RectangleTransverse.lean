import QubitMeasurements.Seven.RectangleResults

/-! The two singleton contact equations in the transverse rectangle. The
coordinate-free split avoids dividing by a projected length or choosing a
square-root branch. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- Project onto the common line using any linear functional nonzero on u. -/
theorem transverse_line {a b u v c : V3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : inner ℝ a b = 0) (hau : inner ℝ a u = 0) (hav : inner ℝ a v = 0)
    (hbu : inner ℝ b u = 0) (hbv : inner ℝ b v = 0) (hc : inner ℝ u c ≠ 0) :
    inner ℝ u c • v = inner ℝ v c • u := by
  have hu : u ≠ 0 := fun h => hc (by rw [h,inner_zero_left])
  have har : Parallel.area a b ≠ 0 := by
    rw [Parallel.area,hab,mul_zero,sub_zero]
    exact mul_ne_zero (mt (inner_self_eq_zero (𝕜 := ℝ)).mp ha)
      (mt (inner_self_eq_zero (𝕜 := ℝ)).mp hb)
  have he : Parallel.area u v = 0 :=
    (mul_eq_zero.mp (Parallel.mixed_zero (p := v) hau hav hbu hbv)).resolve_left har
  have hv := Parallel.collapse he
  have hl := congrArg (fun x => inner ℝ x c) hv
  simp only [real_inner_smul_left] at hl
  apply sub_eq_zero.mp
  have hp : inner ℝ u u ≠ 0 := mt (inner_self_eq_zero (𝕜 := ℝ)).mp hu
  apply (smul_eq_zero.mp ?_).resolve_left hp
  rw [smul_sub,smul_comm (inner ℝ u u) (inner ℝ u c),hv,smul_smul,smul_smul,
    mul_comm (inner ℝ u c),hl,sub_self]

def splitMass (w : Fin 10 → ℝ) := w 1+w 8+w 6

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

/-- The mixed column after removing its D₁ component lies along C₁+C₂.
In the manuscript's transverse coordinates this is the zero displacement identity. -/
theorem Input.transverse (h : Input x w) :
    splitMass w • (‖x 2‖^2 • x 5 + w 3 • x 2) =
    (‖x 2‖^2*(w 1+w 8)) • (x 5+x 6) := by
  let n := x 1 - x 0 + x 3 - x 4
  have g := h.gram
  obtain ⟨_,h3,_,_,h6,_⟩ := h.positive
  have hd : x 2 ≠ 0 := by
    intro he
    have := g.g26
    rw [he,inner_zero_left] at this
    exact h3.ne this
  have hn : n ≠ 0 := by
    intro he
    have hh := congrArg (fun y => inner ℝ y (x 4)) he
    dsimp [n] at hh
    simp only [inner_sub_left,inner_add_left,inner_zero_left,g.g14,g.g04,g.g34,
      real_inner_self_eq_norm_sq] at hh
    linarith only [hh,h6,h.pos 1,h.pos 8,sq_nonneg ‖x 4‖]
  have dn : inner ℝ (x 2) n = 0 := by
    simp only [n,inner_sub_right,inner_add_right,real_inner_comm (x 1) (x 2),
      real_inner_comm (x 0) (x 2),g.g02,g.g12,g.g23,g.g24]
    ring
  have nu : inner ℝ n (x 5) = 0 := by
    simp only [n,inner_sub_left,inner_add_left,g.g15,g.g05,g.g35,g.g45]
    ring
  have nv : inner ℝ n (x 6) = 0 := by
    simp only [n,inner_sub_left,inner_add_left,g.g16,g.g06,g.g36,g.g46]
    ring
  have hc : inner ℝ (x 5+x 6) (x 4) = splitMass w := by
    rw [real_inner_comm,inner_add_right,g.g45,g.g46]
    rfl
  have ht : 0 < splitMass w := add_pos_of_nonneg_of_pos (add_nonneg (h.pos 1) (h.pos 8)) h6
  have hv : inner ℝ (‖x 2‖^2 • x 5 + w 3 • x 2) (x 4) = ‖x 2‖^2*(w 1+w 8) := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm (x 4),
      g.g45,g.g24,mul_zero,add_zero]
  rw [← hc,← hv]
  apply transverse_line hd hn dn
  · rw [inner_add_right,g.g25,g.g26,neg_add_cancel]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,g.g25,
      real_inner_self_eq_norm_sq]
    ring
  · rw [inner_add_right,nu,nv,zero_add]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,nu,
      real_inner_comm (x 2) n,dn,mul_zero,mul_zero,zero_add]
  · exact hc.trans_ne ht.ne'

/-- Two polynomial forms avoiding every division, including at zero weights. -/
theorem Input.singleton (h : Input x w) :
    splitMass w * w 3 * (w 5+w 7) = w 6 * ‖x 2‖^2 * (w 1+w 8+w 0) ∧
    splitMass w * (‖x 2‖^2*(w 2-w 8)+w 3*w 5) =
      ‖x 2‖^2*(w 1+w 8)*(w 2-w 8+w 4) := by
  have g := h.gram
  have hp := congrArg (fun v => inner ℝ (x 3) v) h.transverse
  have hq := congrArg (fun v => inner ℝ (x 0) v) h.transverse
  simp only [inner_add_right,real_inner_smul_right,real_inner_comm (x 2) (x 3),
    g.g35,g.g23,g.g36] at hp
  simp only [inner_add_right,real_inner_smul_right,g.g05,g.g02,g.g06] at hq
  refine ⟨?_,hq⟩
  unfold splitMass at hp ⊢
  linarith only [hp]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
