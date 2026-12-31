import QubitMeasurements.Seven.OmitStripData

/-! A rescaled frame bound. The first three unit directions are multiplied by twice the reciprocal of √3. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def tilt : ℝ := 2 * Real.sqrt 3 / 3

theorem tilt_sq : tilt ^ 2 = 4/3 := by
  unfold tilt
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem tilt_pos : 0 < tilt := by unfold tilt; positivity

def gramPair (x y : Fin 7 → V3) :=
  ∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (y i) (y j)

structure Scaled (y : Fin 7 → V3) : Prop where
  a : ‖y 0‖^2 = 4/3
  b : ‖y 1‖^2 = 4/3
  c : ‖y 2‖^2 = 4/3
  k : ‖y 3‖^2 = 1
  l : ‖y 4‖^2 = 1
  m : ‖y 5‖^2 = 1
  n : ‖y 6‖^2 = 1

def tiltedScore (x : Fin 7 → V3) := normSum x + (tilt - 1)*lengths x

theorem scaled_frame (x : Fin 7 → V3) :
    ∃ y, Scaled y ∧ (tiltedScore x)^2 ≤ 3*gramPair x y := by
  obtain ⟨u,hu⟩ := A4.directions_exist x
  let k : Fin 7 → ℝ := ![tilt,tilt,tilt,1,1,1,1]
  have hk (i : Fin 7) : 0 ≤ k i := by
    fin_cases i <;> simp [k,tilt_pos.le]
  let z := fun i => k i • x i
  let y := fun i => k i • u i
  have hz : A4.Directions z u := by
    refine ⟨hu.unit,fun i => ?_⟩
    dsimp [z]
    rw [norm_smul,Real.norm_of_nonneg (hk i),mul_smul,← hu.along]
  have ht : normSum z = tiltedScore x := by
    unfold tiltedScore lengths normSum
    simp only [z,norm_smul, Real.norm_of_nonneg (hk _)]
    simp [k,Fin.sum_univ_succ]
    ring
  have he : gramPair x y = gramPair z u := by
    unfold gramPair
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [y,z,real_inner_smul_left,real_inner_smul_right]
    ring
  refine ⟨y,?_,?_⟩
  · constructor <;> simp [y,k,norm_smul,hu.unit,Real.norm_eq_abs,tilt_sq]
  rw [← ht,he,gramPair,A4.frame_square hz]
  have hn := A4.error_nonneg z u
  rw [A4.trace_free hz] at hn
  linarith only [hn]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
