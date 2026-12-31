import QubitMeasurements.Seven.SplitGramTrace

/-! Exact native test tuple with three orthogonal coordinate scales. All 64 squared row lengths are checked over the integers. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

namespace Sample

abbrev Triple := Fin 3 → ℤ

def den : ℤ := 78995086010719450
def coeff : Fin 7 → Triple := fun i =>
  ![![4468230,-4538820,-2194025,1579698,1053132,-438805,0] i,
    ![-106329,-106329,-69285,-69285,36952,101618,928419] i,
    ![0,0,3675,2268,1122,1645,0] i]

def value (u v : Triple) : ℤ :=
  201 * u 0 * v 0 + 37050 * u 1 * v 1 + 405368059 * u 2 * v 2

def combo (t : Fin 64) : Triple :=
  fun a => ∑ i, (Slack.word t i : ℤ) * coeff i a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem table : ∀ t, value (combo t) (combo t) ≤ den ∧
    (value (combo t) (combo t) = den ↔ t ∈ local316) := by decide +kernel

def scale : Fin 3 → ℝ := ![√(201 / den : ℝ),√(37050 / den : ℝ),√(405368059 / den : ℝ)]
def lift (v : Triple) : V3 := WithLp.toLp 2 fun a => scale a * (v a : ℝ)
def tuple (i : Fin 7) : V3 := lift (coeff i)

theorem dot (u v : Triple) : inner ℝ (lift u) (lift v) = (value u v : ℝ) / den := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,lift,scale,value,-Real.sqrt_div]
  have h1 := Real.sq_sqrt (by norm_num [den] : (0 : ℝ) ≤ 201 / den)
  have h2 := Real.sq_sqrt (by norm_num [den] : (0 : ℝ) ≤ 37050 / den)
  have h3 := Real.sq_sqrt (by norm_num [den] : (0 : ℝ) ≤ 405368059 / den)
  linear_combination (u 0 : ℝ)*v 0*h1 + (u 1 : ℝ)*v 1*h2 + (u 2 : ℝ)*v 2*h3

theorem row_lift (t : Fin 64) : row tuple t = lift (combo t) := by
  ext a
  simp only [row,tuple,lift,combo,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,Finset.mul_sum,
    Int.cast_sum,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem input : Input tuple := by
  have h (t : Fin 64) : ‖row tuple t‖^2 = (value (combo t) (combo t) : ℝ) / den := by
    rw [← real_inner_self_eq_norm_sq,row_lift,dot]
  have hd : 0 < (den : ℝ) := by norm_num [den]
  constructor
  · apply cap_of_rows
    intro t
    apply le_of_sq_le_sq _ zero_le_one
    rw [h,one_pow,div_le_iff₀ hd,one_mul]
    exact_mod_cast (table t).1
  · intro t
    change 1 - ‖row tuple t‖^2 = 0 ↔ _
    rw [h,sub_eq_zero,eq_comm,div_eq_iff hd.ne',one_mul]
    exact_mod_cast (table t).2

end Sample

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
