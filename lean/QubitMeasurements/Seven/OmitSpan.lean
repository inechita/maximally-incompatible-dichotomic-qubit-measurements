import QubitMeasurements.Seven.OmitRefine

/-! A lower frame bound from three generators in dimension three. The kernel witness supplies the missing spanning argument. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def energy (A B C H : V3) :=
  inner ℝ A H ^ 2 + inner ℝ B H ^ 2 + inner ℝ C H ^ 2

def combination (A B C : V3) (x y z : ℝ) := x • A + y • B + z • C

def Stable (A B C : V3) (k : ℝ) : Prop :=
  ∀ x y z : ℝ, k*(x^2+y^2+z^2) ≤ ‖combination A B C x y z‖^2

variable {A B C H : V3} {k : ℝ}

theorem Stable.span (h : Stable A B C k) (hk : 0 < k) (H : V3) :
    ∃ x y z, H = combination A B C x y z := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    inner ℝ (![A,B,C,H] i) (![A,B,C,H] j)
  have hm : M.det = 0 := cross_minor_zero ![A,B,C,H] ![A,B,C,H]
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  let V := combination A B C (w 0) (w 1) (w 2) + w 3 • H
  have aux (i : Fin 4) : inner ℝ (![A,B,C,H] i) V = 0 := by
    have ha := congrFun he i
    simp [Matrix.mulVec,dotProduct,M,Fin.sum_univ_succ] at ha
    simp only [V,combination,inner_add_right,real_inner_smul_right]
    linarith only [ha]
  have hv : V = 0 := by
    have hvv : inner ℝ V V = 0 := by
      change inner ℝ (combination A B C (w 0) (w 1) (w 2) + w 3 • H) V = 0
      simp only [combination,inner_add_left,real_inner_smul_left,
        show inner ℝ A V = 0 from aux 0,show inner ℝ B V = 0 from aux 1,
        show inner ℝ C V = 0 from aux 2,show inner ℝ H V = 0 from aux 3,mul_zero,add_zero]
    exact inner_self_eq_zero.mp hvv
  have hw3 : w 3 ≠ 0 := by
    intro hz
    unfold V at hv
    rw [hz,zero_smul,add_zero] at hv
    have ht := h (w 0) (w 1) (w 2)
    rw [hv,norm_zero] at ht
    have hu : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by linarith only [ht]) hk
    apply hw
    funext i
    rw [Pi.zero_apply]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
  refine ⟨-(w 3)⁻¹ * w 0,-(w 3)⁻¹ * w 1,-(w 3)⁻¹ * w 2,?_⟩
  have ht := congrArg (fun v : V3 => (w 3)⁻¹ • v) hv
  simp only [V,smul_add,inv_smul_smul₀ hw3,smul_zero] at ht
  rw [add_eq_zero_iff_neg_eq] at ht
  rw [← ht]
  simp [combination,mul_smul,smul_add]
  abel

theorem Stable.lower (h : Stable A B C k) (hk : 0 < k) (H : V3) :
    k*‖H‖^2 ≤ energy A B C H := by
  obtain ⟨x,y,z,he⟩ := h.span hk H
  have ht := h x y z
  rw [← he] at ht
  have hp : x*inner ℝ A H + y*inner ℝ B H + z*inner ℝ C H = ‖H‖^2 := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← real_inner_smul_left,
      ← inner_add_left,← inner_add_left,← combination,← he,real_inner_self_eq_norm_sq]
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left ht hk.le,
    congrArg (fun r : ℝ => k*r) hp,sq_nonneg (inner ℝ A H-k*x),
    sq_nonneg (inner ℝ B H-k*y),sq_nonneg (inner ℝ C H-k*z)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
