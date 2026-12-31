import QubitMeasurements.Seven.TenWHead

/-! The two orientations reduce to the same planar polynomial
comparison. There are no remaining unknown axial lengths or roots
in the sufficient certificate. All inequalities on the price side
may be non-strict. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
open Thirteen.A4 (benchmark_lower)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2800000
noncomputable section

def triple (a b p q r s : ℝ) :=
  tu a p q r s * uv b p q r s * tv a b p q r s

def sufficesAt (ρ a b M N D w j : ℝ) : Prop :=
  (1+j)*(j*budget ρ a b w*D+ρ*(ρ+a)*(M*(M+N))) ≤
    365/100*j*(ρ*(ρ+a))*(ρ^2*D+M^2)

def Certificate (ρ a b p q r s : ℝ) : Prop :=
  ∃ w j : ℝ, Paid ρ a b p q r s w ∧ 0 < j ∧
    sufficesAt ρ a b (denominator a b p q r s)
      (numerator a b p q r s) (triple a b p q r s) w j

section Arithmetic
variable {ρ a b H p q r s t u v T F M N D J U j w : ℝ}

theorem Shape.power (h : Shape a b H p q r s t u v) :
    0 < triple a b p q r s ∧
    H^2*triple a b p q r s = denominator a b p q r s ^ 2 := by
  obtain ⟨hx,hy,hz⟩ := h.products
  rw [triple,hx,hy,hz,h.den]
  refine ⟨mul_pos (mul_pos (mul_pos h.tp h.up) (mul_pos h.up h.vp))
    (mul_pos h.tp h.vp),?_⟩
  ring

theorem planar_tail (hm : 0 < M) (hd : 0 < D) (he : H^2*D = M^2)
    (ht : M*T^2 ≤ H^2*(M+N)) :
    T^2*D ≤ M*(M+N) := by
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_right ht hd.le,
    congrArg (fun r : ℝ => r*(M+N)) he]

theorem prices (hj : 0 < j) (hc : 0 < J) (hd : 0 < D)
    (hf : J*F^2 < U) (ht : T^2*D ≤ M*(M+N))
    (hl : 365/100 ≤ (F+T)^2)
    (he : ρ^2*D + M^2 = D) :
    365/100*j*J*(ρ^2*D+M^2) < (1+j)*(j*U*D+J*(M*(M+N))) := by
  have h₁ : 365/100*j ≤ (1+j)*(j*F^2+T^2) := by
    linarith only [sq_nonneg (j*F-T),mul_le_mul_of_nonneg_right hl hj.le]
  have h₂ : J*D*(j*F^2+T^2) < j*U*D+J*(M*(M+N)) := by
    linarith only [mul_lt_mul_of_pos_left hf (mul_pos hj hd),
      mul_le_mul_of_nonneg_left ht hc.le]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hc hd).le,
    mul_lt_mul_of_pos_left h₂ (add_pos zero_lt_one hj)]

end Arithmetic

variable {x : Fin 7 → V} {d : Site}

theorem safe (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (k : Certificate ‖centre x‖ ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x)) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨w,j,hw,hj,hc⟩ := k
  have hs := sector hd h hl
  have hu := coupled hd h hs.disk
  have sh := shape hs hu
  have hh := head_budget hd h hl hw
  have ht := planar_tail sh.den_pos sh.power.1 sh.power.2 (tail_price hs hu)
  have hp : ‖centre x‖^2*triple ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x)
      + denominator ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x)^2 =
        triple ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x) := by
    rw [← sh.power.2,← add_mul,angular_unit hd h,one_mul]
  apply hc.not_gt
  apply prices hj (mul_pos hs.disk.rn (add_pos hs.disk.rn sh.ap)) sh.power.1 hh ht _ hp
  have he := pow_lt_pow_left₀ (benchmark_lower.trans_le hl)
    (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  rw [normSum,Fin.sum_univ_seven] at he
  linarith only [he]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
