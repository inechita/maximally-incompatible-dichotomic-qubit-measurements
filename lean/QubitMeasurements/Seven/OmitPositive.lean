import QubitMeasurements.Seven.OmitHeights

/-! The common vector has positive coordinates in the normalized axis basis. The sign is derived before using it in the contrast bounds. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f : ℝ}

variable {u v w : ℝ}

theorem Zone.coordinates {x : Fin 7 → V3} (h : Zone x) :
    ∃ u v w : ℝ, common x = combination (axis (x 0)) (axis (x 1)) (axis (x 2)) u v w ∧
    |u| ≤ 22/100 ∧ |v| ≤ 22/100 ∧ |w| ≤ 22/100 := by
  obtain ⟨u,v,w,ht⟩ := h.block.regular.span (by linarith only [h.block.gap]) (common x)
  have hx := h.block.regular u v w
  rw [← ht] at hx
  have hm := budget h.input h.score
  rw [sum_norm] at hm
  have hh : u^2+v^2+w^2 ≤ (22/100)^2 := by
    linarith only [hx,mul_le_mul_of_nonneg_right h.block.gap
      (show 0 ≤ u^2+v^2+w^2 by positivity),hm,h.small,lengths_upper x,
      pow_le_pow_left₀ (by norm_num) h.sizes.1 2]
  refine ⟨u,v,w,ht,?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [hh,sq_nonneg u,sq_nonneg v,sq_nonneg w]

theorem cross_small {q : ℝ} (hb : 1 ≤ 11*‖B‖) (hd : 0 < d) (hq : 0 < q)
    (ha : inner ℝ B A = -q) (hu : inner ℝ U B = d) (hv : |v| ≤ 22/100) :
    v*inner ℝ (axis B) (A+U) ≤ 242/100*(q+d) := by
  have h1 := axis_dot hb hq.le (X:=-A) (by rw [inner_neg_left,real_inner_comm,ha,neg_neg])
  rw [inner_neg_right] at h1
  have h2 := axis_dot hb hd.le hu
  have hm : |inner ℝ (axis B) (A+U)| ≤ 11*(q+d) := by
    rw [inner_add_right,abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hd,hq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  linarith only [mul_le_mul hv hm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 22/100)]

theorem Block.oriented (h : Block A B C U V W d e f 47)
    (hy : ‖B‖ ≤ 31/100) (hz : ‖C‖ ≤ 31/100)
    (hh : inner ℝ (A+U) H = inner ℝ (B+V) (C+W))
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hv : |v| ≤ 22/100) (hw : |w| ≤ 22/100) : 0 ≤ u := by
  have hn := h.large hy hz hh
  rw [ht,real_inner_comm,combination,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left] at hn
  have hb := cross_small h.y h.first.paid h.third.paid ((real_inner_comm A B).trans
    h.third.angle) h.first.next hv
  have hc := cross_small h.z h.first.paid h.second.paid h.second.angle h.first.last hw
  have ha : 0 ≤ inner ℝ (axis A) (A+U) := by
    rw [inner_add_right,h.proj.2.2]
    have he : inner ℝ (axis A) A = ‖A‖ := by
      conv_lhs => rhs; rw [← normalized h.x]
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,axis_unit h.x,one_pow,mul_one]
    rw [he]
    exact add_nonneg (norm_nonneg _) h.proj.1
  by_contra! hu
  linarith only [hb,hc,hn,h.first.paid,h.second.paid,h.third.paid,
    mul_nonpos_of_nonpos_of_nonneg hu.le ha]

def contrast (U H : V3) (e f : ℝ) := inner ℝ U H-e-f

theorem Block.mark (h : Block A B C U V W d e f 47)
    (hx : ‖A‖ ≤ 31/100) (hy : ‖B‖ ≤ 31/100) (hz : ‖C‖ ≤ 31/100)
    (hh : inner ℝ (A+U) H = inner ℝ (B+V) (C+W))
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    915/1000*u ≤ inner ℝ U H ∧
    (81/100-63/100*‖A‖)*rho B C + 60/100*‖A‖*(rho C A+rho A B) ≤ contrast U H e f := by
  have hp : 915/1000*u ≤ inner ℝ U H := by
    rw [real_inner_comm,ht,combination,inner_add_left,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,h.proj.2.2]
    linarith only [mul_le_mul_of_nonneg_right h.height.2.1 hu,
      mul_nonneg hv (axis_dot h.y h.first.paid.le h.first.next).1,
      mul_nonneg hw (axis_dot h.z h.first.paid.le h.first.last).1]
  have ha : inner ℝ A H ≤ ‖A‖*u := by
    conv_lhs => lhs; rw [← normalized h.x]
    rw [real_inner_smul_left,h.expand ht]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
    linarith only [mul_nonneg h.turn.rates.1 hw,mul_nonneg h.turn.turn.rates.1 hv]
  have he : e+f ≤ 31/100*‖A‖*(rho C A+rho A B) := by
    linarith only [h.turn.identity,h.turn.turn.identity,
      mul_le_mul_of_nonneg_right hy (mul_nonneg (norm_nonneg A) h.turn.turn.rates.1),
      mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg A) h.turn.rates.1)]
  have hvw := h.cross_mass hh
  rw [inner_add_left] at hvw
  have hr : (915/1000+‖A‖)*(81/100-63/100*‖A‖) ≤ 915/1000*(8375/10000) := by
    linarith only [sq_nonneg (‖A‖-1557/8400)]
  have hc : (915/1000+‖A‖)*(60/100)+‖A‖*(31/100) ≤ (915/1000)^2 := by
    linarith only [hx]
  refine ⟨hp,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 915/1000+‖A‖ by positivity)
  unfold contrast
  linarith only [mul_le_mul_of_nonneg_right hr h.rates.1,mul_le_mul_of_nonneg_right hc
    (mul_nonneg (norm_nonneg A) (add_nonneg h.turn.rates.1 h.turn.turn.rates.1)),
    mul_le_mul_of_nonneg_left hp (norm_nonneg A),mul_le_mul_of_nonneg_left he (norm_nonneg A),
    hvw,ha,h.mixed_floor]

def gain (a r s t : ℝ) :=
  675/1000*(81/100-63/100*a)^2*r^2 + 25/100*a*r*(s+t) - 40/1000*a^2*(s+t)^2

theorem contrast_gain {a r l E u p : ℝ} (ha : a ≤ 31/100) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (he : 0 ≤ E) (he' : E ≤ 31/100*l) (hu : 0 ≤ u) (hp : 915/1000*u ≤ p)
    (hm : (81/100-63/100*a)*r + 60/100*l ≤ p-E) :
    675/1000*(81/100-63/100*a)^2*r^2 + 25/100*r*l - 40/1000*l^2 ≤
      1275/1000*(p-E)^2 - 1/2*u^2 := by
  let b := (81/100-63/100*a)*r + 60/100*l
  have hb : 61/100*r + 60/100*l ≤ b := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right ha hr,hr]
  have hx : 0 ≤ p-E := by linarith only [hm,hb,hr,hl,show b ≤ p-E from hm]
  have hy : 1/2*u^2 ≤ 60/100*p^2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ 915/1000*u by positivity) hp 2,sq_nonneg u]
  have hc : 675/1000*b^2-372/1000*b*l ≤ 675/1000*(p-E)^2-372/1000*(p-E)*l := by
    have hh : 0 ≤ 675/1000*(p-E+b)-372/1000*l :=
      by linarith only [hb,hr,hl,show b ≤ p-E from hm]
    linarith only [mul_nonneg (sub_nonneg.mpr (show b ≤ p-E from hm)) hh]
  have hd : 675/1000*b^2-372/1000*b*l-60/100*(31/100*l)^2 ≤
      1275/1000*(p-E)^2-1/2*u^2 := by
    linarith only [hy,hc,pow_le_pow_left₀ he he' 2,mul_le_mul_of_nonneg_left he' hx]
  unfold b at hd
  linarith only [hd,mul_le_mul_of_nonneg_right ha (mul_nonneg hr hl),
    mul_nonneg hr hl,sq_nonneg l]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
