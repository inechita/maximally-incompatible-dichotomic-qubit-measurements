import QubitMeasurements.Seven.OmitAccount

/-! A common price for the paired errors, using the exact total variance and the common vector. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def allowance (x : Fin 7 → V3) := 11/100*‖common x‖^2+21/100*variance x

def pairPrice (x : Fin 7 → V3) := max (22/1000) (82/1000-12*allowance x)

theorem price_pos (x : Fin 7 → V3) : 0 < pairPrice x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem price_target (x : Fin 7 → V3) :
    (pairPrice x + 596/10000)*(43/100*(149/10000)+allowance x) ≥ 4*(149/10000)^2 := by
  have hp : 0 ≤ allowance x := by unfold allowance; have := variance_pos x; positivity
  have hx : 0 ≤ 43/100*(149/10000)+allowance x := by positivity
  rcases le_total (allowance x) (5/1000) with h|h
  · have hb : 82/1000-12*allowance x ≤ pairPrice x := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hb hx,mul_nonneg hp (sub_nonneg.mpr h),hp]
  · have hb : 22/1000 ≤ pairPrice x := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_right hb hx,h]

theorem price_variance {a b c : ℝ} (ht : a^2+b^2+c^2 ≤ 153/1000) :
    82/1000 ≤ 1666/10000-875/1000*(a^2+b^2+c^2)+1125/1000*a^2+
      252/100*((a-Real.sqrt 3/9)^2+(b-Real.sqrt 3/9)^2+(c-Real.sqrt 3/9)^2) := by
  linarith only [ht,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    sq_nonneg (a-2520/3045*(Real.sqrt 3/9)),sq_nonneg (b-252/192*(Real.sqrt 3/9)),
    sq_nonneg (c-252/192*(Real.sqrt 3/9))]

variable {x : Fin 7 → V3}

structure Competitive (x : Fin 7 → V3) : Prop where
  input : Omissions.Input x
  score : benchmark ≤ normSum x

theorem Competitive.trace (h : Competitive x) : S x ≤ 153/1000 :=
  (envelope h.input h.score).2.2.le

theorem Competitive.limit (h : Competitive x) : D x ≤ 149/10000 :=
  (envelope h.input h.score).2.1.le

theorem Competitive.cap (h : Competitive x) : S x + ‖common x‖^2 ≤ 162203/1000000 := by
  linarith only [budget h.input h.score,sum_norm x,h.limit]

theorem Competitive.price_cap (h : Competitive x) (a b c : ℝ) (ht : a^2+b^2+c^2 = S x)
    (hv : (a-Real.sqrt 3/9)^2+(b-Real.sqrt 3/9)^2+(c-Real.sqrt 3/9)^2 = variance x) :
    pairPrice x ≤ 1666/10000-875/1000*S x+1125/1000*a^2-89/100*‖common x‖^2 := by
  unfold pairPrice allowance
  apply max_le
  · linarith only [h.cap,sq_nonneg a,ht,sq_nonneg b,sq_nonneg c]
  · linarith only [price_variance (ht.le.trans h.trace),hv,ht,sq_nonneg ‖common x‖]


theorem harmonic_control {p q c : ℝ} (hp : 0 < p+q)
    (hc : (p-q)^2 ≤ (p+q)*(p+q-c/2)) (L J : V3) :
    c/8*‖L+J‖^2 ≤ p*‖L‖^2+q*‖J‖^2 := by
  apply le_of_mul_le_mul_left _ hp
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖L+J‖)
  have he := sq_nonneg ‖p • L - q • J‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at he
  rw [norm_add_sq_real] at h ⊢
  linarith only [h,he]

theorem cross_control {a u E q : ℝ} (_ha : 0 ≤ a) (_hu : 0 ≤ u)
    (hE : 0 ≤ E) (hD : E ≤ 149/10000) (hq : |q| ≤ a*u) :
    (q-E)^2 ≤ (387/10000+1125/1000*a^2)*(89/100*u^2+58/10000) := by
  have hh : |q-E| ≤ a*u+E :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hE]; exact add_le_add hq le_rfl)
  have he := pow_le_pow_left₀ (abs_nonneg _) (hh.trans (add_le_add le_rfl hD)) 2
  rw [sq_abs] at he
  linarith only [he,sq_nonneg (u-435/1000*a),sq_nonneg u,sq_nonneg a,sq_nonneg (a*u)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
