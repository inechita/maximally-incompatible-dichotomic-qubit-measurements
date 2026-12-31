import QubitMeasurements.Seven.A4Optimizer

/-!
# Eliminate the marked common length

Both endpoint charges are exact squares. Use a single uniform bound
on the secant slope, including the point e = m. Completing the square
then eliminates e separately at both endpoints.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem pass_mono {a b T a' b' : ℝ} (h : Pass a b T) (ha : a ≤ a') (hb : b ≤ b') :
    Pass a' b' T := by
  refine ⟨h.1.trans ha, h.2.1.trans hb, or_iff_not_imp_left.mpr fun ht => ?_⟩
  have he := h.2.2.resolve_left (by linarith)
  have hl : (T - a' - b') ^ 2 ≤ (T - a - b) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact hl.trans (he.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
    hb h.2.1 (mul_nonneg (by norm_num) (h.1.trans ha))))

theorem complete_square (A B z y c : ℝ) (ha : 0 < A) (hb : 0 < B) :
    B * (y + z * c) ^ 2 / (A + 3 / 4 * B * c ^ 2) ≤ 4 / 3 * z ^ 2 + B * (y ^ 2 / A) := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  have e : A * ((4 / 3 * z ^ 2 + B * (y ^ 2 / A)) * (A + 3 / 4 * B * c ^ 2)) -
      A * (B * (y + z * c) ^ 2) = 4 / 3 * (A * z - 3 / 4 * B * c * y) ^ 2 := by
    field_simp
    ring
  linarith only [e, sq_nonneg (A * z - 3 / 4 * B * c * y)]

def slope (k m e : ℝ) := 1 + 2 * k / (m * e)

def relaxed (k m y : ℝ) :=
  2 * k * (y + charge k m) ^ 2 / (1 - 8 * k + 3 / 4 * (2 * k) * slope k m (77 / 1000) ^ 2)

theorem eliminate_length (k m e y : ℝ) (hk : 0 < k) (hm : 0 < m) (he : 77 / 1000 < e)
    (ha : 0 < 1 - 8 * k) :
    relaxed k m y ≤ 4 / 3 * (m - e) ^ 2 + 2 * k * ((y + charge k e) ^ 2 / (1 - 8 * k)) := by
  have hp : 0 < e := by linarith
  have hs : slope k m e ≤ slope k m (77 / 1000) :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left he.le hm.le))
  have hi : 0 < slope k m e := by unfold slope; positivity
  have hi' : y + charge k m = y + charge k e + (m - e) * slope k m e := by
    unfold charge slope
    field_simp
    ring
  unfold relaxed
  rw [hi']
  refine le_trans ?_ (complete_square _ (2 * k) (m - e) (y + charge k e)
    (slope k m e) ha (by positivity))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hs 2) (by positivity))

namespace Parameters

variable (s : Parameters)

def mean := (benchmark - s.f - s.d) / 4

def bound6 :=
  3 - (s.g ^ 2 + s.d ^ 2 + 4 * s.mean ^ 2) - 2 / 3 * (benchmark - s.delta) ^ 2 -
    relaxed s.k s.mean ((s.g + s.d) * (1 - 2 * s.k / (s.g * s.d)))

def bound7 :=
  3 - (s.a ^ 2 + s.b ^ 2 + s.d ^ 2 + 4 * s.mean ^ 2) - 2 / 3 * benchmark ^ 2 -
    relaxed s.k s.mean (charge s.k s.b + charge s.k s.d)

theorem variance :
    s.common = s.d ^ 2 + 4 * s.mean ^ 2 + 4 / 3 * (s.mean - s.e) ^ 2 := by
  unfold common tailSum mean
  ring

theorem mean_box (hd : s.Domain) : 77 / 1000 < s.mean ∧ s.mean < 47 / 100 := by
  have he := hd.lengths s.d (by simp)
  have hf := hd.pair
  have hu : benchmark < 2 := by
    unfold benchmark
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  unfold mean
  constructor <;> linarith [benchmark_lower]

theorem relaxed_test (hd : s.Domain) (hp : s.Passes) : Pass s.bound6 s.bound7 s.T := by
  have hm := (s.mean_box hd).1
  have he := (hd.lengths s.e (by simp)).1
  have ha := hd.missing
  have hc (y) := eliminate_length s.k s.mean s.e y hd.positive (by linarith) he (by linarith)
  apply pass_mono hp
  · simp only [margin, zero_mul, sub_zero, add_zero, one_mul, six, projection6,
      bound6, variance]
    linarith only [hc ((s.g + s.d) * (1 - 2 * s.k / (s.g * s.d)))]
  · simp only [margin, sub_self, zero_mul, mul_zero, sub_zero, zero_add, one_mul, seven,
      projection7, bound7, variance]
    linarith only [hc (charge s.k s.b + charge s.k s.d)]

end Parameters

end

end QubitSettings.Seven.Census.Thirteen.A4
