import QubitMeasurements.Seven.TenSideSealed

/-! Positive-part projections and clipped alternatives on the common A4 domain. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

open Thirteen.A4
open Capped (bare6 bare7)

noncomputable section

/-- A negative lower bound at a marked length cannot be squared. Raise its
constant term until the bound there is zero. This can only increase the
relaxed fee because the value at the mean was proved nonnegative. -/
theorem one_sided_length (k m e y : ℝ) (hk : 0 < k) (hm : 0 < m) (he : 77 / 1000 < e)
    (ha : 0 < 1 - 8 * k) (hy : 0 ≤ y + charge k m) :
    relaxed k m y ≤ 4 / 3 * (m - e) ^ 2 +
      2 * k * (max (y + charge k e) 0 ^ 2 / (1 - 8 * k)) := by
  let z := max (y + charge k e) 0 - charge k e
  have h1 : y ≤ z := (le_sub_iff_add_le.mpr (le_max_left _ _))
  have h2 : z + charge k e = max (y + charge k e) 0 := sub_add_cancel _ _
  have hm' : relaxed k m y ≤ relaxed k m z := by
    unfold relaxed
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (add_le_add h1 le_rfl) _) (by positivity)) (by positivity)
  have hl := eliminate_length k m e z hk hm he ha
  rw [h2] at hl
  exact hm'.trans hl

def price6 (s : Parameters) := max s.projection6 0 ^ 2 / (1 - 8 * s.k)
def price7 (s : Parameters) := max s.projection7 0 ^ 2 / (1 - 8 * s.k)

theorem reject_one_sided {s : Parameters} (hd : s.Domain)
    (h : Pass (s.six - 2 * s.k * min (price6 s) 1)
      (s.seven - 2 * s.k * min (price7 s) (1 / 7)) s.T) : False := by
  have h6 : s.six ≤ bare6 s := by
    rw [Parameters.six,Parameters.variance,bare6]
    linarith only [sq_nonneg (s.mean - s.e)]
  have h7 : s.seven ≤ bare7 s := by
    rw [Parameters.seven,Parameters.variance,bare7]
    linarith only [sq_nonneg (s.mean - s.e)]
  have hx : 0 < 1 - 8 * s.k := by linarith [hd.missing]
  have p6 : 0 ≤ 2 * s.k * min (price6 s) 1 :=
    mul_nonneg (mul_nonneg (by norm_num) hd.positive.le)
      (le_min (div_nonneg (sq_nonneg _) hx.le) (by norm_num))
  have p7 : 0 ≤ 2 * s.k * min (price7 s) (1 / 7) :=
    mul_nonneg (mul_nonneg (by norm_num) hd.positive.le)
      (le_min (div_nonneg (sq_nonneg _) hx.le) (by norm_num))
  have hc := pass_mono h ((sub_le_self _ p6).trans h6) ((sub_le_self _ p7).trans h7)
  obtain ⟨ha,hb,hu,hv⟩ := clear_root s (Boxes.root_fits hd) hd hc
  rcases le_total 1 (price6 s) with h6'|h6'
  · rw [min_eq_right h6',mul_one] at h
    exact hu (pass_mono h (sub_le_sub_right h6 _) ((sub_le_self _ p7).trans h7))
  rw [min_eq_left h6'] at h
  have he := (hd.lengths s.e (by simp)).1
  have hm := (Parameters.mean_box s hd).1
  have ha' : s.six - 2 * s.k * price6 s ≤ s.bound6 := by
    unfold firstTerm at ha
    have ht := one_sided_length s.k s.mean s.e _ hd.positive (by linarith) he hx ha
    rw [Parameters.six,Parameters.variance,price6,Parameters.projection6,Parameters.bound6]
    linarith only [ht]
  rcases le_total (1 / 7) (price7 s) with h7'|h7'
  · rw [min_eq_right h7'] at h
    exact hv (pass_mono h ha' (by linarith only [h7]))
  rw [min_eq_left h7'] at h
  have hb' : s.seven - 2 * s.k * price7 s ≤ s.bound7 := by
    unfold secondTerm at hb
    have ht := one_sided_length s.k s.mean s.e _ hd.positive (by linarith) he hx hb
    rw [Parameters.seven,Parameters.variance,price7,Parameters.projection7,Parameters.bound7]
    linarith only [ht]
  exact Boxes.free_root s (Boxes.root_fits hd) hd (pass_mono h ha' hb')

end

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
