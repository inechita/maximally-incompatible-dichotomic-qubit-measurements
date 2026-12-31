import QubitMeasurements.Seven.Templates

/-!
# A lossless check of signed second moments

To check an interpolation row we compare one signed integer instead of
49 scalar sums. The digits are the products sᵢsⱼ in row-major order.
Only differences of digits need to be small. They are bounded by
22 · 2 + 1 = 45, strictly below the radix 64.
-/

namespace QubitSettings.Seven.Census.Interpolation

local notation "W" => Fin 64

/-- Signed Horner evaluation of the first n coefficients. -/
def digits (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 64 * digits f n + f n

theorem digits_injective {f g : ℕ → ℤ} {n : ℕ}
    (h : digits f n = digits g n) (hb : ∀ k < n, |f k - g k| < 64) :
    ∀ k < n, f k = g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [digits, digits] at h
    have hl := abs_lt.mp (hb n (by omega))
    have he : digits f n = digits g n := by omega
    intro k hk
    by_cases hkn : k = n
    · subst k; omega
    exact ih he (fun l hlt => hb l (by omega)) k (by omega)

theorem digits_linear (a : Fin 22 → ℤ) (f : Fin 22 → ℕ → ℤ) (n : ℕ) :
    digits (fun i => ∑ k, a k * f k i) n = ∑ k, a k * digits (f k) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [digits]; ring

def component (t : W) (n : ℕ) : ℤ :=
  feature t (Fin.ofNat 7 (n / 7)) (Fin.ofNat 7 (n % 7))

theorem component_at (t : W) (i j : Fin 7) :
    component t (7 * i.val + j.val) = feature t i j := by
  have hi : Fin.ofNat 7 ((7 * i.val + j.val) / 7) = i := by
    apply Fin.ext
    change ((7 * i.val + j.val) / 7) % 7 = i.val
    omega
  have hj : Fin.ofNat 7 ((7 * i.val + j.val) % 7) = j := by
    apply Fin.ext
    change ((7 * i.val + j.val) % 7) % 7 = j.val
    omega
  rw [component, hi, hj]

private theorem abs_unit : ∀ u : ℤˣ, |(u : ℤ)| = 1 := by decide +kernel

theorem component_abs (t : W) (n : ℕ) : |component t n| = 1 := by
  simp only [component, feature, abs_mul, abs_unit, one_mul]

theorem component_bound (u : Fin 22 → W) (t : W)
    {a : Fin 22 → ℤ} (ha : ∀ k, |a k| ≤ 2) (n : ℕ) :
    |(∑ k, a k * component (u k) n) - component t n| < 64 := by
  have hsum : |∑ k, a k * component (u k) n| ≤ (44 : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, component_abs, mul_one]
    calc
      _ ≤ ∑ _ : Fin 22, (2 : ℤ) := Finset.sum_le_sum fun k _ => ha k
      _ = 44 := by norm_num
  exact (abs_sub _ _).trans_lt (by rw [component_abs]; omega)

/-- A checked row identity applies to every coordinate pair, including the
constant character on the diagonal. -/
theorem row_sound (u : Fin 22 → W) (t : W) (a : Fin 22 → ℤ)
    (ha : ∀ k, |a k| ≤ 2)
    (h : (∑ k, a k * digits (component (u k)) 49) = digits (component t) 49)
    (i j : Fin 7) :
    ∑ k, a k * feature (u k) i j = feature t i j := by
  rw [← digits_linear a (fun k => component (u k))] at h
  have he := digits_injective h (fun n _ => component_bound u t ha n)
    (7 * i.val + j.val) (by omega)
  simpa only [component_at] using he

end QubitSettings.Seven.Census.Interpolation
