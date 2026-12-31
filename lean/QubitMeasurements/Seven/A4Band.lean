import QubitMeasurements.Seven.A4Chart

/-!
# Nonnegative fixed-point enclosures

Subtraction on naturals truncates. Use it for a real difference
only after proving its sign, or for its explicitly positive part.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes

def scale : ℕ := 1000000000

noncomputable def val (n : ℕ) : ℝ := (n : ℝ) / scale

theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]
theorem val_nn (n : ℕ) : 0 ≤ val n := div_nonneg (by positivity) scale_pos.le

theorem val_le {n m : ℕ} : val n ≤ val m ↔ n ≤ m := by
  rw [val, val, div_le_div_iff_of_pos_right scale_pos, Nat.cast_le]

theorem val_add (n m : ℕ) : val (n + m) = val n + val m := by simp [val, add_div]

theorem val_mul (k n : ℕ) : val (k * n) = (k : ℝ) * val n := by
  simp [val, mul_div_assoc]

theorem val_sub (n m : ℕ) : val (n - m) = max (val n - val m) 0 := by
  rcases le_total m n with h|h
  · rw [max_eq_left (sub_nonneg.mpr (val_le.mpr h)), val, val, val,
      Nat.cast_sub h, sub_div]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.mpr (val_le.mpr h))]
    simp [val]

theorem val_max (n m : ℕ) : val (max n m) = max (val n) (val m) := by
  rcases le_total m n with h|h
  · rw [max_eq_left h, max_eq_left (val_le.mpr h)]
  · rw [max_eq_right h, max_eq_right (val_le.mpr h)]

theorem val_min (n m : ℕ) : val (min n m) = min (val n) (val m) := by
  rcases le_total m n with h|h
  · rw [min_eq_right h, min_eq_right (val_le.mpr h)]
  · rw [min_eq_left h, min_eq_left (val_le.mpr h)]

def up (n m : ℕ) := n / m + 1

theorem down_le (n m : ℕ) : ((n / m : ℕ) : ℝ) * m ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n m

theorem le_up (n m : ℕ) (hm : 0 < m) : (n : ℝ) ≤ (up n m : ℝ) * m := by
  have h : n ≤ (n / m + 1) * m := by
    rw [add_mul, one_mul, mul_comm (n / m)]
    have := Nat.mod_add_div n m
    have := Nat.mod_lt n hm
    omega
  exact_mod_cast h

structure Band where
  lo : ℕ
  hi : ℕ

def In (x : ℝ) (a : Band) := val a.lo ≤ x ∧ x ≤ val a.hi

def pt (n : ℕ) : Band := ⟨n * scale, n * scale⟩
def plus (a b : Band) : Band := ⟨a.lo + b.lo, a.hi + b.hi⟩
def minus (a b : Band) : Band := ⟨a.lo - b.hi, a.hi - b.lo⟩
def times (k : ℕ) (a : Band) : Band := ⟨k * a.lo, k * a.hi⟩
def per (a : Band) (k : ℕ) : Band := ⟨a.lo / k, up a.hi k⟩
def prod (a b : Band) : Band := ⟨a.lo * b.lo / scale, up (a.hi * b.hi) scale⟩
def ratio (a b : Band) : Band :=
  ⟨a.lo * scale / b.hi, up (a.hi * scale) (max b.lo 1)⟩
def trim (a b : Band) : Band := ⟨max a.lo b.lo, min a.hi b.hi⟩

variable {a b : Band} {x y : ℝ}

theorem In.nn (ha : In x a) : 0 ≤ x := (val_nn _).trans ha.1
theorem In.good (ha : In x a) : a.lo ≤ a.hi := val_le.mp (ha.1.trans ha.2)
theorem In.trim (ha : In x a) (hb : In x b) : In x (trim a b) := by
  simp only [In, Boxes.trim, val_max, val_min]
  exact ⟨max_le ha.1 hb.1, le_min ha.2 hb.2⟩

theorem in_pt (n : ℕ) : In (n : ℝ) (pt n) := by
  simp [In, pt, val, mul_div_cancel_right₀ _ scale_pos.ne']

theorem In.add (ha : In x a) (hb : In y b) : In (x + y) (plus a b) := by
  simp only [In, plus, val_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem In.sub (ha : In x a) (hb : In y b) (h : y ≤ x) : In (x - y) (minus a b) := by
  simp only [In, minus, val_sub]
  exact ⟨max_le (sub_le_sub ha.1 hb.2) (sub_nonneg.mpr h),
    (sub_le_sub ha.2 hb.1).trans (le_max_left _ _)⟩

theorem In.smul (ha : In x a) (k : ℕ) : In ((k : ℝ) * x) (times k a) := by
  simp only [In, times, val_mul]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (by positivity),
    mul_le_mul_of_nonneg_left ha.2 (by positivity)⟩

theorem In.per (ha : In x a) (k : ℕ) (hk : 0 < k) : In (x / k) (per a k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(le_div_iff₀ hp).mpr (le_trans ?_ ha.1),
    (div_le_iff₀ hp).mpr (le_trans ha.2 ?_)⟩
  · simp only [Boxes.per, val, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (down_le _ _) scale_pos.le
  · simp only [Boxes.per, val, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_up _ _ hk) scale_pos.le

theorem In.mul (ha : In x a) (hb : In y b) : In (x * y) (prod a b) := by
  have hs := scale_pos
  refine ⟨le_trans ?_ (mul_le_mul ha.1 hb.1 (val_nn _) ha.nn),
    le_trans (mul_le_mul ha.2 hb.2 hb.nn (val_nn _)) ?_⟩
  · simp only [prod, val]
    field_simp
    exact_mod_cast down_le (a.lo * b.lo) scale
  · simp only [prod, val]
    field_simp
    rw [mul_comm (scale : ℝ)]
    exact_mod_cast le_up (a.hi * b.hi) scale (by decide)

theorem In.square (ha : In x a) : In (x ^ 2) (prod a a) := by rw [sq]; exact ha.mul ha

theorem In.div (ha : In x a) (hb : In y b) (hy : val 1 ≤ y) : In (x / y) (ratio a b) := by
  have hs := scale_pos
  have hp : 0 < y := lt_of_lt_of_le (by unfold val; positivity) hy
  have hl : val (max b.lo 1) ≤ y := by rw [val_max]; exact max_le hb.1 hy
  refine ⟨(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hb.2 (val_nn _)).trans
    (le_trans ?_ ha.1)), (div_le_iff₀ hp).mpr (ha.2.trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hl (val_nn _))))⟩
  · simp only [ratio, val]
    field_simp
    rw [mul_comm (scale : ℝ)]
    exact_mod_cast down_le (a.lo * scale) b.hi
  · simp only [ratio, val]
    field_simp
    exact_mod_cast le_up (a.hi * scale) (max b.lo 1) (by omega)

end QubitSettings.Seven.Census.Thirteen.A4.Boxes
