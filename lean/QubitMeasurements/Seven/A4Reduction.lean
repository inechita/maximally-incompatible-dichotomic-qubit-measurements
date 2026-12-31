import QubitMeasurements.Seven.A4Box

/-!
# Removing the tuple from the last inequality

Keep the length e of the marked common column, and minimize the sum
of squares of the other three at fixed total length. Both frame budgets
increase when the total length is relaxed to the benchmark. All divisions
in the scalar test have positive denominators on the stated domain.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation

structure Parameters where
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  g : ℝ
  p : ℝ
  k : ℝ

namespace Parameters

variable (s : Parameters)

def f := s.a + s.b
def r := 1 - s.d ^ 2
def G := s.f + s.d * s.p
def zeta := s.a * s.G / (2 * s.r)
def J := 4 * s.a * s.b * s.zeta
def delta := s.f - s.g
def T := 4 * s.delta ^ 2 / 3 + 4 * s.J * (1 - s.zeta) * s.delta / s.g

/-- The total of the other three common lengths at the lower endpoint. -/
def tailSum := benchmark - s.f - s.d - s.e

def common := s.d ^ 2 + s.e ^ 2 + s.tailSum ^ 2 / 3
def six := 3 - (s.g ^ 2 + s.common) - 2 / 3 * (benchmark - s.delta) ^ 2
def seven := 3 - (s.a ^ 2 + s.b ^ 2 + s.common) - 2 / 3 * benchmark ^ 2
def projection6 := (s.g + s.d) * (1 - 2 * s.k / (s.g * s.d)) + charge s.k s.e
def projection7 := charge s.k s.b + charge s.k s.d + charge s.k s.e

def margin (t : ℝ) :=
  (1 - t) * (s.six - 2 * s.k * (s.projection6 ^ 2 / (1 - 8 * s.k))) +
  t * (s.seven - 2 * s.k * (s.projection7 ^ 2 / (1 - 8 * s.k))) -
  t * (1 - t) * s.T

structure Domain : Prop where
  lengths : ∀ l ∈ [s.a, s.b, s.d, s.e], 77 / 1000 < l ∧ l < 47 / 100
  pair : 293 / 1000 < s.f ∧ s.f < 4 / 5
  contrast : 0 < s.g
  radius : 0 < s.r
  slope : 0 < s.p ∧ s.p ≤ s.a
  positive : 0 < s.k
  missing : 9 / 2500 < 1 - 8 * s.k
  price : s.k = s.b * s.d * s.p
  weak : s.p * s.r ≤ s.d * s.G
  first : s.a ^ 2 = (s.b + s.d * s.p) ^ 2 + s.r * s.p ^ 2
  second : s.g ^ 2 = s.f ^ 2 - s.J

end Parameters

def params (x : Fin 7 → V3) (k p : ℝ) : Parameters :=
  ⟨‖x 0‖, ‖x 1‖, ‖x 3‖, ‖x 4‖, ‖x 0 - x 1‖, p, k⟩

variable {x u : Fin 7 → V3} {k p : ℝ}

theorem missing_floor (he : Transport.Exact x (retained 1 606823)) (hg : Geometry x k)
    (hd : ‖x 3‖ < 47 / 100) : 9 / 2500 < 1 - 8 * k := by
  have hn := (original_flips he).2.1
  have hv : ‖omitted x - (2 : ℝ) • x 3‖ = 1 := by
    nlinarith [norm_nonneg (omitted x - (2 : ℝ) • x 3)]
  have ha : inner ℝ (x 3) (omitted x) = ‖x 3‖ ^ 2 - 2 * k :=
    (marked_dot he hg (i := 1) (Or.inr (Or.inl rfl))).2
  have hb := real_inner_le_norm (-x 3) (omitted x - (2 : ℝ) • x 3)
  rw [inner_neg_left, inner_sub_right, real_inner_smul_right, ha, real_inner_self_eq_norm_sq,
    hv, norm_neg] at hb
  nlinarith only [hb, hd, sq_nonneg (‖x 3‖ - 47 / 100)]

theorem scalar_domain (he : Transport.Exact x (retained 1 606823)) (h : Stationary x u k p)
    (hs : benchmark ≤ normSum x) (hb : 0 ≤ originalBudget x) : (params x k p).Domain := by
  obtain ⟨hl, hf⟩ := length_box hs hb
  refine ⟨?_, hf, h.g_pos, h.r_pos, ⟨h.p_pos, h.lengths.2.2⟩, h.positive,
    missing_floor he h.toGeometry (hl 3).2, h.price, h.bound, h.lengths.1, h.contrast⟩
  intro l hmem
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hl 0
  · exact hl 1
  · exact hl 3
  · exact hl 4

theorem scalar_budgets (hs : benchmark ≤ normSum x) (hd : (params x k p).Domain) :
    budget (merged x) ≤ (params x k p).six ∧ originalBudget x ≤ (params x k p).seven := by
  let s := params x k p
  have hd' : s.d < 47 / 100 := (hd.lengths s.d (by simp [s, params])).2
  have he' : s.e < 47 / 100 := (hd.lengths s.e (by simp [s, params])).2
  have hf : s.f < 4 / 5 := hd.pair.2
  have ht : 0 < s.tailSum := by
    unfold Parameters.tailSum
    linarith only [hf, hd', he', benchmark_lower]
  have hq : s.tailSum ≤ ‖x 2‖ + ‖x 5‖ + ‖x 6‖ := by
    simp [s, Parameters.tailSum, Parameters.f, params, normSum, Fin.sum_univ_succ] at hs ⊢
    linarith
  have hc : s.tailSum ^ 2 / 3 ≤ ‖x 2‖ ^ 2 + ‖x 5‖ ^ 2 + ‖x 6‖ ^ 2 := by
    have hm := pow_le_pow_left₀ ht.le hq 2
    linarith only [hm, sq_nonneg (‖x 2‖ - ‖x 5‖), sq_nonneg (‖x 2‖ - ‖x 6‖),
      sq_nonneg (‖x 5‖ - ‖x 6‖)]
  have hy : s.g ^ 2 + s.common ≤ ∑ i, ‖merged x i‖ ^ 2 := by
    change ‖x 0 - x 1‖ ^ 2 + (‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 + s.tailSum ^ 2 / 3) ≤ _
    simp [merged, Fin.sum_univ_succ]
    linarith
  have hx : s.a ^ 2 + s.b ^ 2 + s.common ≤ ∑ i, ‖x i‖ ^ 2 := by
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 + s.tailSum ^ 2 / 3) ≤ _
    simp [Fin.sum_univ_succ]
    linarith
  have hb : 0 < benchmark - s.delta := by
    have hg : 0 < s.g := hd.contrast
    unfold Parameters.delta
    linarith only [hf,hg,benchmark_lower]
  have hh : benchmark - s.delta ≤ normSum (merged x) := by
    have he : normSum x - normSum (merged x) = s.delta := length_loss x
    linarith
  change _ ≤ s.six ∧ _ ≤ s.seven
  unfold budget originalBudget Parameters.six Parameters.seven
  exact ⟨by linarith only [hy, pow_le_pow_left₀ hb.le hh 2],
    by linarith only [hx, pow_le_pow_left₀ (by linarith [benchmark_lower]) hs 2]⟩

theorem scalar_test (hs : benchmark ≤ normSum x) (hd : (params x k p).Domain)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : 0 ≤ testValue x k p t) :
    0 ≤ (params x k p).margin t := by
  obtain ⟨hm,ho⟩ := scalar_budgets hs hd
  apply h.trans
  exact sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub ho le_rfl) ht.1)) le_rfl

end

end QubitSettings.Seven.Census.Thirteen.A4
