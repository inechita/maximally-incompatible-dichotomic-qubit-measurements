import QubitMeasurements.Seven.TenSideMotion

/-! Either third slot may have the smaller length. Both branches include equality. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4

noncomputable section

variable {S : Finset (Fin 64)}

variable {x u : Fin 7 → V3} {k p : ℝ}

def leastLength (x : Fin 7 → V3) := min ‖x 4‖ ‖x 2‖

def actual (x : Fin 7 → V3) (k p : ℝ) : Parameters :=
  {params x k p with e := leastLength x}

theorem third_positive (hs : benchmark ≤ normSum x) (hb : 0 ≤ originalBudget x) :
    0 < leastLength x := by
  obtain ⟨hl,_⟩ := length_box hs hb
  exact lt_min (by linarith [(hl 4).1]) (by linarith [(hl 2).1])

theorem tightD (he : Rows x S) : ‖omitted x - (2 : ℝ) • x 3‖ ^ 2 = 1 := by
  rw [show omitted x - (2 : ℝ) • x 3 = center x - x 3 - (2 : ℝ) • x 1 by
    unfold omitted center; rw [two_smul, two_smul]; abel]
  exact (corners he).2.2.2.2

theorem radius_floor (he : Rows x S) (hg : Geometry x k)
    (hd : ‖x 3‖ < 47 / 100) : 9 / 2500 < 1 - 8 * k := by
  have hn := tightD he
  have hv : ‖omitted x - (2 : ℝ) • x 3‖ = 1 := by
    nlinarith [norm_nonneg (omitted x - (2 : ℝ) • x 3)]
  have ha : inner ℝ (x 3) (omitted x) = ‖x 3‖ ^ 2 - 2 * k := by
    rw [norm_sub_sq_real, hg.missing_sq, real_inner_smul_right, real_inner_comm, norm_smul,
      mul_pow] at hn
    norm_num at hn
    linarith
  have hb := real_inner_le_norm (-x 3) (omitted x - (2 : ℝ) • x 3)
  rw [inner_neg_left, inner_sub_right, real_inner_smul_right, ha, real_inner_self_eq_norm_sq,
    hv, norm_neg] at hb
  nlinarith only [hb, hd, sq_nonneg (‖x 3‖ - 47 / 100)]

theorem domain (he : Rows x S) (h : Stationary x u k p)
    (hs : benchmark ≤ normSum x) (hb : 0 ≤ originalBudget x) : (actual x k p).Domain := by
  obtain ⟨hl, hf⟩ := length_box hs hb
  refine ⟨?_, hf, h.g_pos, h.r_pos, ⟨h.p_pos, h.lengths.2.2⟩, h.positive,
    radius_floor he h.toGeometry (hl 3).2, h.price, h.bound, h.lengths.1, h.contrast⟩
  intro l hmem
  simp only [actual, params, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hl 0
  · exact hl 1
  · exact hl 3
  · change 77 / 1000 < min ‖x 4‖ ‖x 2‖ ∧ min ‖x 4‖ ‖x 2‖ < 47 / 100
    exact ⟨lt_min (hl 4).1 (hl 2).1,(min_le_left _ _).trans_lt (hl 4).2⟩

def auxiliary (x : Fin 7 → V3) (k p : ℝ) : Parameters :=
  {params x k p with e := ‖x 2‖}

theorem second_budgets (hs : benchmark ≤ normSum x) (hd : (auxiliary x k p).Domain) :
    budget (merged x) ≤ (auxiliary x k p).six ∧ originalBudget x ≤ (auxiliary x k p).seven := by
  let s := auxiliary x k p
  have hd' : s.d < 47 / 100 := (hd.lengths s.d (by simp [s, auxiliary, params])).2
  have he' : s.e < 47 / 100 := (hd.lengths s.e (by simp [s, auxiliary, params])).2
  have hf : s.f < 4 / 5 := hd.pair.2
  have ht : 0 < s.tailSum := by
    unfold Parameters.tailSum
    linarith only [hf, hd', he', benchmark_lower]
  have hq : s.tailSum ≤ ‖x 4‖ + ‖x 5‖ + ‖x 6‖ := by
    simp [s, Parameters.tailSum, Parameters.f, auxiliary, params, normSum, Fin.sum_univ_succ] at hs ⊢
    linarith
  have hc : s.tailSum ^ 2 / 3 ≤ ‖x 4‖ ^ 2 + ‖x 5‖ ^ 2 + ‖x 6‖ ^ 2 := by
    have hm := pow_le_pow_left₀ ht.le hq 2
    linarith only [hm, sq_nonneg (‖x 4‖ - ‖x 5‖), sq_nonneg (‖x 4‖ - ‖x 6‖),
      sq_nonneg (‖x 5‖ - ‖x 6‖)]
  have hy : s.g ^ 2 + s.common ≤ ∑ i, ‖merged x i‖ ^ 2 := by
    change ‖x 0 - x 1‖ ^ 2 + (‖x 3‖ ^ 2 + ‖x 2‖ ^ 2 + s.tailSum ^ 2 / 3) ≤ _
    simp [merged, Fin.sum_univ_succ]
    linarith
  have hx : s.a ^ 2 + s.b ^ 2 + s.common ≤ ∑ i, ‖x i‖ ^ 2 := by
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (‖x 3‖ ^ 2 + ‖x 2‖ ^ 2 + s.tailSum ^ 2 / 3) ≤ _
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

theorem two_budgets (hs : benchmark ≤ normSum x) (hd : (actual x k p).Domain) :
    budget (merged x) ≤ (actual x k p).six ∧ originalBudget x ≤ (actual x k p).seven := by
  rcases le_total ‖x 4‖ ‖x 2‖ with h|h
  · have he : actual x k p = params x k p := by
      simp only [actual,leastLength,params,min_eq_left h]
    rw [he] at hd ⊢
    exact scalar_budgets hs hd
  · have he : actual x k p = auxiliary x k p := by
      simp only [actual,auxiliary,leastLength,params,min_eq_right h]
    rw [he] at hd ⊢
    exact second_budgets hs hd

end

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
