import QubitMeasurements.Seven.SharedPairFrame

/-! Shared terms are paid once. Split the common lower bound into three parts, including equality and zero coefficients. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


def charge (w : Fin 9 → ℝ) := w 1 + w 6 + w 7

theorem distribute {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hd : r ≤ a+b+c) :
    ∃ s t v, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ v ∧ s ≤ a ∧ t ≤ b ∧ v ≤ c ∧ s+t+v = r := by
  by_cases h : r ≤ a
  · exact ⟨r,0,0,hr,le_rfl,le_rfl,h,hb,hc,by ring⟩
  by_cases e : r-a ≤ b
  · exact ⟨a,r-a,0,ha,sub_nonneg.mpr (le_of_not_ge h),le_rfl,le_rfl,e,hc,by ring⟩
  exact ⟨a,b,r-a-b,ha,hb,sub_nonneg.mpr (le_of_not_ge e),
    le_rfl,le_rfl,by linarith only [hd],by ring⟩

theorem triple_cost {u : Fin 7 → V3} (hu : Directions x u)
    (a b c : Fin 9) (j : Fin 7) (s : ℤ)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = j then s else 0)
    (hn : |s| = 1) :
    1 ≤ 3 * (‖combination u a‖^2 + ‖combination u b‖^2 + ‖combination u c‖^2) := by
  have he : combination u a + combination u b - combination u c = (s : ℝ) • u j := by
    unfold combination
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
    simp
  exact OffsetPair.triple (combination u a) (combination u b) (combination u c)
    (by rw [he,norm_smul,Real.norm_eq_abs,← Int.cast_abs,hn,hu.unit]; norm_num)

structure Floor (w : Fin 9 → ℝ) (r : ℝ) : Prop where
  m0 : r ≤ w 0
  m2 : r ≤ w 2
  m3 : r ≤ w 3
  m4 : r ≤ w 4
  m5 : r ≤ w 5
  m8 : r ≤ w 8

theorem Expansion.loss (h : Expansion x w) {r : ℝ} (hr : 0 ≤ r)
    (hd : r ≤ charge w) (hm : Floor w r) : 2 / 3 * r ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨s,t,v,hs,ht,hv,h1,h6,h7,he⟩ := distribute (h.pos 1) (h.pos 6) (h.pos 7) hr hd
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  have bn (a : Fin 9) {z : ℝ} (h : 0 ≤ z) := mul_nonneg h (sq_nonneg ‖combination u a‖)
  have h3 : t+v ≤ w 3 := by linarith only [hm.m3,he,hs]
  have h4 : t+v ≤ w 4 := by linarith only [hm.m4,he,hs]
  have h2 : s ≤ w 2 := by linarith only [hm.m2,he,ht,hv]
  have h8 : s ≤ w 8 := by linarith only [hm.m8,he,ht,hv]
  linarith only [hb,he,
    mul_le_mul_of_nonneg_left (triple_cost hu 1 2 8 6 (-1) (by decide +kernel) (by decide)) hs,
    mul_le_mul_of_nonneg_left (triple_cost hu 4 6 3 0 1 (by decide +kernel) (by decide)) ht,
    mul_le_mul_of_nonneg_left (triple_cost hu 3 7 4 6 1 (by decide +kernel) (by decide)) hv,
    bn 0 (h.pos 0),bn 1 (sub_nonneg.mpr h1),bn 2 (sub_nonneg.mpr h2),
    bn 3 (sub_nonneg.mpr h3),bn 4 (sub_nonneg.mpr h4),bn 5 (h.pos 5),
    bn 6 (sub_nonneg.mpr h6),bn 7 (sub_nonneg.mpr h7),bn 8 (sub_nonneg.mpr h8)]

theorem Expansion.score (h : Expansion x w) {r : ℝ} (hr : 0 ≤ r) (hd : r ≤ charge w) (hm : Floor w r)
    (he : 13053 * mass w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * r) :
    normSum x < benchmark := by
  have hb := h.loss hr hd hm
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,hr]

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
