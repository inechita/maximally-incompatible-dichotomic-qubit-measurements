import QubitMeasurements.Seven.CornersPool

/-! Two frame inequalities with the exceptional ray at full trace cost. -/

namespace QubitSettings.Seven.Census.Fourteen.Corners

open Thirteen
open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum eta eta_range length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 9 → ℝ}


def base (w : Fin 9 → ℝ) := ∑ a, w a * (bodyWeight a : ℝ)

theorem Expansion.gap (h : Expansion x w) : base w < total w := by
  rw [base,total,MarkedPair.sum9,MarkedPair.sum9]
  simp only [multiplicity,bodyWeight,Matrix.cons_val]
  norm_num
  linarith only [h.pos 0,h.pos 2,h.pos 8]

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * total w = 1 := by
  have ht := h.trace
  rw [SplitPair.sum7] at ht
  unfold axSq bodySq
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * base w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    h.offdiag (i := 0) (j := 2) (by decide), h.offdiag (i := 0) (j := 4) (by decide),
    h.offdiag (i := 0) (j := 6) (by decide), h.offdiag (i := 2) (j := 4) (by decide),
    h.offdiag (i := 2) (j := 6) (by decide), h.offdiag (i := 4) (j := 6) (by decide)] at he
  have hb : ∀ a, (bodyWeight a : ℤ) ≤ mixedTable a 0 2 - mixedTable a 0 4 + mixedTable a 0 6 -
      mixedTable a 2 4 + mixedTable a 2 6 - mixedTable a 4 6 := by decide +kernel
  have hm (a : Fin 9) : (bodyWeight a : ℝ) ≤ (mixedTable a 0 2 : ℝ) - (mixedTable a 0 4 : ℝ) +
      (mixedTable a 0 6 : ℝ) - (mixedTable a 2 4 : ℝ) + (mixedTable a 2 6 : ℝ) -
      (mixedTable a 4 6 : ℝ) := by exact_mod_cast hb a
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (hm a) (h.pos a).le)
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hv
  unfold bodySq base
  linarith only [he,hv]


theorem Expansion.frame (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * (∑ a, w a * ordinary u a) ≤ originalBudget x := by
  have hf :
      (∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
        (∑ i, ‖x i‖^2) + ∑ i, correction w i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [hu.unit]
    · intro j _ hj
      simp [h.offdiag hj.symm,correction]
    · simp
  rw [frame_square hu,collect] at hf
  have hz : (∑ i, correction w i i) = 0 := by simp [correction,diagonal]
  rw [hz] at hf
  have hsum : (∑ a, w a * ordinary u a) = (∑ a, w a * q u a) + 3 * total w := by
    simp only [ordinary,total,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  have he := error_nonneg x u
  rw [trace_free hu] at he
  unfold originalBudget
  linarith only [he,h.trace,hf,hsum]

theorem Expansion.rich (h : Expansion x w) (ha : benchmark ≤ normSum x) :
    ∀ i ∈ core, 6*high w ≤ 5*w i := by
  obtain ⟨j,hj,hw⟩ := Finset.exists_min_image core w (by decide)
  suffices 6*high w ≤ 5*w j by
    intro i hi
    linarith only [this,hw i hi]
  by_contra! hd
  obtain ⟨u,hu⟩ := directions_exist x
  have hp := h.first (ordinary_paid hu) (h.pos j).le hw hd.le
  have hf := h.frame hu
  have hcut : 26106 * total w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w j := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Pays.bound cut1_valid h
    · exact Pays.bound cut3_valid h
    · exact Pays.bound cut4_valid h
    · exact Pays.bound cut5_valid h
    · exact Pays.bound cut6_valid h
    · exact Pays.bound cut7_valid h
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  unfold originalBudget at hf
  linarith only [hs,h.trace,hp,hf,hcut,h.pos j]

theorem Expansion.frame_bound (h : Expansion x w) (hr : ∀ i ∈ core, 6*high w ≤ 5*w i) :
    (2 * ax x + √3 * body x)^2 / 3 ≤
      4 * axSq x + 3 * bodySq x + (37 * total w + 3 * base w) / 4 := by
  obtain ⟨u,hu⟩ := directions_exist x
  have ht : Directions (scaled x) u := by
    refine ⟨hu.unit,fun i => ?_⟩
    rw [scaled_norm,mul_smul,← hu.along i]
    rfl
  have hf :
      (∑ i, ∑ j, inner ℝ (scaled x i) (scaled x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (scaled u i) (scaled u j)) =
      (∑ i, (size i : ℝ) * ‖x i‖^2) + ∑ i, correction w i i * (size i : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
        hu.unit i,scaled_unit hu,scaled_norm,mul_pow,scale_sq]
      ring
    · intro j _ hj
      simp only [scaled,real_inner_smul_left,real_inner_smul_right,h.offdiag hj.symm,correction]
      ring
    · simp
  rw [frame_square ht,collect] at hf
  have hz : (∑ i, correction w i i * (size i : ℝ)) = 0 := by simp [correction,diagonal]
  rw [hz] at hf
  have hp := h.second (premium_paid hu) hr
  have hs : (∑ a,w a * premium u a) =
      4*(∑ a,w a * q (scaled u) a) + 37*total w + 3*base w := by
    simp only [premium,total,base,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  have he := error_nonneg (scaled x) u
  rw [trace_free ht,scaled_sum] at he
  have hm : (∑ i, (size i : ℝ) * ‖x i‖^2) = 4 * axSq x + 3 * bodySq x := by
    rw [SplitPair.sum7,axSq,bodySq]
    change ((3 : ℤ) : ℝ) * ‖x 0‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 1‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 2‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 3‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 4‖^2 +
      ((4 : ℤ) : ℝ) * ‖x 5‖^2 +
      ((3 : ℤ) : ℝ) * ‖x 6‖^2 = _
    push_cast
    ring
  linarith only [he,hf,hm,hp,hs]

theorem Expansion.strict (h : Expansion x w) : normSum x < benchmark := by
  by_contra! ha
  have hl : 0 < 2 - 37*eta/12 := by linarith only [eta_range.2]
  have he : 0 < eta := by linarith only [eta_range.1]
  have hp : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  have hu : MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) < 1 := by
    unfold MarkedPair.form MarkedPair.coeff
    linarith only [h.parts,mul_le_mul_of_nonneg_left (h.frame_bound (h.rich ha)) he.le,
      mul_le_mul_of_nonneg_left h.bodies hp,mul_pos hl (sub_pos.mpr h.gap)]
  have hb : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hb.le ha 2
  have hlt := mul_lt_mul_of_pos_left hu (pow_pos hb 2)
  linarith only [length_bound x,hle,hlt]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark031 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 360811737623))) :
    normSum x < benchmark := by
  let y := Transport.switch key.σ key.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related key.σ key.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (Interpolation.retained 2 792337) := by
    unfold y
    rwa [Transport.exact_switch_iff, key_binding, Transport.exact_switch_iff]
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  obtain ⟨v,h⟩ := expand cap hy
  have hz := (Transport.switch_related chart.σ chart.d y).length
  exact (hz.trans (h₁.length.trans h₂.length)).symm.trans_lt h.strict

theorem benchmark031_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 360811737623))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark031 σ d hc ht)

end

end QubitSettings.Seven.Census.Fourteen.Corners
