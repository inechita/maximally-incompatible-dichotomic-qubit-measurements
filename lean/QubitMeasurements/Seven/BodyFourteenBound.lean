import QubitMeasurements.Seven.BodyFourteenData

/-!
# Strict weighted-frame discount on the two-omission chart

The product of each row by its transpose is positive semidefinite.
Keeping the pentagonal row at double multiplicity makes the strict
weighted bound independent of length ordering and root choices.
-/

namespace QubitSettings.Seven.Census.Fourteen.Body

open Thirteen
open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 9 → ℝ}

def correction (w : Fin 9 → ℝ) (i j : Idx) := ∑ a, w a * (mixedTable a i j : ℝ)

theorem correction_nonneg (w : Fin 9 → ℝ) (hw : ∀ a, 0 ≤ w a) (u : Idx → V3) :
    0 ≤ ∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j) := by
  have hs :
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
      ∑ a, w a * ‖∑ i, (factors a i : ℝ) • u i‖^2 := by
    simp only [correction,Finset.sum_mul]
    have swap (i : Idx) :
        (∑ j, ∑ a, w a * (mixedTable a i j : ℝ) * inner ℝ (u i) (u j)) =
        ∑ a, ∑ j, w a * (mixedTable a i j : ℝ) * inner ℝ (u i) (u j) :=
      Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,
      mixedTable,Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)


theorem Expansion.discount (h : Expansion x w) :
    ∑ i, correction w i i * (size i : ℝ) < 10 * total w := by
  have hd : ∀ a, ∑ i, mixedTable a i i * size i ≤ 10 * (multiplicity a : ℤ) := by
    decide +kernel
  have he : ∑ i, mixedTable 5 i i * size i < 10 * (multiplicity 5 : ℤ) := by
    decide +kernel
  unfold correction
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum,← Int.cast_mul,← Int.cast_sum]
  rw [total,Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ?_
  · intro a _
    rw [mul_left_comm (10 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd a) (h.pos a).le
  · refine ⟨5,Finset.mem_univ _,?_⟩
    rw [mul_left_comm (10 : ℝ)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast he) (h.pos 5)

theorem Expansion.parts (h : Expansion x w) :
    axSq x + bodySq x + 2 * total w = 1 := by
  have ht := h.trace
  rw [SplitPair.sum7] at ht
  unfold axSq bodySq
  linarith only [ht]

theorem Expansion.bodies (h : Expansion x w) : 2 * total w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    h.offdiag (i := 0) (j := 2) (by decide), h.offdiag (i := 0) (j := 4) (by decide),
    h.offdiag (i := 0) (j := 6) (by decide), h.offdiag (i := 2) (j := 4) (by decide),
    h.offdiag (i := 2) (j := 6) (by decide), h.offdiag (i := 4) (j := 6) (by decide)] at he
  have hb : ∀ a, (multiplicity a : ℤ) ≤ mixedTable a 0 2 - mixedTable a 0 4 + mixedTable a 0 6 -
      mixedTable a 2 4 + mixedTable a 2 6 - mixedTable a 4 6 := by decide +kernel
  have hm (a : Fin 9) : (multiplicity a : ℝ) ≤ (mixedTable a 0 2 : ℝ) - (mixedTable a 0 4 : ℝ) +
      (mixedTable a 0 6 : ℝ) - (mixedTable a 2 4 : ℝ) + (mixedTable a 2 6 : ℝ) -
      (mixedTable a 4 6 : ℝ) := by exact_mod_cast hb a
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (hm a) (h.pos a).le)
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hv
  unfold bodySq total
  linarith only [he,hv]


theorem Expansion.frame_bound (h : Expansion x w) :
    (2 * ax x + √3 * body x)^2 / 3 <
      4 * axSq x + 3 * bodySq x + 10 * total w := by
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
  rw [frame_square ht] at hf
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
  linarith only [he,hf,hm,h.discount,correction_nonneg w (fun i => (h.pos i).le) (scaled u)]

theorem Expansion.strict (h : Expansion x w) : normSum x < benchmark := by
  have he : 0 < eta := by linarith only [eta_range.1]
  have hp : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  have hu : MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) < 1 := by
    unfold MarkedPair.form MarkedPair.coeff
    linarith only [h.parts,mul_lt_mul_of_pos_left h.frame_bound he,
      mul_le_mul_of_nonneg_left h.bodies hp]
  have hb : 0 < benchmark := by unfold benchmark; positivity
  by_contra! ha
  have hle := pow_le_pow_left₀ hb.le ha 2
  have hlt := mul_lt_mul_of_pos_left hu (pow_pos hb 2)
  linarith only [length_bound x,hle,hlt]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem benchmark196 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2342471048669036807))) :
    normSum x < benchmark := by
  let y := Transport.switch key.σ key.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related key.σ key.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (Interpolation.retained 2 1675556) := by
    unfold y
    rwa [Transport.exact_switch_iff, key_binding, Transport.exact_switch_iff]
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  obtain ⟨v,h⟩ := expand cap hy
  have hz := (Transport.switch_related chart.σ chart.d y).length
  exact (hz.trans (h₁.length.trans h₂.length)).symm.trans_lt h.strict

theorem benchmark196_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 2342471048669036807))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark196 σ d hc ht)

end

end QubitSettings.Seven.Census.Fourteen.Body
