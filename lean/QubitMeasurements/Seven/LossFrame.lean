import QubitMeasurements.Seven.LossPremium

/-! The weighted frame for a sufficiently large common part of the core. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}
open MarkedPair (scaled size scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
variable {B : Data n} {C D E : Finset (Fin n)}
set_option maxHeartbeats 1500000

def Body (B : Data n) : Prop :=
  (∀ a, B.credit a ≤ B.form a 0 2 - B.form a 0 4 + B.form a 0 6 -
      B.form a 2 4 + B.form a 2 6 - B.form a 4 6) ∧
  (∀ a, B.credit a ≤ (B.mass a : ℤ)) ∧ ∃ a, B.credit a < (B.mass a : ℤ)

instance (B : Data n) : Decidable (Body B) := by unfold Body; infer_instance

theorem gap_of_positive (hb : Body B) (hp : ∀ i, 0 < w i) : fees B w < NineGroups.total B w := by
  obtain ⟨i,hi⟩ := hb.2.2
  apply Finset.sum_lt_sum
  · exact fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hb.2.1 j) (hp j).le
  · exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast hi) (hp i)⟩

theorem marked_parts (h : Expansion B x w) :
    axSq x + bodySq x + 2 * NineGroups.total B w = 1 := by
  have ht := h.trace
  rw [SplitPair.sum7] at ht
  unfold axSq bodySq
  linarith only [ht]

theorem marked_bodies (hb : Body B) (h : Expansion B x w) : 2 * fees B w ≤ bodySq x := by
  have he := sq_nonneg ‖x 0 + x 2 - x 4 + x 6‖
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    h.offdiag (i := 0) (j := 2) (by decide), h.offdiag (i := 0) (j := 4) (by decide),
    h.offdiag (i := 0) (j := 6) (by decide), h.offdiag (i := 2) (j := 4) (by decide),
    h.offdiag (i := 2) (j := 6) (by decide), h.offdiag (i := 4) (j := 6) (by decide)] at he
  have hm (a : Fin n) : (B.credit a : ℝ) ≤ (B.form a 0 2 : ℝ) - (B.form a 0 4 : ℝ) +
      (B.form a 0 6 : ℝ) - (B.form a 2 4 : ℝ) + (B.form a 2 6 : ℝ) -
      (B.form a 4 6 : ℝ) := by exact_mod_cast hb.1 a
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (hm a) (h.pos a))
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hv
  unfold bodySq fees
  linarith only [he,hv]

theorem marked_frame (h : Expansion B x w) (hr : ∀ u, Directions x u → 0 ≤ ∑ i, w i * charge B u i) :
    (2 * ax x + √3 * body x)^2 / 3 ≤
      4 * axSq x + 3 * bodySq x + (37 * NineGroups.total B w + 3 * fees B w) / 4 := by
  obtain ⟨u,hu⟩ := directions_exist x
  have ht : Directions (scaled x) u := by
    refine ⟨hu.unit,fun i => ?_⟩
    rw [scaled_norm,mul_smul,← hu.along i]
    rfl
  have hf :
      (∑ i, ∑ j, inner ℝ (scaled x i) (scaled x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, NineGroups.correction B w i j * inner ℝ (scaled u i) (scaled u j)) =
      (∑ i, (size i : ℝ) * ‖x i‖^2) + ∑ i, NineGroups.correction B w i i * (size i : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
        hu.unit i,scaled_unit hu,scaled_norm,mul_pow,scale_sq]
      ring
    · intro j _ hj
      simp only [scaled,real_inner_smul_left,real_inner_smul_right,h.offdiag hj.symm,NineGroups.correction]
      ring
    · simp
  rw [frame_square ht,NineGroups.collect] at hf
  have hz : (∑ i, NineGroups.correction B w i i * (size i : ℝ)) = 0 := by simp [NineGroups.correction,h.diagonal]
  rw [hz] at hf
  have hs : (∑ a,w a * charge B u a) =
      4*(∑ a,w a * NineGroups.q B (scaled u) a) + 37*NineGroups.total B w + 3*fees B w := by
    simp only [charge,bonus,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,NineGroups.total,fees,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm,add_assoc]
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
  linarith only [he,hf,hm,hr u hu,hs]

theorem rich_strict (h : Expansion B x w) (hb : Body B) (gap : fees B w < NineGroups.total B w)
    (hd : Disjoint C D) (hc : C ⊆ E) (hs : Supported w E) (pr : Paid B C D E) (hw : Rich w C D) : normSum x < benchmark := by
  by_contra! ha
  have hl : 0 < 2 - 37*eta/12 := by linarith only [eta_range.2]
  have he : 0 < eta := by linarith only [eta_range.1]
  have hp : 0 ≤ 5 * eta / 3 - 1 := by linarith only [eta_range.1]
  have hf := marked_frame h (by
    intro u hu
    apply pool h.pos hs hd hc hw
    intro i hi
    obtain ⟨p,hp⟩ := pr i hi
    exact validate hp h hu)
  have hu : MarkedPair.form (ax x) (body x) (axSq x) (bodySq x) < 1 := by
    unfold MarkedPair.form MarkedPair.coeff
    linarith only [marked_parts h,mul_le_mul_of_nonneg_left hf he.le,
      mul_le_mul_of_nonneg_left (marked_bodies hb h) hp,mul_pos hl (sub_pos.mpr gap)]
  have hb : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hb.le ha 2
  have hlt := mul_lt_mul_of_pos_left hu (pow_pos hb 2)
  linarith only [length_bound x,hle,hlt]

end

end QubitSettings.Seven.Census.Thirteen.Loss
