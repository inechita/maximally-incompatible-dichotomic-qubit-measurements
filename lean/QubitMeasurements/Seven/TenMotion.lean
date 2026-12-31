import QubitMeasurements.Seven.TenComparison

/-! A nonpositive second variation suffices at the contact rows.
Subtract an arbitrarily small multiple of the tuple from the acceleration.
The objective accounts for that correction exactly. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Motion

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Thirteen.A4 (row)
open ContactRank (contacts)
variable {x : Fin 7 → V}

theorem row_sum (y : Fin 7 → V) (s : Fin 7 → ℤˣ) :
    row y (Transport.encode s) = (s 0)⁻¹ • (∑ i, s i • y i) := by
  simp only [row,Transport.word_encode,mul_smul,Finset.smul_sum]

theorem weak (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (y z : Fin 7 → V) (hd : ∀ i, ⟪x i, y i⟫ = 0)
    (active : ∀ t ∈ contacts x,
      ⟪row x t,row y t⟫ ≤ 0 ∧ ‖row y t‖^2 + ⟪row x t,row z t⟫ ≤ 0) :
    (∑ i, (‖y i‖ ^ 2 + ⟪x i, z i⟫) / ‖x i‖) ≤ 0 := by
  let L := ∑ i, (‖y i‖ ^ 2 + ⟪x i, z i⟫) / ‖x i‖
  have hn := nonzero_of_optimal hf hl
  have H (s : Fin 7 → ℤˣ) (h : ‖∑ i, s i • x i‖ = 1) :
      ⟪∑ i, s i • x i, ∑ i, s i • y i⟫ ≤ 0 ∧
      ‖∑ i, s i • y i‖ ^ 2 + ⟪∑ i, s i • x i, ∑ i, s i • z i⟫ ≤ 0 := by
    have ht : Transport.encode s ∈ contacts x := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change ‖row x (Transport.encode s)‖ = 1
      rw [row_sum,norm_units_zsmul,h]
    have ha := active _ ht
    rw [row_sum,row_sum,row_sum,norm_units_zsmul] at ha
    rcases Int.units_eq_one_or ((s 0)⁻¹) with h' | h' <;>
      rw [h'] at ha <;> simpa [Units.smul_def] using ha
  by_contra! hp
  have hnL : 0 < normSum x := Finset.sum_pos (fun i _ => norm_pos_iff.mpr (hn i))
    Finset.univ_nonempty
  let d := L / normSum x / 2
  have hd' : 0 < d := half_pos (div_pos hp hnL)
  have hsum (s : Fin 7 → ℤˣ) :
      ∑ i, s i • (z i - d • x i) =
        (∑ i, s i • z i) - d • ∑ i, s i • x i := by
    simp only [smul_sub, smul_comm (_ : ℤˣ) d, Finset.sum_sub_distrib, Finset.smul_sum]
  have hv := ContactRank.variation hf hl hn y (fun i => z i - d • x i) hd
    (fun s h => (H s h).1) (by
      intro s h
      rw [hsum,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h]
      linarith only [(H s h).2,hd'])
  have he (i : Fin 7) :
      (‖y i‖ ^ 2 + ⟪x i, z i - d • x i⟫) / ‖x i‖ =
      (‖y i‖ ^ 2 + ⟪x i, z i⟫) / ‖x i‖ - d * ‖x i‖ := by
    have hne := norm_ne_zero_iff.mpr (hn i)
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum] at hv
  change L - d * normSum x ≤ 0 at hv
  have hh : d * normSum x = L/2 := by unfold d; field_simp
  change 0 < L at hp
  linarith only [hp,hv,hh]

theorem normal (a b n : V) :
    ∃ v : V, ‖v‖ = 1 ∧ ⟪a,v⟫ = 0 ∧ ⟪b,v⟫ = 0 ∧ ⟪n,v⟫ ≤ 0 := by
  let s : Fin 2 → V := ![a,b]
  let U := Submodule.span ℝ (Set.range s)
  have hd : Uᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]
    intro h
    have h₂ := finrank_range_le_card (R := ℝ) s
    change Module.finrank ℝ U ≤ Fintype.card (Fin 2) at h₂
    rw [h,finrank_top,finrank_euclideanSpace_fin,Fintype.card_fin] at h₂
    omega
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have ho (i : Fin 2) : ⟪s i,w⟫ = 0 := by
    have hi : s i ∈ U := Submodule.subset_span (Set.mem_range_self i)
    rw [real_inner_comm]
    unfold w
    rw [real_inner_smul_left,Submodule.inner_left_of_mem_orthogonal hi hv,mul_zero]
  have ha : ⟪a,w⟫ = 0 := ho 0
  have hb : ⟪b,w⟫ = 0 := ho 1
  rcases le_total ⟪n,w⟫ 0 with h|h
  · exact ⟨w,hw,ha,hb,h⟩
  · exact ⟨-w,by rwa [norm_neg],by rw [inner_neg_right,ha,neg_zero],
      by rw [inner_neg_right,hb,neg_zero],by rw [inner_neg_right]; exact neg_nonpos.mpr h⟩

end QubitSettings.Seven.Census.Deletion.Ten.Motion
