import QubitMeasurements.Seven.ActiveRankSpectrum

/-! Pairwise obtuse directions in a common open half-space are independent. Taking absolute values of a dependence can only decrease its squared norm. No generic-position assumption is needed. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Parallel (toggle probe)
open Slack (word)

theorem independence {ι : Type} [Fintype ι] (z : ι → E) (u : E)
    (hu : ∀ i, 0 < ⟪z i,u⟫) (ho : ∀ i j, i ≠ j → ⟪z i,z j⟫ ≤ 0) :
    LinearIndependent ℝ z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hh (i j : ι) : ⟪|c i| • z i, |c j| • z j⟫ ≤ ⟪c i • z i, c j • z j⟫ := by
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← abs_mul]
    by_cases h : i = j
    · subst j
      rw [abs_of_nonneg (mul_self_nonneg _)]
    · exact mul_le_mul_of_nonpos_right (le_abs_self _) (ho i j h)
  have he : (∑ i, |c i| • z i) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    refine le_antisymm ?_ real_inner_self_nonneg
    calc
      _ ≤ ⟪∑ i, c i • z i, ∑ j, c j • z j⟫ := by
        simp only [sum_inner,inner_sum]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh j i
      _ = 0 := by rw [hc,inner_zero_left]
  have zero : ∑ i, |c i| * ⟪z i,u⟫ = 0 := by
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using
      congrArg (fun v => ⟪v,u⟫) he
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (abs_nonneg (c j)) (hu j).le)).mp zero i (Finset.mem_univ _)
  exact abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hu i).ne')

def neighbors (S : Finset (Fin 64)) (t : Fin 64) : Finset (Fin 7) :=
  Finset.univ.filter fun i => toggle i t ∈ S

theorem degree (hf : maxSignedSum x ≤ 1) (hn : ∀ i, x i ≠ 0)
    {t : Fin 64} (ht : t ∈ contacts x) : (neighbors (contacts x) t).card ≤ 3 := by
  have ha (i : ↥(neighbors (contacts x) t)) : toggle i.val t ∈ contacts x :=
    (Finset.mem_filter.mp i.property).2
  have hi := independence (fun i : ↥(neighbors (contacts x) t) => word t i.val • x i.val)
    (probe x t) (fun i => inward hf hn ht i.val)
    (fun i j hij => obtuse hf ht (fun h => hij (Subtype.ext h)) (ha i) (ha j))
  simpa using hi.fintype_card_le_finrank

end QubitSettings.Seven.Census.ContactRank
