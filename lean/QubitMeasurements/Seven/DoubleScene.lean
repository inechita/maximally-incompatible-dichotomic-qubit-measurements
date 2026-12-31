import QubitMeasurements.Seven.DoubleData280

/-! The signed triangle, with its cap inequalities kept in the same orientation. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Scene (y c D X N V R E : V3) : Prop where
  sum : c = X + N
  diff : V = X - D
  h2 : ‖y + c + D‖ ^ 2 = 1
  h3 : ‖y + c - D‖ ^ 2 = 1
  h4 : ‖-y + c + D‖ ^ 2 = 1
  h5 : ‖-y + c - D‖ ^ 2 = 1
  h6 : ‖y + N - V‖ ^ 2 = 1
  h7 : ‖-y + N - V‖ ^ 2 = 1
  h8 : ‖y + R - V‖ ^ 2 = 1
  h9 : ‖y + R + V‖ ^ 2 = 1
  rev : ‖-y + R + V‖ ^ 2 ≤ 1
  revD : ‖y + N - X - D‖ ^ 2 ≤ 1
  cap : ∀ i j : ℤˣ, ‖y + i • c + j • E‖ ^ 2 ≤ 1
  join : ∀ i j : ℤˣ, ‖y + R + i • X + j • E‖ ^ 2 ≤ 1

variable {z : Fin 7 → V3}

theorem signed_cap (h : Doubled.Input z) (w : Fin 7 → ℤˣ) :
    ‖∑ i, w i • z i‖ ^ 2 ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap w) 2).trans (by norm_num)

theorem face (h : Doubled.Input z) :
    Planar (z 0) (z 1) (z 2 + (z 3 + z 4)) (z 5 + z 6) := by
  apply planar_aux
  · intro a b e hab
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or e with rfl | rfl
    all_goals try simp at hab
    · have ht := h.tight 0
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
    · have ht := h.tight 1
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
    · have ht := h.tight 2
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
    · have ht := h.tight 3
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
    · have ht := h.tight 4
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
    · have ht := h.tight 5
      simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
      convert ht using 3 <;> abel
  · have hh := signed_cap h ![-1,-1,1,1,1,1,1]
    simp [Fin.sum_univ_succ, Units.smul_def] at hh ⊢
    convert hh using 2; abel

theorem scene (h : Doubled.Input z) :
    Scene (z 0 - z 1) (z 2 + (z 3 + z 4)) (z 5 + z 6) (z 2)
      (z 3 + z 4) (z 2 - (z 5 + z 6)) (z 4 - z 3) (z 6 - z 5) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht := h.tight 2
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 3
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 4
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 5
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 6
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 7
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 8
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have ht := h.tight 9
    simp [words, Fin.sum_univ_succ, Units.smul_def] at ht ⊢
    convert ht using 3 <;> abel
  · have hh := signed_cap h ![-1,1,1,-1,1,-1,-1]
    simp [Fin.sum_univ_succ, Units.smul_def] at hh ⊢
    convert hh using 2; abel
  · have hh := signed_cap h ![1,-1,-1,1,1,-1,-1]
    simp [Fin.sum_univ_succ, Units.smul_def] at hh ⊢
    convert hh using 2; abel
  · intro i j
    have hh := signed_cap h ![1,-1,i,i,i,-j,j]
    simp [Fin.sum_univ_succ, Units.smul_def, smul_add, smul_sub] at hh ⊢
    convert hh using 2; abel
  · intro i j
    have hh := signed_cap h ![1,-1,i,-1,1,-j,j]
    simp [Fin.sum_univ_succ, Units.smul_def, smul_sub] at hh ⊢
    convert hh using 2; abel

end

end QubitSettings.Seven.Census.Thirteen.Doubled
