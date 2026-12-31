import QubitMeasurements.Seven.Quadratic

/-!
# The strict interpolation test

A matrix of unlisted rows can be displayed by giving each column as a
quadratic sign function vanishing on the listed rows. The unlisted row
order is arbitrary. No inverse or rank computation is needed for the
negative implication.
-/

namespace QubitSettings.Seven.Census

local notation "W" => Fin 64

variable {m n : ℕ}

/-- Column data for an omitted-column interpolation matrix. Every
unlisted row must be present. The row data refer to the same matrix. -/
structure Presentation (A : Finset W) (M : Fin m → Fin n → ℤ) where
  row : Fin m → W
  covers : ∀ t ∉ A, ∃ i, row i = t
  c : Fin n → ℝ
  G : Fin n → Fin 7 → Fin 7 → ℝ
  zero : ∀ t ∈ A, ∀ j, form (c j) (G j) t = 0
  agree : ∀ i j, form (c j) (G j) (row i) = (M i j : ℝ)

theorem form_combination (c : Fin n → ℝ) (G : Fin n → Fin 7 → Fin 7 → ℝ)
    (v : Fin n → ℝ) (t : W) :
    form (∑ j, c j * v j) (fun a b => ∑ j, G j a b * v j) t =
      ∑ j, form (c j) (G j) t * v j := by
  simp only [form, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm (f := fun j a => ∑ b, (feature t a b : ℝ) * (G j a b * v j))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Excluded.infeasible {A : Finset W} {M : Fin m → Fin n → ℤ}
    (h : Excluded A) (p : Presentation A M) : ¬ Slack.Feasible M := by
  rintro ⟨v, hv⟩
  refine h (∑ j, p.c j * v j) (fun a b => ∑ j, p.G j a b * v j) ?_
  intro t
  rw [form_combination]
  by_cases ht : t ∈ A
  · simp [p.zero t ht, ht]
  · obtain ⟨i, rfl⟩ := p.covers t ht
    simp only [p.agree]
    exact ⟨(hv i).le, iff_of_false (hv i).ne' ht⟩

end QubitSettings.Seven.Census
