import QubitMeasurements.Companion.Operational
import QubitMeasurements.Companion.Growth

/-!
# Passing from optimizing columns to lines

Both directions use the same signed permutation and a single real
orthogonal map. In the reverse direction the reference column lengths
are restored before invoking the vector theorem.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}


def Related (x y : Fin g → V) : Prop :=
  ∃ (O : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin g)) (d : Fin g → ℤˣ),
    ∀ i, O (x i) = d i • y (σ i)

def Lines (A : Fin g → M2) (y : Fin g → V) : Prop :=
  ∃ u : Fin g → V, (∀ i, ‖u i‖ = 1) ∧ A = pauli ∘ sharp u ∧ Related u (dir ∘ y)

def Worst (A : Fin g → M2) : Prop :=
  (∀ i, MatrixBinary (A i)) ∧ threshold 1 A = gamma (1 : Fin g → ℝ)

lemma dir_map (O : V ≃ₗᵢ[ℝ] V) (x : V) : O (dir x) = dir (O x) := by
  rw [dir, dir, map_smul, O.norm_map]

lemma dir_sign (d : ℤˣ) (y : V) : dir (d • y) = d • dir y := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> simp [dir]

lemma Related.directions {x y : Fin g → V} (h : Related x y) :
    Related (dir ∘ x) (dir ∘ y) := by
  obtain ⟨O,σ,d,he⟩ := h
  refine ⟨O,σ,d,fun i => ?_⟩
  simp only [Function.comp_apply, dir_map, he, dir_sign]

lemma lift_directions {u y : Fin g → V} (h : Related u (dir ∘ y)) :
    ∃ x, Related x y ∧ dir ∘ x = u := by
  obtain ⟨O,σ,d,he⟩ := h
  let x := fun i => O.symm (d i • y (σ i))
  have ht (i) : O (x i) = d i • y (σ i) := O.apply_symm_apply _
  refine ⟨x, ⟨O,σ,d,ht⟩, funext fun i => O.injective ?_⟩
  rw [Function.comp_apply, dir_map, ht, dir_sign, he]
  rfl

/-- Taking the other outcome as positive reverses the observable. -/
lemma swap_outcome (a : M2) (s : ℤˣ) :
    matrixEffect (-a) s = matrixEffect a (-s) := by simp [matrixEffect]

lemma equal_support (hg : 2 ≤ g) : FullSupport (1 : Fin g → ℝ) := by
  intro x hx hl
  rw [radius_one] at hl
  exact equal_nonzero hg hx (by simpa [lengthW, normSum] using hl)

/-- Equal weights, with no hypothesis about support or the structure of optimizers. -/
theorem worst_iff {A : Fin g → M2} (hg : 2 ≤ g) :
    Worst A ↔ ∃ x : Fin g → V, maxSignedSum x ≤ 1 ∧ normSum x = R g ∧
      A = pauli ∘ sharp (dir ∘ x) := by
  have eq (ha : ∀ i, MatrixBinary (A i)) :=
    matrix_sharpness (w := 1) hg (fun _ => zero_lt_one) (equal_support hg) ha
  constructor
  · rintro ⟨ha,ht⟩
    simpa [cap, lengthW, normSum, radius_one] using (eq ha).mp ht
  · rintro ⟨x,hx,hl,he⟩
    have ha : ∀ i, MatrixBinary (A i) := by
      intro i
      rw [he, Function.comp_apply, pauli_binary]
      simp [sharp, Binary, dir_unit (equal_nonzero hg hx hl i)]
    exact ⟨ha, (eq ha).mpr ⟨x,hx,by simpa [lengthW, normSum, radius_one] using hl,he⟩⟩

theorem optimizer_lines {y : Fin g → V} (hg : 2 ≤ g)
    (ho : ∀ x : Fin g → V, maxSignedSum x ≤ 1 ∧ normSum x = R g ↔ Related x y)
    (A : Fin g → M2) : Worst A ↔ Lines A y := by
  rw [worst_iff hg]
  constructor
  · rintro ⟨x,hf,hl,hA⟩
    exact ⟨_, fun i => dir_unit (equal_nonzero hg hf hl i), hA,
      ((ho x).mp ⟨hf,hl⟩).directions⟩
  · rintro ⟨u,_,hA,h⟩
    obtain ⟨x,hx,he⟩ := lift_directions h
    obtain ⟨hf,hl⟩ := (ho x).mpr hx
    exact ⟨x,hf,hl,by rw [he, hA]⟩

end QubitSettings.Companion
