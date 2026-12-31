import QubitMeasurements.Seven.Orbit
import QubitMeasurements.Seven.Slack

/-!
# A realized literal list for the sixteen-contact benchmark

For the representative of key 615305063778353427 in the supplement, the
columns appear in a different order and some signs are reversed. This file
checks the signs against the actual Euclidean witness. It does not use an
interpolation matrix or the external orbit algorithm.
-/

namespace QubitSettings.Seven.Literal

open Slack (word deficit)

def label : Equiv.Perm (Fin 7) where
  toFun := ![0, 3, 1, 5, 6, 2, 4]
  invFun := ![0, 2, 5, 1, 6, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def signs : Fin 7 → ℤˣ := ![1, -1, -1, -1, 1, 1, -1]

noncomputable def tuple (i : Fin 7) := signs i • witness (label i)

theorem related : Related tuple witness :=
  ⟨LinearIsometryEquiv.refl ℝ _, label, signs, fun _ => rfl⟩

def active : List (Fin 64) :=
  [1, 3, 7, 15, 31, 32, 33, 37, 39, 48, 52, 53, 55, 60, 62, 63]

def decode (t : Fin 64) (j : Fin 7) : ℤˣ :=
  word t (label.symm j) * signs (label.symm j)

set_option maxHeartbeats 2400000 in
theorem test : ∀ t, energy (decode t) = 27 ↔ t ∈ active := by
  decide +kernel

theorem exact_list (t : Fin 64) : deficit tuple t = 0 ↔ t ∈ active := by
  have he : (∑ i, word t i • tuple i) = ∑ j, decode t j • witness j := by
    rw [← Equiv.sum_comp label (fun j => decode t j • witness j)]
    simp only [tuple, decode, label.symm_apply_apply, mul_smul]
  rw [deficit, he, ← test, ← contact_iff]
  constructor
  · intro h
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith
  · intro h
    rw [h, one_pow, sub_self]

theorem realized :
    ∃ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
      maxSignedSum x = 1 ∧ normSum x = 4 / 3 + 1 / √3 ∧
        ∀ t, deficit x t = 0 ↔ t ∈ active :=
  ⟨tuple, (cube_orbit related).1, (cube_orbit related).2, exact_list⟩

end QubitSettings.Seven.Literal
