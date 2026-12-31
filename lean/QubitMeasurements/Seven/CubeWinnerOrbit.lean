import QubitMeasurements.Seven.CubeWinnerAxis

/-! Equality fixes all seven vectors in the signed witness orbit. No assumption of a chosen extreme point is needed. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem Expansion.related (h : Expansion x w) (he : normSum x = benchmark) :
    Related x witness := by
  obtain ⟨O,h1,h3,h5⟩ := axes h (h.lengths he)
  have s := h.shape he
  obtain ⟨b0,b2,b4,b6⟩ := witness_shape
  refine ⟨O,physical.σ,physical.d,?_⟩
  intro i
  fin_cases i
  · change O (x 0) = (1 : ℤˣ) • witness 5
    rw [one_smul,s.d0,map_sub,map_add,map_neg,h1,h3,h5,b0]
  · change O (x 1) = (1 : ℤˣ) • witness 0
    rwa [one_smul]
  · change O (x 2) = (1 : ℤˣ) • witness 3
    rw [one_smul,s.d2,map_add,map_add,h1,h3,h5,b2]
  · change O (x 3) = (1 : ℤˣ) • witness 1
    rwa [one_smul]
  · change O (x 4) = (-1 : ℤˣ) • witness 4
    rw [s.d4,map_add,map_add,map_neg,h1,h3,h5,← b4]
    simp [Units.smul_def]
  · change O (x 5) = (1 : ℤˣ) • witness 2
    rwa [one_smul]
  · change O (x 6) = (1 : ℤˣ) • witness 6
    rw [one_smul,s.d6,map_add,map_sub,map_neg,h1,h3,h5,b6]

theorem Input.rigid (h : Input x) (he : normSum x = benchmark) :
    Related x witness := by
  obtain ⟨w,hw⟩ := h.expand
  exact hw.related he

theorem compose {y z : Fin 7 → V3} (h : Related x y) (k : Related y z) :
    Related x z := by
  obtain ⟨O,σ,d,ho⟩ := h
  obtain ⟨P,τ,e,hp⟩ := k
  refine ⟨O.trans P,σ.trans τ,fun i => d i * e (σ i),fun i => ?_⟩
  change P (O (x i)) = (d i * e (σ i)) • z (τ (σ i))
  rw [ho,mul_smul,← hp]
  simp only [Units.smul_def,map_zsmul]

theorem orbit_length (h : Rotated x witness) : normSum x = benchmark :=
  (related_iff_rotated.mpr h).length.trans witness_length

theorem Input.iff_rotated (h : Input x) : normSum x = benchmark ↔ Rotated x witness :=
  ⟨fun e => related_iff_rotated.mp (h.rigid e),orbit_length⟩

end

end QubitSettings.Seven.Census.CubeWinner
