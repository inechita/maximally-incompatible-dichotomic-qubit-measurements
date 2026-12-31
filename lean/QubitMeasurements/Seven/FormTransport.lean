import QubitMeasurements.Seven.Transport
import QubitMeasurements.Seven.Quadratic

/-!
# Signed transport of strict quadratic tests

A reindexing preserves the entire slack vector up to the induced permutation
of the antipodal words. This works for nonsymmetric real coefficient arrays,
without any rank or positivity condition on them.
-/

namespace QubitSettings.Seven.Census

local notation "W" => Fin 64
local notation "Word" => Fin 7 → ℤˣ

private theorem unit_square : ∀ u : ℤˣ, (u : ℤ) * (u : ℤ) = 1 := by
  decide +kernel

/-- The common sign from normalizing the first coordinate cancels. -/
theorem feature_move (σ : Equiv.Perm (Fin 7)) (d : Word) (t : W) (i j : Fin 7) :
    feature (Transport.perm σ d t) (σ i) (σ j) =
      feature t i j * ((d i : ℤ) * (d j : ℤ)) := by
  change feature (Transport.move σ d t) (σ i) (σ j) = _
  simp only [feature, Transport.word_move, Units.val_mul]
  let u := (Transport.raw σ d t 0)⁻¹
  calc
    _ = ((u : ℤ) * (u : ℤ)) *
        (((Slack.word t i : ℤ) * (Slack.word t j : ℤ)) * ((d i : ℤ) * (d j : ℤ))) := by
          unfold u
          ring
    _ = _ := by rw [unit_square, one_mul]

noncomputable def pullForm (σ : Equiv.Perm (Fin 7)) (d : Word)
    (G : Fin 7 → Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  (((d i : ℤ) * (d j : ℤ) : ℤ) : ℝ) * G (σ i) (σ j)

theorem form_move (σ : Equiv.Perm (Fin 7)) (d : Word) (c : ℝ)
    (G : Fin 7 → Fin 7 → ℝ) (t : W) :
    form c G (Transport.perm σ d t) = form c (pullForm σ d G) t := by
  unfold form
  congr 1
  rw [← Equiv.sum_comp σ (fun i => ∑ j, (feature (Transport.perm σ d t) i j : ℝ) * G i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => (feature (Transport.perm σ d t) (σ i) j : ℝ) * G (σ i) j)]
  simp only [feature_move, Int.cast_mul, mul_assoc, pullForm]

theorem strict_mask_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset W)
    (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) :
    Strict (form c G) (Transport.mask σ d A) ↔ Strict (form c (pullForm σ d G)) A := by
  constructor
  · intro h t
    simpa only [form_move, Transport.mem_mask] using h (Transport.perm σ d t)
  · intro h u
    obtain ⟨t, rfl⟩ := (Transport.perm σ d).surjective u
    simpa only [form_move, Transport.mem_mask] using h t

theorem Excluded.mask {A : Finset W} (h : Excluded A)
    (σ : Equiv.Perm (Fin 7)) (d : Word) : Excluded (Transport.mask σ d A) := by
  intro c G hs
  exact h c (pullForm σ d G) ((strict_mask_iff σ d A c G).mp hs)

theorem mask_back (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset W) :
    Transport.mask σ.symm (fun j => (d (σ.symm j))⁻¹) (Transport.mask σ d A) = A := by
  ext t
  let e := fun j => (d (σ.symm j))⁻¹
  have hi : Transport.perm σ.symm e (Transport.perm σ d t) = t := Transport.move_back σ d t
  have hm := Transport.mem_mask σ.symm e (Transport.mask σ d A) (Transport.perm σ d t)
  rw [hi, Transport.mem_mask] at hm
  exact hm

theorem excluded_mask_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset W) :
    Excluded (Transport.mask σ d A) ↔ Excluded A := by
  refine ⟨fun h => ?_, fun h => h.mask σ d⟩
  simpa only [mask_back] using h.mask σ.symm (fun j => (d (σ.symm j))⁻¹)

end QubitSettings.Seven.Census
