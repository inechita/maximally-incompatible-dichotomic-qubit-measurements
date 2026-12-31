import QubitMeasurements.Seven.ActiveRankCount
import QubitMeasurements.Seven.ParallelScreen

/-! Signed differences on the 64 antipodal representatives. Pairs of adjacent contacts give nonpositive inner products and a full square gives orthogonality. No generic-position assumption is needed. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Transport (encode encode_word word_encode)
open Slack (word deficit)
open Parallel (toggle probe)
open Thirteen.SixContacts (flip change_sum)

theorem toggle_encode (s : Fin 7 → ℤˣ) (i : Fin 7) :
    toggle i (encode s) = encode (flip s i) := by
  rw [Parallel.toggle_eq]
  change encode (Transport.raw (Equiv.refl _) (fun j => if j = i then -1 else 1) (encode s)) = _
  refine Eq.trans ?_ (Transport.encode_scale (s 0)⁻¹ (flip s i))
  apply congrArg encode
  funext j
  by_cases h : j = i
  · simp [Transport.raw,h,word_encode,Thirteen.SixContacts.flip]
  · simp [Transport.raw,h,word_encode,Thirteen.SixContacts.flip]

theorem defect (s : Fin 7 → ℤˣ) :
    deficit x (encode s) = 1 - ‖∑ i, s i • x i‖^2 := by
  have h : (∑ i, word (encode s) i • x i) = (s 0)⁻¹ • ∑ i, s i • x i := by
    simp only [word_encode,mul_smul,Finset.smul_sum]
  rw [deficit,h,norm_units_zsmul]

theorem four_words (t : Fin 64) {i j : Fin 7} (hij : i ≠ j) :
    deficit x t - deficit x (toggle i t) - deficit x (toggle j t) +
      deficit x (toggle j (toggle i t)) = -8 * ⟪word t i • x i, word t j • x j⟫ := by
  have aux (s : Fin 7 → ℤˣ) :
      deficit x (encode s) - deficit x (toggle i (encode s)) - deficit x (toggle j (encode s)) +
        deficit x (toggle j (toggle i (encode s))) = -8 * ⟪s i • x i, s j • x j⟫ := by
    simp only [toggle_encode,defect]
    have he : flip s i j = s j := Function.update_of_ne hij.symm _ _
    rw [change_sum x (flip s i), change_sum x s i, change_sum x s j, he]
    simp only [two_smul, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_comm (s i • x i) (s j • x j)]
    ring
  simpa only [encode_word] using aux (word t)

theorem inward (hf : maxSignedSum x ≤ 1) (hn : ∀ i, x i ≠ 0)
    {t : Fin 64} (ht : t ∈ contacts x) (i : Fin 7) :
    0 < ⟪word t i • x i,probe x t⟫ := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left]
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr (hn i)) _)
    (Parallel.orient hf ((exact_contacts x t).mpr ht) i)

theorem obtuse (hf : maxSignedSum x ≤ 1) {t : Fin 64} (ht : t ∈ contacts x)
    {i j : Fin 7} (hij : i ≠ j)
    (hi : toggle i t ∈ contacts x) (hj : toggle j t ∈ contacts x) :
    ⟪word t i • x i, word t j • x j⟫ ≤ 0 := by
  have h := four_words (x := x) t hij
  rw [(exact_contacts x _).mpr ht,(exact_contacts x _).mpr hi,(exact_contacts x _).mpr hj] at h
  have hpos : 0 ≤ deficit x (toggle j (toggle i t)) := by
    by_cases hm : toggle j (toggle i t) ∈ contacts x
    · exact ((exact_contacts x _).mpr hm).ge
    · exact (((Transport.exact_iff_strict hf _).mp (exact_contacts x)).2 _ hm).le
  linarith only [h,hpos]

def SquareOn (S : Finset (Fin 64)) (i j : Fin 7) : Prop :=
  i ≠ j ∧ ∃ t ∈ S, toggle i t ∈ S ∧ toggle j t ∈ S ∧ toggle j (toggle i t) ∈ S

theorem square_orthogonal {i j : Fin 7} (h : SquareOn (contacts x) i j) : ⟪x i,x j⟫ = 0 := by
  obtain ⟨hij,t,ht,hi,hj,h2⟩ := h
  have he := four_words (x := x) t hij
  rw [(exact_contacts x _).mpr ht,(exact_contacts x _).mpr hi,
    (exact_contacts x _).mpr hj,(exact_contacts x _).mpr h2] at he
  rcases Int.units_eq_one_or (word t i) with ei | ei <;>
    rcases Int.units_eq_one_or (word t j) with ej | ej <;>
    rw [ei,ej] at he <;> simp [Units.smul_def] at he <;> linarith only [he]

end QubitSettings.Seven.Census.ContactRank
