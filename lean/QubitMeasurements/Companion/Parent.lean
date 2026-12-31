import QubitMeasurements.Companion.Defs

/-!
# Joint measurements and their signed moments

The antipodal construction of Maley §2 uses an arbitrary feasible moment
decomposition. A product distribution implements the classical output
channel for general binary observables, including a nonzero bias.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}


lemma effect_noise (a : B) (s : ℤˣ) (t : ℝ) :
    effect (t • a) s = t • effect a s + (1 - t) • ((2 : ℝ)⁻¹ • ident) := by
  unfold effect
  module

lemma effect_sum (a : B) : effect a 1 + effect a (-1) = ident := by
  simp only [effect, bit_neg, bit_one, neg_smul, one_smul]
  module

lemma binary_iff (a : B) : Binary a ↔ ∀ s, Pos (effect a s) := by
  have h (s : ℤˣ) : Pos (effect a s) ↔ ‖a.2‖ ≤ 1 + bit s * a.1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      norm_num [Pos, effect, ident, norm_smul] <;> constructor <;> intro <;> linarith
  simp only [h, Binary, ← le_sub_iff_add_le, abs_le]
  constructor
  · rintro ⟨ha,hb⟩ s
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linarith
  · intro H
    have hp := H 1
    have hn := H (-1)
    simp at hp hn
    constructor <;> linarith

/-- The two actual effect marginals follow from the signed moments. -/
lemma Parent.marginal {J : Sign g → B} {A : Fin g → B} (h : Parent J A)
    (i : Fin g) (r : ℤˣ) :
    (∑ s : Sign g with s i = r, J s) = effect (A i) r := by
  rw [sum_filter, effect, ← h.2.1, ← h.2.2 i, smul_sum, ← sum_add_distrib, smul_sum]
  apply sum_congr rfl
  intro s _
  rcases Int.units_eq_one_or (s i) with hs | hs <;>
    rcases Int.units_eq_one_or r with rfl | rfl <;>
    norm_num [hs, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide] <;> module

private lemma sum_flip {D : Type*} [AddCommMonoid D] (f : Sign g → D) :
    ∑ s, f (-s) = ∑ s, f s :=
  Equiv.sum_comp (Equiv.neg _) _

/-- Antipodal symmetrization with equal shares of unused scalar mass. -/
def symParent (v : Sign g → V) (s : Sign g) : B :=
  ((‖v s‖ + ‖v (-s)‖) / 2 + (1 - ∑ t, ‖v t‖) / Fintype.card (Sign g),
    (2 : ℝ)⁻¹ • (v s - v (-s)))

theorem symParent_spec (v : Sign g → V) (h : (∑ s, ‖v s‖) ≤ 1) :
    Parent (symParent v) (sharp (moments v)) := by
  have hc : (0 : ℝ) < Fintype.card (Sign g) := by positivity
  refine ⟨fun s => ?_, ?_, fun i => ?_⟩
  · simp only [Pos, symParent, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have he := div_nonneg (sub_nonneg.mpr h) hc.le
    linarith [norm_sub_le (v s) (v (-s))]
  · apply Prod.ext
    · simp only [Prod.fst_sum, symParent, sum_add_distrib, ← sum_div, sum_const,
        card_univ, nsmul_eq_mul, ident]
      rw [sum_flip (fun s => ‖v s‖)]
      field_simp
      ring
    · simp only [Prod.snd_sum, symParent, ← smul_sum, sum_sub_distrib, sum_flip v,
        sub_self, smul_zero, ident]
  · apply Prod.ext
    · let f := fun s : Sign g => (bit (s i)) * (symParent v s).1
      have he : ∑ s, f s = 0 := by
        have hf (s) : f (-s) = -f s := by
          simp [f, symParent, add_comm]
        have hh := sum_flip f
        simp_rw [hf, sum_neg_distrib] at hh
        linarith
      simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, sharp] using he
    · have hf := sum_flip (fun s => bit (s i) • v s)
      simp only [Pi.neg_apply, bit_neg, neg_smul, sum_neg_distrib] at hf
      simp only [Prod.snd_sum, Prod.smul_snd, symParent, smul_comm (bit _) ((2 : ℝ)⁻¹),
        ← smul_sum, smul_sub, sum_sub_distrib, sharp, moments]
      rw [← hf]
      module

theorem compatible_sharp_iff (u : Fin g → V) :
    Compatible (sharp u) ↔ ∃ v : Sign g → V, (∑ s, ‖v s‖) ≤ 1 ∧ moments v = u := by
  constructor
  · rintro ⟨J, hj, he, hm⟩
    refine ⟨fun s => (J s).2, (sum_le_sum (fun s _ => hj s)).trans ?_, funext fun i => ?_⟩
    · simpa only [Prod.fst_sum, ident] using (congrArg Prod.fst he).le
    · simpa only [moments, Prod.snd_sum, Prod.smul_snd, sharp] using congrArg Prod.snd (hm i)
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, symParent_spec v hv⟩

end QubitSettings.Companion
