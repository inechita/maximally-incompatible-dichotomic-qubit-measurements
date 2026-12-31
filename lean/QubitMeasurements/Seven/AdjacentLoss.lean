import QubitMeasurements.Seven.AdjacentPairs
import QubitMeasurements.Seven.AdjacentFar

/-! Allocate the two extra weights without double counting the common triangle. The six pair cuts exclude every early exhaustion of the budget. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

set_option maxHeartbeats 2500000

def allocationA (w : Fin 8 → ℝ) := min (w 6) (min (w 2) (w 5))
def allocationB (w : Fin 8 → ℝ) := min (w 6 - allocationA w) (min (w 0) (w 1))
def allocationC (w : Fin 8 → ℝ) := min (w 7) (min (w 3) (w 0 - allocationB w))

theorem unitTriple {u : Fin 7 → V3} (hu : Directions x u)
    (a b c : Fin 8) (j : Fin 7) (s : ℤ)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = j then s else 0)
    (hn : |s| = 1) :
    1 ≤ 3 * (‖combination u a‖^2 + ‖combination u b‖^2 + ‖combination u c‖^2) := by
  have he : combination u a + combination u b - combination u c = (s : ℝ) • u j := by
    unfold combination
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
    simp
  have hf := OffsetPair.triple (combination u a) (combination u b) (combination u c)
    (by rw [he,norm_smul,Real.norm_eq_abs,← Int.cast_abs,hn,hu.unit]; norm_num)
  exact hf

theorem Expansion.loss (h : Expansion x w) :
    2 / 3 * (allocationA w + allocationB w + allocationC w) ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hf : 0 ≤ allocationA w := le_min (h.pos 6) (le_min (h.pos 2) (h.pos 5))
  have hs : 0 ≤ allocationB w :=
    le_min (sub_nonneg.mpr (min_le_left _ _)) (le_min (h.pos 0) (h.pos 1))
  have ht : 0 ≤ allocationC w := le_min (h.pos 7)
    (le_min (h.pos 3) (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _))))
  have h0 : allocationB w + allocationC w ≤ w 0 := by
    have e : allocationC w ≤ w 0 - allocationB w := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [e]
  have h1 : allocationB w ≤ w 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : allocationA w ≤ w 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : allocationC w ≤ w 3 := (min_le_right _ _).trans (min_le_left _ _)
  have h5 : allocationA w ≤ w 5 := (min_le_right _ _).trans (min_le_right _ _)
  have h6 : allocationA w + allocationB w ≤ w 6 := by
    have e : allocationB w ≤ w 6 - allocationA w := min_le_left _ _
    linarith only [e]
  have h7 : allocationC w ≤ w 7 := min_le_left _ _
  have hb := h.frame hu
  rw [penalty,sum8] at hb
  linarith only [hb,
    mul_le_mul_of_nonneg_left (unitTriple hu 2 6 5 3 1 (by decide +kernel) (by decide)) hf,
    mul_le_mul_of_nonneg_left (unitTriple hu 0 1 6 3 (-1) (by decide +kernel) (by decide)) hs,
    mul_le_mul_of_nonneg_left (unitTriple hu 0 3 7 2 (-1) (by decide +kernel) (by decide)) ht,
    mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖combination u 0‖),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖combination u 1‖),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖combination u 2‖),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖combination u 3‖),
    mul_nonneg (h.pos 4) (sq_nonneg ‖combination u 4‖),
    mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖combination u 5‖),
    mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖combination u 6‖),
    mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖combination u 7‖)]

theorem Expansion.no_cut (h : Expansion x w) (ha : benchmark ≤ normSum x) {r : ℝ}
    (hr : 0 ≤ r) (he : Cut x w r) : allocationA w + allocationB w + allocationC w < r := by
  by_contra! hl
  have hb := h.loss
  have ht := h.total_trace
  unfold mass at ht
  unfold Cut at he
  unfold originalBudget at hb
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  linarith only [ht,he,hb,hs,hr,hl]

theorem Expansion.funded (h : Expansion x w) (ha : benchmark ≤ normSum x) :
    w 6 + w 7 = allocationA w + allocationB w + allocationC w := by
  let a := allocationA w
  let b := allocationB w
  let c := allocationC w
  have pb : 0 ≤ b :=
    le_min (sub_nonneg.mpr (min_le_left _ _)) (le_min (h.pos 0) (h.pos 1))
  have pc : 0 ≤ c := le_min (h.pos 7)
    (le_min (h.pos 3) (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _))))
  have eb : b ≤ w 6 - a := min_le_left _ _
  have k02 : a+b+c < w 0 + w 2 :=
    h.no_cut ha (add_nonneg (h.pos 0) (h.pos 2)) (h.pair pair02_valid)
  have k05 : a+b+c < w 0 + w 5 :=
    h.no_cut ha (add_nonneg (h.pos 0) (h.pos 5)) (h.pair pair05_valid)
  have k12 : a+b+c < w 1 + w 2 :=
    h.no_cut ha (add_nonneg (h.pos 1) (h.pos 2)) (h.pair pair12_valid)
  have k15 : a+b+c < w 1 + w 5 :=
    h.no_cut ha (add_nonneg (h.pos 1) (h.pos 5)) (h.pair pair15_valid)
  have k06 : a+b+c < w 0 + w 6 :=
    h.no_cut ha (add_nonneg (h.pos 0) (h.pos 6)) (h.pair pair06_valid)
  have k36 : a+b+c < w 3 + w 6 :=
    h.no_cut ha (add_nonneg (h.pos 3) (h.pos 6)) (h.pair pair36_valid)

  have va : a = w 6 ∨ a = w 2 ∨ a = w 5 := by
    rcases min_choice (w 6) (min (w 2) (w 5)) with t|t
    · exact .inl t
    · exact .inr ((min_choice (w 2) (w 5)).imp (t.trans ·) (t.trans ·))
  have vb : b = w 6 - a ∨ b = w 0 ∨ b = w 1 := by
    rcases min_choice (w 6-a) (min (w 0) (w 1)) with t|t
    · exact .inl t
    · exact .inr ((min_choice (w 0) (w 1)).imp (t.trans ·) (t.trans ·))
  have fp : a+b = w 6 := by
    rcases va with a6|a2|a5
    · linarith only [a6,eb,pb]
    · rcases vb with br|b0|b1
      · linarith only [br]
      · linarith only [a2,b0,pc,k02]
      · linarith only [a2,b1,pc,k12]
    · rcases vb with br|b0|b1
      · linarith only [br]
      · linarith only [a5,b0,pc,k05]
      · linarith only [a5,b1,pc,k15]
  have vc : c = w 7 ∨ c = w 3 ∨ c = w 0 - b := by
    rcases min_choice (w 7) (min (w 3) (w 0-b)) with t|t
    · exact .inl t
    · exact .inr ((min_choice (w 3) (w 0-b)).imp (t.trans ·) (t.trans ·))
  change w 6 + w 7 = a+b+c
  rcases vc with c7|c3|c0
  · rw [fp,c7]
  · linarith only [fp,c3,k36]
  · rcases va with a6|a2|a5
    · linarith only [a6,c0,k06]
    · linarith only [a2,c0,k02]
    · linarith only [a5,c0,k05]

theorem Expansion.rich (h : Expansion x w) (ha : benchmark ≤ normSum x) (i : Fin 8)
    (hi : i.val < 6) :
    9 * w 6 + 22 * w 7 ≤ 20 * w i := by
  by_contra! hbad
  have hn : ¬ Cut x w (w 6 + w 7) := fun he =>
    (h.no_cut ha (add_nonneg (h.pos 6) (h.pos 7)) he).ne (h.funded ha).symm
  apply hn
  fin_cases i
  · exact h.far far0_valid (by decide) hbad.le
  · exact h.far far1_valid (by decide) hbad.le
  · exact h.far far2_valid (by decide) hbad.le
  · exact h.far far3_valid (by decide) hbad.le
  · exact h.far far4_valid (by decide) hbad.le
  · exact h.far far5_valid (by decide) hbad.le
  · simp at hi
  · simp at hi

end

end QubitSettings.Seven.Census.Fourteen.Adjacent
