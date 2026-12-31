import QubitMeasurements.Seven.ElevenFrame

/-! Reprice the eight old integer cuts on all eleven rows, including the double
multiplicity of the pentagon. No ordering of the weights is assumed. -/

namespace QubitSettings.Seven.Census.Fourteen.Eleven

open Thirteen
open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 11 → ℝ}

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem cut2_pays : Pays MarkedPair.cut2 2 384200 0 25 := by decide +kernel
theorem cut8_pays : Pays MarkedPair.cut8 8 61472 0 4 := by decide +kernel
theorem far0_pays : Pays MarkedPair.far0 0 274110 55268 25 := by decide +kernel
theorem far2_pays : Pays MarkedPair.far2 2 1273725 8330 100 := by decide +kernel
theorem far3_pays : Pays MarkedPair.far3 3 404995 (-101794) 25 := by decide +kernel
theorem far4_pays : Pays MarkedPair.far4 4 321835 (-2002) 25 := by decide +kernel
theorem far5_pays : Pays MarkedPair.far5 5 406810 (-103972) 25 := by decide +kernel
theorem far8_pays : Pays MarkedPair.far8 8 56015 (-5746) 4 := by decide +kernel

theorem Expansion.full_charge (h : Expansion x w) (ha : benchmark ≤ normSum x) :
    w 1 ≤ reserve w := by
  rcases min_choice (w 1) (min (w 2) (w 8)) with e|e
  · exact e.ge
  rcases min_choice (w 2) (w 8) with f|f
  · have hl : w 2 ≤ reserve w := (e.trans f).ge
    exact False.elim ((h.score (h.pos 2) hl
      (cut2_pays.bound h _ (by push_cast; linarith only []))).not_ge ha)
  have hl : w 8 ≤ reserve w := (e.trans f).ge
  exact False.elim ((h.score (h.pos 8) hl
    (cut8_pays.bound h _ (by push_cast; linarith only []))).not_ge ha)

structure Rich (w : Fin 11 → ℝ) : Prop where
  g0 : 6 * w 1 ≤ 5 * w 0
  g2 : 6 * w 1 ≤ 5 * w 2
  g3 : 6 * w 1 ≤ 5 * w 3
  g4 : 6 * w 1 ≤ 5 * w 4
  g5 : 6 * w 1 ≤ 5 * w 5
  g8 : 6 * w 1 ≤ 5 * w 8

theorem Expansion.rich (h : Expansion x w) (ha : benchmark ≤ normSum x) : Rich w := by
  have hl := h.full_charge ha
  have hs := h.score (h.pos 1) hl
  constructor
  · by_contra! he
    exact (hs (far0_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha
  · by_contra! he
    exact (hs (far2_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha
  · by_contra! he
    exact (hs (far3_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha
  · by_contra! he
    exact (hs (far4_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha
  · by_contra! he
    exact (hs (far5_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha
  · by_contra! he
    exact (hs (far8_pays.bound h _ (by push_cast; linarith only [he]))).not_ge ha

end

end QubitSettings.Seven.Census.Fourteen.Eleven
