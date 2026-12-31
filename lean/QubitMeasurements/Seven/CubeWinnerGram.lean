import QubitMeasurements.Seven.CubeWinnerData

/-! The mixed differences determine all off-diagonal entries even when some ray coefficients vanish. The face includes all sixteen reference pairs. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open SplitFrame (rays sum9 Entries mixedTable factor_table)

theorem Expansion.diff (h : Expansion x w) {i j : Fin 7} (hij : i ≠ j)
    (b : Fin 9 → ℤ) (hb : ∀ a, SixContacts.mixed (rays a) i j = b a) :
    inner ℝ (x i) (x j) = -∑ a, w a * (b a : ℝ) := by
  have hm : (∑ a, w a * (rays a 1 : ℝ)) - (∑ a, w a * (rays a (SixContacts.flip 1 i) : ℝ)) -
      (∑ a, w a * (rays a (SixContacts.flip 1 j) : ℝ)) +
      (∑ a, w a * (rays a (SixContacts.flip (SixContacts.flip 1 i) j) : ℝ)) =
        ∑ a, w a * (b a : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hb a]
    unfold SixContacts.mixed
    push_cast
    ring
  linarith only [hm,SixContacts.square_diff x hij,h.slack 1,h.slack (SixContacts.flip 1 i),
    h.slack (SixContacts.flip 1 j),h.slack (SixContacts.flip (SixContacts.flip 1 i) j)]

theorem Expansion.offdiag (h : Expansion x w) {i j : Fin 7} (hij : i ≠ j) :
    inner ℝ (x i) (x j) = -∑ a, w a * ((mixedTable a i j : ℤ) : ℝ) :=
  h.diff hij _ (factor_table i j hij)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16384 in
theorem Expansion.entries (h : Expansion x w) : Entries x w := by
  constructor
  case' g01 =>
    rw [h.diff (i := 0) (j := 1) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g02 =>
    rw [h.diff (i := 0) (j := 2) (by decide) ![0,0,1,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g03 =>
    rw [h.diff (i := 0) (j := 3) (by decide) ![0,0,-1,0,0,0,0,-1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g04 =>
    rw [h.diff (i := 0) (j := 4) (by decide) ![0,0,0,0,-1,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g05 =>
    rw [h.diff (i := 0) (j := 5) (by decide) ![0,0,0,0,1,0,0,1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g06 =>
    rw [h.diff (i := 0) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g12 =>
    rw [h.diff (i := 1) (j := 2) (by decide) ![-1,-1,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g13 =>
    rw [h.diff (i := 1) (j := 3) (by decide) ![0,1,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g14 =>
    rw [h.diff (i := 1) (j := 4) (by decide) ![1,0,0,0,0,0,1,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g15 =>
    rw [h.diff (i := 1) (j := 5) (by decide) ![0,0,0,0,0,0,-1,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g16 =>
    rw [h.diff (i := 1) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g23 =>
    rw [h.diff (i := 2) (j := 3) (by decide) ![0,-1,-1,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g24 =>
    rw [h.diff (i := 2) (j := 4) (by decide) ![-1,0,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g25 =>
    rw [h.diff (i := 2) (j := 5) (by decide) ![0,0,0,0,0,-1,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g26 =>
    rw [h.diff (i := 2) (j := 6) (by decide) ![0,0,0,0,0,1,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g34 =>
    rw [h.diff (i := 3) (j := 4) (by decide) ![0,0,0,-1,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g35 =>
    rw [h.diff (i := 3) (j := 5) (by decide) ![0,0,0,0,0,0,0,-1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g36 =>
    rw [h.diff (i := 3) (j := 6) (by decide) ![0,0,0,1,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g45 =>
    rw [h.diff (i := 4) (j := 5) (by decide) ![0,0,0,0,-1,0,-1,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g46 =>
    rw [h.diff (i := 4) (j := 6) (by decide) ![0,0,0,-1,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g56 =>
    rw [h.diff (i := 5) (j := 6) (by decide) ![0,0,0,0,0,-1,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  all_goals norm_num
  all_goals ring

end

end QubitSettings.Seven.Census.CubeWinner
