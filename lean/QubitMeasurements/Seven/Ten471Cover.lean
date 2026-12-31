import QubitMeasurements.Seven.Ten471Part0
import QubitMeasurements.Seven.Ten471Part1
import QubitMeasurements.Seven.Ten471Part2
import QubitMeasurements.Seven.Ten471Part3

/-! The joins use actual shared endpoints. A point on any cut can use either child. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

theorem joined0 : Covers ((0/16 : ℚ) : ℝ) ((2/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis tile0 tile2

theorem joined1 : Covers ((2/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) :=
  cut_s tile3 tile4

theorem joined2 : Covers ((2/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) :=
  cut_axis tile1 joined1

theorem joined3 : Covers ((2/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_s tile5 tile6

theorem joined4 : Covers ((2/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis joined2 joined3

theorem joined5 : Covers ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_s joined0 joined4

theorem joined6 : Covers ((2/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) :=
  cut_axis tile14 tile15

theorem joined7 : Covers ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) :=
  cut_s tile13 joined6

theorem joined8 : Covers ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_axis joined7 tile16

theorem joined9 : Covers ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_axis joined5 joined8

theorem joined10 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis tile9 tile10

theorem joined11 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis tile7 joined10

theorem joined12 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis tile11 tile12

theorem joined13 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_axis tile8 joined12

theorem joined14 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  cut_s joined11 joined13

theorem joined15 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) :=
  cut_s tile17 tile19

theorem joined16 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) :=
  cut_s tile18 tile20

theorem joined17 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_axis joined16 tile21

theorem joined18 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_axis joined15 joined17

theorem joined19 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_axis joined14 joined18

theorem joined20 : Covers ((0/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  cut_s joined9 joined19

theorem rectangle : Covers 0 (1/2) 0 1 := by
  have h := joined20
  norm_num at h
  exact h

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
