import QubitMeasurements.Seven.Ten471Checker

/-! Closed rectangle certificates for the scalar comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem tile18 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) :=
  certify (4/16) (6/16) (10/16) (12/16)
    ⟨5887,28373,41828,75206⟩ ⟨2250,18640,59758,95896⟩
    ⟨1947,15837,37006,72634⟩ ⟨730,10503,55554,93335⟩ (by decide +kernel)

theorem tile19 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) :=
  certify (6/16) (8/16) (8/16) (10/16)
    ⟨4159,21220,22038,54642⟩ ⟨1920,15724,37006,72634⟩
    ⟨3,387,20712,54121⟩ ⟨2,290,35388,71824⟩ (by decide +kernel)

theorem tile20 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((10/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) :=
  certify (6/16) (8/16) (10/16) (12/16)
    ⟨1920,15724,37006,72634⟩ ⟨720,10430,55554,93335⟩
    ⟨2,290,35388,71824⟩ ⟨2,194,54058,92452⟩ (by decide +kernel)

theorem tile21 : Covers ((4/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((12/16 : ℚ) : ℝ) ((16/16 : ℚ) : ℝ) :=
  certify (4/16) (8/16) (12/16) (16/16)
    ⟨2469,19554,59758,95896⟩ ⟨2,3,100002,141423⟩
    ⟨7,940,54058,92452⟩ ⟨2,3,100002,141423⟩ (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
