import QubitMeasurements.Seven.Ten471Checker

/-! Closed rectangle certificates for the scalar comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem tile6 : Covers ((3/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  certify (3/16) (4/16) (6/16) (8/16)
    ⟨27434,59688,16782,41084⟩ ⟨15564,45174,29927,58272⟩
    ⟨21576,50489,14064,40051⟩ ⟨11917,38413,26303,56497⟩ (by decide +kernel)

theorem tile7 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) :=
  certify (4/16) (6/16) (0/16) (4/16)
    ⟨74016,104674,2,3⟩ ⟨35882,66099,5742,25651⟩
    ⟨41911,59271,1,2⟩ ⟨15164,34899,4417,25388⟩ (by decide +kernel)

theorem tile8 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((0/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) :=
  certify (6/16) (8/16) (0/16) (4/16)
    ⟨41618,58856,1,2⟩ ⟨14992,34627,4417,25388⟩
    ⟨774,1094,2,3⟩ ⟨8,580,4058,25328⟩ (by decide +kernel)

theorem tile9 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) :=
  certify (4/16) (6/16) (4/16) (6/16)
    ⟨35882,66099,5742,25651⟩ ⟨22051,51246,14064,40051⟩
    ⟨15164,34899,4417,25388⟩ ⟨8244,27461,11210,39140⟩ (by decide +kernel)

theorem tile10 : Covers ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) :=
  certify (4/16) (6/16) (6/16) (8/16)
    ⟨22051,51246,14064,40051⟩ ⟨12207,38969,26303,56497⟩
    ⟨8244,27461,11210,39140⟩ ⟨4215,21375,22038,54642⟩ (by decide +kernel)

theorem tile11 : Covers ((6/16 : ℚ) : ℝ) ((8/16 : ℚ) : ℝ) ((4/16 : ℚ) : ℝ) ((6/16 : ℚ) : ℝ) :=
  certify (6/16) (8/16) (4/16) (6/16)
    ⟨14992,34627,4417,25388⟩ ⟨8139,27255,11210,39140⟩
    ⟨8,580,4058,25328⟩ ⟨5,483,10388,38913⟩ (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
