import QubitMeasurements.Seven.RectangleChecker

/-! A closed five-coordinate cell outside the earlier q ≥ 1/10 region. The two intermediate brackets and four square-root caps are certificate data only. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

def patch59 : Cell :=
  ⟨⟨78380000,78420000⟩,⟨249980000,250020000⟩,⟨120868000,120908000⟩,
   ⟨49390000,49430000⟩,⟨224500000,227500000⟩⟩

def proof59 : Evidence :=
  ⟨⟨75985000,76045000⟩,⟨38120000,38345000⟩,66950000,67850000,
   341700000,267600000,212000000,573100000⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem patch_radial : radialOK patch59 proof59 = true := by decide +kernel
theorem patch_divisions : divisionsOK patch59 proof59 = true := by decide +kernel
theorem patch_signs : signsOK patch59 proof59 = true := by decide +kernel
theorem patch_caps : capsOK patch59 proof59 = true := by decide +kernel

theorem patch_pass : accepts patch59 proof59 = true := by
  simp only [accepts,patch_radial,patch_divisions,patch_signs,patch_caps,Bool.and_self]

variable {s : State}

theorem patch_encloses (hr : RankData s) (hw : Weak s) (hc : Covers patch59 s) :
    Encloses s (val 66950000) (val 67850000) :=
  (hc.prices (hw.basis hr) patch_radial patch_divisions).enclose patch_signs

theorem patch_bound (hw : Weak s) (hr : RankData s) (hc : Covers patch59 s) :
    s.score ≤ 1909/1000 :=
  checked_bound patch_pass hc hw hr

theorem patch_low_q (hc : Covers patch59 s) : s.q < 1/10 := by
  exact hc.q.2.trans_lt (by norm_num [patch59,val,scale])

theorem patch_shift (hw : Weak s) (hr : RankData s) (hc : Covers patch59 s) :
    1752/100000 ≤ s.w 0 ∧ s.w 0 ≤ 1846/100000 := by
  obtain ⟨hl,hu⟩ := (patch_encloses hr hw hc).bounds hr
  have ha := hc.a
  unfold shift at hl hu
  norm_num [patch59,In,val,scale] at hl hu ha
  constructor <;> linarith only [hl,hu,ha.1,ha.2]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
