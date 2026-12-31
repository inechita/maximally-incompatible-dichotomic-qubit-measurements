import QubitMeasurements.Seven.RectangleGram

/-! Single-word slack witnesses for six coefficients. These use strict absence, including on chamber boundaries. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def Detects (t : Fin 64) (a : Fin 10) : Prop :=
  t ∉ local59 ∧ ∀ i, rows59 i (Slack.word t) = if i = a then 1 else 0

instance (t : Fin 64) (a : Fin 10) : Decidable (Detects t a) := by
  unfold Detects
  infer_instance

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.detect (h : Input x w) {t : Fin 64} {a : Fin 10} (ha : Detects t a) :
    Slack.deficit x t = 8*w a ∧ 0 < w a := by
  have ht := ((Transport.exact_iff_strict h.cap _).mp h.pattern).2 t ha.1
  have he : Slack.deficit x t = 8*w a := by
    unfold Slack.deficit
    rw [h.slack]
    simp [ha.2]
  exact ⟨he,by linarith only [ht,he]⟩

theorem Input.positive (h : Input x w) :
    0 < w 0 ∧ 0 < w 3 ∧ 0 < w 4 ∧ 0 < w 5 ∧ 0 < w 6 ∧ 0 < w 7 :=
  ⟨(h.detect (t:=32) (a:=0) (by decide +kernel)).2,
   (h.detect (t:=41) (a:=3) (by decide +kernel)).2,
   (h.detect (t:=25) (a:=4) (by decide +kernel)).2,
   (h.detect (t:=16) (a:=5) (by decide +kernel)).2,
   (h.detect (t:=35) (a:=6) (by decide +kernel)).2,
   (h.detect (t:=8) (a:=7) (by decide +kernel)).2⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
