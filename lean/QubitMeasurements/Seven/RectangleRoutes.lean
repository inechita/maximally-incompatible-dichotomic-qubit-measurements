import QubitMeasurements.Seven.RectangleLimit

/-! Charge an additional row along both available pairs of reference rows. These bounds use real nonnegative weights and exact squared norms. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

def via (t a b c d : ℝ) := series t (series a b + series c d)

theorem two_routes {t a b c d : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (R X Y P Q U : V3)
    (h1 : R+(X+Y) = U) (h2 : R+(P+Q) = U) :
    via t a b c d * ‖U‖^2 ≤ t*‖R‖^2 +
      (a*‖X‖^2+b*‖Y‖^2) + (c*‖P‖^2+d*‖Q‖^2) := by
  have hf : P+Q = X+Y := add_left_cancel (h2.trans h1.symm)
  have hv := series_bound hc hd P Q
  rw [hf] at hv
  have hg := series_bound ht (add_nonneg (series_nonneg ha hb) (series_nonneg hc hd)) R (X+Y)
  rw [h1] at hg
  unfold via
  linarith only [hg,hv,series_bound ha hb X Y]

def val1 (w : Fin 10 → ℝ) := via (total w) (w 4) (w 8) (w 0) (w 6)
def val7 (w : Fin 10 → ℝ) := via (total w) (w 4) (w 5) (w 0) (w 3)
def val9 (w : Fin 10 → ℝ) := via (total w) (w 4) (w 6) (w 0) (w 8)
def val2 (w : Fin 10 → ℝ) := via (total w) (w 4) (w 3) (w 0) (w 5)

def minimumCost (w : Fin 10 → ℝ) :=
  w 1*val1 w + w 7*val7 w + w 9*val9 w + w 2*(4/3)*val2 w

theorem total_nonneg {w : Fin 10 → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ total w :=
  add_nonneg (add_nonneg (add_nonneg (hw 1) (hw 7)) (hw 9)) (hw 2)

theorem two_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (A K L M N : V3) :
    0 ≤ twoCost p q A K L M N :=
  add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hq (sq_nonneg _))

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
