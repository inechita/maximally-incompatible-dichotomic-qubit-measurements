import QubitMeasurements.Seven.SplitPairSoft

/-! Necessary conditions at the ten-ray address (13,316), K17738282963991, including both score normalizations. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

/-- This test can be read directly on a transported tuple. -/
structure Pass (x : Fin 7 → V3) : Prop where
  first : ‖x 0‖ ≤ ‖x 1‖
  strictE : inner ℝ (x 4) (x 5) < inner ℝ (x 2) (x 4)
  strictD : inner ℝ (x 3) (x 5) < inner ℝ (x 2) (x 3)
  westCost : ‖x 2‖ * ‖x 5‖ ≤ ‖x 5‖^2 + 2 * inner ℝ (x 3) (x 5)
  eastCost : ‖x 4‖ * ‖x 3‖ ≤ ‖x 3‖^2 + 2 * inner ℝ (x 3) (x 5)

theorem Expansion.pass (h : Expansion x w) (ho : normSum x = R 7) : Pass x := by
  have ha := h.order01 ho
  have he := h.gap_gt ha
  have hd := h.loss_lt he.le
  obtain ⟨hw,hy⟩ := h.corrected ho
  refine ⟨ha,?_,?_,?_,?_⟩
  · rw [h.entries.g45,h.entries.g24]; exact he
  · rw [h.entries.g35,h.entries.g23]; exact hd
  · rw [h.entries.g35]; exact hw
  · rw [h.entries.g35]; exact hy

structure Residual (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  screen : Pass x
  firstProduct : (left w * right w - gap w * loss w) *
      (‖z x‖^2 + left w + right w + gap w) > left w * right w * loss w
  lastProduct : (west w * east w - loss w * gap w) *
      (‖x 6‖^2 + west w + east w + loss w) > west w * east w * gap w
  firstWeight : right w * east w ≤ (gap w - right w) * (west w + loss w)
  lastWeight : right w * (east w + loss w) ≤ left w * (west w + loss w)
  positive : 0 < loss w
  deficit : 1 - ‖row x 50‖^2 = 8 * loss w

theorem Expansion.residual (h : Expansion x w) (ho : normSum x = R 7) : Residual x w :=
  ⟨h.pass ho,h.product,h.dual_product,h.weighted_gap (h.order01 ho),
    h.weighted_left,h.loss_pos,h.deficit50⟩

open Rectangle (normalize normalize_spec)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem reduction316 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 17738282963991)))
    (ho : normSum x = R 7) :
    ∃ w, Expansion (bring σ d x) w ∧ Residual (bring σ d x) w := by
  obtain ⟨w,h⟩ := expand316 σ d hc he
  exact ⟨w,h,h.residual ((identify316 σ d hc he).1.trans ho)⟩

theorem reduction316_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 17738282963991)))
    (ho : normSum x / maxSignedSum x = R 7) :
    ∃ w, Expansion (bring σ d (normalize x)) w ∧ Residual (bring σ d (normalize x)) w := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact reduction316 σ d hc ht (hl.trans ho)

theorem filter316 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 17738282963991)))
    (hf : ¬ Pass (bring σ d x)) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  obtain ⟨w,h⟩ := expand316 σ d hc he
  exact hf (h.pass ((identify316 σ d hc he).1.trans ho))

theorem filter316_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 17738282963991)))
    (hf : ¬ Pass (bring σ d (normalize x))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact hl.symm.trans_lt (filter316 σ d hc ht hf)

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
