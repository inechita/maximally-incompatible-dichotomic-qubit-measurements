import QubitMeasurements.Seven.TiltedPairImage

/-! The missing rows force all nine weights positive, giving six nonzero cofactors. The trace fixes the seventh squared length. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

variable {r s : Fin 7 → ℝ}

set_option maxHeartbeats 2200000 in
theorem Root.unique (h : Root w r) (k : Root w s) (hp : ∀ j, 0 < w j) : r = s := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h8 := hp 8
  have e0 : r 0 = s 0 := by
    have hc : coeff (-w 1) (-w 0) (0) (w 1 + w 2) (w 0) (w 5) (-w 3 - w 6) (w 3) (w 5 + w 6) =
        (w 0 * w 2 * w 5 + w 0 * w 2 * w 6 + w 0 * w 3 * w 5 + w 0 * w 5 * w 6 + w 1 * w 3 * w 5) := by
      unfold coeff
      ring
    have hn : coeff (-w 1) (-w 0) (0) (w 1 + w 2) (w 0) (w 5) (-w 3 - w 6) (w 3) (w 5 + w 6) ≠ 0 := by
      rw [hc]
      exact ne_of_gt (by positivity)
    have a := h.m0
    have b := k.m0
    unfold eq0 at a b
    exact isolate hn a b
  have e1 : r 1 = s 1 := by
    have hc : coeff (-w 2 - w 7) (w 2) (w 4) (w 5) (w 6) (w 4) (-w 5 - w 7) (-w 3 - w 6) (w 3) =
        -(w 2 * w 3 * w 4 + w 2 * w 3 * w 5 + w 2 * w 3 * w 6 + w 2 * w 4 * w 5 + w 2 * w 4 * w 6 + w 2 * w 4 * w 7 + w 3 * w 4 * w 5 + w 3 * w 4 * w 7 + w 3 * w 6 * w 7) := by
      unfold coeff
      ring
    have hn : coeff (-w 2 - w 7) (w 2) (w 4) (w 5) (w 6) (w 4) (-w 5 - w 7) (-w 3 - w 6) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m1
    have b := k.m1
    unfold eq1 at a b
    exact isolate hn a b
  have e2 : r 2 = s 2 := by
    have hc : coeff (-w 8) (w 2) (w 4) (0) (w 6) (w 4) (-w 8) (-w 3 - w 6) (w 3) =
        -(w 2 * w 4 * w 8 + w 3 * w 4 * w 8 + w 3 * w 6 * w 8) := by
      unfold coeff
      ring
    have hn : coeff (-w 8) (w 2) (w 4) (0) (w 6) (w 4) (-w 8) (-w 3 - w 6) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m2
    have b := k.m2
    unfold eq2 at a b
    exact isolate hn a b
  have e3 : r 3 = s 3 := by
    have hc : coeff (w 4) (-w 4) (-w 7 - w 8) (-w 0) (0) (-w 8) (w 0) (w 5) (-w 5 - w 7) =
        (w 0 * w 4 * w 5 + w 0 * w 4 * w 7 + w 0 * w 4 * w 8 + w 0 * w 5 * w 7 + w 0 * w 5 * w 8 + w 4 * w 5 * w 8) := by
      unfold coeff
      ring
    have hn : coeff (w 4) (-w 4) (-w 7 - w 8) (-w 0) (0) (-w 8) (w 0) (w 5) (-w 5 - w 7) ≠ 0 := by
      rw [hc]
      exact ne_of_gt (by positivity)
    have a := h.m3
    have b := k.m3
    unfold eq3 at a b
    exact isolate hn a b
  have e4 : r 4 = s 4 := by
    have hc : coeff (-w 8) (-w 2 - w 7) (w 2) (0) (w 5) (w 6) (-w 8) (-w 5 - w 7) (-w 3 - w 6) =
        (w 2 * w 5 * w 8 + w 2 * w 6 * w 8 + w 3 * w 5 * w 8) := by
      unfold coeff
      ring
    have hn : coeff (-w 8) (-w 2 - w 7) (w 2) (0) (w 5) (w 6) (-w 8) (-w 5 - w 7) (-w 3 - w 6) ≠ 0 := by
      rw [hc]
      exact ne_of_gt (by positivity)
    have a := h.m4
    have b := k.m4
    unfold eq4 at a b
    exact isolate hn a b
  have e5 : r 5 = s 5 := by
    have hc : coeff (-w 2 - w 7) (w 2) (-w 7 - w 8) (w 0 + w 1) (-w 1) (-w 8) (w 0) (w 3) (w 3) =
        -(w 0 * w 1 * w 7 + w 0 * w 1 * w 8 + w 0 * w 2 * w 3 + w 0 * w 2 * w 8 + w 0 * w 3 * w 7 + w 0 * w 3 * w 8 + w 1 * w 3 * w 8 + w 2 * w 3 * w 8 + w 3 * w 7 * w 8) := by
      unfold coeff
      ring
    have hn : coeff (-w 2 - w 7) (w 2) (-w 7 - w 8) (w 0 + w 1) (-w 1) (-w 8) (w 0) (w 3) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m5
    have b := k.m5
    unfold eq5 at a b
    exact isolate hn a b
  have e6 : r 6 = s 6 := by
    have a := h.trace
    have b := k.trace
    rw [SplitPair.sum7,e0,e1,e2,e3,e4,e5] at a
    rw [SplitPair.sum7] at b
    linarith only [a,b]
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6

theorem Expansion.root_iff (h : Expansion x w) :
    Root w r ↔ r = fun i => ‖x i‖^2 := by
  refine ⟨fun k => k.unique h.root h.strict,?_⟩
  rintro rfl
  exact h.root

theorem Expansion.unique_axes (h : Expansion x w) {y : Fin 7 → V3} (k : Expansion y w) :
    ‖SplitPair.z y‖^2 = ‖SplitPair.z x‖^2 ∧ ‖y 6‖^2 = ‖x 6‖^2 := by
  have he (i : Fin 7) : ‖y i‖^2 = ‖x i‖^2 := congrFun (h.root_iff.mp k.root) i
  exact ⟨by rw [SplitPair.z,SplitPair.z,norm_sub_sq_real,norm_sub_sq_real,he 0,he 1,
    k.entries.g01,h.entries.g01], he 6⟩

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
