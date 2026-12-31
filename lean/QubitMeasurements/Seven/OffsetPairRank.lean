import QubitMeasurements.Seven.OffsetPairTrace

/-! Native rank comparison for case 980. The signs apply to strictly positive weights extracted from the actual exact mask. -/

namespace QubitSettings.Seven.Census.Thirteen.OffsetPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open TiltedPair (det4 isolate overlap)

def eq0 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 1) (-w 0 - w 7) (w 7) (-w 8)
       (w 1) (w 0) (w 5) (0)
       (-w 3 - w 6) (w 3) (w 5 + w 6) (-w 8)
       (w 2) (w 4) (-w 2 - w 4) t = 0

def eq1 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (0) (w 2) (w 4) (-w 8)
       (w 5) (w 2 + w 6) (w 4 + w 7) (w 7)
       (-w 5) (-w 3 - w 6) (w 3) (-w 8)
       (w 0 + w 1) (-w 1) (-w 0 - w 7) t = 0

def eq2 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (w 2) (w 4) (0)
       (w 7) (w 2 + w 6) (w 4 + w 7) (w 5)
       (-w 8) (-w 3 - w 6) (w 3) (-w 5)
       (w 0 + w 1) (w 1) (w 0) t = 0

def eq3 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (0) (w 4) (w 2)
       (w 7) (w 5) (w 4 + w 7) (w 2 + w 6)
       (-w 8) (-w 5) (w 3) (-w 3 - w 6)
       (-w 1) (w 1) (w 3) t = 0

def eq4 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (0) (-w 2 - w 4) (w 4)
       (-w 1) (w 1) (w 2 + w 6) (w 3)
       (-w 8) (-w 5) (w 5 + w 6) (w 3)
       (-w 0 - w 7) (w 0) (w 4 + w 7) t = 0

def eq5 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (0) (-w 8) (-w 2 - w 4)
       (-w 1) (w 1) (-w 3 - w 6) (w 2 + w 6)
       (-w 0 - w 7) (w 0) (w 3) (w 4 + w 7)
       (w 7) (w 5) (w 5 + w 6) t = 0

/-- One trace equation and six overlap determinants. -/
structure Root (w : Fin 9 → ℝ) (r : Fin 7 → ℝ) : Prop where
  trace : (∑ i, r i) + mass w = 1
  m0 : eq0 w (r 0)
  m1 : eq1 w (r 1)
  m2 : eq2 w (r 2)
  m3 : eq3 w (r 3)
  m4 : eq4 w (r 4)
  m5 : eq5 w (r 5)

set_option maxHeartbeats 1500000 in
theorem Expansion.root (h : Expansion x w) : Root w (fun i => ‖x i‖^2) := by
  have e := h.entries
  refine ⟨h.total_trace,?_,?_,?_,?_,?_,?_⟩
  · have ht := overlap x 1 2 6 3 4 5 0
    rw [real_inner_comm (x 0) (x 1),
        real_inner_comm (x 0) (x 2),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 5) (x 6),
        real_inner_comm (x 0) (x 6)] at ht
    rw [e.g13,e.g14,e.g15,e.g01,e.g23,e.g24,e.g25,e.g02,
        e.g36,e.g46,e.g56,e.g06,e.g03,e.g04,e.g05] at ht
    exact ht
  · have ht := overlap x 0 5 6 2 3 4 1
    rw [real_inner_comm (x 2) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 1) (x 5),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 1) (x 6)] at ht
    rw [e.g02,e.g03,e.g04,e.g01,e.g25,e.g35,e.g45,e.g15,
        e.g26,e.g36,e.g46,e.g16,e.g12,e.g13,e.g14] at ht
    exact ht
  · have ht := overlap x 0 5 6 1 3 4 2
    rw [real_inner_comm (x 1) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 2) (x 5),
        real_inner_comm (x 1) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 1) (x 2)] at ht
    rw [e.g01,e.g03,e.g04,e.g02,e.g15,e.g35,e.g45,e.g25,
        e.g16,e.g36,e.g46,e.g26,e.g12,e.g23,e.g24] at ht
    exact ht
  · have ht := overlap x 0 5 6 1 2 4 3
    rw [real_inner_comm (x 1) (x 5),
        real_inner_comm (x 2) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 1) (x 6),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 1) (x 3),
        real_inner_comm (x 2) (x 3)] at ht
    rw [e.g01,e.g02,e.g04,e.g03,e.g15,e.g25,e.g45,e.g35,
        e.g16,e.g26,e.g46,e.g36,e.g13,e.g23,e.g34] at ht
    exact ht
  · have ht := overlap x 0 3 6 1 2 5 4
    rw [real_inner_comm (x 1) (x 3),
        real_inner_comm (x 2) (x 3),
        real_inner_comm (x 1) (x 6),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 5) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 1) (x 4),
        real_inner_comm (x 2) (x 4)] at ht
    rw [e.g01,e.g02,e.g05,e.g04,e.g13,e.g23,e.g35,e.g34,
        e.g16,e.g26,e.g56,e.g46,e.g14,e.g24,e.g45] at ht
    exact ht
  · have ht := overlap x 0 3 4 1 2 6 5
    rw [real_inner_comm (x 1) (x 3),
        real_inner_comm (x 2) (x 3),
        real_inner_comm (x 1) (x 4),
        real_inner_comm (x 2) (x 4),
        real_inner_comm (x 1) (x 5),
        real_inner_comm (x 2) (x 5)] at ht
    rw [e.g01,e.g02,e.g06,e.g05,e.g13,e.g23,e.g36,e.g35,
        e.g14,e.g24,e.g46,e.g45,e.g15,e.g25,e.g56] at ht
    exact ht

variable {r s : Fin 7 → ℝ}

set_option maxHeartbeats 2800000 in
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
    have hc : TiltedPair.coeff (-w 1) (-w 0 - w 7) (w 7) (w 1) (w 0) (w 5) (-w 3 - w 6) (w 3) (w 5 + w 6) =
        (w 0 * w 3 * w 5 + w 0 * w 3 * w 7 + w 0 * w 5 * w 6 + w 0 * w 6 * w 7 + w 1 * w 3 * w 5 + w 1 * w 3 * w 7 + w 1 * w 5 * w 7 + w 1 * w 6 * w 7 + w 3 * w 5 * w 7 + w 5 * w 6 * w 7) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (-w 1) (-w 0 - w 7) (w 7) (w 1) (w 0) (w 5) (-w 3 - w 6) (w 3) (w 5 + w 6) ≠ 0 := by
      rw [hc]
      exact ne_of_gt (by positivity)
    have a := h.m0
    have b := k.m0
    unfold eq0 at a b
    exact isolate hn a b
  have e1 : r 1 = s 1 := by
    have hc : TiltedPair.coeff (0) (w 2) (w 4) (w 5) (w 2 + w 6) (w 4 + w 7) (-w 5) (-w 3 - w 6) (w 3) =
        -(w 2 * w 3 * w 5 + w 2 * w 5 * w 7 + w 3 * w 4 * w 5) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (0) (w 2) (w 4) (w 5) (w 2 + w 6) (w 4 + w 7) (-w 5) (-w 3 - w 6) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m1
    have b := k.m1
    unfold eq1 at a b
    exact isolate hn a b
  have e2 : r 2 = s 2 := by
    have hc : TiltedPair.coeff (-w 8) (w 2) (w 4) (w 7) (w 2 + w 6) (w 4 + w 7) (-w 8) (-w 3 - w 6) (w 3) =
        -(w 2 * w 3 * w 7 + w 2 * w 3 * w 8 + w 2 * w 7 * w 8 + w 3 * w 4 * w 7 + w 3 * w 4 * w 8 + w 3 * w 6 * w 8 + w 3 * w 7 * w 8 + w 4 * w 6 * w 7 + w 6 * w 7 * w 8) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (-w 8) (w 2) (w 4) (w 7) (w 2 + w 6) (w 4 + w 7) (-w 8) (-w 3 - w 6) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m2
    have b := k.m2
    unfold eq2 at a b
    exact isolate hn a b
  have e3 : r 3 = s 3 := by
    have hc : TiltedPair.coeff (-w 8) (0) (w 4) (w 7) (w 5) (w 4 + w 7) (-w 8) (-w 5) (w 3) =
        -(w 3 * w 5 * w 8 + w 4 * w 5 * w 7 + w 5 * w 7 * w 8) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (-w 8) (0) (w 4) (w 7) (w 5) (w 4 + w 7) (-w 8) (-w 5) (w 3) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m3
    have b := k.m3
    unfold eq3 at a b
    exact isolate hn a b
  have e4 : r 4 = s 4 := by
    have hc : TiltedPair.coeff (-w 8) (0) (-w 2 - w 4) (-w 1) (w 1) (w 2 + w 6) (-w 8) (-w 5) (w 5 + w 6) =
        -(w 1 * w 2 * w 5 + w 1 * w 2 * w 8 + w 1 * w 4 * w 5 + w 1 * w 4 * w 8 + w 1 * w 5 * w 8 + w 1 * w 6 * w 8 + w 2 * w 5 * w 8 + w 5 * w 6 * w 8) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (-w 8) (0) (-w 2 - w 4) (-w 1) (w 1) (w 2 + w 6) (-w 8) (-w 5) (w 5 + w 6) ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (ne_of_gt (by positivity))
    have a := h.m4
    have b := k.m4
    unfold eq4 at a b
    exact isolate hn a b
  have e5 : r 5 = s 5 := by
    have hc : TiltedPair.coeff (-w 8) (0) (-w 8) (-w 1) (w 1) (-w 3 - w 6) (-w 0 - w 7) (w 0) (w 3) =
        -(w 0 * w 3 * w 8 + w 0 * w 6 * w 8 + w 1 * w 3 * w 8 + w 1 * w 7 * w 8) := by
      unfold TiltedPair.coeff
      ring
    have hn : TiltedPair.coeff (-w 8) (0) (-w 8) (-w 1) (w 1) (-w 3 - w 6) (-w 0 - w 7) (w 0) (w 3) ≠ 0 := by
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

end QubitSettings.Seven.Census.Thirteen.OffsetPair
