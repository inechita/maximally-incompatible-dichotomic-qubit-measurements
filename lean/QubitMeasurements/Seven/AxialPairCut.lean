import QubitMeasurements.Seven.AxialPairFrame

/-! One certificate suffices for the entire paired ordering cone. Both length comparisons may be ties. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

def cut : Receipt where
  rows := [
    (1,![99759,3201,99733,-6435,-116638,8482,69922]),
    (1,![0,99707,-30849,78781,-8033,-40467,55750]),
    (1,![0,0,50287,11657,-2185,-64432,42849]),
    (1,![0,0,0,9621,1354,-7332,5023]),
    (1,![0,0,0,0,10408,-5948,-218]),
    (1,![0,0,0,0,0,13018,-4885]),
    (1,![0,0,0,0,0,0,8333])]
  floor := ![26106000000,26106000000,26106000000,26106000000,26106000000,26106000000,52212000000,26106000000,26106000000,26106000000,104424000000]
  ceiling := ![10000000000,10000000000,13475404280,6524595720,13832056981,6167943019,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid : cut.Valid := by decide +kernel

theorem Expansion.cap_of_orders (h : Expansion x w)
    (hc : ‖x 2‖ ≤ ‖x 3‖) (he : ‖x 4‖ ≤ ‖x 5‖) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) := by
  have hq := valid.bound h
  rw [sum11,SplitPair.sum7] at hq
  change w 0 * ((26106000000 : ℤ) : ℝ) +
    w 1 * ((26106000000 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((26106000000 : ℤ) : ℝ) +
    w 5 * ((26106000000 : ℤ) : ℝ) +
    w 6 * ((52212000000 : ℤ) : ℝ) +
    w 7 * ((26106000000 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) +
    w 9 * ((26106000000 : ℤ) : ℝ) +
    w 10 * ((104424000000 : ℤ) : ℝ) ≤
    ((10000000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((13475404280 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((6524595720 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((13832056981 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((6167943019 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7]
  unfold mass
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hc 2,pow_le_pow_left₀ (norm_nonneg _) he 2]

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  obtain ⟨hc,he⟩ := h.orders ho
  exact (h.trace_strict (h.cap_of_orders hc he)).ne ho

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude689 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 18031990697439771))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand689 σ d hc he
  rw [← (identify689 σ d hc he).1]
  exact h.exclude

theorem exclude689_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 18031990697439771))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude689 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
