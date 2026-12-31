import QubitMeasurements.Seven.TiltedPairTrace

/-! Two exact trace certificates cover both branches of the signed exchange inequality. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

/-- The exceptional flip costs 2b in the length product. Keep equality at g = 2d. -/
theorem branches {g d b : ℝ} (hg : 0 ≤ g) (hd : 0 < d) (hb : 0 < b) (hc : g*d ≤ d^2 + 2*b) :
    g^2 ≤ d^2 + 6*b ∨ d^2 ≤ 2*b := by
  by_cases ht : g ≤ 2*d
  · left
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right hc (add_pos_of_nonneg_of_pos hg hd).le,
      mul_le_mul_of_nonneg_right ht hb.le]
  · right
    linarith only [hc,mul_lt_mul_of_pos_right (lt_of_not_ge ht) hd]

def nearCut : Receipt where
  rows := [
    (1,![99970,10102,87939,4084,-99385,17957,80399]),
    (1,![0,74595,-64014,93527,8026,-18666,42851]),
    (1,![0,0,49903,19134,-6430,-96164,50093]),
    (1,![0,0,0,4827,409,-5819,3470]),
    (1,![0,0,0,0,3263,-2130,-337]),
    (1,![0,0,0,0,0,6101,-1876]),
    (1,![0,0,0,0,0,0,3036])]
  floor := ![26106000000,31149428940,26106000000,26106000000,26106000000,26106000000,26106000000,26106000000,26106000000]
  ceiling := ![10000000000,5672491821,14327508179,9159428510,10000000000,10000000000,10840571490]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem near_valid : nearCut.Valid := by decide +kernel

theorem Expansion.near_bound (h : Expansion x w)
    (hc : ‖x 2‖ ≤ ‖x 1‖) (he : ‖x 6‖^2 ≤ ‖x 3‖^2 + 6 * w 1) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) := by
  have hq := near_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((26106000000 : ℤ) : ℝ) +
    w 1 * ((31149428940 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((26106000000 : ℤ) : ℝ) +
    w 5 * ((26106000000 : ℤ) : ℝ) +
    w 6 * ((26106000000 : ℤ) : ℝ) +
    w 7 * ((26106000000 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) ≤
    ((10000000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((5672491821 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((14327508179 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((9159428510 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10840571490 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hc 2,he]

def farCut : Receipt where
  rows := [
    (1,![99447,18443,56575,24666,-95336,20192,73991]),
    (1,![0,80888,-79516,153149,23597,383,31542]),
    (1,![0,0,58076,14591,-5154,-92425,54795]),
    (1,![0,0,0,25917,3287,-19491,14031]),
    (1,![0,0,0,0,14374,-8046,-1086]),
    (1,![0,0,0,0,0,22242,-7606]),
    (1,![0,0,0,0,0,0,12716])]
  floor := ![26106000000,56222138874,26106000000,26106000000,26106000000,26106000000,26106000000,26106000000,26106000000]
  ceiling := ![10000000000,6993301767,13006698233,25058069437,10000000000,10000000000,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem far_valid : farCut.Valid := by decide +kernel

theorem Expansion.far_bound (h : Expansion x w)
    (hc : ‖x 2‖ ≤ ‖x 1‖) (he : ‖x 3‖^2 ≤ 2 * w 1) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) := by
  have hq := far_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((26106000000 : ℤ) : ℝ) +
    w 1 * ((56222138874 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((26106000000 : ℤ) : ℝ) +
    w 5 * ((26106000000 : ℤ) : ℝ) +
    w 6 * ((26106000000 : ℤ) : ℝ) +
    w 7 * ((26106000000 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) ≤
    ((10000000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((6993301767 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((13006698233 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((25058069437 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hc 2,he]

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  have hc := h.order21 ho
  have hp : 0 < inner ℝ (x 0) (x 3) := by rw [h.entries.g03]; exact h.strict 2
  have hd := (CrossPair.pair_pos hp).2
  rcases branches (norm_nonneg _) hd (h.strict 1) (h.cost63 ho) with hs | hs
  · exact (h.trace_strict (h.near_bound hc hs)).ne ho
  · exact (h.trace_strict (h.far_bound hc hs)).ne ho

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude782 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 54113564277739847))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand782 σ d hc he
  rw [← (identify782 σ d hc he).1]
  exact h.exclude

theorem exclude782_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 54113564277739847))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude782 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
