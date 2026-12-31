import QubitMeasurements.Seven.DoubleChord

/-! Quantitative nondegeneracy at competition. Each inequality uses the full frame. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def cut : ℝ := 47767 / 25000

structure Lengths (f m g h : ℝ) : Prop where
  fpos : 29/100 < f
  mpos : 77/1000 < m
  gpos : 29/100 < g
  hpos : 29/100 < h
  triple : 54/100 < m + g
  other : 54/100 < f + m
  small : m < 47/100
  upper : f < 4/5
  compete : cut ≤ f + m + g + h

variable {z : Fin 7 → V3}

theorem lengths (hb : Bound z) (hl : cut ≤ normSum z) :
    Lengths (‖z 0‖ + ‖z 1‖) ‖z 2‖ (‖z 3‖ + ‖z 4‖) (‖z 5‖ + ‖z 6‖) := by
  obtain ⟨h,_,hu⟩ := limits hb ((show target ≤ cut by unfold target cut; norm_num).trans hl)
  have hq := sq_nonneg (normSum z - cut)
  unfold Bound at hb
  simp [normSum, Fin.sum_univ_succ, cut] at hb hl hq
  refine ⟨?_,?_,?_,?_,?_,?_,(h 2).2,hu,?_⟩
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 145/1000),
      sq_nonneg (‖z 1‖ - 145/1000),
      sq_nonneg (‖z 2‖ - 324/1000),
      sq_nonneg (‖z 3‖ - 324/1000),
      sq_nonneg (‖z 4‖ - 324/1000),
      sq_nonneg (‖z 5‖ - 324/1000),
      sq_nonneg (‖z 6‖ - 324/1000)]
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 306/1000),
      sq_nonneg (‖z 1‖ - 306/1000),
      sq_nonneg (‖z 2‖ - 77/1000),
      sq_nonneg (‖z 3‖ - 306/1000),
      sq_nonneg (‖z 4‖ - 306/1000),
      sq_nonneg (‖z 5‖ - 306/1000),
      sq_nonneg (‖z 6‖ - 306/1000)]
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 324/1000),
      sq_nonneg (‖z 1‖ - 324/1000),
      sq_nonneg (‖z 2‖ - 324/1000),
      sq_nonneg (‖z 3‖ - 145/1000),
      sq_nonneg (‖z 4‖ - 145/1000),
      sq_nonneg (‖z 5‖ - 324/1000),
      sq_nonneg (‖z 6‖ - 324/1000)]
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 324/1000),
      sq_nonneg (‖z 1‖ - 324/1000),
      sq_nonneg (‖z 2‖ - 324/1000),
      sq_nonneg (‖z 3‖ - 324/1000),
      sq_nonneg (‖z 4‖ - 324/1000),
      sq_nonneg (‖z 5‖ - 145/1000),
      sq_nonneg (‖z 6‖ - 145/1000)]
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 343/1000),
      sq_nonneg (‖z 1‖ - 343/1000),
      sq_nonneg (‖z 2‖ - 18/100),
      sq_nonneg (‖z 3‖ - 18/100),
      sq_nonneg (‖z 4‖ - 18/100),
      sq_nonneg (‖z 5‖ - 343/1000),
      sq_nonneg (‖z 6‖ - 343/1000)]
  · linarith only [hb,hl,hq,
      sq_nonneg (‖z 0‖ - 18/100),
      sq_nonneg (‖z 1‖ - 18/100),
      sq_nonneg (‖z 2‖ - 18/100),
      sq_nonneg (‖z 3‖ - 343/1000),
      sq_nonneg (‖z 4‖ - 343/1000),
      sq_nonneg (‖z 5‖ - 343/1000),
      sq_nonneg (‖z 6‖ - 343/1000)]
  · unfold cut
    linarith only [hl]

theorem nonzero {A B X Y Z U W : V3} (h : Scene (A-B) (X + (Y + Z)) (U+W)
      (X) (Y + Z) (X - (U+W)) (Z - Y) (W-U))
    (hf : Planar A B (X + (Y + Z)) (U+W))
    (hl : Lengths (‖A‖+‖B‖) ‖X‖ (‖Y‖+‖Z‖) (‖U‖+‖W‖)) :
    0 < ‖A-B‖ ∧ 0 < ‖X + (Y + Z)‖ ∧ 0 < ‖U+W‖ := by
  have hz : ‖W-U‖^2 ≤ ‖U+W‖^2 := by
    linarith only [h.cost, abs_nonneg (inner ℝ (A-B) (W-U)),
      abs_nonneg (inner ℝ (X + (Y + Z)) (W-U))]
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_comm U W] at hz
  obtain ⟨_,he,_,_,hc,_⟩ := h.pivot
  refine ⟨?_,?_,?_⟩
  · have h1 : 0 < (‖A‖+‖B‖)^2 := sq_pos_of_pos (by linarith only [hl.fpos])
    nlinarith only [h1,norm_nonneg (A-B),norm_sub_sq_real A B,hf.obtuse,sq_nonneg (‖A‖-‖B‖)]
  · have h1 : 0 < ‖X‖^2 := sq_pos_of_pos (by linarith only [hl.mpos])
    nlinarith only [h1, hc, he,sq_nonneg ‖Y + Z‖, norm_nonneg (X + (Y + Z))]
  · have h1 : 0 < (‖U‖+‖W‖)^2 := sq_pos_of_pos (by linarith only [hl.hpos])
    nlinarith only [h1,norm_nonneg (U+W),norm_add_sq_real U W,hz,sq_nonneg (‖U‖-‖W‖)]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
