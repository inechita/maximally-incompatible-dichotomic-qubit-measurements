import QubitMeasurements.Seven.DoubleChart

/-! Quantitative reduction for actual signed tuples on either marked face. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {z : Fin 7 → V3}

theorem to_chart (h : Doubled.Input z) (hl : cut ≤ normSum z) :
    Chart ‖z 0 - z 1‖ ‖z 2 + (z 3 + z 4)‖ ‖z 5 + z 6‖ ‖z 3 + z 4‖
      ‖z 2 - (z 5 + z 6)‖ ‖z 2‖ (‖z 0‖ + ‖z 1‖) (‖z 3‖ + ‖z 4‖) (‖z 5‖ + ‖z 6‖) := by
  have hs := scene h
  have hf := face h
  have ht := lengths h.frame hl
  obtain ⟨ha,hc,hd⟩ := nonzero hs hf ht
  have he : ‖z 2 + (z 3 + z 4)‖^2 + ‖z 5 + z 6‖^2 =
      ‖z 3 + z 4‖^2 + ‖z 2 - (z 5 + z 6)‖^2 := by
    linarith only [hs.first.rad,hs.second.rad]
  obtain ⟨_,hx,_,_,hr,_⟩ := hs.pivot
  have hv := (limits h.frame ((show target ≤ cut by unfold target cut; norm_num).trans hl)).1
  refine ⟨ht,ha,hc,hd,norm_nonneg _,norm_nonneg _,hs.first.rad,he,
    pivot_length hc.le hd.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hx he hr (hs.base ha),
    norm_sub_le _ _, first_cost ?_ ?_,join_pair hs ha hc hd⟩
  · rw [norm_sub_sq_real]
    linarith only [hf.obtuse,sq_nonneg (‖z 0‖-‖z 1‖)]
  · rw [hf.radius]
    exact hf.loss (hv 0).1 (hv 1).1 hd

theorem Admits.chart {k : ℕ} (h : Admits k) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t ∈ Transport.mask σ d (unpack k), Slack.deficit x t = 0)
    (hl : cut ≤ normSum x) :
    ∃ a c D n v m f g H : ℝ, Chart a c D n v m f g H ∧ f + m + g + H = normSum x := by
  obtain ⟨z,hz,hi⟩ := h σ d x hc he
  refine ⟨_,_,_,_,_,_,_,_,_,to_chart hi (hz.symm ▸ hl),?_⟩
  rw [← hz]
  simp [normSum,Fin.sum_univ_succ,add_assoc]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
