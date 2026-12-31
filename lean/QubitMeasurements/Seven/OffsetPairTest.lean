import QubitMeasurements.Seven.OffsetPairHard

/-! The only index pair needing stationarity is (0,4). The nine pairs include every tie. -/

namespace QubitSettings.Seven.Census.Thirteen.OffsetPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  obtain ⟨i,hi,ha⟩ := pick w 0 5 7
  obtain ⟨j,hj,hb⟩ := pick w 2 3 4
  have hl : Low w i j := ⟨ha,hb⟩
  refine (h.score hl ?_).ne ho
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact h.cut02_bound
  · exact h.cut03_bound
  · rcases h.split54 ho with he | he <;> rcases h.split60 ho with hg | hg
    · exact h.cut04_00_bound he hg
    · exact h.cut04_01_bound he hg
    · exact h.cut04_10_bound he hg
    · exact h.cut04_11_bound he hg
  · exact h.cut52_bound
  · exact h.cut53_bound
  · exact h.cut54_bound
  · exact h.cut72_bound
  · exact h.cut73_bound
  · exact h.cut74_bound

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude980 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1172061803025076763))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand980 σ d hc he
  rw [← (identify980 σ d hc he).1]
  exact h.exclude

theorem exclude980_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1172061803025076763))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude980 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.OffsetPair
