import QubitMeasurements.Seven.TenForced

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 15000000

/-- Closed high-axis strip. The curvature correction is charged once per pair. -/
theorem strip {x : ℝ} (hx : 435/1000 ≤ x) (hy : x ≤ 535/1000) :
    ∀ t, 1/4 ≤ t → t ≤ 23/25 →
      Fits x t (base (519/1000+2*(17508/10000)/3) (1+2*(7651/10000-1)/3) x +
        1218/1000*bend t) := by
  intro t ht ht'
  rcases le_total t (290/1000) with hz0|hz0
  · apply rectangle (c := 540/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨5017222/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5228051/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5905296/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6085435/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (335/1000) with hz1|hz1
  · apply rectangle (c := 625/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 hz1
    · refine ⟨5228051/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5490448/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6085435/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6312291/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (410/1000) with hz2|hz2
  · apply rectangle (c := 745/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz1 hz2
    · refine ⟨5490448/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5977668/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6312291/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6740365/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (470/1000) with hz3|hz3
  · apply rectangle (c := 880/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz2 hz3
    · refine ⟨5977668/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6404102/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6740365/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7121272/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (505/1000) with hz4|hz4
  · apply rectangle (c := 975/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz3 hz4
    · refine ⟨6404102/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6665210/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7121272/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7356971/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (540/1000) with hz5|hz5
  · apply rectangle (c := 1045/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz4 hz5
    · refine ⟨6665210/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6934156/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7356971/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7601482/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (575/1000) with hz6|hz6
  · apply rectangle (c := 1115/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz5 hz6
    · refine ⟨6934156/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7210064/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7601482/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7853981/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (645/1000) with hz7|hz7
  · apply rectangle (c := 1220/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz6 hz7
    · refine ⟨7210064/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7779783/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7853981/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨8380037/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (805/1000) with hz8|hz8
  · apply rectangle (c := 1450/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz7 hz8
    · refine ⟨7779783/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨9150138/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨8380037/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨9665662/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1725/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz8 ht'
  · refine ⟨9150138/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨10176568/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9665662/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨10642487/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
