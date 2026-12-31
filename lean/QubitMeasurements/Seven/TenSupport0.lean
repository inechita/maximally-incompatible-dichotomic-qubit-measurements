import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 12000000

theorem region0 {x : ℝ} (hx : 77/1000 ≤ x) (hy : x ≤ 140/1000) : Support x := by
  refine ⟨18995/10000,2060/10000,138/100,by norm_num,by norm_num,?_,?_⟩
  · unfold base
    linarith
  intro t ht ht'
  rcases le_total t (440/1000) with hz0|hz0
  · apply rectangle (c := 690/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨2615895/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨4466868/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨2865311/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨4617360/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (630/1000) with hz1|hz1
  · apply rectangle (c := 1070/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 hz1
    · refine ⟨4466868/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6346883/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨4617360/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6453683/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (830/1000) with hz2|hz2
  · apply rectangle (c := 1460/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz1 hz2
    · refine ⟨6346883/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨8335642/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6453683/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨8417246/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1750/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz2 ht'
  · refine ⟨8335642/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9232168/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨8417246/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9305914/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
