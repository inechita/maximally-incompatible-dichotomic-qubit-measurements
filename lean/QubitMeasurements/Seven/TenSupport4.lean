import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 12000000

theorem region4 {x : ℝ} (hx : 450/1000 ≤ x) (hy : x ≤ 535/1000) : Support x := by
  refine ⟨17140/10000,8441/10000,125/100,by norm_num,by norm_num,?_,?_⟩
  · unfold base
    linarith
  intro t ht ht'
  rcases le_total t (540/1000) with hz0|hz0
  · apply rectangle (c := 790/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨5147817/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7029226/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5905296/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7601482/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1460/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 ht'
  · refine ⟨7029226/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨10241583/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨7601482/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨10642487/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
