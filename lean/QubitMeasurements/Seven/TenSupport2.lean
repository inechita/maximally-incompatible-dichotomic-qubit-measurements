import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 12000000

theorem region2 {x : ℝ} (hx : 250/1000 ≤ x) (hy : x ≤ 350/1000) : Support x := by
  refine ⟨18300/10000,5490/10000,128/100,by norm_num,by norm_num,?_,?_⟩
  · unfold base
    linarith
  intro t ht ht'
  rcases le_total t (580/1000) with hz0|hz0
  · apply rectangle (c := 830/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨3535535/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6315855/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨4301164/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨6774217/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1500/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 ht'
  · refine ⟨6315855/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9533626/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨6774217/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9843273/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
