import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 12000000

theorem region3 {x : ℝ} (hx : 350/1000 ≤ x) (hy : x ≤ 450/1000) : Support x := by
  refine ⟨17740/10000,7096/10000,125/100,by norm_num,by norm_num,?_,?_⟩
  · unfold base
    linarith
  intro t ht ht'
  rcases le_total t (620/1000) with hz0|hz0
  · apply rectangle (c := 870/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨4301164/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7119693/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5147817/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7660941/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1540/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 ht'
  · refine ⟨7119693/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9843273/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨7660941/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨10241583/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
