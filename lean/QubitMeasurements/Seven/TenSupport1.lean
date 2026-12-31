import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 12000000

theorem region1 {x : ℝ} (hx : 140/1000 ≤ x) (hy : x ≤ 250/1000) : Support x := by
  refine ⟨18753/10000,3656/10000,131/100,by norm_num,by norm_num,?_,?_⟩
  · unfold base
    linarith
  intro t ht ht'
  rcases le_total t (500/1000) with hz0|hz0
  · apply rectangle (c := 750/2000) (by norm_num) (by norm_num) (by norm_num) hx hy ht hz0
    · refine ⟨2865311/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5192303/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨3535535/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5590171/10000000,?_⟩
      norm_num [line,base]
  rcases le_total t (770/1000) with hz1|hz1
  · apply rectangle (c := 1270/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz0 hz1
    · refine ⟨5192303/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨7826239/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨5590171/10000000,?_⟩
      norm_num [line,base]
    · refine ⟨8095679/10000000,?_⟩
      norm_num [line,base]
  apply rectangle (c := 1690/2000) (by norm_num) (by norm_num) (by norm_num) hx hy hz1 ht'
  · refine ⟨7826239/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9305914/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨8095679/10000000,?_⟩
    norm_num [line,base]
  · refine ⟨9533626/10000000,?_⟩
    norm_num [line,base]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
