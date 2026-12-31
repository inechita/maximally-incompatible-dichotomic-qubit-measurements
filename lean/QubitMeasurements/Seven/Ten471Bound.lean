import QubitMeasurements.Seven.Ten471Geometry
import QubitMeasurements.Seven.Ten471Scalar

/-! Optimizer exclusion for the twelve-contact key K438204236807. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem local_lt {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x localSet) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  obtain ⟨K,a,l,W,D,d,e,f,g,hK,ha,hl,hW,hD,hd,he',hf,hg,
    hcircle,hs,hw,hbase,hp,hq,hr,ht,hscore⟩ := calibrated hc he ho
  have h := scalar hK ha hl hW hD hd he' hf hg hcircle hs hw hbase hp hq hr ht
  have hb : (191/100 : ℝ) < R 7 :=
    (by norm_num : (191 : ℝ)/100 < 47767/25000).trans
      (Thirteen.A4.benchmark_lower.trans_le benchmark_le_R)
  exact (h.trans hb).ne (hscore.symm.trans ho)

theorem canonical471 : Nine.Canonical (· < R 7) 438204236807 := by
  intro x hc he
  rw [← binding471] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x localSet).mpr he
  change normSum x < R 7
  rw [← h.length]
  exact local_lt (h.cap.trans_le hc) hy

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
