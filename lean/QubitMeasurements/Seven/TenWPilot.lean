import QubitMeasurements.Seven.TenWDomain

/-! Two exact controls in the scaled scalar domain. The same positive
weight 9/10 suffices in both. The controls assert neither a realization
by vectors nor any stationarity property. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
set_option maxHeartbeats 3200000

theorem pilot_radial :
    ∃ k : ℝ, 0 < k ∧
      Region (821*k) (429*k) (700*k) (51*k) (206*k) (40*k) (88*k) ∧
      Certificate (821*k) (429*k) (700*k) (51*k) (206*k) (40*k) (88*k) := by
  let k := Real.sqrt (615971023041456/934789814404320047796)
  have hk : 0 < k := by unfold k; positivity
  have hs : k^2 = 615971023041456/934789814404320047796 :=
    Real.sq_sqrt (by norm_num)
  have hk₂ := sq_pos_of_pos hk
  have hk₄ := pow_pos hk 4
  refine ⟨k,hk,?_,25000*k^2,9/10,Or.inl ⟨156*k,by positivity,?_,?_⟩,by norm_num,?_⟩
  · refine ⟨?_,?_,?_,?_,by positivity,by positivity,by positivity,by positivity,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith only [hs]
    · ring
    · linarith only [hk]
    · linarith only [hk]
    · unfold tu
      linarith only [hk₂]
    · unfold uv
      linarith only [hk₂]
    · linarith only [hk₂]
    · linarith only [hk₄]
    · linarith only [hs]
    · unfold triple denominator tu uv tv
      linarith only [congrArg (fun x : ℝ => x*k^6) hs]
    · unfold denominator numerator tu uv tv
      linarith only [hk₄]
  · unfold base
    linarith only [hk₂]
  · unfold base signed
    linarith only [hk₄]
  · unfold sufficesAt budget denominator numerator triple tu uv tv
    linarith only [pow_pos hk 10]

theorem pilot_inner :
    ∃ k : ℝ, 0 < k ∧
      Region (461*k) (261*k) (380*k) (45*k) (87*k) (32*k) (54*k) ∧
      Certificate (461*k) (261*k) (380*k) (45*k) (87*k) (32*k) (54*k) := by
  let k := Real.sqrt (23836560966900/11405598945541582500)
  have hk : 0 < k := by unfold k; positivity
  have hs : k^2 = 23836560966900/11405598945541582500 :=
    Real.sq_sqrt (by norm_num)
  have hk₂ := sq_pos_of_pos hk
  have hk₄ := pow_pos hk 4
  refine ⟨k,hk,?_,4200*k^2,9/10,Or.inl ⟨92*k,by positivity,?_,?_⟩,by norm_num,?_⟩
  · refine ⟨?_,?_,?_,?_,by positivity,by positivity,by positivity,by positivity,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith only [hs]
    · ring
    · linarith only [hk]
    · linarith only [hk]
    · unfold tu
      linarith only [hk₂]
    · unfold uv
      linarith only [hk₂]
    · linarith only [hk₂]
    · linarith only [hk₄]
    · linarith only [hs]
    · unfold triple denominator tu uv tv
      linarith only [congrArg (fun x : ℝ => x*k^6) hs]
    · unfold denominator numerator tu uv tv
      linarith only [hk₄]
  · unfold base
    linarith only [hk₂]
  · unfold base signed
    linarith only [hk₄]
  · unfold sufficesAt budget denominator numerator triple tu uv tv
    linarith only [pow_pos hk 10]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
