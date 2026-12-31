import QubitMeasurements.Seven.TenJAlgebra

/-! Exact controls for the sign disjunction.
The failed tuple is outside the native chamber. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
set_option maxHeartbeats 4500000

theorem equality_guards :
    Line (1/4) (-1) 2 ∧ Line (1/4) 1 (-2) ∧ ¬ Line (1/4) (-1) (-2) := by
  norm_num [Line]

theorem price_tie : Algebra (3/10) (36/100) (1/3) 1 1 := by
  norm_num [Algebra, Signs, coeff, radial, disc, Line]

theorem close_control :
    Algebra (378/1000) (424/1000) (341/1000) (860951/1000000) (789/1000) := by
  norm_num [Algebra, Signs, coeff, radial, disc, Line]

theorem relaxed_rejected :
    (67:ℝ)/100 = 1/4 + (14/25)*(1-1/4) ∧
    (1/4+67/100 : ℝ)*(21/25) < 4/5 ∧
    (47:ℝ)/100 < 67/100*(21/25) ∧
    ¬ Algebra (199/500) (21/25) (1/4) (67/100) (14/25) := by
  norm_num [Algebra, Signs, coeff, radial, disc, Line]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
