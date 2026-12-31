import QubitMeasurements.Seven.TenWCone

/-! A valid angular test point outside the price-free sufficient cut.
This is an arithmetic control, without a claim of vector realization. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000

theorem cone_control :
    let f := frame (3/10) (2/5) (1/2) (1/10)
    Bounds (3/10) (2/5) (1/2) (1/10) (1/5) ∧ Slice f (1/5) ∧
      f.b*(f.q+f.r) < 50*(f.p+f.s)*f.a ∧ conePoly f (1/5) < 0 ∧
      RayTest f (1/5) := by
  dsimp only
  have hg : Slice (frame (3/10) (2/5) (1/2) (1/10)) (1/5) := by
    constructor <;> norm_num [frame,M,N,D,A,B,C]
  refine ⟨?_,hg,?_,?_,?_⟩
  · constructor <;> norm_num
  · norm_num [frame]
  · norm_num [conePoly,frame,M,N,D,A,B,C]
  · refine Or.inr (Or.inr (Or.inl ⟨?_,?_,margin_sound hg ?_ ?_ (show 0 < (7:ℝ)/10 by norm_num) ?_⟩))
    · norm_num [capped,U,L,frame,signed,base]
    · norm_num [frame]
    · norm_num [capped,U,L,frame,signed,base]
    · norm_num [frame]
    · norm_num [margin,total,tail,head,J,capped,U,L,frame,signed,base,M,N,D,A,B,C]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
