import QubitMeasurements.Seven.TenFlowPayment

/-! The horizontal coordinate and the left midpoint charge in both orientations. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
open Thirteen.A4 (row)
open Thirteen.Doubled (Tri)
open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

variable {J N H A L M D F X : V}

theorem Plane.depth (p : Plane A J N H) (hh : 0 < ‖H‖) :
    height H N = -(‖J‖*‖N‖/radial A) ∧ height H J = height H N := by
  obtain ⟨hk,he⟩ := p.radius
  have hr := p.right.rad
  rw [norm_sub_sq_real] at hr
  have eq : ‖J‖^2+‖N‖^2+‖H‖^2-(radial A)^2 = 2*inner ℝ J N := by
    linarith only [hr,he]
  have e := p.relation
  rw [eq,← p.entry.2.1,height_eq N hh] at e
  constructor
  · field_simp
    apply mul_left_cancel₀ hh.ne'
    linarith only [e]
  · unfold height
    rw [p.entry.1,p.entry.2.1]

theorem side_credit (p : Plane A J N H) (hh : 0 < ‖H‖)
    (hf : inner ℝ (J-N) F = 0) (ht : Tri J L A)
    (he : ‖D+L+A‖^2 = 1) :
    let d := ‖H‖+‖J‖*‖N‖/radial A
    let X := D+F
    (-height H (X+A+(N-H)) = d-height H X) ∧
    (-height (-H) (X+A-(N-H)) = d+height H X) ∧
    (‖D+(N-H)+A‖^2 = 1 →
      inner ℝ L D = inner ℝ X N - ‖H‖*height H X + d*height H F) ∧
    (‖D-(N-H)+A‖^2 = 1 →
      inner ℝ L D = -inner ℝ X N + ‖H‖*height H X + d*height (-H) F) := by
  let d := ‖H‖+‖J‖*‖N‖/radial A
  let X := D+F
  have e : height H (N-H) = -d := by
    have h : height H H = ‖H‖ := by
      apply mul_left_cancel₀ hh.ne'
      rw [← height_eq _ hh, real_inner_self_eq_norm_sq,sq]
    rw [show height H (N-H) = height H N-height H H by
      simp only [height,inner_sub_left,sub_div],(p.depth hh).1,h]
    unfold d
    ring
  have hv : inner ℝ (N-H) F = -d*height H F := by
    rw [real_inner_comm F (N-H),flat_dot p.right p.axis hh p.midpoints.2.2 hf,e]
    have h : height A (N-H) = 0 := by simp [height,p.left.cd]
    rw [h]
    ring
  have neg (Z : V) : height (-H) Z = -height H Z := by
    simp [height,inner_neg_right,neg_div]
  have hc : height H A = 0 := by
    unfold height
    rw [real_inner_comm,p.right.yd,zero_div]
  have v : inner ℝ (N-H) D = inner ℝ X N - ‖H‖*height H X + d*height H F := by
    rw [← height_eq _ hh]
    unfold X
    rw [inner_sub_left,real_inner_comm D N,real_inner_comm D H]
    simp only [inner_add_left,inner_sub_left,real_inner_comm F N,real_inner_comm F H] at hv ⊢
    linarith only [hv]
  have hm : ‖L‖^2 = ‖N-H‖^2 := by linarith only [ht.rad,p.left.rad]
  change -height H (X+A+(N-H)) = d-height H X ∧
    -height (-H) (X+A-(N-H)) = d+height H X ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [show height H (X+A+(N-H)) = height H X + height H A + height H (N-H) by
      simp only [height,inner_add_left,add_div],hc,e]
    ring
  · rw [neg,show height H (X+A-(N-H)) = height H X + height H A - height H (N-H) by
      simp only [height,inner_add_left,inner_sub_left,sub_div,add_div],hc,e]
    ring
  · intro h
    change inner ℝ L D = inner ℝ X N - ‖H‖*height H X + d*height H F
    rw [← v]
    rw [norm_add_sq_real,inner_add_left,ht.cd,norm_add_sq_real D,real_inner_comm L D] at he
    rw [norm_add_sq_real,inner_add_left,p.left.cd,norm_add_sq_real D,real_inner_comm (N-H) D] at h
    linarith only [he,h,hm]
  · intro h
    change inner ℝ L D = -inner ℝ X N + ‖H‖*height H X + d*height (-H) F
    rw [neg]
    rw [norm_add_sq_real,inner_add_left,ht.cd,norm_add_sq_real D,real_inner_comm L D] at he
    rw [norm_add_sq_real,inner_sub_left,p.left.cd,norm_sub_sq_real D,real_inner_comm (N-H) D] at h
    linarith only [he,h,hm,v]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
