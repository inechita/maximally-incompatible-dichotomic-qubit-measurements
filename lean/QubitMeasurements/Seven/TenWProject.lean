import QubitMeasurements.Seven.TenAngularBill

/-! The three tail columns have a fixed sign pattern relative to the
orthogonal triple. All three axial components are strictly positive. -/
open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000
noncomputable section

def component (A U : V) := ⟪A,U⟫ / ‖A‖

theorem component_spec {A : V} (ha : 0 < ‖A‖) (U : V) :
    ⟪A,U⟫ = ‖A‖ * component A U := (mul_div_cancel₀ _ ha.ne').symm

theorem component_pos {A U : V} (ha : 0 < ‖A‖) (hu : 0 < ⟪A,U⟫) :
    0 < component A U := div_pos hu ha

theorem resolve {A B D : V} (h₁ : ⟪A,B⟫ = 0) (h₂ : ⟪A,D⟫ = 0) (h₃ : ⟪B,D⟫ = 0)
    (ha : 0 < ‖A‖) (hb : 0 < ‖B‖) (hd : 0 < ‖D‖) (U Z : V) :
    ⟪U,Z⟫ = component A U * component A Z + component B U * component B Z +
      component D U * component D Z := by
  have e := Thirteen.Rectangle.resolve_three h₁ h₂ h₃ U Z
  rw [component_spec ha U,component_spec ha Z,component_spec hb U,component_spec hb Z,
    component_spec hd U,component_spec hd Z] at e
  apply mul_left_cancel₀ (show ‖A‖^2*‖B‖^2*‖D‖^2 ≠ 0 by positivity)
  linarith only [e]

variable {x : Fin 7 → V} {site : Site}

theorem ypos (hs : Sector x) : 0 < ‖Y x‖ := by
  obtain ⟨_,_,_,ha⟩ := hs.large
  exact lt_trans (mul_pos (by norm_num : (0:ℝ)<5217/10000) hs.disk.rn) ha

theorem dot (hs : Sector x) (U Z : V) :
    ⟪U,Z⟫ = component (Y x) U * component (Y x) Z +
      component (C x) U * component (C x) Z + component (axis x) U * component (axis x) Z :=
  resolve hs.disk.yc hs.disk.yd hs.disk.cd (ypos hs) hs.disk.cn hs.disk.dn U Z

theorem length (hs : Sector x) (U : V) :
    ‖U‖^2 = component (Y x) U ^ 2 + component (C x) U ^ 2 + component (axis x) U ^ 2 := by
  have h := dot hs U U
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h]

def p (x : Fin 7 → V) := component (C x) (x 4)
def q (x : Fin 7 → V) := component (Y x) (x 5)
def r (x : Fin 7 → V) := component (Y x) (x 6)
def s (x : Fin 7 → V) := component (C x) (x 5)
def t (x : Fin 7 → V) := component (axis x) (x 4)
def u (x : Fin 7 → V) := component (axis x) (x 5)
def v (x : Fin 7 → V) := component (axis x) (x 6)

theorem left (hs : Sector x) : component (Y x) (x 4) = -(q x+r x) := by
  have h := hs.disk.yd
  rw [axis,inner_add_right,inner_add_right] at h
  unfold q r component
  rw [← add_div,← neg_div,show ⟪Y x,x 4⟫ = -(⟪Y x,x 5⟫+⟪Y x,x 6⟫) by linarith only [h]]

theorem right (hs : Sector x) : component (C x) (x 6) = -(p x+s x) := by
  have h := hs.disk.cd
  rw [axis,inner_add_right,inner_add_right] at h
  unfold p s component
  rw [← add_div,← neg_div,show ⟪C x,x 6⟫ = -(⟪C x,x 4⟫+⟪C x,x 5⟫) by linarith only [h]]

structure Shape (a b H p q r s t u v : ℝ) : Prop where
  ap : 0 < a
  bp : 0 < b
  pp : 0 < p
  qp : 0 < q
  rp : 0 < r
  sp : 0 < s
  tp : 0 < t
  up : 0 < u
  vp : 0 < v
  total : t+u+v = H
  first : (a+q+r)*q = t*u+p*s
  second : (b+p+s)*s = u*v+q*r
  third : (a+q+r)*r+(b+p+s)*p = t*v

theorem shape (hs : Sector x) (h : Coupled x) :
    Shape ‖Y x‖ ‖C x‖ ‖axis x‖ (p x) (q x) (r x) (s x) (t x) (u x) (v x) := by
  have ha := ypos hs
  have hb := hs.disk.cn
  have hc := hs.disk.dn
  have he := h.edge₁
  have hf := h.edge₂
  have hg := h.edge₃
  have ht : 0 < ⟪axis x,x 4⟫ := by
    rw [axis,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm (x 4) (x 5),real_inner_comm (x 4) (x 6)]
    linarith only [he,hg,h.middle.1,h.right.1,h.left.2,sq_nonneg ‖x 4‖]
  have hu : 0 < ⟪axis x,x 5⟫ := by
    rw [axis,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm (x 5) (x 6)]
    linarith only [he,hf,h.middle.1,h.middle.2,sq_nonneg ‖x 5‖]
  have hv : 0 < ⟪axis x,x 6⟫ := by
    rw [axis,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq]
    linarith only [hg,hf,h.right.1,h.left.2,h.middle.2,sq_nonneg ‖x 6‖]
  refine ⟨ha,hb,component_pos hb h.left.2,component_pos ha h.middle.1,
    component_pos ha h.right.1,component_pos hb h.middle.2,component_pos hc ht,
    component_pos hc hu,component_pos hc hv,?_,?_,?_,?_⟩
  · unfold t u v component
    rw [← add_div,← add_div,← inner_add_right,← inner_add_right]
    change ⟪axis x,axis x⟫/‖axis x‖ = ‖axis x‖
    rw [real_inner_self_eq_norm_sq,div_eq_iff hc.ne',sq]
  · rw [dot hs (x 4) (x 5),left hs,component_spec ha (x 5)] at he
    unfold q r at he
    unfold p q r s t u
    linarith only [he]
  · rw [dot hs (x 5) (x 6),right hs,component_spec hb (x 5)] at hf
    unfold p s at hf
    unfold p q r s u v
    linarith only [hf]
  · rw [dot hs (x 4) (x 6),left hs,right hs,component_spec ha (x 6),component_spec hb (x 4)] at hg
    unfold p s q r at hg
    unfold p q r s t v
    linarith only [hg]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
