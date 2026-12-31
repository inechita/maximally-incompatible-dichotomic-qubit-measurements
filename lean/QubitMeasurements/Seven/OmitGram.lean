import QubitMeasurements.Seven.OmitEndpoint

/-! Mixed fourth minors in one symmetric chart. The data a,b,c are squared lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Gram where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

structure Row where
  x : ℝ
  y : ℝ
  z : ℝ

def Gram.turn (g : Gram) : Gram := ⟨g.b,g.c,g.a,g.e,g.f,g.d⟩
def Row.turn (p : Row) : Row := ⟨p.y,p.z,p.x⟩
def Gram.area (g : Gram) := g.b*g.c - g.d^2
def Gram.det (g : Gram) :=
  g.a*g.b*g.c - g.a*g.d^2 - g.b*g.e^2 - g.c*g.f^2 - 2*g.d*g.e*g.f
def Gram.bilinear (g : Gram) (u v : Row) :=
  g.area*u.x*v.x + g.turn.area*u.y*v.y + g.turn.turn.area*u.z*v.z +
    (g.c*g.f+g.d*g.e)*(u.x*v.y+u.y*v.x) +
    (g.a*g.d+g.e*g.f)*(u.y*v.z+u.z*v.y) +
    (g.b*g.e+g.f*g.d)*(u.z*v.x+u.x*v.z)

def record (A B C : V3) : Gram :=
  ⟨‖A‖^2,‖B‖^2,‖C‖^2,-inner ℝ B C,-inner ℝ C A,-inner ℝ A B⟩

def dots (A B C V : V3) : Row := ⟨inner ℝ A V,inner ℝ B V,inner ℝ C V⟩

set_option maxHeartbeats 600000 in
theorem mixed (A B C U V : V3) :
    (record A B C).det * inner ℝ U V =
      (record A B C).bilinear (dots A B C U) (dots A B C V) := by
  have he := cross_minor_zero ![A,B,C,U] ![A,B,C,V]
  rw [Minor.expand] at he
  simp [Minor.two,real_inner_comm A B,real_inner_comm B C,real_inner_comm C A,
    real_inner_comm A U,real_inner_comm B U,real_inner_comm C U] at he
  simp only [record,dots,Gram.det,Gram.bilinear,Gram.area,Gram.turn]
  linarith only [he]

theorem area_pos {A B C U : V3}
    (h : Face A B C U (-inner ℝ B C)) : 0 < (record A B C).area := by
  let d := -inner ℝ B C
  have hd : 0 < d := h.paid
  have hn : ‖C‖^2 • B + d • C ≠ 0 := by
    intro he
    have hu := congrArg (inner ℝ U) he
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h.next,h.last,inner_zero_right] at hu
    change ‖C‖ ^ 2 * d + d * d = 0 at hu
    exact absurd hu (ne_of_gt (by positivity))
  have ht := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hd.le] at ht
  apply pos_of_mul_pos_right _ (sq_nonneg ‖C‖)
  simp only [record,Gram.area]
  unfold d at ht
  linarith only [ht]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
