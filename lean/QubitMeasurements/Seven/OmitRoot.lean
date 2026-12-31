import QubitMeasurements.Seven.OmitGram

/-! The matched flip singles out the increasing sheet of each scalar quadratic. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Gram.linear (g : Gram) (p : ℝ) :=
  g.area*p + g.d*(g.c*g.f+g.d*g.e+g.b*g.e+g.f*g.d)
def Gram.slack (g : Gram) := g.area - g.b*g.c*(g.b+g.c+2*g.d)

structure Sheet (g : Gram) (p : ℝ) : Prop where
  flip : g.a+g.e+g.f ≤ p
  area : 0 < g.area
  signed : 0 < g.linear p
  root : g.linear p ^ 2 = g.det * g.slack
  rank : 0 < g.det
  floor : g.a^2 * g.area ≤ g.det

theorem Sheet.monotone {g : Gram} {p u : ℝ} (h : Sheet g p)
    (hu : 0 ≤ g.linear u) :
    u ≤ p ↔ g.linear u ^ 2 ≤ g.det*g.slack := by
  rw [← h.root,sq_le_sq₀ hu h.signed.le]
  unfold Gram.linear
  rw [add_le_add_iff_right,mul_le_mul_iff_right₀ h.area]

theorem Sheet.unique {g : Gram} {p u : ℝ} (h : Sheet g p) (k : Sheet g u) : p = u :=
  le_antisymm ((k.monotone h.signed.le).mpr h.root.le) ((h.monotone k.signed.le).mpr k.root.le)

set_option maxHeartbeats 700000 in
theorem solve {g : Gram} {p : ℝ} (ha : 0 ≤ g.a) (hb : 0 ≤ g.b) (hc : 0 ≤ g.c)
    (hd : 0 < g.d) (he : 0 < g.e) (hf : 0 < g.f)
    (hx : 0 < g.area) (hy : 0 < g.turn.area) (hz : 0 < g.turn.turn.area)
    (hv : 0 ≤ 1-g.b-g.c-2*g.d) (hp : g.a+g.e+g.f ≤ p)
    (hu : g.det*(1-g.b-g.c-2*g.d) = g.bilinear ⟨p,g.d,g.d⟩ ⟨p,g.d,g.d⟩) :
    Sheet g p := by
  have hm : g.area*g.a < g.linear p := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (show g.a < p by linarith) hx)
    unfold Gram.linear
    exact le_add_of_nonneg_right (by positivity)
  have hn : 0 < g.linear p := lt_of_le_of_lt (mul_nonneg hx.le ha) hm
  have hr : g.linear p ^ 2 = g.det * g.slack := by
    have hh := congrArg (fun x => g.area*x) hu
    simp only [Gram.linear,Gram.slack,Gram.bilinear,Gram.turn,Gram.area,Gram.det] at hh ⊢
    linarith only [hh]
  have ht : g.slack ≤ g.area := sub_le_self _ (by positivity)
  have hpos : 0 < g.det := by
    have hp' : 0 < p := by linarith only [ha,he,hf,hp]
    have hm' : 0 < g.det*(1-g.b-g.c-2*g.d) := by
      rw [hu]
      simp only [Gram.bilinear]
      positivity
    exact pos_of_mul_pos_left hm' hv
  refine ⟨hp,hx,hn,hr,hpos,le_of_mul_le_mul_left ?_ hx⟩
  linarith only [pow_le_pow_left₀ (mul_nonneg hx.le ha) hm.le 2,hr,
    mul_le_mul_of_nonneg_left ht hpos.le]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
