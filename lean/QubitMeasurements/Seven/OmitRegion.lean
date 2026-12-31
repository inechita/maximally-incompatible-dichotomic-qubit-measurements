import QubitMeasurements.Seven.OmitRates

/-! Clear the positive two-axis minor before comparing the increasing signed root with a lower price. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Region (g : Gram) (r k : ℝ) : Prop where
  x : r ≤ g.a
  y : r ≤ g.b
  z : r ≤ g.c
  d : 0 ≤ g.d
  e : 0 ≤ g.e
  f : 0 ≤ g.f
  small : g.trace ≤ 153/1000
  limit : g.d + g.e + g.f ≤ k

def Gram.A (g : Gram) := 30*(g.e^2+g.f^2)
def Gram.B (g : Gram) := 60*g.d^2
def Gram.E (g : Gram) := 30*g.d*(g.e+g.f)

variable {r k p v a b u : ℝ} {g : Gram}

theorem Region.turn (h : Region g r k) : Region g.turn r k := by
  refine ⟨h.y,h.z,h.x,h.e,h.f,h.d,?_,?_⟩
  · have hs := h.small
    unfold Gram.trace at *
    simp only [Gram.turn]
    linarith
  · simp only [Gram.turn]
    linarith only [h.limit]

theorem factor30 {y z d : ℝ} (hy : r ≤ y) (hz : r ≤ z)
    (hd : 0 ≤ d) (hk : d ≤ k) (hr : 1/30 ≤ r-k) :
    y+d ≤ 30*(y*z-d^2) := by
  have hp : 0 ≤ y := by linarith
  linarith only [mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_left hy hd,
    mul_le_mul_of_nonneg_left hr (add_nonneg hp hd),mul_le_mul_of_nonneg_left hk hp,
    mul_le_mul_of_nonneg_left hk hd]

theorem Region.scales (h : Region g r k) (hr : 1/30 ≤ r-k) :
    g.b+g.d ≤ 30*g.area ∧ g.c+g.d ≤ 30*g.area := by
  have hd : g.d ≤ k := by linarith only [h.e,h.f,h.limit]
  exact ⟨factor30 h.y h.z h.d hd hr,by
    unfold Gram.area
    rw [mul_comm g.b g.c]
    exact factor30 h.z h.y h.d hd hr⟩

theorem Region.estimates (h : Region g r k) (hr : 1/30 ≤ r-k) (u : ℝ) :
    g.area*(g.a-g.A) ≤ g.det ∧
    g.area*(1-g.b-g.c-(2*g.d+g.B)) ≤ g.slack ∧
    g.linear u ≤ g.area*(u+g.E) := by
  obtain ⟨hy,hz⟩ := h.scales hr
  refine ⟨?_,?_,?_⟩
  · unfold Gram.area at hy hz
    unfold Gram.det Gram.A Gram.area
    linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg g.e),
      mul_le_mul_of_nonneg_right hz (sq_nonneg g.f),
      mul_nonneg h.d (sq_nonneg (g.e-g.f))]
  · unfold Gram.area at hy hz
    unfold Gram.slack Gram.B Gram.area
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hy hz) (sq_nonneg g.d)]
  · unfold Gram.linear Gram.E
    linarith only [mul_le_mul_of_nonneg_right hy (mul_nonneg h.d h.e),
      mul_le_mul_of_nonneg_right hz (mul_nonneg h.d h.f)]

theorem Region.penalties (h : Region g r k) :
    g.A ≤ 30*k^2 ∧ 2*g.d+g.B ≤ 2*k+60*k^2 := by
  have hd : g.d ≤ k := by linarith only [h.e,h.f,h.limit]
  have he : g.e+g.f ≤ k := by linarith only [h.d,h.limit]
  unfold Gram.A Gram.B
  constructor
  · linarith only [pow_le_pow_left₀ (add_nonneg h.e h.f) he 2,mul_nonneg h.e h.f]
  · linarith only [hd,pow_le_pow_left₀ h.d hd 2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
