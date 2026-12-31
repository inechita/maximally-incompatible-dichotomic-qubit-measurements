import QubitMeasurements.Seven.TenCoupled

/-!
# A polynomial certificate without a radial coordinate
For F = r + v and Z = radial k r v, the rational lower bound on z is
k Z (3 F² + Z) / (F (F² + 3 Z)). Keep z² = k² Z exactly everywhere
else. Scale the height bound by 4 d Z to avoid rounding the tangent.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
set_option maxHeartbeats 5500000

variable {a K z k r v w d l h L F Z H U : ℝ}

def denom (F Z : ℝ) := F*(F^2+3*Z)
def support (k F Z : ℝ) := k*Z*(3*F^2+Z)

theorem support_le (hz : 0 ≤ z) (hf : 0 < F) (hp : 0 < Z)
    (hZ : Z ≤ F^2) (he : z^2 = k^2*Z) :
    support k F Z ≤ z*denom F Z := by
  have hn : 0 ≤ k^2*Z*(F^2-Z)^3 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hp.le) (pow_nonneg (sub_nonneg.mpr hZ) 3)
  unfold support denom
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow z, he]
  linarith only [hn]

def bill (H f M V₀ V₂ n₀ n₁ n₂ a : ℝ) :=
  let V := V₀ + V₂*a^2
  (12/5)*M*(H*((47767/25000-f-a)^2+4*a^2)-V) -
    (V+H*(36/25-24/5*a))*(n₀+n₁*a+n₂*a^2)

theorem bill_quartic (H f M V₀ V₂ n₀ n₁ n₂ : ℝ) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, ∀ a : ℝ,
    bill H f M V₀ V₂ n₀ n₁ n₂ a = Poly a c₀ c₁ c₂ c₃ c₄ := by
  let t := 47767/25000-f
  let A := V₀+H*(36/25)
  refine ⟨12/5*M*(H*t^2-V₀)-A*n₀,
    -(24/5)*M*H*t-A*n₁+24/5*H*n₀,
    12/5*M*(5*H-V₂)-A*n₂+24/5*H*n₁-V₂*n₀,
    24/5*H*n₂-V₂*n₁,-V₂*n₂,?_⟩
  intro a
  unfold bill Poly
  dsimp only [A,t]
  ring

def paid (k r v w d a : ℝ) :=
  let s := 2*v*k^2
  let j := coeff r v s
  let F := r+v
  let Z := radial k r v
  let H := denom F Z
  let U := support k F Z
  let B := 1-k^2*Z
  let T := 4*d*Z
  bill H (F*k) (T*B) (2*H-2*U) (2*H+1307/1000*U)
    ((2-w)*j*(disc k r v w+T*d*B)) (-(2-w)*T*(B-j*(1-s))) (-(2-w)*j*T*d) a

def Strip (l h k r v w d : ℝ) : Prop :=
  let q := paid k r v w d
  0 < d ∧ Samples (q l) (q ((3*l+h)/4)) (q ((l+h)/2)) (q ((l+3*h)/4)) (q h)

theorem bill_positive {f M V₀ V₂ n₀ n₁ n₂ : ℝ} (hl : l ≤ a) (hu : a ≤ h)
    (hp : let q := bill H f M V₀ V₂ n₀ n₁ n₂
          Samples (q l) (q ((3*l+h)/4)) (q ((l+h)/2)) (q ((l+3*h)/4)) (q h)) :
    0 < bill H f M V₀ V₂ n₀ n₁ n₂ a := by
  obtain ⟨c₀,c₁,c₂,c₃,c₄,eq⟩ := bill_quartic H f M V₀ V₂ n₀ n₁ n₂
  dsimp only at hp
  simp only [eq] at hp
  rw [eq]
  exact poly_samples hl hu hp

theorem Strip.positive (g : Strip l h k r v w d) (hl : l ≤ a) (hu : a ≤ h) :
    0 < paid k r v w d a := by
  dsimp only [paid]
  apply bill_positive hl hu
  exact g.2

theorem paid_identity (hz : z^2 = k^2*radial k r v)
    (p : ℝ) (he : 4*d*radial k r v*p = disc k r v w) :
    paid k r v w d a =
    let T := 4*d*radial k r v
    let H := denom (r+v) (radial k r v)
    let U := support k (r+v) (radial k r v)
    let M := (1-z^2)
    let V := 2*H-2*U+(2*H+1307/1000*U)*a^2
    let N := quadratic a z k r v w p d
    T*((12/5)*M*(H*((47767/25000-(r+v)*k-a)^2+4*a^2)-V) -
      (V+H*(36/25-24/5*a))*N) := by
  dsimp only [paid,bill,quadratic]
  rw [hz,← he]
  ring

theorem surplus_from_paid {f M V N : ℝ} (hH : 0 < H) (hM : 0 < M) (hN : 0 ≤ N)
    (hu : H*upper a z ≤ V)
    (hb : 0 < 12/5*M*(H*((47767/25000-f-a)^2+4*a^2)-V) -
      (V+H*(36/25-24/5*a))*N) : 0 ≤ surplus a f (upper a z) (6/5) M N := by
  apply le_of_mul_le_mul_left _ hH
  unfold surplus
  linarith only [hb,mul_le_mul_of_nonneg_right hu hM.le,mul_le_mul_of_nonneg_right hu hN]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
