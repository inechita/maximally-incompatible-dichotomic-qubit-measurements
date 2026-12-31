import QubitMeasurements.Seven.TenJYoung
import QubitMeasurements.Seven.TenQuartic

/-!
# Quartic test for the regular outer comparison

An upper bound V₀ + V₂ a² on the squared mass leaves a polynomial
of degree at most four in a. The five evaluations below are transformed
to Bernstein coefficients before any sign comparison.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
noncomputable section
set_option maxHeartbeats 3500000

def axialBill (f b P s Z «λ'» p V₀ V₂ a : ℝ) :=
  surplus a f (V₀+V₂*a^2) p (scale Z P s «λ'») (limit a Z f b P s «λ'»)

def Positive (l h f b P s Z «λ'» p V₀ V₂ : ℝ) : Prop :=
  let q := axialBill f b P s Z «λ'» p V₀ V₂
  Samples (q l) (q ((3*l+h)/4)) (q ((l+h)/2)) (q ((l+3*h)/4)) (q h)

theorem surplus_coefficients (f p M V₀ V₂ n₀ n₁ n₂ : ℝ) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, ∀ a : ℝ,
      surplus a f (V₀+V₂*a^2) p M (n₀+n₁*a+n₂*a^2) = Poly a c₀ c₁ c₂ c₃ c₄ := by
  let t := 47767/25000-f
  refine ⟨2*p*M*(t^2-V₀)-(V₀+p^2)*n₀,
    -4*p*M*t-(V₀+p^2)*n₁+4*p*n₀,
    2*p*M*(5-V₂)-(V₀+p^2)*n₂+4*p*n₁-V₂*n₀,
    4*p*n₂-V₂*n₁, -(V₂*n₂),?_⟩
  intro a
  unfold Poly surplus t
  ring

theorem axial_quartic (f b P s Z «λ'» p V₀ V₂ : ℝ) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, ∀ a : ℝ,
      axialBill f b P s Z «λ'» p V₀ V₂ a = Poly a c₀ c₁ c₂ c₃ c₄ := by
  let n₀ := headroom f b P s*(«λ'»^2*Z*(1-Z)+(2*s-s^2-Z))
  let n₁ := -2*«λ'»*Z*debit Z f b P s
  let n₂ := -(headroom f b P s*«λ'»^2*Z)
  have he (a : ℝ) : limit a Z f b P s «λ'» = n₀+n₁*a+n₂*a^2 := by
    unfold limit n₀ n₁ n₂
    ring
  obtain ⟨c₀,c₁,c₂,c₃,c₄,h⟩ :=
    surplus_coefficients f p (scale Z P s «λ'») V₀ V₂ n₀ n₁ n₂
  refine ⟨c₀,c₁,c₂,c₃,c₄,?_⟩
  intro a
  rw [axialBill,he,h]

variable {l h a f b P s Z «λ'» p V₀ V₂ : ℝ}

theorem Positive.holds (c : Positive l h f b P s Z «λ'» p V₀ V₂)
    (h₁ : l ≤ a) (h₂ : a ≤ h) :
    0 ≤ surplus a f (V₀+V₂*a^2) p (scale Z P s «λ'») (limit a Z f b P s «λ'») := by
  obtain ⟨c₀,c₁,c₂,c₃,c₄,hq⟩ := axial_quartic f b P s Z «λ'» p V₀ V₂
  dsimp only [Positive] at c
  simp only [hq] at c
  change 0 ≤ axialBill f b P s Z «λ'» p V₀ V₂ a
  rw [hq]
  exact (poly_samples h₁ h₂ c).le

set_option maxHeartbeats 5000000 in
/-- One marked triple (α,β,s) = (113,292,217)/1000. The two mass
coefficients are from the balanced product endpoint with radius floor
441/500 and a lower chord for the marked length over [9/25,41/100].
This checks the signs for that triple only. -/
theorem balanced_control :
    Positive (77/1000) (47/100) (81/200) (73/250) (8249/125000)
      (217/1000) (4678273/31250000) (29/20) (6/5)
      (14771727/12031250) (109152796/45285625) := by
  norm_num [Positive,Samples,axialBill,surplus,scale,factor,limit,headroom,debit]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
