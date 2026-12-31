import QubitMeasurements.Seven.OmitResults

/-! Sign-preserving elimination of three radicals with a common positive scale. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Two (a b t : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ t^2-a-b ∧ 4*a*b = (t^2-a-b)^2

theorem two_iff {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x^2 = a) (hb : y^2 = b) (t : ℝ) :
    Two a b t ↔ x+y = t := by
  subst a b
  constructor
  · rintro ⟨ht,hn,he⟩
    have hs : 2*x*y = t^2 - x^2 - y^2 := by
      apply (sq_eq_sq₀ (by positivity : 0 ≤ 2*x*y) hn).mp
      linarith only [he]
    apply (sq_eq_sq₀ (add_nonneg hx hy) ht).mp
    linarith only [hs]
  · rintro rfl
    refine ⟨add_nonneg hx hy,?_,?_⟩
    · linarith only [mul_nonneg hx hy]
    · ring

def Three (a b c t : ℝ) : Prop :=
  0 ≤ t ∧ c ≤ t^2 ∧ Two (4*a*b) (4*t^2*c) (t^2+c-a-b)

theorem three_iff {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : x^2=a) (hb : y^2=b) (hc : z^2=c) (t : ℝ) :
    Three a b c t ↔ x+y+z=t := by
  subst a b c
  constructor
  · rintro ⟨ht,hc,he⟩
    have hn := sub_nonneg.mpr ((sq_le_sq₀ hz ht).mp hc)
    have hh := (two_iff (by positivity : 0 ≤ 2*x*y) (by positivity : 0 ≤ 2*t*z)
      (by ring : (2*x*y)^2=4*x^2*y^2) (by ring : (2*t*z)^2=4*t^2*z^2) _).mp he
    have hj : x+y = t-z := by
      apply (sq_eq_sq₀ (add_nonneg hx hy) hn).mp
      linarith only [hh]
    linarith only [hj]
  · intro hs
    have ht : 0 ≤ t := by linarith
    refine ⟨ht,pow_le_pow_left₀ hz (by linarith) 2,?_⟩
    apply (two_iff (by positivity : 0 ≤ 2*x*y) (by positivity : 0 ≤ 2*t*z)
      (by ring : (2*x*y)^2=4*x^2*y^2) (by ring : (2*t*z)^2=4*t^2*z^2) _).mpr
    rw [← hs]
    ring

end

end QubitSettings.Seven.Census.Thirteen.Omissions
