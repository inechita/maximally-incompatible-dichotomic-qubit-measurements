import QubitMeasurements.Seven.SixPlane

/-!
# Two quartic certificates for the six-contact obstruction

Use a cubic lower bound on the contrast and the tangent to the
square of the merged length sum at 73/40. Each remaining quartic
is a positive constant plus nonnegative terms on [0,4/5]. This
avoids squaring a comparison of unknown sign.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

def target : ℝ := 9553 / 5000

def obstacle (f a c B : ℝ) :=
  f ^ 2 - a * f ^ 4 + B +
    2 / 3 * (2 * (73 / 40) * (target - c * f ^ 3) - (73 / 40) ^ 2) - 3

theorem low (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 4 / 5) :
    0 < obstacle f (291/1000) (154/1000) ((target - f) ^ 2 / 5) := by
  have h := sub_nonneg.mpr hu
  have e : obstacle f (291/1000) (154/1000) ((target - f) ^ 2 / 5) =
      1627277/375000000 + (215697/32000000) * (4/5 - f) +
      (12763/320000) * (4/5 - f) ^ 2 +
      (4/5 - f) * (f - 17/40) ^ 2 * (5621/15000 + (291/1000) * (f + 4/5 + 2*(17/40))) := by
    unfold obstacle target
    ring
  rw [e]
  positivity

theorem high (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 4 / 5) :
    0 < obstacle f (321/1000) (17/100) ((3/8) ^ 2 + (target - f - 3/8) ^ 2 / 4) := by
  have h := sub_nonneg.mpr hu
  have e : obstacle f (321/1000) (17/100) ((3/8) ^ 2 + (target - f - 3/8) ^ 2 / 4) =
      1562/1171875 + (11249/375000) * (4/5 - f) +
      (869/37500) * (4/5 - f) ^ 2 +
      (4/5 - f) * (f - 2/5) ^ 2 * (1241/3000 + (321/1000) * (f + 4/5 + 2*(2/5))) := by
    unfold obstacle target
    ring
  rw [e]
  positivity

theorem contrast {f A D a c : ℝ} (hA : 0 ≤ A) (hu : f ^ 2 ≤ 16 / 25)
    (hd : 0 < 1 - D ^ 2) (ha : 1 ≤ 4 * (1 - D ^ 2) * a)
    (hc : a + c ^ 2 * (16 / 25) ≤ 2 * c)
    (he : 4 * (1 - D ^ 2) * (f ^ 2 - A ^ 2) ≤ f ^ 4) :
    f ^ 2 - a * f ^ 4 ≤ A ^ 2 ∧ f - c * f ^ 3 ≤ A := by
  have hq : f ^ 2 - a * f ^ 4 ≤ A ^ 2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [he, mul_le_mul_of_nonneg_right ha (show 0 ≤ f ^ 4 by positivity)]
  refine ⟨hq, ?_⟩
  have hx : 0 ≤ 2 * c - a - c ^ 2 * f ^ 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left hu (sq_nonneg c)]
  have hs : (f - c * f ^ 3) ^ 2 ≤ A ^ 2 := by
    linarith only [hq, mul_nonneg (show 0 ≤ f ^ 4 by positivity) hx]
  nlinarith only [hs, hA]

theorem contradiction_of_cost {f A D E T a c B : ℝ}
    (hA : 0 ≤ A) (hu : f ^ 2 ≤ 16 / 25) (hd : 0 < 1 - D ^ 2)
    (ha : 1 ≤ 4 * (1 - D ^ 2) * a) (hc : a + c ^ 2 * (16 / 25) ≤ 2 * c)
    (he : 4 * (1 - D ^ 2) * (f ^ 2 - A ^ 2) ≤ f ^ 4)
    (hl : target ≤ f + T) (hb : B ≤ E)
    (hf : A ^ 2 + E + 2 / 3 * (A + T) ^ 2 ≤ 3)
    (hp : 0 < obstacle f a c B) : False := by
  obtain ⟨hs,ht⟩ := contrast hA hu hd ha hc he
  unfold obstacle at hp
  linarith only [hl,hb,hf,hp,hs,ht,sq_nonneg (A + T - 73/40)]

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
