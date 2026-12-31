import QubitMeasurements.Seven.Ten471Lines

/-! The only finite computation is on rationals. Lift every checked
inequality to the reals before interpolating, including the orientation
of the strict square-root comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 1800000

def Checked (j x y z w r d e f g : ℚ) : Prop :=
  0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ r ∧
    x^2 + y^2 ≤ (d+y)^2 ∧ x^2 + d^2 ≤ f^2 ∧
    y^2 + z^2 ≤ (e+z)^2 ∧ y^2 + e^2 ≤ g^2 ∧
    (w+f+g)^2 * ((1-j)^2+j^2) < r^2

instance (j x y z w r d e f g : ℚ) : Decidable (Checked j x y z w r d e f g) := by
  unfold Checked
  infer_instance

theorem lift_checked {j x y z w r d e f g : ℚ} (h : Checked j x y z w r d e f g) :
    Admits j x y z w r := by
  have l {a b : ℚ} (hab : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have t {a b : ℚ} (hab : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  obtain ⟨hy,hz,hd,he,hf,hg,hr,ha,hb,hc,hu,hv⟩ := h
  have h₁ := l hy
  have h₂ := l hz
  have h₃ := l hd
  have h₄ := l he
  have h₅ := l hf
  have h₆ := l hg
  have h₇ := l hr
  have h₈ := l ha
  have h₉ := l hb
  have h₁₀ := l hc
  have h₁₁ := l hu
  have h₁₂ := t hv
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  refine ⟨(d : ℝ),(e : ℝ),(f : ℝ),(g : ℝ),⟨h₁,h₃,⟨add_nonneg h₃ h₁,h₈⟩,⟨h₅,h₉⟩⟩,
    ⟨h₂,h₄,⟨add_nonneg h₄ h₂,h₁₀⟩,⟨h₆,h₁₁⟩⟩,?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 h₇
  rw [mul_pow,radius_sq]
  exact h₁₂

structure Data where
  d : ℕ
  f : ℕ
  e : ℕ
  g : ℕ

def AtCorner (l r j s u : ℚ) (a : Data) : Prop :=
  let h := (l+r)/2
  let k := 1-u
  let x := k * (1 - 9/2*h^2 + 2*h^4 + (s-h)*(-9*h + 8*h^3))
  let z := k * ((3 - 4*(l^2 + l*r + r^2))*s + 4*l*r*(l+r))
  Checked j x u z (3*s*k) ((191/100)*(k*(1-j)+u*j))
    (a.d / (100000 : ℚ)) (a.e / (100000 : ℚ))
    (a.f / (100000 : ℚ)) (a.g / (100000 : ℚ))

instance (l r j s u : ℚ) (a : Data) : Decidable (AtCorner l r j s u a) := by
  dsimp only [AtCorner]
  infer_instance

theorem corner {l r j s u : ℚ} {a : Data} (h : AtCorner l r j s u a) :
    Estimates l r j s (1 - (u : ℝ)) u := by
  dsimp only [AtCorner] at h
  have e := lift_checked h
  push_cast at e
  exact e

def Tile (l r p q : ℚ) (a b c d : Data) : Prop :=
  0 ≤ l ∧ l < r ∧ r ≤ 1/2 ∧ p < q ∧
    AtCorner l r ((p+q)/2) l p a ∧ AtCorner l r ((p+q)/2) l q b ∧
    AtCorner l r ((p+q)/2) r p c ∧ AtCorner l r ((p+q)/2) r q d

instance (l r p q : ℚ) (a b c d : Data) : Decidable (Tile l r p q a b c d) := by
  unfold Tile
  infer_instance

theorem certify (l r p q : ℚ) (a b c d : Data) (h : Tile l r p q a b c d) :
    Covers l r p q := by
  obtain ⟨h0,hlr,h1,hpq,ha,hb,hc,hd⟩ := h
  refine four_corners (j := (((p+q)/2 : ℚ) : ℝ)) ?_ ?_ ?_ ?_
    (corner ha) (corner hb) (corner hc) (corner hd)
  · exact_mod_cast h0
  · exact_mod_cast hlr
  · have e : (r : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at e
    exact e
  · exact_mod_cast hpq

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
