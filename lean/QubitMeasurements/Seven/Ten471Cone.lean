import QubitMeasurements.Seven.TenComparison

/-!
# Two split-pair bounds under convex interpolation

Both split lengths enter through the same two Euclidean norm epigraphs.
The inequalities stay valid at zero center or zero length. The strict
score margin survives a positive combination, including either endpoint.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 1800000

noncomputable section

theorem dot_square (x y a b : ℝ) :
    (x*a + y*b)^2 ≤ (x^2+y^2)*(a^2+b^2) := by
  linarith only [sq_nonneg (x*b - y*a)]

theorem from_square {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! he
  exact (pow_lt_pow_left₀ he hy (by decide : (2 : ℕ) ≠ 0)).not_ge h

/-- The norm epigraph represented without a square root. -/
def Disk (x y z : ℝ) : Prop := 0 ≤ z ∧ x^2 + y^2 ≤ z^2

theorem Disk.scale {x y z a : ℝ} (h : Disk x y z) (ha : 0 ≤ a) :
    Disk (a*x) (a*y) (a*z) := by
  refine ⟨mul_nonneg ha h.1,?_⟩
  simpa only [mul_pow,mul_add] using mul_le_mul_of_nonneg_left h.2 (sq_nonneg a)

theorem Disk.add {x y z u v w : ℝ} (h : Disk x y z) (g : Disk u v w) :
    Disk (x+u) (y+v) (z+w) := by
  have hh : x*u + y*v ≤ z*w := by
    apply from_square (mul_nonneg h.1 g.1)
    rw [mul_pow]
    exact (dot_square _ _ _ _).trans (mul_le_mul h.2 g.2
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  exact ⟨add_nonneg h.1 g.1, by linarith only [h.2,g.2,hh]⟩

/-- The witness d need not be the actual difference length. -/
structure Upper (g c d f : ℝ) : Prop where
  center : 0 ≤ c
  witness : 0 ≤ d
  first : Disk g c (d+c)
  second : Disk g d f

theorem Upper.scale {g c d f a : ℝ} (h : Upper g c d f) (ha : 0 ≤ a) :
    Upper (a*g) (a*c) (a*d) (a*f) := by
  refine ⟨mul_nonneg ha h.center,mul_nonneg ha h.witness,?_,h.second.scale ha⟩
  rw [← mul_add]
  exact h.first.scale ha

theorem Upper.add {g c d f g' c' d' f' : ℝ}
    (h : Upper g c d f) (k : Upper g' c' d' f') :
    Upper (g+g') (c+c') (d+d') (f+f') := by
  refine ⟨add_nonneg h.center k.center,add_nonneg h.witness k.witness,?_,h.second.add k.second⟩
  rw [show d+d'+(c+c') = (d+c)+(d'+c') by ring]
  exact h.first.add k.first

theorem Upper.bound {g c d f G C D F : ℝ} (h : Upper g c d f)
    (hg : 0 ≤ G) (hd : 0 ≤ D) (hG : G ≤ g) (hC : c ≤ C)
    (hfirst : G^2 = D^2 + 2*D*C) (hsecond : F^2 = G^2 + D^2) :
    F ≤ f := by
  have hgg := pow_le_pow_left₀ hg hG 2
  have hx : D ≤ d := by
    by_contra! ht
    have hp := mul_le_mul ht.le hC h.center hd
    have hsq := pow_lt_pow_left₀ ht h.witness (by decide : (2 : ℕ) ≠ 0)
    linarith only [hsq,hp,h.first.2,hgg,hfirst]
  apply from_square h.second.1
  rw [hsecond]
  exact (add_le_add hgg (pow_le_pow_left₀ hd hx 2)).trans h.second.2

def radius (j : ℝ) := Real.sqrt ((1-j)^2 + j^2)

theorem radius_pos (j : ℝ) : 0 < radius j := by
  apply Real.sqrt_pos.mpr
  linarith only [sq_nonneg (j - 1 / 2)]

theorem radius_sq (j : ℝ) : radius j ^ 2 = (1-j)^2 + j^2 :=
  Real.sq_sqrt (by positivity)

def Admits (j x y z w r : ℝ) : Prop :=
  ∃ d e f g, Upper x y d f ∧ Upper y z e g ∧ (w+f+g)*radius j < r

theorem Admits.combine {j x y z w r x' y' z' w' r' a b : ℝ}
    (h : Admits j x y z w r) (k : Admits j x' y' z' w' r')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) :
    Admits j (a*x+b*x') (a*y+b*y') (a*z+b*z') (a*w+b*w') (a*r+b*r') := by
  obtain ⟨d,e,f,g,hu,hv,hl⟩ := h
  obtain ⟨d',e',f',g',hu',hv',hl'⟩ := k
  refine ⟨a*d+b*d',a*e+b*e',a*f+b*f',a*g+b*g',
    (hu.scale ha).add (hu'.scale hb),(hv.scale ha).add (hv'.scale hb),?_⟩
  rcases lt_or_eq_of_le ha with ha'|ha'
  · linarith only [mul_lt_mul_of_pos_left hl ha',mul_le_mul_of_nonneg_left hl'.le hb]
  · have hb' : 0 < b := by linarith only [hp,ha']
    linarith only [mul_lt_mul_of_pos_left hl' hb',mul_le_mul_of_nonneg_left hl.le ha]

end

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
