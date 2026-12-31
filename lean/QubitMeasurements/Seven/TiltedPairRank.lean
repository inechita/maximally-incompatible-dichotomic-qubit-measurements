import QubitMeasurements.Seven.TiltedPairCut

/-! Recover the diagonal by overlap minors. Each chosen pair of triples is disjoint, avoiding divisions by unknown heights. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def det4 (a b c j d e f k g h i l m n o t : ℝ) :=
  (a*e-b*d)*(i*t-l*o) - (a*f-c*d)*(h*t-l*n) +
  (a*k-j*d)*(h*o-i*n) + (b*f-c*e)*(g*t-l*m) -
  (b*k-j*e)*(g*o-i*m) + (c*k-j*f)*(g*n-h*m)

def coeff (a b c d e f g h i : ℝ) :=
  (a*e-b*d)*i - (a*f-c*d)*h + (b*f-c*e)*g

theorem isolate {a b c j d e f k g h i l m n o t s : ℝ}
    (hn : coeff a b c d e f g h i ≠ 0)
    (ht : det4 a b c j d e f k g h i l m n o t = 0) (hs : det4 a b c j d e f k g h i l m n o s = 0) : t = s := by
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show coeff a b c d e f g h i * (t - s) = 0 from ?_)).resolve_left hn
  unfold det4 at ht hs
  unfold coeff
  linear_combination ht - hs

theorem overlap (x : Fin 7 → V3) (a b c d e f p : Fin 7) :
    det4 (inner ℝ (x a) (x d)) (inner ℝ (x a) (x e)) (inner ℝ (x a) (x f)) (inner ℝ (x a) (x p))
         (inner ℝ (x b) (x d)) (inner ℝ (x b) (x e)) (inner ℝ (x b) (x f)) (inner ℝ (x b) (x p))
         (inner ℝ (x c) (x d)) (inner ℝ (x c) (x e)) (inner ℝ (x c) (x f)) (inner ℝ (x c) (x p))
         (inner ℝ (x p) (x d)) (inner ℝ (x p) (x e)) (inner ℝ (x p) (x f)) (‖x p‖^2) = 0 := by
  have ht := Minor.block_det x ![a,b,c,p] ![d,e,f,p]
  rw [Minor.expand] at ht
  rw [← real_inner_self_eq_norm_sq]
  exact ht

def eq0 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 1) (-w 0) (0) (-w 8)
       (w 1 + w 2) (w 0) (w 5) (-w 2 - w 7)
       (-w 3 - w 6) (w 3) (w 5 + w 6) (-w 7 - w 8)
       (w 2) (w 4) (-w 4) t = 0

def eq1 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 2 - w 7) (w 2) (w 4) (-w 8)
       (w 5) (w 6) (w 4) (0)
       (-w 5 - w 7) (-w 3 - w 6) (w 3) (-w 8)
       (w 0 + w 1) (-w 1) (-w 0) t = 0

def eq2 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (w 2) (w 4) (-w 2 - w 7)
       (0) (w 6) (w 4) (w 5)
       (-w 8) (-w 3 - w 6) (w 3) (-w 5 - w 7)
       (w 0 + w 1) (w 1 + w 2) (w 0) t = 0

def eq3 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (w 4) (-w 4) (-w 7 - w 8) (w 2)
       (-w 0) (0) (-w 8) (-w 1)
       (w 0) (w 5) (-w 5 - w 7) (w 1 + w 2)
       (w 3) (w 6) (-w 3 - w 6) t = 0

def eq4 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 8) (-w 2 - w 7) (w 2) (w 4)
       (0) (w 5) (w 6) (w 4)
       (-w 8) (-w 5 - w 7) (-w 3 - w 6) (w 3)
       (-w 0) (w 0) (w 3) t = 0

def eq5 (w : Fin 9 → ℝ) (t : ℝ) :=
  det4 (-w 2 - w 7) (w 2) (-w 7 - w 8) (-w 4)
       (w 0 + w 1) (-w 1) (-w 8) (0)
       (w 0) (w 3) (w 3) (w 4)
       (w 5) (w 6) (w 5 + w 6) t = 0

/-- The six signed, unsquared overlap minors and the tight trace equation.
No sufficiency for a real Gram completion is assumed. -/
structure Root (w : Fin 9 → ℝ) (r : Fin 7 → ℝ) : Prop where
  trace : (∑ i, r i) + mass w = 1
  m0 : eq0 w (r 0)
  m1 : eq1 w (r 1)
  m2 : eq2 w (r 2)
  m3 : eq3 w (r 3)
  m4 : eq4 w (r 4)
  m5 : eq5 w (r 5)

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
