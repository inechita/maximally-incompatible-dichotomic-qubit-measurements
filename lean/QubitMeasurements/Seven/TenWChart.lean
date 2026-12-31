import QubitMeasurements.Seven.TenWMixed

/-! Retain all signed projections of P. In the positive orientation
the flipped transverse charges are t and t+v. In the negative
orientation they are u+v and u. Neither branch permits zero tilt. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2700000
noncomputable section

def n (x : Fin 7 → V) := component (Y x) (P x)
def m (x : Fin 7 → V) := component (C x) (P x)
def e (x : Fin 7 → V) := |component (axis x) (P x)|

structure Chart (a b H p q r s t u v n m e : ℝ) : Prop extends
    Shape a b H p q r s t u v where
  ep : 0 < e
  np : 0 < n
  cap : n^2+m^2+e^2+2*(a*n+H*e) = b^2
  charges : ∃ A B : ℝ, ((A = t ∧ B = t+v) ∨ (A = u+v ∧ B = u)) ∧
    n*(q+r) = (b+m)*p+e*A ∧ n*q = (b-m)*s+e*B

theorem positive_n {A B D F L : V} (k : Tilt A B D F L)
    (ha : 0 < ‖A‖) (hb : 0 < ‖B‖) (hd : 0 < ⟪D,F⟫) :
    0 < component A F :=
  component_pos ha (pos_of_mul_pos_right
    ((mul_pos (sq_pos_of_pos ha) hd).trans_le (k.slope hb)) (sq_nonneg _))

variable {x : Fin 7 → V} {d : Site}

theorem chart (hd : d = site1794 ∨ d = site2170) (h : Model d x) (hs : Sector x) :
    Chart ‖Y x‖ ‖C x‖ ‖axis x‖ (p x) (q x) (r x) (s x) (t x) (u x) (v x) (n x) (m x) (e x) := by
  have w := shape hs (coupled hd h hs.disk)
  have hy : ⟪Y x,P x⟫ = ‖Y x‖*n x := component_spec w.ap _
  have hc : ⟪axis x,P x⟫ = ‖axis x‖*component (axis x) (P x) := component_spec hs.disk.dn _
  have h₀ : ‖P x‖^2 = n x^2+m x^2+e x^2 := by
    unfold n m e
    rw [sq_abs]
    exact length hs (P x)
  have h₁ : ⟪P x,x 4⟫ = n x * (-(q x+r x)) + m x * p x +
      component (axis x) (P x) * t x := by
    rw [dot hs (P x) (x 4),left hs]
    rfl
  have h₂ : ⟪P x,x 5⟫ = n x*q x + m x*s x + component (axis x) (P x)*u x := dot hs _ _
  have h₃ : ⟪C x,x 4⟫ = ‖C x‖*p x := component_spec w.bp _
  have h₄ : ⟪C x,x 5⟫ = ‖C x‖*s x := component_spec w.bp _
  rcases oriented hd h hs with ⟨rfl,hp,hx,hz⟩|⟨rfl,hp,hx,hz⟩
  · have ht : 0 < component (axis x) (P x) := component_pos hs.disk.dn hp
    have he : e x = component (axis x) (P x) := abs_of_pos ht
    have k := tilt1794 h hs.disk
    have hg := k.contacts.2.2.1
    rw [← he] at hc h₁ h₂
    refine ⟨w,abs_pos.mpr ht.ne',positive_n k w.ap w.bp hp,?_,
      t x,t x+v x,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linarith only [hg,hy,hc,h₀]
    · linarith only [h₁,hx,h₃]
    · linarith only [h₂,hz,h₄,hc,congrArg (fun a : ℝ => e x*a) w.total]
  · have ht : component (axis x) (P x) < 0 := div_neg_of_neg_of_pos hp hs.disk.dn
    have he : component (axis x) (P x) = -(e x) := by unfold e; rw [abs_of_neg ht,neg_neg]
    have k := tilt2170 h hs.disk
    rw [show -x 3 + -x 2 = -C x by unfold C; abel] at k
    have hg := k.contacts.2.2.1
    rw [norm_neg,inner_neg_left] at hg
    rw [he] at hc h₁ h₂
    refine ⟨w,abs_pos.mpr ht.ne,positive_n k w.ap (by rw [norm_neg]; exact w.bp)
      (reverse2170 h hs.disk),?_,u x+v x,u x,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linarith only [hg,hy,hc,h₀]
    · linarith only [h₁,hx,h₃,hc,congrArg (fun a : ℝ => e x*a) w.total]
    · linarith only [h₂,hz,h₄]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
