import QubitMeasurements.Seven.TenJCompress
import QubitMeasurements.Seven.TenHexMonotone

/-! # Polynomial comparison of the sum of outer heights

Write f = α+β, P = 2αβ, s = βξ and Z = z² for the marked data.
The actual chord identity fixes the positive square-root branch.
A homogeneous test compares m times the height sum with D. It uses
no reciprocal and no division by a potentially vanishing threshold.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
noncomputable section
set_option maxHeartbeats 3500000

namespace Joint

def headroom (f b P s : ℝ) := 2*(s-f*b)*(f*b-P*s)

def liftPay (a f b P s Z m D : ℝ) :=
  (1-Z)*s*(s-P)*D + 2*a*m*(s-f*b)*(s*(1-Z)-(f*b-P*s)*(1-s))

def square (a f b P s Z m : ℝ) :=
  (m*headroom f b P s)^2 * ((1-a^2-Z)*(2*s-s^2-Z))

/-- Closed and strict comparisons both need the positive branch
because the price and physical radicand are strictly positive. -/
def Pass (a f b P s Z m D : ℝ) : Prop :=
  0 < liftPay a f b P s Z m D ∧
    square a f b P s Z m < Z * (liftPay a f b P s Z m D)^2

def Weak (a f b P s Z m D : ℝ) : Prop :=
  0 < liftPay a f b P s Z m D ∧
    square a f b P s Z m ≤ Z * (liftPay a f b P s Z m D)^2

theorem signed_test {z c v : ℝ} (hz : 0 < z) (hc : 0 < c) :
    (c < z*v ↔ 0 < v ∧ c^2 < z^2*v^2) ∧
    (c ≤ z*v ↔ 0 < v ∧ c^2 ≤ z^2*v^2) := by
  rw [← mul_pow]
  have hp : c ≤ z*v → 0 < v := fun h => pos_of_mul_pos_right (hc.trans_le h) hz.le
  refine ⟨⟨fun h => ⟨hp h.le,?_⟩,?_⟩,⟨fun h => ⟨hp h,?_⟩,?_⟩⟩
  · exact pow_lt_pow_left₀ h hc.le (by decide : (2 : ℕ) ≠ 0)
  · exact fun h => lt_of_pow_lt_pow_left₀ 2 (mul_pos hz h.1).le h.2
  · exact pow_le_pow_left₀ hc.le h 2
  · exact fun h => le_of_sq_le_sq h.2 (mul_pos hz h.1).le

end Joint

open Joint (headroom)
variable {L m U V T : ℝ}

/-- The marked length equation eliminates the remaining squared
merged length from the polynomial tests if desired. -/
theorem Flow.j_length (e : Flow L) :
    e.z^2 = e.marked.cost^2-e.marked.cross*(e.marked.β*e.ξ) := by
  have he := e.select.price
  unfold Pair.gain at he
  linarith only [he]

theorem Flow.j_identity (e : Flow L) (m : ℝ) :
    let s := e.marked.β*e.ξ
    e.z * Joint.liftPay e.a e.marked.cost e.marked.β e.marked.cross s (e.z^2)
      m (m*(e.left.q+e.right.q)) =
      (m*headroom e.marked.cost e.marked.β e.marked.cross s) *
        √((1-e.a^2-e.z^2)*(2*s-s^2-e.z^2)) := by
  have h := e.law.identity
  unfold Pair.allowance at h
  rw [e.select.debit_eq] at h
  dsimp only [Joint.liftPay,headroom]
  have hp : 0 < e.marked.cross :=
    mul_pos (mul_pos (by norm_num) e.marked.αpos) e.marked.βpos
  apply mul_left_cancel₀ hp.ne'
  unfold Pair.cross at h ⊢
  linear_combination (2*m*e.marked.β^2)*h

theorem Flow.j_tests (e : Flow L) (hm : 0 < m) (D : ℝ) :
    let s := e.marked.β*e.ξ
    (m*(e.left.q+e.right.q) < D ↔
      Joint.Pass e.a e.marked.cost e.marked.β e.marked.cross s (e.z^2) m D) ∧
    (m*(e.left.q+e.right.q) ≤ D ↔
      Joint.Weak e.a e.marked.cost e.marked.β e.marked.cross s (e.z^2) m D) := by
  let s := e.marked.β*e.ξ
  let R := (1-e.a^2-e.z^2)*(2*s-s^2-e.z^2)
  let H := headroom e.marked.cost e.marked.β e.marked.cross s
  let W := Joint.liftPay e.a e.marked.cost e.marked.β e.marked.cross s (e.z^2) m
  let B := e.left.q+e.right.q
  have hZ : 0 < 1-e.z^2 := by
    linarith only [e.circle,e.marked.cpos,sq_nonneg e.a]
  have hR : 0 < R :=
    mul_pos (by linarith only [e.circle,e.marked.cpos]) (e.select.root e.apos e.circle).1
  have hs : 0 < s-e.marked.cross := by
    unfold Pair.cross s
    linarith only [mul_pos e.marked.βpos (sub_pos.mpr
      (show 2*e.marked.α < e.ξ by linarith only [e.order,e.lower]))]
  have hs' : 0 < s :=
    mul_pos e.marked.βpos ((add_pos e.marked.αpos e.marked.βpos).trans e.law.price)
  have hH : 0 < H := by
    have h₁ : 0 < s-e.marked.cost*e.marked.β := by
      unfold s
      linarith only [mul_pos e.marked.βpos (sub_pos.mpr e.law.price)]
    have h₂ : 0 < e.marked.cost*e.marked.β-e.marked.cross*s := by
      unfold s
      linarith only [mul_pos e.marked.βpos e.law.factor]
    exact mul_pos (mul_pos (by norm_num) h₁) h₂
  have h := Joint.signed_test (v := W D) e.marked.gpos
    (mul_pos (mul_pos hm hH) (Real.sqrt_pos.mpr hR))
  rw [mul_pow (m*H),Real.sq_sqrt hR.le] at h
  have he : e.z * W (m*B) = m*H * √R := e.j_identity m
  rw [← he] at h
  have hp := mul_pos (mul_pos (mul_pos e.marked.gpos hZ) hs') hs
  have ht : e.z * W D - e.z * W (m*B) =
      e.z*(1-e.z^2)*s*(s-e.marked.cross)*(D-m*B) := by
    unfold W Joint.liftPay
    ring
  have h₁ : m*B < D ↔ e.z * W (m*B) < e.z * W D := by
    conv_rhs => rw [← sub_pos,ht]
    rw [mul_pos_iff_of_pos_left hp,sub_pos]
  have h₂ : m*B ≤ D ↔ e.z * W (m*B) ≤ e.z * W D := by
    conv_rhs => rw [← sub_nonneg,ht]
    rw [mul_nonneg_iff_of_pos_left hp,sub_nonneg]
  exact ⟨h₁.trans h.1,h₂.trans h.2⟩

/-- Once an upper envelope V for the squared sum of the two masses
is available, use U for its linear coefficient. T is the actual score
threshold, and the sign guard precedes squaring the cost. -/
theorem Flow.j_compare (e : Flow L) (h : e.left.gain ≤ rise e.a e.g*e.left.q)
    (hu : 2*e.a < U)
    (hp : (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤ V)
    (hv : V ≤ U^2) (ht : 0 < T-e.a-e.marked.cost)
    (hs : Joint.Pass e.a e.marked.cost e.marked.β e.marked.cross (e.marked.β*e.ξ)
      (e.z^2) (U-2*e.a) ((T-e.a-e.marked.cost)^2-V+4*e.a^2)) : L < T := by
  have he := (e.j_tests (sub_pos.mpr hu) _).1.mpr hs
  have ho : 0 ≤ U := by linarith only [e.apos,hu]
  apply Compression.joint_strict e h ho hp hv (le_refl _) ht
  linarith only [he]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
