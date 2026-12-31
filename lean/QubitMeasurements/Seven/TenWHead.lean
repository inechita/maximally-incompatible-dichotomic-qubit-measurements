import QubitMeasurements.Seven.TenWAffine

/-! Price the cross term in the sum of the two pairs as well as
the squared lengths. All that remains of the mixed contacts in
this bound is the planar predicate Paid. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2800000
noncomputable section

def budget (ρ a b w : ℝ) :=
  ρ*(ρ+a)*(293/125*ρ^2-29/99*(a-b)^2)-3/2*b^2*w

theorem cross_charge {ρ a b f g w : ℝ} (hr : 0 < ρ) (ha : ρ/2 ≤ a)
    (hb : 0 ≤ b) (he : ρ^2 = a^2+b^2) (hp : 0 ≤ f)
    (hf : f^2 = 2*ρ*(ρ-b)) (hg : g^2 < 2*ρ*(ρ-a))
    (hl : ρ*(ρ+a)*g^2+b^2*w < 2*ρ^2*b^2) :
    ρ*(ρ+a)*(f+g)^2 < budget ρ a b w := by
  have ha' : 0 < a := by linarith only [hr,ha]
  have hb' : b ≤ 7/8*ρ := le_of_sq_le_sq (by
    linarith only [he,pow_le_pow_left₀ (by positivity) ha 2,sq_nonneg ρ]) (by positivity)
  let G := Real.sqrt (2*ρ*(ρ-a))
  have hG : G^2 = 2*ρ*(ρ-a) := Real.sq_sqrt ((sq_nonneg g).trans hg.le)
  have hG' : 0 ≤ G := Real.sqrt_nonneg _
  have h₀ : g ≤ G := le_of_sq_le_sq (hg.le.trans hG.symm.le) hG'
  have h₁ : G ≤ 2*f := le_of_sq_le_sq (by
    linarith only [hG,hf,mul_le_mul_of_nonneg_left hb' hr.le,
      mul_le_mul_of_nonneg_left ha hr.le]) (by positivity)
  have h₂ : (f+g)^2 + 3/2*(G^2-g^2) ≤ (f+G)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁),
      sq_nonneg (G-g)]
  have hs : 0 ≤ a+b-ρ := sub_nonneg.mpr (le_of_sq_le_sq (by
    linarith only [he,mul_nonneg ha'.le hb]) (add_nonneg ha'.le hb))
  have hd : 2*(ρ-b)*(ρ-a) = (a+b-ρ)^2 := by linarith only [he]
  have ht : f*G ≤ 99/70*ρ*(a+b-ρ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow f G,hf,hG]
    linarith only [congrArg (fun t : ℝ => 2*ρ^2*t) hd,sq_nonneg (ρ*(a+b-ρ))]
  have h₃ : (f+G)^2+29/99*(a-b)^2 ≤ 293/125*ρ^2 := by
    linarith only [he,hf,hG,ht,sq_nonneg (99/70*ρ-a-b),sq_nonneg ρ]
  have hu := mul_pos hr (add_pos hr ha')
  unfold budget
  linarith only [hl,mul_le_mul_of_nonneg_left h₂ hu.le,mul_le_mul_of_nonneg_left h₃ hu.le,
    congrArg (fun x : ℝ => ρ*(ρ+a)*x) hG,congrArg (fun x : ℝ => 2*ρ^2*x) he]

variable {x : Fin 7 → V} {d : Site} {w : ℝ}

theorem charge_le (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    ‖C x‖^2*(‖axis x‖*e x + m x^2/2) ≤ charge x := by
  have ht : |⟪axis x,P x⟫| = ‖axis x‖*e x := by
    rw [component_spec hs.disk.dn,abs_mul,abs_of_nonneg (norm_nonneg _)]
    rfl
  have hz : ‖C x‖*m x = (‖x 2‖+‖x 3‖)*(‖x 3‖-‖x 2‖) := by
    change ‖C x‖ * component (C x) (P x) = _
    rw [← component_spec hs.disk.cn]
    unfold C P
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm (x 2) (x 3)]
    ring
  have hg := mul_le_mul_of_nonneg_right (second_pair_strict hd h hs.disk).le
    (sq_nonneg (‖x 3‖-‖x 2‖))
  have hm := congrArg (fun t : ℝ => t^2) hz
  simp only [mul_pow] at hm
  unfold charge
  rw [ht]
  linarith only [hg,hm]

theorem head_budget (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x)
    (hw : Paid ‖centre x‖ ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x) w) :
    ‖centre x‖*(‖centre x‖+‖Y x‖)*(‖x 0‖+‖x 1‖+(‖x 2‖+‖x 3‖))^2 <
      budget ‖centre x‖ ‖Y x‖ ‖C x‖ w := by
  have hs := sector hd h hl
  have hr := hs.disk.rn
  obtain ⟨_,hk,_,ha⟩ := hs.large
  change 5217/10000*‖centre x‖ < ‖Y x‖ at ha
  have hh : ‖centre x‖ ≤ 2*‖axis x‖ := by linarith only [axis_lower hd h hl,hr]
  have hu := (chart hd h hs).price hr hh hs.disk.rad hw
  have hv := (mul_le_mul_of_nonneg_left hu (sq_nonneg ‖C x‖)).trans (charge_le hd h hs)
  unfold charge at hv
  apply cross_charge hr (by linarith only [ha,hr]) (norm_nonneg _) hs.disk.rad
    (by positivity) hk.gain (second_pair_strict hd h hs.disk)
  linarith only [(second_pair_loss hd h hs.disk).2,hv]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
