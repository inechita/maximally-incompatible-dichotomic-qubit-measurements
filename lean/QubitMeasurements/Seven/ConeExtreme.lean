import QubitMeasurements.Seven.ConeInterior
import QubitMeasurements.Seven.ConeClip

/-!
# Active equations and geometric extremality

A feasible point spans an extreme ray exactly when it is nonzero and
its active equations leave one line. The proof works on proper faces
and never assumes a strictly feasible point.
-/

namespace QubitSettings.Seven.Census.Cone

def Extreme (L : Space) (D : Finset Word) (x : Vec) : Prop :=
  Feasible L D x ∧ x ≠ 0 ∧
    ∀ u v, Feasible L D u → Feasible L D v → x = u + v →
      ∃ a : ℝ, 0 ≤ a ∧ u = a • x

variable {L : Space} {D : Finset Word} {x : Vec}

theorem ray_iff_extreme (hd : Separates L D) : Ray L D x ↔ Extreme L D x := by
  constructor
  · intro hx
    refine ⟨hx.1, hx.2.1, fun u v hu hv he => ?_⟩
    have ha : Along D x u := by
      intro i hi hz
      rw [he, Pi.add_apply] at hz
      exact le_antisymm (by linarith only [hz, hv.2 i hi]) (hu.2 i hi)
    obtain ⟨a, h⟩ := hx.2.2 u hu.1 ha
    obtain ⟨j, hj, hjp⟩ := has_pos hd hx.1 hx.2.1
    have hs := hu.2 j hj
    rw [h, Pi.smul_apply, smul_eq_mul] at hs
    exact ⟨a, nonneg_of_mul_nonneg_left hs hjp, h⟩
  · intro hx
    refine ⟨hx.1, hx.2.1, fun y hy ha => ?_⟩
    obtain ⟨s, hs, hz⟩ := feasible_step hx.1 hy ha
    have hal : Along D x (x - s • y) := by
      intro j hj he
      simp [he, ha j hj he]
    obtain ⟨t, ht, hv⟩ := feasible_step hx.1 hz.1 hal
    have hu : Feasible L D (t • (x - s • y)) :=
      ⟨L.smul_mem _ hz.1, fun j hj => mul_nonneg ht.le (hz.2 j hj)⟩
    obtain ⟨a, _, h⟩ := hx.2.2 _ _ hu hv (by abel)
    have h' : x - s • y = (t⁻¹ * a) • x := by
      rw [mul_smul, ← h, inv_smul_smul₀ ht.ne']
    refine ⟨s⁻¹ * (1 - t⁻¹ * a), ?_⟩
    rw [mul_smul, sub_smul, one_smul, ← h', sub_sub_cancel, inv_smul_smul₀ hs.ne']

end QubitSettings.Seven.Census.Cone
