import QubitMeasurements.Seven.OmitCutoff

/-! Fix a specific signed reindexing for K60132840471 so that D can be tested on the input tuple itself. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

open Interpolation

def keyPlace : Place :=
  ⟨⟨![5,1,0,2,4,3,6],![2,1,3,5,4,0,6],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![-1,1,1,1,1,1,-1]⟩

theorem binding50 :
    Transport.mask keyPlace.σ keyPlace.d (retained 2 794385) = unpack 60132840471 := by
  decide +kernel

def show50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place50.σ place50.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

theorem identify50 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 60132840471))) :
    normSum (show50 σ d x) = normSum x ∧ Omissions.Input (show50 σ d x) := by
  unfold show50
  constructor
  · rw [(Transport.switch_related place50.σ place50.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · apply gather checked0050.family place50 forms50 anchor50 frame50
    · rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
        (Transport.switch_related σ d _).cap]
    · rwa [Transport.exact_switch_iff,binding50,Transport.exact_switch_iff]

def unitCap (x : Fin 7 → V3) := fun i => (maxSignedSum x)⁻¹ • x i

theorem normal_form {x : Fin 7 → V3} {S : Finset (Fin 64)}
    (hx : x ≠ 0) (he : AtMax x S) :
    maxSignedSum (unitCap x) ≤ 1 ∧ Transport.Exact (unitCap x) S ∧
      normSum (unitCap x) = normSum x / maxSignedSum x := by
  let M := maxSignedSum x
  have hm : 0 < M := cap_pos hx
  let y := fun i => M⁻¹ • x i
  have h (s : Fin 7 → ℤˣ) : ‖∑ i, s i • y i‖ = ‖∑ i, s i • x i‖ / M := by
    have hz (i : Fin 7) : s i • y i = M⁻¹ • (s i • x i) := by
      simp only [y, Units.smul_def, smul_comm (s i : ℤ) (M⁻¹)]
    simp_rw [hz]
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      div_eq_inv_mul]
  refine ⟨maxSignedSum_le_iff.mpr ?_, ?_, ?_⟩
  · intro s
    change ‖∑ i, s i • y i‖ ≤ 1
    rw [h, div_le_one hm]
    exact maxSignedSum_le_iff.mp le_rfl s
  · intro t
    change Slack.deficit y t = 0 ↔ t ∈ S
    rw [← he t]
    unfold Slack.deficit
    rw [sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hn := norm_nonneg (∑ i, Slack.word t i • y i)
    rw [or_iff_left (by linarith), h, div_eq_one_iff_eq hm.ne']
  · change normSum y = normSum x / M
    simp only [normSum, y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      ← Finset.mul_sum, div_eq_inv_mul]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
