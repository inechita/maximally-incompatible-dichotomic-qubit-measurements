import QubitMeasurements.Seven.RectangleOrder

/-! Fix the signed pullback before inspecting the vector tuple. Homogeneous inputs are divided by their actual positive maximum. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Interpolation

def keyPlace : Place :=
  ⟨⟨![1,0,2,5,6,4,3],![1,0,2,6,5,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,-1,1,-1]⟩

theorem binding59 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 606453) = unpack 77544310611 := by
  decide +kernel

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place59.σ place59.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

def normalize (x : Fin 7 → V3) : Fin 7 → V3 := fun i => (maxSignedSum x)⁻¹ • x i

theorem normalize_spec {x : Fin 7 → V3} {S : Finset (Fin 64)}
    (hx : x ≠ 0) (he : AtMax x S) :
    maxSignedSum (normalize x) ≤ 1 ∧ Transport.Exact (normalize x) S ∧
      normSum (normalize x) = normSum x / maxSignedSum x := by
  let M := maxSignedSum x
  have hm : 0 < M := cap_pos hx
  let y := fun i => M⁻¹ • x i
  have h (s : Fin 7 → ℤˣ) : ‖∑ i, s i • y i‖ = ‖∑ i, s i • x i‖ / M := by
    have hz (i : Fin 7) : s i • y i = M⁻¹ • (s i • x i) := by
      simp only [y, Units.smul_def, smul_comm (s i : ℤ) (M⁻¹)]
    simp_rw [hz]
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      div_eq_inv_mul]
  change maxSignedSum y ≤ 1 ∧ Transport.Exact y S ∧ normSum y = normSum x / M
  refine ⟨maxSignedSum_le_iff.mpr ?_, ?_, ?_⟩
  · intro s
    rw [h, div_le_one hm]
    exact maxSignedSum_le_iff.mp le_rfl s
  · intro t
    rw [← he t]
    unfold Slack.deficit
    rw [sub_eq_zero, eq_comm, sq_eq_one_iff]
    have hn := norm_nonneg (∑ i, Slack.word t i • y i)
    rw [or_iff_left (by linarith), h, div_eq_one_iff_eq hm.ne']
  · simp only [normSum, y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      ← Finset.mul_sum, div_eq_inv_mul]


variable {x : Fin 7 → V3} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify59 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 77544310611))) :
    normSum (bring σ d x) = normSum x ∧ ∃ w, Input (bring σ d x) w := by
  unfold bring
  constructor
  · rw [(Transport.switch_related place59.σ place59.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · apply orient
    · rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
        (Transport.switch_related σ d _).cap]
    · rwa [Transport.exact_switch_iff,binding59,Transport.exact_switch_iff]

theorem homogeneous59 (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 77544310611))) :
    normSum (bring σ d (normalize x)) = normSum x / maxSignedSum x ∧
      ∃ w, Input (bring σ d (normalize x)) w := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  obtain ⟨hn,hs⟩ := identify59 σ d hc ht
  exact ⟨hn.trans hl,hs⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
