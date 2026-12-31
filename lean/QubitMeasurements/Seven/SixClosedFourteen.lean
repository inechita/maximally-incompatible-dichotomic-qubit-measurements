import QubitMeasurements.Seven.SixScale

/-!
# A closed six-contact face in the fourteen-contact census

The extra tie of (14,0) is word 30 in the chamber coordinates of (13,13).
Both frame inequalities for that chamber use only nonnegative coefficients.
We therefore retain their proofs even when the extra slack vanishes.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

open Cone Interpolation
local notation "V" => EuclideanSpace ℝ (Fin 3)

def toFourteen : Place :=
  ⟨⟨![5,4,1,0,3,6,2], ![3,2,6,4,1,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

set_option maxHeartbeats 8000000 in
theorem extra_tie :
    Transport.mask toFourteen.σ toFourteen.d (insert 30 (retained 0 544339)) =
      unpack 16110624999 := by decide +kernel

theorem case14zero : Case 16110624999 := by
  intro σ d x hc he
  let y := Transport.switch toFourteen.σ toFourteen.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related toFourteen.σ toFourteen.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (insert 30 (retained 0 544339)) := by
    unfold y
    rwa [Transport.exact_switch_iff, extra_tie, Transport.exact_switch_iff]
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  have ht : ∀ t ∈ retained 0 544339, Slack.deficit y t = 0 :=
    fun t h => (hy t).mpr (Finset.mem_insert_of_mem h)
  exact ⟨_, (Transport.switch_related place13.σ place13.d y).length.trans
    (h₁.length.trans h₂.length), assemble checked0013.family place13 long13 short13
      anchor13 original13 merged13 cap ht⟩

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V}

theorem benchmark14zero (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 16110624999))) :
    normSum x < benchmark :=
  (case14zero.threshold σ d hc he).trans ((by norm_num : (9553 : ℝ) / 5000 <
    47767 / 25000).trans A4.benchmark_lower)

theorem benchmark14zero_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 16110624999))) :
    normSum x / maxSignedSum x < benchmark :=
  (case14zero.ratio σ d hx he).trans ((by norm_num : (9553 : ℝ) / 5000 <
    47767 / 25000).trans A4.benchmark_lower)

end QubitSettings.Seven.Census.Thirteen.SixContacts
