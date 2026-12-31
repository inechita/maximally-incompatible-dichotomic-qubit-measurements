import QubitMeasurements.Seven.CubeWinnerSigned

/-! Homogeneous statement with the true maximum, allowing additional maximizers of the signed sum until equality. The zero tuple is excluded only from the ratio statements. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open Rectangle (normalize normalize_spec)

def MaxOn (x : Fin 7 → V3) (S : Finset (Fin 64)) : Prop :=
  ∀ t ∈ S, ‖row x t‖ = maxSignedSum x

def maximizers (x : Fin 7 → V3) : Finset (Fin 64) :=
  Finset.univ.filter fun t => ‖row x t‖ = maxSignedSum x

theorem all_maximizers (x : Fin 7 → V3) : AtMax x (maximizers x) := by
  intro t
  unfold maximizers
  exact ⟨fun ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩,
    fun ht => (Finset.mem_filter.mp ht).2⟩

theorem normalize_on (hx : x ≠ 0) {S : Finset (Fin 64)} (hm : MaxOn x S) :
    maxSignedSum (normalize x) ≤ 1 ∧ TightOn (normalize x) S ∧
    normSum (normalize x) = normSum x / maxSignedSum x := by
  obtain ⟨hc,he,hl⟩ := normalize_spec hx (all_maximizers x)
  exact ⟨hc,fun t ht => (he t).mpr ((all_maximizers x t).mp (hm t ht)),hl⟩

theorem rescale_back (hx : x ≠ 0) (i : Fin 7) :
    maxSignedSum x • normalize x i = x i := by
  change maxSignedSum x • ((maxSignedSum x)⁻¹ • x i) = x i
  rw [smul_smul,mul_inv_cancel₀ (cap_pos hx).ne',one_smul]

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem ratio_upper (hx : x ≠ 0)
    (hm : MaxOn x (Transport.mask σ d (unpack 615305063778353427))) :
    normSum x / maxSignedSum x ≤ benchmark := by
  obtain ⟨hc,ht,hl⟩ := normalize_on hx hm
  exact hl.symm.trans_le (signed_upper σ d hc ht)

theorem ratio_equality (hx : x ≠ 0)
    (hm : MaxOn x (Transport.mask σ d (unpack 615305063778353427))) :
    normSum x / maxSignedSum x = benchmark ↔ Rotated (normalize x) witness := by
  obtain ⟨hc,ht,hl⟩ := normalize_on hx hm
  rw [← hl]
  exact signed_equality σ d hc ht

theorem ratio_exact (hx : x ≠ 0)
    (hm : MaxOn x (Transport.mask σ d (unpack key))) (he : normSum x / maxSignedSum x = benchmark) :
    AtMax x (Transport.mask σ d (unpack key)) := by
  obtain ⟨hc,ht,hl⟩ := normalize_on hx hm
  have hs := signed_exact σ d hc ht (hl.trans he)
  have hf := (normalize_spec hx (all_maximizers x)).2.1
  exact fun i => (all_maximizers x i).trans ((hf i).symm.trans (hs i))

theorem ratio_strict (hx : x ≠ 0) (hm : MaxOn x (Transport.mask σ d (unpack key)))
    (h : ¬ Rotated (normalize x) witness) : normSum x / maxSignedSum x < R 7 :=
  (lt_of_le_of_ne (ratio_upper σ d hx hm)
    (fun e => h ((ratio_equality σ d hx hm).mp e))).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.CubeWinner
