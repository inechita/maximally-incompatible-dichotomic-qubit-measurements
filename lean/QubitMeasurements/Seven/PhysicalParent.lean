import QubitMeasurements.Seven.PhysicalEffects

/-! The cube parent in the actual fair-noise matrix model. -/
noncomputable section
namespace QubitSettings.Seven.Physical

open Companion (V Sign pauli sharp dir)
local notation "Word" => Sign 7

theorem coordinates (η : ℝ) (a : Fin 7 → ℝ) (u : Fin 7 → V) :
    Bloch.Compatible η a u ↔
    Companion.Compatible (Companion.noisy 1 η (fun i => (a i, u i))) := by
  constructor
  · rintro ⟨p,v,hp,hs,hz,hm⟩
    refine ⟨fun s => (p s,v s),hp,Prod.ext ?_ ?_,fun i => Prod.ext ?_ ?_⟩
    · simpa only [Prod.fst_sum,Companion.ident] using hs
    · simpa only [Prod.snd_sum,Companion.ident] using hz
    · simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,Companion.bit,Companion.noisy,
        Pi.one_apply,mul_one] using (hm i).1
    · simpa only [Prod.snd_sum,Prod.smul_snd,Companion.noisy,Pi.one_apply,mul_one,
        Companion.bit,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ] using (hm i).2
  · rintro ⟨J,hp,hs,hm⟩
    refine ⟨fun s => (J s).1, fun s => (J s).2,hp,?_,?_,fun i => ⟨?_,?_⟩⟩
    · simpa only [Prod.fst_sum,Companion.ident] using congrArg Prod.fst hs
    · simpa only [Prod.snd_sum,Companion.ident] using congrArg Prod.snd hs
    · simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,Companion.bit,Companion.noisy,
        Pi.one_apply,mul_one] using congrArg Prod.fst (hm i)
    · simpa only [Prod.snd_sum,Prod.smul_snd,Companion.noisy,Pi.one_apply,mul_one,
        Companion.bit,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ] using congrArg Prod.snd (hm i)

theorem valid_tests {u : Fin 7 → V} (hu : ∀ i, ‖u i‖ = 1) : Valid (tests u) := by
  rw [valid_iff,tests,difference_positive]
  intro i
  rw [Function.comp_apply, Companion.pauli_binary]
  simp [Companion.Binary,sharp,hu]

theorem admitted_tests (u : Fin 7 → V) :
    admitted (tests u) =
      {η : ℝ | η ∈ Set.Icc (0 : ℝ) 1 ∧ Bloch.Compatible η 0 u} := by
  rw [admitted_eq,tests,difference_positive,Companion.operational_pauli]
  ext η
  simp only [Companion.visibilities, Set.mem_ofPred_eq, Companion.ray, Pi.one_apply,
    mul_one,Set.mem_Icc,coordinates]
  constructor
  · exact fun h => ⟨⟨h.1.1,h.1.2 0⟩,h.2⟩
  · exact fun h => ⟨⟨h.1.1,fun _ => h.1.2⟩,h.2⟩

/-- The sharp axes and body diagonals have this exact visibility,
independently of whether a worse tuple exists. -/
theorem cube_maximum : IsGreatest (admitted (tests (dir ∘ witness))) (3 / (4 + √3)) := by
  rw [admitted_tests]
  exact Parent.cube_visibility

theorem cube_visibility : visibility (tests (dir ∘ witness)) = 3 / (4 + √3) :=
  cube_maximum.csSup_eq

theorem universal_upper : gamma ≤ 3 / (4 + √3) :=
  minimum.2 ⟨_,valid_tests Bloch.cube_sharp.1,cube_visibility⟩

theorem gamma_iff_value :
    gamma = 3 / (4 + √3) ↔ R 7 = 4 / 3 + 1 / √3 := by
  rw [reciprocal, ← benchmark_eq, show 3 / (4 + √3) = benchmark⁻¹ by rw [benchmark,inv_div]]
  exact inv_inj

theorem gamma_iff_sixteen :
    gamma = 3 / (4 + √3) ↔ ∃ x : Fin 7 → V, maxSignedSum x = 1 ∧
      normSum x = R 7 ∧ (Census.ContactRank.contacts x).card = 16 :=
  gamma_iff_value.trans Census.Deletion.value_iff_sixteen

theorem gamma_iff_middle :
    gamma = 3 / (4 + √3) ↔
      ∀ (a : Fin 11) (m : ℕ), Census.Deletion.Middle a m →
        Census.ContactRank.Realized (Census.Deletion.kept a m) →
        ∀ x : Fin 7 → V, maxSignedSum x = 1 → Transport.Exact x (Census.Deletion.kept a m) →
          normSum x ≤ benchmark :=
  gamma_iff_value.trans Census.Deletion.value_iff_middle

end QubitSettings.Seven.Physical
