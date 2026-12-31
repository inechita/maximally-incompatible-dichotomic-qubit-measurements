import QubitMeasurements.Seven.Zero13Results

/-!
# Merging the exceptional pair at (13,6)

In literal coordinates A and B are the first two columns. Restricting
the eleven certified slack rays to opposite signs on A and B leaves
four zero rays, two repeated pairs and three singletons. This proves
the six-column slack identity on all signs for this chamber without
a second cone computation.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

open Cone Interpolation
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Signs" => Fin 6 → ℤˣ

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def packet : Packet := ⟨15036883175, 1, 606823, _, recipe0006, checked0006⟩

noncomputable def merged (x : Fin 7 → V3) : Fin 6 → V3 :=
  ![x 0 - x 1, x 3, -x 6, -x 5, -x 4, x 2]

def splitSigns (s : Signs) : Fin 7 → ℤˣ := ![s 0, -s 0, s 5, s 1, -s 4, -s 3, -s 2]

def liftWord (s : Signs) : Fin 64 := Transport.encode (splitSigns s)

theorem merged_slack (x : Fin 7 → V3) (s : Signs) :
    1 - ‖∑ i, s i • merged x i‖ ^ 2 = Slack.deficit x (liftWord s) := by
  have hs : (∑ i, splitSigns s i • x i) = ∑ i, s i • merged x i := by
    simp [splitSigns, merged, Fin.sum_univ_succ, Units.smul_def, smul_sub]
    abel
  rw [← hs]
  unfold Slack.deficit liftWord
  simp only [Transport.word_encode, mul_smul, ← Finset.smul_sum, norm_units_zsmul]

def normals : Fin 5 → Fin 6 → ℤ :=
  ![![1, 0, -1, 0, 0, 1], ![1, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 1, -1],
    ![1, 0, 0, -1, 1, 0], ![0, 1, -1, 1, 0, 0]]

def quad (s : Signs) (i : Fin 5) : ℤ := (∑ j, normals i j * (s j : ℤ)) ^ 2 - 1

theorem short_normals : ∀ i, (∑ j, normals i j ^ 2) = 3 := by decide +kernel

def repeatForms (v : Fin 5 → ℤ) : Fin 11 → ℤ :=
  ![v 0, 0, v 1, v 2, v 3, v 4, v 3, v 0, 0, 0, 0]

theorem project_table : ∀ (s : Signs) (i : Fin 11),
    8 * (Thirteen.digit (checked0006.family.slack i) (liftWord s) : ℤ) =
      repeatForms (quad s) i := by decide +kernel

noncomputable def weights (c : Fin 11 → ℝ) : Fin 5 → ℝ :=
  ![(c 0 + c 7) / 8, c 2 / 8, c 3 / 8, (c 4 + c 6) / 8, c 5 / 8]

theorem sum_weights (c : Fin 11 → ℝ) (v : Fin 5 → ℤ) :
    ∑ i, c i * (repeatForms v i : ℝ) / 8 = ∑ j, weights c j * (v j : ℝ) := by
  simp [repeatForms, weights, Fin.sum_univ_succ]
  ring

theorem weights_pos {c : Fin 11 → ℝ} (h : ∀ i, 0 < c i) (j : Fin 5) : 0 < weights c j := by
  fin_cases j <;> simp [weights] <;> first | exact h _ | exact add_pos (h _) (h _)

def Decomposition (x : Fin 7 → V3) (w : Fin 5 → ℝ) : Prop :=
  ∀ s : Signs, 1 - ‖∑ i, s i • merged x i‖ ^ 2 = ∑ j, w j * (quad s j : ℝ)

theorem project {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) :
    ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ Decomposition x w := by
  let f := checked0006.family
  obtain ⟨c, hp, hg⟩ := f.gram hc he
  have hh : ∀ i, 0 < c (f.points i) :=
    fun i => hp _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨weights (fun i => c (f.points i)), weights_pos hh, fun s => ?_⟩
  rw [merged_slack, hg.slack, Family.family, Finset.sum_image f.injective.injOn, ← sum_weights]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 8 * (Thirteen.digit (f.slack i) (liftWord s) : ℝ) =
      (repeatForms (quad s) i : ℝ) := by exact_mod_cast project_table s i
  rw [← h]
  simp only [Family.points, point]
  ring

end QubitSettings.Seven.Census.Thirteen.A4
