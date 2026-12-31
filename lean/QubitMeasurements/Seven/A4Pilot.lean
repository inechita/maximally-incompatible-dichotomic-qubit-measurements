import QubitMeasurements.Seven.A4Merged

/-!
# The missing sign at (13,6), K15036883175

The three tight replacements determine the common inner product. The
positive coefficient of the only ray meeting both marked coordinates
is exactly its negative. This is a necessary condition on tuples, with
no stationarity or optimality hypothesis.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

open Cone Interpolation
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Signs" => Fin 6 → ℤˣ

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def tight : List (Fin 64) := [33, 35, 47, 48, 49, 51, 56, 58, 59, 62, 63]

theorem contact_table : ∀ t : Fin 64,
    t ∈ retained 1 606823 ↔ t ∈ 7 :: 15 :: tight := by decide +kernel

theorem restricted_table : ∀ t : Fin 64,
    (t ∈ retained 1 606823 ∧ ∃ s : Signs, liftWord s = t) ↔ t ∈ tight := by decide +kernel

theorem restricted_exact {x : Fin 7 → V3} (he : Transport.Exact x (retained 1 606823))
    (s : Signs) : 1 - ‖∑ i, s i • merged x i‖ ^ 2 = 0 ↔ liftWord s ∈ tight := by
  rw [merged_slack, he, ← restricted_table]
  exact ⟨fun h => ⟨h, s, rfl⟩, And.left⟩

noncomputable def rest (x : Fin 7 → V3) : V3 := -x 6 + -x 5 + -x 4 + x 2

def flip (a b : ℤˣ) : Signs := ![a, b, 1, 1, 1, 1]

theorem replacement (x : Fin 7 → V3) (a b : ℤˣ) :
    a • (x 0 - x 1) + b • x 3 + rest x = ∑ i, flip a b i • merged x i := by
  simp [flip, merged, rest, Fin.sum_univ_succ]
  abel

theorem polarize (y d c : V3) (k : ℝ)
    (h : 1 - ‖y + d + c‖ ^ 2 = 8 * k)
    (p : 1 - ‖-y + d + c‖ ^ 2 = 0)
    (q : 1 - ‖y + -d + c‖ ^ 2 = 0)
    (r : 1 - ‖-y + -d + c‖ ^ 2 = 0) :
    inner ℝ y d = -k ∧ inner ℝ y c = -k ∧ inner ℝ d c = -k := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm y d, real_inner_comm y c, real_inner_comm d c] at h p q r
  exact ⟨by linarith, by linarith, by linarith⟩

theorem missing {x : Fin 7 → V3} {w : Fin 5 → ℝ} (h : Decomposition x w) :
    1 - ‖(x 0 - x 1) + x 3 + rest x‖ ^ 2 = 8 * w 1 := by
  have e := h (flip 1 1)
  have v : quad (flip 1 1) = ![0, 8, 0, 0, 0] := by decide +kernel
  rw [← replacement, one_smul, one_smul, v] at e
  rw [e]
  simp [Fin.sum_univ_succ]
  ring

def Necessary (x : Fin 7 → V3) : Prop :=
  (∀ s : Signs, 1 - ‖∑ i, s i • merged x i‖ ^ 2 = 0 ↔ liftWord s ∈ tight) ∧
  ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ Decomposition x w ∧
    1 - ‖(x 0 - x 1) + x 3 + rest x‖ ^ 2 = 8 * w 1 ∧
    inner ℝ (x 0 - x 1) (x 3) = -w 1 ∧ inner ℝ (x 0 - x 1) (rest x) = -w 1 ∧
    inner ℝ (x 3) (rest x) = -w 1

theorem literal {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) : Necessary x := by
  obtain ⟨w, hw, h⟩ := project hc he
  refine ⟨restricted_exact he, w, hw, h, missing h, polarize _ _ _ _ (missing h) ?_ ?_ ?_⟩
  · have p := (restricted_exact he (flip (-1) 1)).mpr (by decide +kernel)
    rw [← replacement] at p
    simpa [Units.smul_def] using p
  · have q := (restricted_exact he (flip 1 (-1))).mpr (by decide +kernel)
    rw [← replacement] at q
    simpa [Units.smul_def] using q
  · have r := (restricted_exact he (flip (-1) (-1))).mpr (by decide +kernel)
    rw [← replacement] at r
    simpa [Units.smul_def] using r

/-- Fix the transport before the tuple, for every signed presentation of the key. -/
theorem pilot (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    ∃ τ b, Transport.mask τ b (retained 1 606823) = unpack 15036883175 ∧
      ∀ x : Fin 7 → V3, maxSignedSum x ≤ 1 →
        Transport.Exact x (Transport.mask σ d (unpack 15036883175)) →
        Necessary (Transport.switch τ b (Transport.switch σ d x)) := by
  obtain ⟨τ, b, hb⟩ := packet.binding (by decide +kernel)
  change Transport.mask τ b (retained 1 606823) = unpack 15036883175 at hb
  refine ⟨τ, b, hb, fun x hc he => ?_⟩
  apply literal
  · rw [(Transport.switch_related τ b _).cap, (Transport.switch_related σ d _).cap]
    exact hc
  · rw [Transport.exact_switch_iff, hb, Transport.exact_switch_iff]
    exact he

end QubitSettings.Seven.Census.Thirteen.A4
