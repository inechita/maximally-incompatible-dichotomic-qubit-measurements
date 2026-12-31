import QubitMeasurements.Seven.A4Reduction

/-!
# Necessary scalar inequalities at the first open address

For every signed presentation of (13,6), a maximizing tuple would
satisfy the same scalar test. Minimize over the mixing parameter exactly.
The remaining task is to rule out the scalar domain with these bounds.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation

def Pass (a b T : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ (T ≤ a + b ∨ (T - a - b) ^ 2 ≤ 4 * a * b)

theorem eliminate_blend (a b T : ℝ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t) * a + t * b - t * (1 - t) * T) :
    Pass a b T := by
  have ha : 0 ≤ a := by simpa using h 0 (by simp)
  have hb : 0 ≤ b := by simpa using h 1 (by simp)
  refine ⟨ha, hb, or_iff_not_imp_left.mpr fun ht => ?_⟩
  have hp : 0 < T := by linarith
  let t := (T + a - b) / (2 * T)
  have hi : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · exact (div_le_iff₀ (by positivity : 0 < 2 * T)).mpr (by linarith)
  have hv : t * (2 * T) = T + a - b := div_mul_cancel₀ _ (by positivity)
  have eq : 4 * T * ((1 - t) * a + t * b - t * (1 - t) * T) =
      4 * a * b - (T - a - b) ^ 2 := by
    linear_combination (t * (2 * T) - (T + a - b)) * hv
  exact sub_nonneg.mp (eq ▸ mul_nonneg (by positivity) (h t hi) :
    0 ≤ 4 * a * b - (T - a - b) ^ 2)

def Parameters.Passes (s : Parameters) := Pass (s.margin 0) (s.margin 1) s.T

theorem Parameters.passes {s : Parameters} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s.margin t) :
    s.Passes := by
  apply eliminate_blend
  intro t ht
  convert h t ht using 1
  unfold margin
  ring

structure Conditions (x : Fin 7 → V3) : Prop where
  exactMask : Transport.Exact x (retained 1 606823)
  optimum : normSum x = R 7
  support : ∃ (w : Fin 5 → ℝ) (u : Fin 7 → V3) (p : ℝ),
    (∀ a, 0 < w a) ∧ Decomposition x w ∧ Stationary x u (w 1) p ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ testValue x (w 1) p t) ∧
    (params x (w 1) p).Domain ∧ (params x (w 1) p).Passes

theorem optimizer_literal {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) (ho : normSum x = R 7) :
    Conditions x := by
  obtain ⟨_,w,hw,hd,hm,hy,_⟩ := literal hc he
  have hg := geometry hc he (hw 1) hy hm
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨p,hp⟩ := stationarity hg hu hc he ho
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  have hb : 0 ≤ originalBudget x :=
    le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg _ _))
      (mul_nonneg (mul_nonneg (by norm_num) hg.positive.le)
        (div_nonneg (sq_nonneg _) hg.missing_pos.le))) (original_bound hu hc he hg)
  have dom := scalar_domain he hp hs hb
  have hmarg (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    coupled hc he hp (fun a => (hw a).le) hd ht
  exact ⟨he, ho, w, u, p, hw, hd, hp, hmarg, dom,
    Parameters.passes (fun t ht => scalar_test hs dom ht (hmarg t ht))⟩

theorem optimizer (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    ∃ τ b, Transport.mask τ b (retained 1 606823) = unpack 15036883175 ∧
      ∀ x : Fin 7 → V3, maxSignedSum x ≤ 1 → normSum x = R 7 →
        Transport.Exact x (Transport.mask σ d (unpack 15036883175)) →
        Conditions (Transport.switch τ b (Transport.switch σ d x)) := by
  obtain ⟨τ, b, hb⟩ := packet.binding (by decide +kernel)
  change Transport.mask τ b (retained 1 606823) = unpack 15036883175 at hb
  refine ⟨τ, b, hb, fun x hc ho he => ?_⟩
  apply optimizer_literal
  · rw [(Transport.switch_related τ b _).cap, (Transport.switch_related σ d _).cap]
    exact hc
  · rw [Transport.exact_switch_iff, hb, Transport.exact_switch_iff]
    exact he
  · rw [(Transport.switch_related τ b _).length, (Transport.switch_related σ d _).length]
    exact ho

/-- The remaining scalar obstruction has no vector or certificate hypotheses. -/
theorem necessary_parameters (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7)
    (he : Transport.Exact x (Transport.mask σ d (unpack 15036883175))) :
    ∃ s : Parameters, s.Domain ∧ s.Passes := by
  obtain ⟨_, _, _, hs⟩ := optimizer σ d
  obtain ⟨_, _, _, _, _, _, _, hdom, hp⟩ := (hs x hc ho he).support
  exact ⟨_, hdom, hp⟩

end

end QubitSettings.Seven.Census.Thirteen.A4
