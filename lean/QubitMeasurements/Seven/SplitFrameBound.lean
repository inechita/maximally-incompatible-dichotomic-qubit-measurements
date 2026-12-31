import QubitMeasurements.Seven.SplitFramePayment

/-! Use each of the six main weights once to cover the three charged terms simultaneously. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


open MarkedPair (scaled ax body axSq bodySq scalar_strict length_bound)

theorem Expansion.allocate (h : Expansion x w) (hr : Rich w)
    {u : Fin 7 → V3} (hu : Directions x u) :
    441 * charge w ≤ 250 * penalty w (scaled u) := by
  have h1 := mul_le_mul_of_nonneg_left (Payment.bound pay1_valid hu) (h.pos 1)
  have h6 := mul_le_mul_of_nonneg_left (Payment.bound pay6_valid hu) (h.pos 6)
  have h7 := mul_le_mul_of_nonneg_left (Payment.bound pay7_valid hu) (h.pos 7)
  unfold mainCost cost at h1 h6 h7
  have hq (i : Fin 9) {c : ℝ} (e : c * charge w ≤ 25 * w i) :=
    mul_le_mul_of_nonneg_right e (sq_nonneg ‖combination (scaled u) i‖)
  have hp : 441 * charge w ≤ 250 * penalty w (scaled u) := by
    rw [penalty,sum9]
    have e0 := hq 0 hr.g0
    have e2 := hq 2 hr.g2
    have e3 := hq 3 hr.g3
    have e4 := hq 4 hr.g4
    have e5 := hq 5 hr.g5
    have e8 := hq 8 hr.g8
    unfold charge at e0 e2 e3 e4 e5 e8 ⊢
    linarith only [h1,h6,h7,e0,e2,e3,e4,e5,e8]
  exact hp

theorem Expansion.ordered_score (h : Expansion x w) (ho : charge w ≤ other w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hd : 0 < charge w := add_pos (add_pos (h.strict 1) (h.strict 6)) (h.strict 7)
  have hs := scalar_strict h.parts h.bodies hd (h.weighted hu) (h.allocate (h.rich ha ho) hu)
  have hp : 0 < benchmark := by unfold benchmark; positivity
  have hle := pow_le_pow_left₀ hp.le ha 2
  have hlt := mul_lt_mul_of_pos_left hs (pow_pos hp 2)
  linarith only [length_bound x,hle,hlt]

def exchange : Place :=
  ⟨⟨![1,0,5,4,3,2,6], ![1,0,5,4,3,2,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,-1,-1,-1,-1,1]⟩

def reverseSlots : Equiv.Perm (Fin 9) :=
  ⟨![7,4,6,3,1,5,2,0,8], ![7,4,6,3,1,5,2,0,8],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def moved (s : Fin 7 → ℤˣ) : Fin 7 → ℤˣ :=
  fun j => s (exchange.σ.symm j) * exchange.d (exchange.σ.symm j)

theorem exchange_mask :
    Transport.mask exchange.σ exchange.d local0133 = local0133 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem exchange_rays : ∀ (s : Fin 7 → ℤˣ) (i : Fin 9),
    rays (reverseSlots i) (moved s) = rays i s := by decide +kernel

theorem Expansion.exchanged (h : Expansion x w) :
    Expansion (Transport.switch exchange.σ exchange.d x) (w ∘ reverseSlots) := by
  have hc := h.toInput.cap
  have ht := h.toInput.pattern
  refine ⟨⟨?_,?_⟩, fun i => h.pos (reverseSlots i),?_⟩
  · rwa [(Transport.switch_related exchange.σ exchange.d x).cap]
  · rwa [Transport.exact_switch_iff, exchange_mask]
  intro s
  have he : (∑ i, s i • Transport.switch exchange.σ exchange.d x i) =
      ∑ j, moved s j • x j := by
    rw [← Equiv.sum_comp exchange.σ (fun j => moved s j • x j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [moved,exchange.σ.symm_apply_apply,Transport.switch,mul_smul]
  rw [he,h.slack,← Equiv.sum_comp reverseSlots]
  simp only [exchange_rays,Function.comp_apply]

theorem Expansion.strict_score (h : Expansion x w) : normSum x < benchmark := by
  rcases le_total (charge w) (other w) with ho|ho
  · exact h.ordered_score ho
  have hr : charge (w ∘ reverseSlots) ≤ other (w ∘ reverseSlots) := by
    change w 4 + w 2 + w 0 ≤ w 7 + w 6 + w 1
    unfold other charge at ho
    linarith only [ho]
  have hs := h.exchanged.ordered_score hr
  rwa [(Transport.switch_related exchange.σ exchange.d x).length] at hs

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 :=
  h.strict_score.trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
