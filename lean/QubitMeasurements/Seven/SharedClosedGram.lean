import QubitMeasurements.Seven.SharedPairTest

/-!
# Closed Gram identities for the opposite pair of missing corners

Keep the nine native factors from A5. Additional tight words may kill
individual coefficients. Only nonnegativity is needed for the two frame
bounds and the signed linear receipts.
-/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

structure ClosedExpansion (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop where
  tight : ∀ t ∈ local0289, Slack.deficit x t = 0
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand_closed (hc : maxSignedSum x ≤ 1)
    (ht : ∀ t ∈ local0289, Slack.deficit x t = 0) :
    ∃ w, ClosedExpansion x w := by
  have hf := ht
  rw [native0289] at hf
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0289.family place0289 hc hf
  have hx : Transport.switch place0289.σ place0289.d x = x := by
    funext i
    change (1 : ℤˣ) • x i = x i
    exact one_smul _ _
  rw [hx] at hs
  refine ⟨fun a => c (slot a) / 8,ht,fun a => div_nonneg (hp (slot a)) (by norm_num),?_⟩
  intro s
  rw [hs,← Equiv.sum_comp slot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rays]
  ring

theorem ClosedExpansion.hit (h : ClosedExpansion x w) {q : Fin 64} (hq : q ∈ local0289) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp (h.tight q hq)).symm

theorem ClosedExpansion.single_deficit (h : ClosedExpansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem ClosedExpansion.diff (h : ClosedExpansion x w) {i j : Fin 7} (hij : i ≠ j)
    (b : Fin 9 → ℤ) (hb : ∀ a, SixContacts.mixed (rays a) i j = b a) :
    inner ℝ (x i) (x j) = -∑ a, w a * (b a : ℝ) := by
  have hm : (∑ a, w a * (rays a 1 : ℝ)) - (∑ a, w a * (rays a (SixContacts.flip 1 i) : ℝ)) -
      (∑ a, w a * (rays a (SixContacts.flip 1 j) : ℝ)) +
      (∑ a, w a * (rays a (SixContacts.flip (SixContacts.flip 1 i) j) : ℝ)) =
        ∑ a, w a * (b a : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hb a]
    unfold SixContacts.mixed
    push_cast
    ring
  linarith only [hm,SixContacts.square_diff x hij,h.slack 1,h.slack (SixContacts.flip 1 i),
    h.slack (SixContacts.flip 1 j),h.slack (SixContacts.flip (SixContacts.flip 1 i) j)]

theorem ClosedExpansion.offdiag (h : ClosedExpansion x w) {i j : Fin 7} (hij : i ≠ j) :
    inner ℝ (x i) (x j) = -∑ a, w a * ((mixedTable a i j : ℤ) : ℝ) :=
  h.diff hij _ (factor_table i j hij)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16384 in
theorem ClosedExpansion.entries (h : ClosedExpansion x w) : Entries x w := by
  constructor
  case' g01 =>
    rw [h.diff (i := 0) (j := 1) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g02 =>
    rw [h.diff (i := 0) (j := 2) (by decide) ![0,0,1,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g03 =>
    rw [h.diff (i := 0) (j := 3) (by decide) ![0,0,-1,0,0,0,0,-1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g04 =>
    rw [h.diff (i := 0) (j := 4) (by decide) ![0,0,0,0,-1,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g05 =>
    rw [h.diff (i := 0) (j := 5) (by decide) ![0,0,0,0,1,0,0,1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g06 =>
    rw [h.diff (i := 0) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g12 =>
    rw [h.diff (i := 1) (j := 2) (by decide) ![-1,-1,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g13 =>
    rw [h.diff (i := 1) (j := 3) (by decide) ![0,1,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g14 =>
    rw [h.diff (i := 1) (j := 4) (by decide) ![1,0,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g15 =>
    rw [h.diff (i := 1) (j := 5) (by decide) ![0,0,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g16 =>
    rw [h.diff (i := 1) (j := 6) (by decide) ![0,0,0,0,0,0,0,0,1] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ))) = _
  case' g23 =>
    rw [h.diff (i := 2) (j := 3) (by decide) ![0,-1,-1,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((-1 : ℤ) : ℝ)) + w 2 * (((-1 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g24 =>
    rw [h.diff (i := 2) (j := 4) (by decide) ![-1,0,0,0,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((-1 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g25 =>
    rw [h.diff (i := 2) (j := 5) (by decide) ![0,0,0,0,0,-1,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g26 =>
    rw [h.diff (i := 2) (j := 6) (by decide) ![0,0,0,0,0,1,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((1 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g34 =>
    rw [h.diff (i := 3) (j := 4) (by decide) ![0,0,0,-1,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g35 =>
    rw [h.diff (i := 3) (j := 5) (by decide) ![0,0,0,0,0,0,-1,-1,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((-1 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g36 =>
    rw [h.diff (i := 3) (j := 6) (by decide) ![0,0,0,1,0,0,1,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g45 =>
    rw [h.diff (i := 4) (j := 5) (by decide) ![0,0,0,0,-1,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((-1 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g46 =>
    rw [h.diff (i := 4) (j := 6) (by decide) ![0,0,0,-1,0,0,0,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((-1 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  case' g56 =>
    rw [h.diff (i := 5) (j := 6) (by decide) ![0,0,0,0,0,-1,-1,0,0] (by decide +kernel),sum9]
    change -(w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((-1 : ℤ) : ℝ)) +
      w 6 * (((-1 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((0 : ℤ) : ℝ))) = _
  all_goals norm_num
  all_goals ring
theorem ClosedExpansion.total_trace (h : ClosedExpansion x w) : (∑ i, ‖x i‖^2) + mass w = 1 := by
  have ht := h.hit (q := 1) (by decide +kernel)
  have er : row x 1 = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + -x 6 := by
    have hs : Slack.word 1 = signs := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,signs,Units.smul_def]
    abel
  have e := h.entries
  rw [er] at ht
  simp only [norm_add_sq_real,inner_neg_right,norm_neg,inner_add_left,
    e.g01,e.g02,e.g03,e.g04,e.g05,e.g06,e.g12,e.g13,
    e.g14,e.g15,e.g16,e.g23,e.g24,e.g25,e.g26,
    e.g34,e.g35,e.g36,e.g45,e.g46,e.g56] at ht
  rw [SplitPair.sum7,mass,sum9]
  linarith only [ht]

theorem ClosedExpansion.quadratic_entry (h : ClosedExpansion x w)
    (l : List (SixContacts.Row 7)) (i j : Fin 7) :
    (entry l i j : ℝ) * inner ℝ (x i) (x j) =
      (if j = i then (entry l i i : ℝ) * ‖x i‖^2 else 0) -
      ∑ a, w a * (crossEntry l i j a : ℝ) := by
  by_cases he : j = i
  · subst j
    simp [crossEntry]
  rw [if_neg he,h.offdiag (Ne.symm he),zero_sub,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [crossEntry,if_neg he,Int.cast_mul]
  ring

theorem ClosedExpansion.cross_bound (h : ClosedExpansion x w) (l : List (SixContacts.Row 7)) :
    (∑ a, w a * (price l a : ℝ)) ≤ ∑ i, (entry l i i : ℝ) * ‖x i‖^2 := by
  have hp := entry_nonneg l x
  simp_rw [h.quadratic_entry,Finset.sum_sub_distrib] at hp
  rw [collect_price] at hp
  simpa using sub_nonneg.mp hp

theorem ClosedExpansion.receipt_bound (h : ClosedExpansion x w) {r : Receipt} (hr : r.Valid) :
    (∑ a, w a * (r.floor a : ℝ)) ≤ ∑ i, (r.ceiling i : ℝ) * ‖x i‖^2 := by
  refine le_trans ?_ ((h.cross_bound r.rows).trans ?_)
  · refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (h.pos a)
    exact_mod_cast hr.1 a
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.2 i

theorem ClosedExpansion.frame (h : ClosedExpansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * penalty w u ≤ originalBudget x := by
  have hf :
      (∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
        (∑ i, ‖x i‖^2) + ∑ i, correction w i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [hu.unit]
    · intro j _ hj
      simp [h.offdiag hj.symm,correction]
    · simp
  rw [frame_square hu,correction_square,correction_trace] at hf
  have he := error_nonneg x u
  rw [trace_free hu] at he
  have ht := h.total_trace
  unfold mass at ht
  unfold originalBudget
  linarith only [he,ht,hf]

theorem ClosedExpansion.loss (h : ClosedExpansion x w) {r : ℝ} (hr : 0 ≤ r)
    (hd : r ≤ charge w) (hm : Floor w r) : 2 / 3 * r ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨s,t,v,hs,ht,hv,h1,h6,h7,he⟩ := distribute (h.pos 1) (h.pos 6) (h.pos 7) hr hd
  have hb := h.frame hu
  rw [penalty,sum9] at hb
  have bn (a : Fin 9) {z : ℝ} (h : 0 ≤ z) := mul_nonneg h (sq_nonneg ‖combination u a‖)
  have h3 : t+v ≤ w 3 := by linarith only [hm.m3,he,hs]
  have h4 : t+v ≤ w 4 := by linarith only [hm.m4,he,hs]
  have h2 : s ≤ w 2 := by linarith only [hm.m2,he,ht,hv]
  have h8 : s ≤ w 8 := by linarith only [hm.m8,he,ht,hv]
  linarith only [hb,he,
    mul_le_mul_of_nonneg_left (triple_cost hu 1 2 8 6 (-1) (by decide +kernel) (by decide)) hs,
    mul_le_mul_of_nonneg_left (triple_cost hu 4 6 3 0 1 (by decide +kernel) (by decide)) ht,
    mul_le_mul_of_nonneg_left (triple_cost hu 3 7 4 6 1 (by decide +kernel) (by decide)) hv,
    bn 0 (h.pos 0),bn 1 (sub_nonneg.mpr h1),bn 2 (sub_nonneg.mpr h2),
    bn 3 (sub_nonneg.mpr h3),bn 4 (sub_nonneg.mpr h4),bn 5 (h.pos 5),
    bn 6 (sub_nonneg.mpr h6),bn 7 (sub_nonneg.mpr h7),bn 8 (sub_nonneg.mpr h8)]

theorem ClosedExpansion.score (h : ClosedExpansion x w) {r : ℝ} (hr : 0 ≤ r) (hd : r ≤ charge w) (hm : Floor w r)
    (he : 13053 * mass w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * r) :
    normSum x < benchmark := by
  have hb := h.loss hr hd hm
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs,hr]

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
