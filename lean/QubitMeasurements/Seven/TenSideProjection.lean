import QubitMeasurements.Seven.TenSideDomain
import QubitMeasurements.Seven.TenSideScalar

/-! Directional lower bounds for two possible marked flips, including nontight ones. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
open Thirteen
open Thirteen.A4

noncomputable section

variable {S : Finset (Fin 64)}

open Thirteen.Twin (image)

variable {x u : Fin 7 → V3} {v : Fin 6 → V3} {k : ℝ}

/-- False selects −x₄, true selects x₂. -/
def fullMark (t : Bool) : Fin 7 → ℤ :=
  if t then ![0,1,-1,-1,0,0,0] else ![0,1,0,-1,1,0,0]
def shortMark (t : Bool) : Fin 6 → ℤ :=
  if t then ![-1,-1,0,0,0,-1] else ![-1,-1,0,0,-1,0]
def slot (t : Bool) : Fin 6 := if t then 5 else 4
def selectDir (u : Fin 7 → V3) (t : Bool) : V3 := if t then u 2 else -u 4

theorem below (x : Fin 7 → V3) (t : Bool) :
    leastLength x ≤ ‖merged x (slot t)‖ := by
  cases t <;> simp [slot,merged,leastLength]

/-- A nontight turn gives a lower bound with exactly this sign. -/
theorem weak_turn (hc : maxSignedSum x ≤ 1) (i : Fin 6) :
    ‖omitted x - (2 : ℝ) • merged x i‖ ^ 2 ≤ 1 := by
  have ha : (∑ j, (1 : Fin 6 → ℤˣ) j • merged x j) = omitted x := by
    simp [merged,omitted,rest,Fin.sum_univ_succ]
    abel
  have hb : 0 ≤ Slack.deficit x (liftWord (A4.turn 1 i)) := by
    let s := Slack.word (liftWord (A4.turn 1 i))
    have hh := maxSignedSum_le_iff.mp hc s
    change 0 ≤ 1 - ‖∑ j, s j • x j‖ ^ 2
    nlinarith only [hh,norm_nonneg (∑ j, s j • x j)]
  rw [← merged_slack,turn_sum,ha,Pi.one_apply,one_smul,two_smul] at hb
  rw [two_smul]
  exact sub_nonneg.mp hb

theorem weak_projection (hc : maxSignedSum x ≤ 1) (hg : Geometry x k)
    {i : Fin 6} {w : V3} (hp : 0 < ‖merged x i‖)
    (hz : merged x i = ‖merged x i‖ • w) :
    charge k ‖merged x i‖ ≤ inner ℝ w (omitted x) := by
  have ht := weak_turn hc i
  have he : inner ℝ (merged x i) (omitted x) =
      ‖merged x i‖ * inner ℝ w (omitted x) := by
    rw [← real_inner_smul_left, ← hz]
  rw [norm_sub_sq_real,hg.missing_sq,real_inner_smul_right,real_inner_comm,he,
    norm_smul,mul_pow] at ht
  norm_num at ht
  apply le_of_mul_le_mul_left _ hp
  rw [charge,mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [ht]

theorem shared_charge (hc : maxSignedSum x ≤ 1) (hg : Geometry x k)
    (hp : 0 < leastLength x) (t : Bool) {w : V3}
    (hz : merged x (slot t) = ‖merged x (slot t)‖ • w) :
    charge k (leastLength x) ≤ inner ℝ w (omitted x) := by
  have h := below x t
  apply le_trans _ (weak_projection hc hg (hp.trans_le h) hz)
  exact sub_le_sub h (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hg.positive.le) hp h)

theorem projected_sq {m : V3} {a : ℝ} (hg : Geometry x k)
    (h : a ≤ inner ℝ (-m) (omitted x)) :
    max a 0 ^ 2 / (1 - 8 * k) ≤ ‖m‖ ^ 2 := by
  have hu := h.trans (real_inner_le_norm _ _)
  rw [norm_neg] at hu
  rw [div_le_iff₀ hg.missing_pos, ← hg.missing_sq, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le hu (by positivity)) 2

theorem full_projection (hc : maxSignedSum x ≤ 1) (he : Rows x S)
    (hg : Geometry x k) (hp : 0 < leastLength x)
    (hu : Directions x u) (p : ℝ) (t : Bool) :
    price7 (actual x k p) ≤ ‖image (fullMark t) u‖ ^ 2 := by
  have h1 : ‖omitted x - (2 : ℝ) • (-x 1)‖ ^ 2 = 1 := by
    rw [show omitted x - (2 : ℝ) • (-x 1) = center x + x 3 by
      unfold omitted center; rw [two_smul]; abel]
    exact (corners he).1
  have hn : -x 1 = ‖-x 1‖ • (-u 1) := by rw [norm_neg,smul_neg,← hu.along]
  have hi := tight_projection hg hn h1
  rw [norm_neg] at hi
  have hj := tight_projection hg (hu.along 3) (tightD he)
  have hslot : merged x (slot t) = ‖merged x (slot t)‖ • selectDir u t := by
    cases t
    · simp [merged,slot,selectDir,smul_neg,← hu.along]
    · simpa [merged,slot,selectDir] using hu.along 2
  have hm := shared_charge hc hg hp t hslot
  have e : -image (fullMark t) u = -u 1 + u 3 + selectDir u t := by
    cases t <;> simp [fullMark,selectDir,image,Fin.sum_univ_succ] <;> abel
  apply projected_sq (a := (actual x k p).projection7) hg
  rw [e,inner_add_left,inner_add_left,hi,hj]
  exact add_le_add le_rfl hm

theorem short_projection (hc : maxSignedSum x ≤ 1) (hg : Geometry x k)
    (hp : 0 < leastLength x) (hv : Directions (merged x) v) (p : ℝ) (t : Bool) :
    price6 (actual x k p) ≤ ‖image (shortMark t) v‖ ^ 2 := by
  have hi := weak_projection hc hg (i := 0) hg.g_pos (hv.along 0)
  have hj := weak_projection hc hg (i := 1) hg.d_pos (hv.along 1)
  have hm := shared_charge hc hg hp t (hv.along (slot t))
  have e : -image (shortMark t) v = v 0 + v 1 + v (slot t) := by
    cases t <;> simp [shortMark,slot,image,Fin.sum_univ_succ] <;> abel
  apply projected_sq (a := (actual x k p).projection6) hg
  rw [e,inner_add_left,inner_add_left]
  apply le_trans _ (add_le_add (add_le_add hi hj) hm)
  change (‖x 0 - x 1‖ + ‖x 3‖) * (1 - 2 * k / (‖x 0 - x 1‖ * ‖x 3‖)) + charge k (leastLength x) ≤
    charge k ‖x 0 - x 1‖ + charge k ‖x 3‖ + charge k (leastLength x)
  apply le_of_eq
  have h0 := hg.g_pos
  have h3 := hg.d_pos
  unfold charge
  field_simp
  ring

end

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
