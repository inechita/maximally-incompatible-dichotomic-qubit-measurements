import QubitMeasurements.Seven.TenHexHinge

/-!
# Mask 748: angular separation

The chord and two free prices bound the signed second payment. The
balance identity then squeezes the left merged length from above.
A different consequence of the same seven-column variance budget
forces this length above the cut. No square-root branch is selected.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.A4
set_option maxHeartbeats 2400000

variable {L : ℝ}

/-- Three supporting planes of the *same* variance ball. -/
theorem Window.supports {b : Frame L} (w : Window b) (hl : benchmark ≤ L) :
    b.marked.cost + 9/5*b.right.α < 29/20 ∧
    (b.a ≤ 3/20 → 38/100 < b.left.cost) ∧
    (b.a ≤ 11/50 → 31/100 < b.left.cost) := by
  have hh := benchmark_lower.trans_le hl
  have cap := w.total
  have hs := b.score
  unfold Pair.cost at hs ⊢
  have hL := pow_lt_pow_left₀ hh (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  refine ⟨?_,?_,?_⟩
  · linarith only [hh,hL,hs,cap,sq_nonneg (b.a-208/1000),
      sq_nonneg (b.left.α-208/1000),sq_nonneg (b.left.β-208/1000),
      sq_nonneg (b.marked.α-328/1000),sq_nonneg (b.marked.β-328/1000),
      sq_nonneg (b.right.α-424/1000),sq_nonneg (b.right.β-208/1000)]
  · intro ha
    linarith only [hh,hL,hs,cap,ha,sq_nonneg (b.a-15/100),
      sq_nonneg (b.left.α-19/100),sq_nonneg (b.left.β-19/100),
      sq_nonneg (b.marked.α-345/1000),sq_nonneg (b.marked.β-345/1000),
      sq_nonneg (b.right.α-345/1000),sq_nonneg (b.right.β-345/1000)]
  · intro ha
    linarith only [hh,hL,hs,cap,ha,sq_nonneg (b.a-22/100),
      sq_nonneg (b.left.α-155/1000),sq_nonneg (b.left.β-155/1000),
      sq_nonneg (b.marked.α-345/1000),sq_nonneg (b.marked.β-345/1000),
      sq_nonneg (b.right.α-345/1000),sq_nonneg (b.right.β-345/1000)]

theorem rise_cut {g a t : ℝ} (hg : 0 < g) (ha : 0 < a) (ht : 0 < t)
    (hu : g^2 ≤ t^2+2*a*t) : rise a g ^ 2 ≤ t^2 := by
  refine pow_le_pow_left₀ (rise_pos a hg).le ?_ 2
  have hp := rise_pos a hg
  apply le_of_mul_le_mul_left _ (show 0 < rise a g + t + 2*a by positivity)
  linarith only [hu,rise_eq a g]

theorem Window.above_cut {b : Frame L} (w : Window b) (hl : benchmark ≤ L)
    (hr : b.left.v = 0) : 5/19 < b.g := by
  by_contra! hg
  have hg₂ := pow_le_pow_left₀ b.left.gpos.le hg 2
  have hp := rise_pos b.a b.left.gpos
  have hu := mul_le_mul_of_nonneg_left (b.left.height_cap b.apos.le) hp.le
  have hv := b.left.regular b.apos.le hr
  unfold Pair.gain at hv
  have hx := rise_eq b.a b.g
  rcases le_total b.a (3/20) with ha | ha
  · have ht := (w.supports hl).2.1 ha
    linarith only [hu,hv,hg₂,hx,mul_pos b.apos hp,
      pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)]
  rcases le_total b.a (11/50) with hb | hb
  · have ht := (w.supports hl).2.2 hb
    linarith only [hu,hv,hg₂,
      rise_cut b.left.gpos b.apos (show (0:ℝ) < 154/1000 by norm_num) (by linarith only [hg₂,ha]),
      pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)]
  · have ht := w.left.2.2.1
    linarith only [hu,hv,hg₂,
      rise_cut b.left.gpos b.apos (show (0:ℝ) < 124/1000 by norm_num) (by linarith only [hg₂,hb]),
      pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)]

theorem chord_bound {f r ξ s : ℝ} (hf : 0 < f) (he : f < ξ)
    (hf' : f < 4/5) (hr : 0 < r) (hr' : r < 47/100)
    (hm : f+9/5*r < 29/20) (hs : 2*s ≤ ξ^2)
    (hc : (ξ-f)^2 = r^2*(ξ^2-2*ξ*f+2*s)) :
    ξ < 2*f ∧ s < 3/5 := by
  have hu : f+109/50*r^2 < 109/100 := by
    rcases le_total r (36/100) with hl|hl
    · linarith only [hf',pow_le_pow_left₀ hr.le hl 2]
    · linarith only [hm,hr',mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr'.le)]
  have hp : 1/2 < 1-2*r^2 := by
    linarith only [pow_le_pow_left₀ hr.le hr'.le 2]
  have ht : (1-2*r^2)*ξ ≤ f := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith only [hc,mul_le_mul_of_nonneg_left hs (sq_nonneg r)]
  have hx : ξ < 109/100 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-2*r^2 by linarith only [hp])
    linarith only [ht,hu]
  exact ⟨by linarith only [ht,mul_lt_mul_of_pos_right hp (hf.trans he)],
    by linarith only [hs,pow_le_pow_left₀ (hf.trans he).le hx.le 2]⟩

/-- Split where the maximum of the payment parabola switches from the
free-price endpoint to its vertex. Covers the common endpoint twice. -/
theorem second_payment {α β ξ s : ℝ} (ha : 0 < α) (hb : 0 < β)
    (he : α+β < ξ) (hu : ξ < 2*(α+β))
    (hp : ξ*α < s) (hs : 2*s ≤ ξ^2) :
    2*(β*(s-ξ*β)) ≤ (ξ-(α+β))*(α+β)^2 := by
  let f := α+β
  let d := ξ-f
  have hf : 0 < f := add_pos ha hb
  have hd : 0 < d := sub_pos.mpr he
  have hx := hf.trans he
  have hg : 2*α < ξ := by
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith only [hp,hs]
  have ht : 0 < 2*β-(f-d) := by unfold d f; linarith only [hg]
  have ht' : ξ = f+d := by unfold d; ring
  have hc := mul_le_mul_of_nonneg_left hs hb.le
  change _ ≤ d*f^2
  rcases le_total (3*d) f with h|h
  · have h₁ := mul_nonneg (mul_pos hx ht).le (sub_nonneg.mpr h)
    have h₂ := mul_nonneg hx.le (sq_nonneg (2*β-(f-d)))
    rw [ht'] at h₁ h₂ hc ⊢
    linarith only [h₁,h₂,hc,pow_pos hd 3]
  · have h₁ : 0 ≤ d^2+4*d*f-f^2 := by
      linarith only [sq_nonneg d,mul_le_mul_of_nonneg_right h hf.le,mul_pos hd hf]
    have h₂ := mul_nonneg (show 0 ≤ f-d by unfold d f; linarith only [hu]) h₁
    have h₃ := mul_nonneg hx.le (sq_nonneg (4*β-ξ))
    rw [ht'] at h₃ hc ⊢
    linarith only [h₂,h₃,hc]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
