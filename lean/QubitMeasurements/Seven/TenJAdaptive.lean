import QubitMeasurements.Seven.TenJFloors
import QubitMeasurements.Seven.TenJCover

/-!
# Product endpoints with a certified common floor

Each ticket includes the closed endpoints. In particular the price
comparison is sound when the two squared masses coincide. Both the old
fixed floor and the stronger moment floors have the same interface.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

open Compression
set_option maxHeartbeats 2400000

variable {L a K z A b s d t w W r V : ℝ}

theorem two_ends_at (e : Frame L) (hd : 0 ≤ d) (ht : e.K*t = e.z)
    (hw : Compression.cut (e.K^2-e.z^2) t d w ≤ 0)
    (hg : d ≤ e.g) (hh : d ≤ e.h)
    (hW : 1-e.z^2-2*t*w ≤ W) (hr : 0 < r)
    (hlo : W+r+w^2/r+(1+W/r)*e.a^2 ≤ V)
    (hhi : 4*e.a^2 + 2*e.K*(e.K-e.z) ≤ V) :
    (Compression.mass e.a e.g + Compression.mass e.a e.h)^2 ≤ V := by
  have hl := low_of_floor e ht hd hg hh hw
  have hu := universal_high e
  have hn := (mul_pos e.left.gpos e.right.gpos).le.trans hu
  have hv : 0 ≤ V := by linarith only [hhi,hn,sq_nonneg e.a]
  have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right (e.marked.gpos.le.trans_eq ht.symm) e.Kpos
  have hb : 0 ≤ base (e.K^2-e.z^2) t w := by
    have hx := frame_base e ht
    unfold base at hx ⊢
    linarith only [hx, sq_nonneg e.g, sq_nonneg e.h, mul_nonneg ht' (sub_nonneg.mpr hl)]
  have hb' : e.a^2 + base (e.K^2-e.z^2) t w ≤ W := by
    unfold base
    linarith only [e.circle,hW]
  have he : base (e.K^2-e.z^2) t (e.K*(e.K-e.z)/2) = 2*(e.K*(e.K-e.z)/2) := by
    unfold base
    linear_combination (e.z-e.K)*ht
  have p := low_price (U := Real.sqrt V) hb hb' hr (by rwa [Real.sq_sqrt hv])
  have q := high_price (a := e.a) (U := Real.sqrt V) hn he
    (by rw [Real.sq_sqrt hv]; linarith only [hhi])
  have hm := envelope e ht (Real.sqrt_nonneg V) hl hu p q
  have hs := add_pos (mass_pos e.apos.le e.left.gpos) (mass_pos e.apos.le e.right.gpos)
  exact (pow_le_pow_left₀ hs.le hm 2).trans_eq (Real.sq_sqrt hv)

/-- The original two-ticket criterion, with an explicit floor proof. -/
def Adaptive (a K z A b s : ℝ) : Prop :=
  ∃ d t w W r, Floor a A b d ∧ K*t = z ∧ Compression.cut (K^2-z^2) t d w ≤ 0 ∧
    1-z^2-2*t*w ≤ W ∧ 0 < r ∧
    Ticket a (A+b) b (2*A*b) s (z^2) (W+r+w^2/r+(1+W/r)*a^2) ∧
    Ticket a (A+b) b (2*A*b) s (z^2) (4*a^2 + 2*K*(K-z))

theorem Certified.adapt (c : Certified a K z A b s) : Adaptive a K z A b s := by
  obtain ⟨t,w,W,r,ht,hw,hW,hr,hlo,hhi⟩ := c
  exact ⟨5/19,t,w,W,r,⟨by norm_num,.inl le_rfl⟩,ht,hw,hW,hr,hlo,hhi⟩

theorem Adaptive.sound (e : Flow L) (h : Window e.toFrame)
    (hc : Adaptive e.a e.K e.z e.marked.α e.marked.β (e.marked.β*e.ξ)) :
    L < benchmark := by
  by_contra! hl
  obtain ⟨d,t,w,W,r,hd,ht,hw,hW,hr,lo,hi⟩ := hc
  obtain ⟨hg,hh⟩ := hd.outer e h hl
  have hb {v : ℝ} := two_ends_at (V := v) e.toFrame hd.1 ht hw hg.le hh.le hW hr
  rcases le_total (W+r+w^2/r+(1+W/r)*e.a^2) (4*e.a^2+2*e.K*(e.K-e.z)) with he|he
  · exact one_end e h hl (hb he le_rfl) hi
  · exact one_end e h hl (hb le_rfl he) lo

open Displacement
local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem adaptive_reduction
    (hc : ∀ a K z A b s, Domain a K z A b s → Moment a A b → Adaptive a K z A b s)
    {d : Site} {x : Fin 7 → V3} (hd : d ∈ flowSites) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd h hl
  exact hl.not_gt (Adaptive.sound e he.1
    (hc _ _ _ _ _ _ (domain e he.1 hl) (flow_moment e he.1 hl)))

/-- A full marked corner is excluded by the moment support alone. -/
theorem upper_corner (e : Flow L) (w : Window e.toFrame)
    (ha : 797/2000 ≤ e.a) (hA : e.marked.α ≤ 301/2000) (hb : 189/500 ≤ e.marked.β) :
    L < benchmark := by
  by_contra! hl
  exact (flow_moment e w hl).corner ha hA hb

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
