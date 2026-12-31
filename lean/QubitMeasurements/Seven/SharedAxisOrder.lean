import QubitMeasurements.Seven.SharedAxisFlips

/-! At a maximum, the derivative must be strictly negative in any strictly inward direction when a positive supporting direction exists. This gives a closed two-sided price test and a strict length order. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Filter
open scoped Topology

theorem strict_inward {s v m h : V3} (ht : ∀ w, inner ℝ v w < 0 →
    inner ℝ m w < 0 → inner ℝ s w ≤ 0)
    (hs : s ≠ 0) (hv : inner ℝ v h < 0) (hm : inner ℝ m h < 0) : inner ℝ s h < 0 := by
  have hn := ht h hv hm
  refine lt_of_le_of_ne hn ?_
  intro he
  let f (t : ℝ) := h + t • s
  have ev (a : V3) (ha : inner ℝ a h < 0) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, inner ℝ a (f t) < 0 := by
    have hc : Continuous (fun t : ℝ => inner ℝ a (f t)) := by
      unfold f
      fun_prop
    have h0 : inner ℝ a (f 0) < 0 := by simpa [f] using ha
    exact (hc.continuousWithinAt (s := Set.Ioi 0)).eventually (gt_mem_nhds h0)
  obtain ⟨t,⟨hv',hm'⟩,ht'⟩ := (((ev v hv).and (ev m hm)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hh := ht (f t) hv' hm'
  rw [show f t = h+t • s from rfl, inner_add_right,he,
    real_inner_smul_right,real_inner_self_eq_norm_sq,zero_add] at hh
  exact (mul_pos ht' (pow_pos (norm_pos_iff.mpr hs) 2)).not_ge hh

def northPrice (x : Fin 7 → V3) := inner ℝ (N x + D x) (x 1)
def southPrice (x : Fin 7 → V3) := inner ℝ (N x - D x) (x 1)
def payment (x : Fin 7 → V3) := ‖x 0‖ * ‖x 1‖

theorem Input.payment_range (h : Input x) (ho : normSum x = R 7) :
    min (northPrice x) (southPrice x) ≤ payment x ∧
    payment x ≤ max (northPrice x) (southPrice x) := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨ha,hb⟩ := h.positive
  obtain ⟨hp,hm,hd,_⟩ := h.projections
  have ax (r : V3) (he : inner ℝ r (x 0) = ‖x 0‖^2) : inner ℝ r (u 0) = ‖x 0‖ := by
    apply mul_left_cancel₀ ha.ne'
    rw [← real_inner_smul_right,← hu.along 0,he,sq]
  have bd : 0 < inner ℝ (N x + D x) (u 1) := by
    apply pos_of_mul_pos_right _ hb.le
    rw [← real_inner_smul_right,← hu.along 1]
    exact (pow_pos hb 2).trans hd
  have ne : u 0 + u 1 ≠ 0 := by
    intro e
    have he := congrArg (fun v => inner ℝ (N x+D x) v) e
    simp only [inner_add_right,inner_zero_right,ax _ hp] at he
    exact (add_pos ha bd).ne' he
  have hs (v : V3) (hv : inner ℝ (N x + D x) v < 0)
      (hm : inner ℝ (N x - D x) v < 0) :=
    strict_inward (fun _ => move_test hu h.cap h.pattern ho) ne hv hm
  have he : inner ℝ (u 0 + u 1) (u 0 - u 1) = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hu.unit,hu.unit,real_inner_comm (u 0) (u 1)]
    ring
  have val (r : V3) (ht : inner ℝ r (x 0) = ‖x 0‖^2) :
      ‖x 1‖*inner ℝ r (u 0-u 1) = payment x-inner ℝ r (x 1) := by
    rw [inner_sub_right,mul_sub,ax r ht,← real_inner_smul_right,← hu.along 1,payment,mul_comm]
  have h1 := val _ hp
  have h2 := val _ hm
  unfold northPrice southPrice
  constructor
  · apply le_of_not_gt
    intro ht
    obtain ⟨hl,hr⟩ := lt_min_iff.mp ht
    exact (hs (u 0-u 1) (lt_of_mul_lt_mul_left (by rw [h1,mul_zero]; exact sub_neg.mpr hl) hb.le)
      (lt_of_mul_lt_mul_left (by rw [h2,mul_zero]; exact sub_neg.mpr hr) hb.le)).ne he
  · apply le_of_not_gt
    intro ht
    obtain ⟨hl,hr⟩ := max_lt_iff.mp ht
    have hu1 : 0 < inner ℝ (N x+D x) (u 0-u 1) :=
      pos_of_mul_pos_right (by rw [h1]; exact sub_pos.mpr hl) hb.le
    have hu2 : 0 < inner ℝ (N x-D x) (u 0-u 1) :=
      pos_of_mul_pos_right (by rw [h2]; exact sub_pos.mpr hr) hb.le
    have hg := hs (-(u 0-u 1)) (by rw [inner_neg_right]; exact neg_neg_of_pos hu1)
      (by rw [inner_neg_right]; exact neg_neg_of_pos hu2)
    rw [inner_neg_right,he,neg_zero] at hg
    exact lt_irrefl _ hg

theorem Input.shorter (h : Input x) (ho : normSum x = R 7) : ‖x 1‖ < ‖x 0‖ := by
  apply lt_of_mul_lt_mul_right _ h.positive.2.le
  rw [← sq]
  exact (lt_min h.projections.2.2.1 h.projections.2.2.2).trans_le (h.payment_range ho).1

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
