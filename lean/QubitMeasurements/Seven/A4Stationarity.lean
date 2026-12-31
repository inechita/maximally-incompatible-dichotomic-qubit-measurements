import QubitMeasurements.Seven.A4Variation

/-!
# Stationarity in the exceptional two-column variation

Strict inward tests imply the closed inequalities by perturbing toward
the common interior. Project onto the two orthogonal directions and
test the remaining component. The resulting price inequality is weak.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation Filter
open scoped Topology

def InwardTest (s n d : V3) : Prop :=
  ∀ h, inner ℝ (n + d) h < 0 → inner ℝ (n - d) h < 0 → inner ℝ s h ≤ 0

theorem closed_test {s n d : V3} (hs : InwardTest s n d) (ho : inner ℝ n d = 0)
    (hn : 0 < ‖n‖ ^ 2) (h : V3)
    (hp : inner ℝ (n + d) h ≤ 0) (hm : inner ℝ (n - d) h ≤ 0) :
    inner ℝ s h ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => inner ℝ s (h - t • n)) (𝓝[>] 0) (𝓝 (inner ℝ s h)) := by
    have hc : Continuous (fun t : ℝ => inner ℝ s (h - t • n)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  have he : inner ℝ d n = 0 := by rw [real_inner_comm, ho]
  apply hs
  · rw [inner_sub_right, real_inner_smul_right, inner_add_left n d n,
      real_inner_self_eq_norm_sq, he, add_zero]
    exact sub_neg.mpr (hp.trans_lt (mul_pos htp hn))
  · rw [inner_sub_right, real_inner_smul_right, inner_sub_left n d n,
      real_inner_self_eq_norm_sq, he, sub_zero]
    exact sub_neg.mpr (hm.trans_lt (mul_pos htp hn))

theorem two_normals {s n d : V3} {r g p : ℝ} (hs : InwardTest s n d)
    (ho : inner ℝ n d = 0) (hn : ‖n‖ ^ 2 = r) (hr : 0 < r) (hd : 0 < ‖d‖)
    (hg : inner ℝ s n = g) (hp : inner ℝ s d = ‖d‖ * p) :
    s = (g / r) • n + (p / ‖d‖) • d ∧ p * r ≤ ‖d‖ * g := by
  have he : inner ℝ d n = 0 := by rw [real_inner_comm, ho]
  have hc := closed_test hs ho (hn.symm ▸ hr)
  constructor
  · let h := s - ((g / r) • n + (p / ‖d‖) • d)
    have hi : inner ℝ n h = 0 := by
      unfold h
      rw [inner_sub_right, real_inner_comm s n, hg, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hn, ho, mul_zero, add_zero,
        div_mul_cancel₀ _ hr.ne', sub_self]
    have hj : inner ℝ d h = 0 := by
      unfold h
      rw [inner_sub_right, real_inner_comm s d, hp, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he, mul_zero, zero_add]
      field_simp
      ring
    have hw := hc h (by rw [inner_add_left, hi, hj]; norm_num)
      (by rw [inner_sub_left, hi, hj]; norm_num)
    have hq : inner ℝ h h ≤ 0 := by
      change inner ℝ (s - ((g / r) • n + (p / ‖d‖) • d)) h ≤ 0
      simpa only [inner_sub_left, inner_add_left, real_inner_smul_left, hi, hj, mul_zero,
        add_zero, sub_zero] using hw
    rw [real_inner_self_eq_norm_sq] at hq
    exact sub_eq_zero.mp (show h = 0 from norm_eq_zero.mp (by nlinarith))
  · have hw := hc (r • d - ‖d‖ ^ 2 • n)
        (by simp only [inner_add_left, inner_sub_right, real_inner_smul_right, ho, he,
              real_inner_self_eq_norm_sq, hn]; linarith)
        (by simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, ho, he,
              real_inner_self_eq_norm_sq, hn]; nlinarith [mul_nonneg hr.le (sq_nonneg ‖d‖)])
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hg, hp] at hw
    apply le_of_mul_le_mul_left _ hd
    linarith

def total (x : Fin 7 → V3) (p : ℝ) : ℝ := ‖x 0‖ + ‖x 1‖ + ‖x 3‖ * p

structure Stationary (x u : Fin 7 → V3) (k p : ℝ) : Prop extends Geometry x k where
  unit : Directions x u
  p_pos : 0 < p
  price : k = ‖x 1‖ * ‖x 3‖ * p
  ua : inner ℝ (u 0) (center x) = ‖x 0‖
  va : inner ℝ (u 0) (x 3) = 0
  ub : inner ℝ (u 1) (center x) = ‖x 1‖ + ‖x 3‖ * p
  vb : inner ℝ (u 1) (x 3) = ‖x 3‖ * p
  balance : u 0 + u 1 = (total x p / (1 - ‖x 3‖ ^ 2)) • center x + (p / ‖x 3‖) • x 3
  bound : p * (1 - ‖x 3‖ ^ 2) ≤ ‖x 3‖ * total x p

theorem stationarity {x u : Fin 7 → V3} {k : ℝ} (h : Geometry x k)
    (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) (ho : normSum x = R 7) :
    ∃ p, Stationary x u k p := by
  let p := k / (‖x 1‖ * ‖x 3‖)
  have hb := mul_pos h.b_pos h.d_pos
  have hp : 0 < p := div_pos h.positive hb
  have hk : k = ‖x 1‖ * ‖x 3‖ * p := (mul_div_cancel₀ _ hb.ne').symm
  have hij (i : Fin 7) (v : V3) :
      ‖x i‖ * inner ℝ (u i) v = inner ℝ (x i) v := by
    rw [← real_inner_smul_left, ← hu.along i]
  have ha : inner ℝ (u 0) (center x) = ‖x 0‖ := by
    apply mul_left_cancel₀ h.a_pos.ne'
    rw [hij, h.an, sq]
  have hda : inner ℝ (u 0) (x 3) = 0 := by
    apply mul_left_cancel₀ h.a_pos.ne'
    rw [hij, h.ad, mul_zero]
  have hnb : inner ℝ (u 1) (center x) = ‖x 1‖ + ‖x 3‖ * p := by
    apply mul_left_cancel₀ h.b_pos.ne'
    rw [hij, h.bn, hk]
    ring
  have hdb : inner ℝ (u 1) (x 3) = ‖x 3‖ * p := by
    apply mul_left_cancel₀ h.b_pos.ne'
    rw [hij, h.bd, hk, mul_assoc]
  have hv : InwardTest (u 0 + u 1) (center x) (x 3) :=
    fun _ hp' hm => variation hu hc he ho hp' hm
  obtain ⟨eq, le⟩ := two_normals (g := total x p) (p := p) hv h.orth h.radius h.r_pos h.d_pos
    (by rw [inner_add_left, ha, hnb, total, add_assoc]) (by rw [inner_add_left, hda, hdb, zero_add])
  exact ⟨p, h, hu, hp, hk, ha, hda, hnb, hdb, eq, le⟩

end

end QubitSettings.Seven.Census.Thirteen.A4
