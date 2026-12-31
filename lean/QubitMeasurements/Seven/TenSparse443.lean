import QubitMeasurements.Seven.TenSparsePair
import QubitMeasurements.Seven.TenSparseRays

/-! Exact twelve-contact entry (12,443). All three oriented pairs
share the same seventh column. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Sparse

open Thirteen.A4 (row)
open Thirteen.SixContacts

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem cross_term {f g a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : f^2 = 2*a*(a+c)) (hg : g^2 = 2*b*(b+c)) :
    f * g ≤ 2*a*b + (a+b)*c := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hf,hg]
  linarith only [sq_nonneg ((a-b)*c)]

theorem estimate {f g h a b d c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hk : c ≤ 47/100)
    (hf : f^2 = 2*a*(a+c)) (hg : g^2 = 2*b*(b+c))
    (hh : h^2 = 2*d*(d+c)) (hu : a + b + d + c ≤ 1) :
    f + g + h + c < 9553/5000 := by
  have hq : (f+g+h)^2 ≤ 2 * (a+b+d) * (a+b+d+3*c) := by
    linarith only [hf,hg,hh,cross_term ha hb hc hf hg,cross_term ha hd hc hf hh,
      cross_term hb hd hc hg hh]
  have hle : (a+b+d) * (a+b+d+3*c) ≤ (1-c)*(1+2*c) :=
    mul_le_mul (by linarith only [hu]) (by linarith only [hu]) (by positivity)
      (by linarith only [hk])
  have hl : (f+g+h)^2 < (9553/5000-c)^2 := by
    linarith only [hq,hle,hk,sq_nonneg (c-47/100)]
  exact (lt_sub_iff_add_lt).mp (lt_of_pow_lt_pow_left₀ 2 (by linarith only [hk]) hl)

def localSet : Finset (Fin 64) := {0,1,2,17,18,19,22,27,30,31,32,62}

theorem marks01 : Pattern localSet 0 1 32 62 := by decide +kernel

theorem centre01 (x : Fin 7 → V) :
    normal x 0 32 + normal x 0 62 =
      (x 0-x 1+x 6) + (x 0-x 1+x 6) := by
  have hp : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide
  have hq : Slack.word 62 = ![1,-1,-1,-1,-1,-1,1] := by decide
  simp [normal,row,hp,hq,Fin.sum_univ_succ,Units.smul_def]; abel

theorem marks25 : Pattern localSet 2 5 2 17 := by decide +kernel

theorem centre25 (x : Fin 7 → V) :
    normal x 2 2 + normal x 2 17 =
      (x 2-x 5+x 6) + (x 2-x 5+x 6) := by
  have hp : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide
  have hq : Slack.word 17 = ![1,1,-1,1,1,1,-1] := by decide
  simp [normal,row,hp,hq,Fin.sum_univ_succ,Units.smul_def]; abel

theorem marks34 : Pattern localSet 3 4 22 27 := by decide +kernel

theorem centre34 (x : Fin 7 → V) :
    normal x 3 22 + normal x 3 27 =
      (x 3-x 4+x 6) + (x 3-x 4+x 6) := by
  have hp : Slack.word 22 = ![1,1,-1,1,-1,-1,1] := by decide
  have hq : Slack.word 27 = ![1,1,-1,-1,1,-1,-1] := by decide
  simp [normal,row,hp,hq,Fin.sum_univ_succ,Units.smul_def]; abel

theorem local_bound {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x localSet) (hb : Bound x) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  have hl : 9553 / 5000 ≤ normSum x := by
    rw [ho]
    exact le_trans (by norm_num : (9553 : ℝ) / 5000 ≤ 47767 / 25000)
      (Thirteen.A4.benchmark_lower.le.trans benchmark_le_R)
  have hl' : target ≤ normSum x := hl
  have hp := (limits hb hl').1
  have hn (i : Fin 7) := (hp i).1
  obtain ⟨ha,hh⟩ := sparse_pair hc he ho hn marks01 (centre01 x)
  obtain ⟨hf,hj⟩ := sparse_pair hc he ho hn marks25 (centre25 x)
  obtain ⟨hg,hk⟩ := sparse_pair hc he ho hn marks34 (centre34 x)
  let y := (x 0-x 1) + (x 2-x 5) + (x 3-x 4) + x 6
  have hy : ‖y‖ ≤ 1 := by
    have hz : y = row x 38 := by
      have eq : Slack.word 38 = ![1,-1,1,1,-1,-1,1] := by decide
      simp [y,row,eq,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [hz]
    exact maxSignedSum_le_iff.mp hc _
  have hs : ‖x 0-x 1‖ + ‖x 2-x 5‖ + ‖x 3-x 4‖ + ‖x 6‖ ≤ 1 := by
    have h : inner ℝ y (x 6) ≤ ‖x 6‖ :=
      ((le_abs_self _).trans (abs_real_inner_le_norm y (x 6))).trans
        (mul_le_of_le_one_left (norm_nonneg _) hy)
    unfold y at h
    rw [inner_add_left,inner_add_left,inner_add_left,ha,hf,hg,real_inner_self_eq_norm_sq] at h
    apply le_of_mul_le_mul_right _ (hn 6)
    linarith only [h]
  have ht := estimate (norm_nonneg (x 0-x 1)) (norm_nonneg (x 2-x 5))
    (norm_nonneg (x 3-x 4)) (norm_nonneg (x 6))
    (hp 6).2.le hh hj hk hs
  simp only [normSum, Fin.sum_univ_seven] at hl
  linarith only [hl,ht]

set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
def key : Place :=
  ⟨⟨![3,2,4,1,5,0,6], ![5,3,1,0,2,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,-1]⟩

def anchor : Place :=
  ⟨⟨![0,1,2,3,4,5,6], ![0,1,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

def forms : Fin 21 → Form 7 :=
  ![⟨1,[(1,![1,-1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,-1,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,-1])]⟩,
    ⟨1,[(1,![1,-1,1,0,0,-1,-1])]⟩,
    ⟨3728234438040,[(44383743310,![12,-7,7,7,-7,-7,-7]), (467197298,![0,95,49,-35,-49,35,35]), (10156463,![0,0,552,-245,-77,-420,-420]), (306793,![0,0,0,3145,-2639,1764,-2100]), (3864828,![0,0,0,0,482,-147,175]), (181416180,![0,0,0,0,0,67,35]), (158986543200,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,-1,-1])]⟩,
    ⟨1,[(1,![1,-1,1,1,-1,-1,-1])]⟩,
    ⟨57231075720,[(681322330,![12,-7,7,0,0,-7,-7]), (7171814,![0,95,49,-84,0,35,35]), (155909,![0,0,552,343,-665,-420,-420]), (910195,![0,0,0,179,-133,-84,-84]), (19324140,![0,0,0,0,26,7,7]), (4693380,![0,0,0,0,0,67,-63]), (2440557600,![0,0,0,0,0,0,1])]⟩,
    ⟨1060976096040,[(12630667810,![12,-7,7,0,-7,0,-7]), (132954398,![0,95,49,-84,35,0,35]), (2890313,![0,0,552,343,-420,-665,-420]), (16873615,![0,0,0,179,-84,-133,-84]), (1756740,![0,0,0,0,482,77,-413]), (51627180,![0,0,0,0,0,67,35]), (45244183200,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1053631471620,[(12543231805,![12,-7,7,0,-7,0,-7]), (132034019,![0,95,-35,0,-49,84,35]), (60938778,![0,0,130,133,-84,-84,-35]), (1840758,![0,0,0,629,-322,-322,-665]), (1092234,![0,0,0,0,482,-147,175]), (51269790,![0,0,0,0,0,67,35]), (44930979600,![0,0,0,0,0,0,1])]⟩,
    ⟨81048574740,[(964863985,![12,-7,0,7,-7,0,-7]), (10156463,![0,95,0,-35,-49,84,35]), (964863985,![0,0,12,7,-7,-7,-7]), (80735,![0,0,0,629,-77,-77,511]), (84018,![0,0,0,0,482,-147,175]), (3943830,![0,0,0,0,0,67,35]), (3456229200,![0,0,0,0,0,0,1])]⟩,
    ⟨1053631471620,[(12543231805,![12,-7,7,0,-7,0,-7]), (132034019,![0,95,-35,-84,35,84,35]), (60938778,![0,0,130,-49,98,-84,-35]), (1840758,![0,0,0,629,-322,-322,-665]), (1092234,![0,0,0,0,482,-147,175]), (51269790,![0,0,0,0,0,67,35]), (44930979600,![0,0,0,0,0,0,1])]⟩]

theorem binding443 :
    Transport.mask key.σ key.d (Interpolation.retained 2 857629) =
      unpack 331031314955 := by decide +kernel

theorem position443 :
    Transport.mask anchor.σ anchor.d localSet =
      Interpolation.retained 2 857629 := by decide +kernel

theorem longFits443 :
    ∀ i, Fits (forms i) (ray NewRays.rec443 anchor i) := by decide +kernel

theorem canonical443 : Nine.Canonical (· < R 7) 331031314955 := by
  intro x hc he
  rw [← binding443] at he
  let y := Transport.switch key.σ key.d x
  have h := Transport.switch_related key.σ key.d x
  have hy : Transport.Exact y (Interpolation.retained 2 857629) :=
    (Transport.exact_switch_iff key.σ key.d x _).mpr he
  have hf : maxSignedSum y ≤ 1 := h.cap.trans_le hc
  obtain ⟨c,hn,hs⟩ := on_face NewRays.rec443 anchor hf (fun t ht => (hy t).mpr ht)
  have hz : Transport.Exact (Transport.switch anchor.σ anchor.d y) localSet := by
    rw [Transport.exact_switch_iff, position443]
    exact hy
  have g := Transport.switch_related anchor.σ anchor.d y
  change normSum x < R 7
  rw [← h.length]
  change normSum y < R 7
  rw [← g.length]
  exact local_bound (g.cap.trans_le hf) hz (from_slack _ forms _ c longFits443 hn hs)

end QubitSettings.Seven.Census.Deletion.Ten.Sparse
