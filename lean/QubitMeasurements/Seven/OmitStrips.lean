import QubitMeasurements.Seven.OmitSmallResults

/-! Each face determines four axis-body and two body-body inner products. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def north (A U H : V3) (e f : ℝ) :=
  (inner ℝ A U - ‖A‖^2 + inner ℝ A H - 2*(e+f))/4

def south (A U H : V3) :=
  (inner ℝ A U - ‖A‖^2 - inner ℝ A H)/4

structure Strip (A K L M N : V3) (e f p q : ℝ) : Prop where
  first : inner ℝ A K = p+e+f
  second : inner ℝ A L = -p
  third : inner ℝ A M = q
  fourth : inner ℝ A N = q
  top : inner ℝ K L = p
  base : inner ℝ M N = -q

variable {A B C U V W K L M N H : V3} {d e f : ℝ}

theorem strip (ha : Face A B C U d) (hb : Face B C A V e) (hc : Face C A B W f)
    (hu : U = A + (K-L+M+N)) (hv : V = B + (K+L-M+N)) (hw : W = C + (K+L+M-N))
    (hh : H = K-L-M-N)
    (ht : ‖K‖^2+‖L‖^2-‖M‖^2-‖N‖^2 = inner ℝ U H-e-f)
    (hs : ‖K‖^2+‖L‖^2+‖M‖^2+‖N‖^2 = 1-(inner ℝ A U+inner ℝ B V+inner ℝ C W))
    (hm : ‖H‖^2 = 1+(‖A‖^2+‖B‖^2+‖C‖^2)+2*(d+e+f)-
      2*(inner ℝ A U+inner ℝ B V+inner ℝ C W)) :
    Strip A K L M N e f (north A U H e f) (south A U H) := by
  have h1 : inner ℝ A (U-A) = inner ℝ A (K-L+M+N) := by rw [hu,add_sub_cancel_left]
  have h2 : inner ℝ A H = inner ℝ A (K-L-M-N) := by rw [hh]
  have h3 : inner ℝ A (K+L-M+N) = e+f := by
    rw [show K+L-M+N = V-B by rw [hv,add_sub_cancel_left],inner_sub_right,
      real_inner_comm V A,hb.last,hc.angle]
    ring
  have h4 : inner ℝ A (K+L+M-N) = e+f := by
    rw [show K+L+M-N = W-C by rw [hw,add_sub_cancel_left],inner_sub_right,
      real_inner_comm W A,hc.next,real_inner_comm C A,hb.angle]
    ring
  simp only [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq] at h1 h2 h3 h4
  have hp : U-A = (K-L)+(M+N) := by rw [hu]; abel
  have hn : H = (K-L)-(M+N) := by rw [hh]; abel
  have hx : inner ℝ (U-A) H = ‖K-L‖^2-‖M+N‖^2 := by
    rw [hp,hn,inner_sub_right,inner_add_left,inner_add_left (K-L) (M+N),real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (K-L) (M+N)]
    ring
  have hy : ‖U-A‖^2+‖H‖^2 = 2*(‖K-L‖^2+‖M+N‖^2) := by
    rw [hp,hn,norm_add_sq_real (K-L) (M+N),norm_sub_sq_real (K-L) (M+N)]
    ring
  rw [inner_sub_left,norm_sub_sq_real,norm_add_sq_real] at hx
  rw [norm_sub_sq_real,real_inner_comm A U,norm_sub_sq_real,norm_add_sq_real] at hy
  unfold north south
  constructor
  all_goals linarith only [h1,h2,h3,h4,hx,hy,hm,ht,hs,ha.radial]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
