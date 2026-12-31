import QubitMeasurements.Seven.TenQuintScale

/-! Multiply the native contact, cap or tilt slack by a common
nonnegative mass. The three integer weights are chosen per closed cell. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def price (x p t q y i j l : Form) : Form :=
  let R := ((Form.n 1).add (x.sq))
  let a := ((Form.n 2).mul x)
  let b := ((Form.n 1).sub (x.sq))
  let L := (t.add p)
  let e := ((Form.n 1).sub (p.mul t))
  let H := ((((Form.n 5).mul y).mul (((q.mul (a.add (((Form.n 2).mul b).mul t))).add ((Form.n 2).mul (a.add (b.mul p)))).add ((R.mul y).mul ((((Form.n 2).mul ((Form.n 1).add (p.sq))).sub (q.mul e)).add (((Form.n 2).mul (q.sq)).mul ((Form.n 1).add (t.sq))))))).div 4)
  let K := ((((Form.n 9).mul R).add ((Form.n 7).mul H)).div 20)
  let F := ((a.add (b.mul p)).add ((y.mul R).mul ((Form.n 1).add (p.sq))))
  let M := (((a.add (b.mul t)).mul F).add (q.mul ((((y.mul ((Form.n 1).add (t.sq))).mul R).mul F).sub ((a.add ((y.mul R).mul e)).sq))))
  let N := (R.mul (((a.add (b.mul t)).mul ((Form.n 1).add (p.sq))).add (q.mul (((((Form.n 1).add (t.sq)).mul (a.add (b.mul p))).add ((((Form.n 2).mul y).mul R).mul (L.sq))).sub (((Form.n 2).mul a).mul e)))))
  let Z := ((((b.sq).mul (L.sq)).sub ((((((Form.n 4).mul a).mul b).mul p).mul t).mul L)).sub ((((Form.n 4).mul (b.sq)).mul (p.sq)).mul (t.sq)))
  let D := ((((((Form.n 4).mul y).mul q).mul L).add ((Form.n 2).mul (p.add (q.mul t)))).mul L)
  let W := ((((((Form.n 4).mul p).mul q).mul y).mul Z).add ((t.mul D).mul ((((((Form.n 2).mul b).mul R).mul (t.sub p)).mul y).sub (((R.sq).mul (y.sq)).mul (L.sq)))))
  let V := ((((Form.n 4).mul p).add ((Form.n 2).mul t)).mul D)
  let Cost := (((((((Form.n 293).mul (R.sq)).div 125).sub (((Form.n 29).mul ((a.sub b).sq)).div 99)).mul R).mul V).sub ((((Form.n 3).mul (R.sub a)).mul W).div 2))
  let G := ((((((((Form.n 365).mul K).mul (R.add H)).mul M).mul (R.sq.mul R)).mul V).div 100).sub ((R.add K).mul (((K.mul Cost).mul M).add (((H.mul (R.sq.mul R)).mul V).mul (M.add (y.mul N))))))
  let B := (((b.mul t).sub ((R.mul y).mul e)).add (((q.mul R).mul y).mul ((Form.n 1).add (t.sq))))
  let C := (((Form.n 1).sub (x.mul p)).sub (q.mul ((Form.n 1).add (x.mul t))))
  let T := ((b.sub (a.mul L)).sub ((b.mul p).mul t))
  let Pay := (((M.mul V).mul (R.sq.mul R)).mul (R.add K))
  G.sub (Pay.mul ((((i.mul B).add (j.mul C)).add (l.mul T)).div 1000))

noncomputable def testAt (x p t q y i j l : ℝ) : ℝ :=
  let R := (1+(x^2))
  let a := (2*x)
  let b := (1-(x^2))
  let L := (t+p)
  let e := (1-(p*t))
  let H := (((5*y)*(((q*(a+((2*b)*t)))+(2*(a+(b*p))))+((R*y)*(((2*(1+(p^2)))-(q*e))+((2*(q^2))*(1+(t^2)))))))/4)
  let K := (((9*R)+(7*H))/20)
  let F := ((a+(b*p))+((y*R)*(1+(p^2))))
  let M := (((a+(b*t))*F)+(q*((((y*(1+(t^2)))*R)*F)-((a+((y*R)*e))^2))))
  let N := (R*(((a+(b*t))*(1+(p^2)))+(q*((((1+(t^2))*(a+(b*p)))+(((2*y)*R)*(L^2)))-((2*a)*e)))))
  let Z := ((((b^2)*(L^2))-(((((4*a)*b)*p)*t)*L))-(((4*(b^2))*(p^2))*(t^2)))
  let D := (((((4*y)*q)*L)+(2*(p+(q*t))))*L)
  let W := (((((4*p)*q)*y)*Z)+((t*D)*(((((2*b)*R)*(t-p))*y)-(((R^2)*(y^2))*(L^2)))))
  let V := (((4*p)+(2*t))*D)
  let Cost := ((((((293*(R^2))/125)-((29*((a-b)^2))/99))*R)*V)-(((3*(R-a))*W)/2))
  let G := (((((((365*K)*(R+H))*M)*(R^3))*V)/100)-((R+K)*(((K*Cost)*M)+(((H*(R^3))*V)*(M+(y*N))))))
  let B := (((b*t)-((R*y)*e))+(((q*R)*y)*(1+(t^2))))
  let C := ((1-(x*p))-(q*(1+(x*t))))
  let T := ((b-(a*L))-((b*p)*t))
  let Pay := (((M*V)*(R^3))*(R+K))
  G-Pay*((i*B+j*C+l*T)/1000)

theorem price_rep {z : P} {x p t q y i j l : Form} {X P' T' Q Y I J L' : ℝ}
    (hx : Rep z x X) (hp : Rep z p P') (ht : Rep z t T') (hq : Rep z q Q)
    (hy : Rep z y Y) (hi : Rep z i I) (hj : Rep z j J) (hl : Rep z l L') :
    Rep z (price x p t q y i j l) (testAt X P' T' Q Y I J L') := by
  have hR := ((nat z 1).add (hx.sq))
  have ha := ((nat z 2).mul hx)
  have hb := ((nat z 1).sub (hx.sq))
  have hL := (ht.add hp)
  have he := ((nat z 1).sub (hp.mul ht))
  have hH := ((((nat z 5).mul hy).mul (((hq.mul (ha.add (((nat z 2).mul hb).mul ht))).add ((nat z 2).mul (ha.add (hb.mul hp)))).add ((hR.mul hy).mul ((((nat z 2).mul ((nat z 1).add (hp.sq))).sub (hq.mul he)).add (((nat z 2).mul (hq.sq)).mul ((nat z 1).add (ht.sq))))))).div 4 (by decide))
  have hK := ((((nat z 9).mul hR).add ((nat z 7).mul hH)).div 20 (by decide))
  have hF := ((ha.add (hb.mul hp)).add ((hy.mul hR).mul ((nat z 1).add (hp.sq))))
  have hM := (((ha.add (hb.mul ht)).mul hF).add (hq.mul ((((hy.mul ((nat z 1).add (ht.sq))).mul hR).mul hF).sub ((ha.add ((hy.mul hR).mul he)).sq))))
  have hN := (hR.mul (((ha.add (hb.mul ht)).mul ((nat z 1).add (hp.sq))).add (hq.mul (((((nat z 1).add (ht.sq)).mul (ha.add (hb.mul hp))).add ((((nat z 2).mul hy).mul hR).mul (hL.sq))).sub (((nat z 2).mul ha).mul he)))))
  have hZ := ((((hb.sq).mul (hL.sq)).sub ((((((nat z 4).mul ha).mul hb).mul hp).mul ht).mul hL)).sub ((((nat z 4).mul (hb.sq)).mul (hp.sq)).mul (ht.sq)))
  have hD := ((((((nat z 4).mul hy).mul hq).mul hL).add ((nat z 2).mul (hp.add (hq.mul ht)))).mul hL)
  have hW := ((((((nat z 4).mul hp).mul hq).mul hy).mul hZ).add ((ht.mul hD).mul ((((((nat z 2).mul hb).mul hR).mul (ht.sub hp)).mul hy).sub (((hR.sq).mul (hy.sq)).mul (hL.sq)))))
  have hV := ((((nat z 4).mul hp).add ((nat z 2).mul ht)).mul hD)
  have hCost := (((((((nat z 293).mul (hR.sq)).div 125 (by decide)).sub (((nat z 29).mul ((ha.sub hb).sq)).div 99 (by decide))).mul hR).mul hV).sub ((((nat z 3).mul (hR.sub ha)).mul hW).div 2 (by decide)))
  have hG := ((((((((nat z 365).mul hK).mul (hR.add hH)).mul hM).mul (hR.cube)).mul hV).div 100 (by decide)).sub ((hR.add hK).mul (((hK.mul hCost).mul hM).add (((hH.mul (hR.cube)).mul hV).mul (hM.add (hy.mul hN))))))
  have hB := (((hb.mul ht).sub ((hR.mul hy).mul he)).add (((hq.mul hR).mul hy).mul ((nat z 1).add (ht.sq))))
  have hC := (((nat z 1).sub (hx.mul hp)).sub (hq.mul ((nat z 1).add (hx.mul ht))))
  have hT := ((hb.sub (ha.mul hL)).sub ((hb.mul hp).mul ht))
  have hPay := (((hM.mul hV).mul (hR.cube)).mul (hR.add hK))
  simpa only [Nat.cast_ofNat,Nat.cast_one,price,testAt] using
    hG.sub (hPay.mul ((((hi.mul hB).add (hj.mul hC)).add (hl.mul hT)).div 1000 (by decide)))

structure Cell where
  x : ℚ
  X : ℚ
  p : ℚ
  U : ℚ
  t : ℚ
  T : ℚ
  q : ℚ
  Q : ℚ
  y : ℚ
  Y : ℚ

def Cell.cover (c : Cell) (x p t q y : ℝ) : Prop :=
  c.x ≤ x ∧ x ≤ c.X ∧ c.p ≤ p ∧ p ≤ c.U ∧ c.t ≤ t ∧ t ≤ c.T ∧
  c.q ≤ q ∧ q ≤ c.Q ∧ c.y ≤ y ∧ y ≤ c.Y

def pay (c : Cell) (i j l : ℕ) :=
  (price (axis dk c.x c.X) (axis dj c.p c.U) (axis dh c.t c.T)
    (axis dr c.q c.Q) (axis dw c.y c.Y) (.n i) (.n j) (.n l)).good

theorem valid {c : Cell} {x p t q y : ℝ} (h : c.cover x p t q y)
    {i j l : ℕ} (ok : pay c i j l = true) : 0 ≤ testAt x p t q y i j l := by
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := h
  obtain ⟨vx,lx,ux,ex⟩ := parameter x0 x1
  obtain ⟨vp,lp,up,ep⟩ := parameter p0 p1
  obtain ⟨vt,lt,ut,et⟩ := parameter t0 t1
  obtain ⟨vq,lq,uq,eq⟩ := parameter q0 q1
  obtain ⟨vy,ly,uy,ey⟩ := parameter y0 y1
  let z : P := ⟨vx,vq,vy,vp,vt,lx,ux,lq,uq,ly,uy,lp,up,lt,ut⟩
  have hx : Rep z (axis dk c.x c.X) x := by
    rw [← ex]
    simpa [basis,dk,zero,z] using axis_rep z dk c.x c.X
  have hp : Rep z (axis dj c.p c.U) p := by
    rw [← ep]
    simpa [basis,dj,zero,z] using axis_rep z dj c.p c.U
  have ht : Rep z (axis dh c.t c.T) t := by
    rw [← et]
    simpa [basis,dh,zero,z] using axis_rep z dh c.t c.T
  have hq : Rep z (axis dr c.q c.Q) q := by
    rw [← eq]
    simpa [basis,dr,zero,z] using axis_rep z dr c.q c.Q
  have hy : Rep z (axis dw c.y c.Y) y := by
    rw [← ey]
    simpa [basis,dw,zero,z] using axis_rep z dw c.y c.Y
  exact (price_rep hx hp ht hq hy (nat z i) (nat z j) (nat z l)).nonneg ok

end QubitSettings.Seven.Census.Deletion.Ten.Quint
