import QubitMeasurements.Seven.TenScaledOps

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor
open Hexagon.Joint Hexagon.Joint.FlowCube
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def charge (k r w d a : Form) : Form :=
  let v := (r.add (w.mul ((Form.n 1).sub r)))
  let s := (((Form.n 2).mul v).mul (k.sq))
  let F := (r.add v)
  let j := ((F.div 2).sub (r.mul s))
  let Z := ((F.sq).sub ((((Form.n 4).mul r).mul (v.sq)).mul (k.sq)))
  let H := (F.mul ((F.sq).add ((Form.n 3).mul Z)))
  let U := ((k.mul Z).mul (((Form.n 3).mul (F.sq)).add Z))
  let B := ((Form.n 1).sub ((k.sq).mul Z))
  let T := (((Form.n 4).mul d).mul Z)
  let L := (((Form.n 1).sub r).mul ((((Form.n 4).mul v).sub ((w.sq).mul ((Form.n 1).sub r))).sub (((Form.n 4).mul (v.sq)).mul (k.sq))))
  let E := ((Form.n 2).sub w)
  let V := ((((Form.n 2).mul H).sub ((Form.n 2).mul U)).add ((((Form.n 2).mul H).add (((Form.n 1307).div 1000).mul U)).mul (a.sq)))
  let zeroTerm := ((E.mul j).mul (L.add ((T.mul d).mul B)))
  let oneTerm := (((E.neg).mul T).mul (B.sub (j.mul ((Form.n 1).sub s))))
  let twoTerm := ((((E.neg).mul j).mul T).mul d)
  (((((Form.n 12).div 5).mul (T.mul B)).mul ((H.mul ((((((Form.n 47767).div 25000).sub (F.mul k)).sub a).sq).add ((Form.n 4).mul (a.sq)))).sub V)).sub ((V.add (H.mul (((Form.n 36).div 25).sub (((Form.n 24).div 5).mul a)))).mul ((zeroTerm.add (oneTerm.mul a)).add (twoTerm.mul (a.sq)))))

theorem charge_rep {p : P} {k r w d a : Form} {K R W D A : ℝ}
    (hk : Rep p k K) (hr : Rep p r R) (hw : Rep p w W) (hd : Rep p d D) (ha : Rep p a A) :
    Rep p (charge k r w d a) (paid K R (R+W*(1-R)) W D A) := by
  have hv := (hr.add (hw.mul ((nat p 1).sub hr)))
  have hs := (((nat p 2).mul hv).mul (hk.sq))
  have hF := (hr.add hv)
  have hj := ((hF.div 2 (by decide)).sub (hr.mul hs))
  have hZ := ((hF.sq).sub ((((nat p 4).mul hr).mul (hv.sq)).mul (hk.sq)))
  have hH := (hF.mul ((hF.sq).add ((nat p 3).mul hZ)))
  have hU := ((hk.mul hZ).mul (((nat p 3).mul (hF.sq)).add hZ))
  have hB := ((nat p 1).sub ((hk.sq).mul hZ))
  have hT := (((nat p 4).mul hd).mul hZ)
  have hL := (((nat p 1).sub hr).mul ((((nat p 4).mul hv).sub ((hw.sq).mul ((nat p 1).sub hr))).sub (((nat p 4).mul (hv.sq)).mul (hk.sq))))
  have hE := ((nat p 2).sub hw)
  have hV := ((((nat p 2).mul hH).sub ((nat p 2).mul hU)).add ((((nat p 2).mul hH).add (((nat p 1307).div 1000 (by decide)).mul hU)).mul (ha.sq)))
  have hzeroTerm := ((hE.mul hj).mul (hL.add ((hT.mul hd).mul hB)))
  have honeTerm := (((hE.neg).mul hT).mul (hB.sub (hj.mul ((nat p 1).sub hs))))
  have htwoTerm := ((((hE.neg).mul hj).mul hT).mul hd)
  simpa only [Nat.cast_ofNat,Nat.cast_one,charge,paid,bill,FlowCube.coeff,radial,denom,support,disc] using
    (((((nat p 12).div 5 (by decide)).mul (hT.mul hB)).mul ((hH.mul ((((((nat p 47767).div 25000 (by decide)).sub (hF.mul hk)).sub ha).sq).add ((nat p 4).mul (ha.sq)))).sub hV)).sub ((hV.add (hH.mul (((nat p 36).div 25 (by decide)).sub (((nat p 24).div 5 (by decide)).mul ha)))).mul ((hzeroTerm.add (honeTerm.mul ha)).add (htwoTerm.mul (ha.sq)))))

def five (a b c d e : Form) :=
  a.good &&
    (((((Form.n 48).mul b).sub ((Form.n 36).mul c)).add ((Form.n 16).mul d)).sub
      ((Form.n 13).mul a) |>.sub ((Form.n 3).mul e)).good &&
    ((((Form.n 120).mul c).sub ((Form.n 64).mul (b.add d))).add
      ((Form.n 13).mul (a.add e))).good &&
    (((((Form.n 16).mul b).sub ((Form.n 36).mul c)).add ((Form.n 48).mul d)).sub
      ((Form.n 3).mul a) |>.sub ((Form.n 13).mul e)).good && e.good

theorem five_sound {p : P} {a b c d e : Form} {A B C D E : ℝ}
    (ha : Rep p a A) (hb : Rep p b B) (hc : Rep p c C) (hd : Rep p d D) (he : Rep p e E)
    (ok : five a b c d e = true) : Samples A B C D E := by
  simp only [five,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨oa,ob⟩,oc⟩,od⟩,oe⟩ := ok
  refine ⟨ha.pos oa,?_,?_,?_,he.pos oe⟩
  · simpa only [Nat.cast_ofNat] using
      (((((((nat p 48).mul hb).sub ((nat p 36).mul hc)).add ((nat p 16).mul hd)).sub
        ((nat p 13).mul ha)).sub ((nat p 3).mul he)).pos ob).le
  · simpa only [Nat.cast_ofNat] using
      (((((nat p 120).mul hc).sub ((nat p 64).mul (hb.add hd))).add
        ((nat p 13).mul (ha.add he))).pos oc).le
  · simpa only [Nat.cast_ofNat] using
      (((((((nat p 16).mul hb).sub ((nat p 36).mul hc)).add ((nat p 48).mul hd)).sub
        ((nat p 3).mul ha)).sub ((nat p 13).mul he)).pos od).le

end QubitSettings.Seven.Census.Deletion.Ten.Tensor
