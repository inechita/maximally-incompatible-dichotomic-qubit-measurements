import QubitMeasurements.Seven.TenJSlice

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 10000000

theorem band0 : Faces (77/1000) (220/1000) (975/1000) (1000/1000)
    (190/1000) (704/1000) (230/1000) (111/100) := by
  norm_num [Faces,Positive,Samples,axialBill,surplus,scale,factor,limit,headroom,debit]

theorem band1 : Faces (220/1000) (280/1000) (960/1000) (976/1000)
    (180/1000) (708/1000) (270/1000) (115/100) := by
  norm_num [Faces,Positive,Samples,axialBill,surplus,scale,factor,limit,headroom,debit]

theorem band2 : Faces (280/1000) (360/1000) (932/1000) (960/1000)
    (175/1000) (710/1000) (313/1000) (122/100) := by
  norm_num [Faces,Positive,Samples,axialBill,surplus,scale,factor,limit,headroom,debit]

theorem band3 : Faces (360/1000) (400/1000) (912/1000) (933/1000)
    (170/1000) (710/1000) (363/1000) (127/100) := by
  norm_num [Faces,Positive,Samples,axialBill,surplus,scale,factor,limit,headroom,debit]

theorem full_axis {a K z : ℝ}
    (hd : Domain a K z (113/1000) (292/1000) (217/1000)) :
    Certified a K z (113/1000) (292/1000) (217/1000) := by
  rcases le_total a (220/1000) with hi|hi
  · exact slice hd hd.axis.le hi band0
  rcases le_total a (280/1000) with hj|hj
  · exact slice hd hi hj band1
  rcases le_total a (360/1000) with hh|hh
  · exact slice hd hj hh band2
  have hp : 0 < a := by linarith only [hd.axis]
  have ht : a ≤ 400/1000 := by
    have hs := pow_le_pow_left₀ hp.le hd.high.le 2
    nlinarith only [hs,hp,hd.circle]
  exact slice hd hh ht band3

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
