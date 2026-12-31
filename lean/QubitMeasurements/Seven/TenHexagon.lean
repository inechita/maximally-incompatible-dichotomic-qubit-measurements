import QubitMeasurements.Seven.TenDispTest

/-!
# Cap-one scalar data of the twelve-contact hexagon

Each merged pair has length g and component lengths α,β. The difference
has signed unit-axis height q and inner product v with the actual midpoint
in the transverse plane. Its midpoint has squared length K²−g².
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

structure Pair (a K g : ℝ) where
  α : ℝ
  β : ℝ
  q : ℝ
  v : ℝ
  αpos : 0 < α
  βpos : 0 < β
  qpos : 0 < q
  vnonneg : 0 ≤ v
  gpos : 0 < g
  cpos : 0 < K^2-g^2
  single : α^2 + β^2 + a*q + v = g^2
  projection : 4*α^2*β^2*(K^2-g^2) = (a*q+v)^2*(K^2-g^2) +
    g^2*(q^2*(K^2-g^2)+v^2)

noncomputable def Pair.cost {a K g : ℝ} (p : Pair a K g) : ℝ := p.α + p.β

structure Frame (L : ℝ) where
  a : ℝ
  K : ℝ
  g : ℝ
  z : ℝ
  h : ℝ
  apos : 0 < a
  Kpos : 0 < K
  circle : K^2+a^2 = 1
  plane : K*(g^2+z^2+h^2-K^2)+2*g*z*h = 0
  left : Pair a K g
  marked : Pair a K z
  right : Pair a K h
  tilt : 0 < marked.v
  score : L = a + left.cost + marked.cost + right.cost

structure Flow (L : ℝ) extends Frame L where
  regular : right.v = 0
  tilted : 0 < left.v
  budget : a + marked.q + (left.q + right.q) ≤ 1
  ξ : ℝ
  order : marked.α < marked.β
  lower : 2*marked.β ≤ ξ
  price : 2*marked.α*marked.β^2*ξ = marked.cost^2-z^2
  axial : marked.α*marked.β*ξ*(ξ-2*marked.α)*(left.q+right.q) =
    (ξ-marked.cost)*(marked.cost*marked.q-2*marked.α*marked.β*ξ*(a+marked.q))

structure Loose (L : ℝ) extends Frame L where
  regular : left.v = 0
  tilted : 0 < right.v
  budget : a + marked.q + right.q ≤ 1
  ξ : ℝ
  s : ℝ
  above : marked.cost < ξ
  low : ξ*marked.α < s
  high : ξ*marked.β < s
  bound : 2*s ≤ ξ^2
  price : 2*marked.α*marked.β*s = marked.cost^2-z^2
  axial : marked.α*marked.β*(ξ^2-2*ξ*marked.cost+2*s)*right.q =
    (ξ-marked.cost)*(marked.cost*marked.q-2*marked.α*marked.β*ξ*(a+marked.q))

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
