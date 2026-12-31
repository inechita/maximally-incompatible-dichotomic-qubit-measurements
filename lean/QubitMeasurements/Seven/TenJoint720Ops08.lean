import QubitMeasurements.Seven.TenJoint720Ops07

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector877 : Fin 15 → Fin 191 := ![0,168,2,43,3,16,161,6,7,9,10,11,12,13,14]

theorem node877 : Proves ledger selector877 := by
  refine divide (g := {2,0,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node872 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node873 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node874 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node875 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node876 (by decide +kernel)

def selector878 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,161,6,16,9,10,11,12,13,14]

def test878 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node878 : Proves ledger selector878 :=
  PaidTree.accepted (P := test878) (by decide +kernel)

def selector879 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,161,6,7,9,10,11,12,13,14]

theorem node879 : Proves ledger selector879 := by
  refine divide (g := {2,0,9,5,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node869 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node870 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node871 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node877 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node878 (by decide +kernel)

def selector880 : Fin 15 → Fin 191 := ![45,168,2,43,3,15,79,161,7,9,10,11,12,18,14]

def test880 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node880 : Proves ledger selector880 :=
  PaidTree.accepted (P := test880) (by decide +kernel)

def selector881 : Fin 15 → Fin 191 := ![0,168,45,43,3,15,79,161,7,9,10,11,12,18,14]

def test881 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node881 : Proves ledger selector881 :=
  PaidTree.accepted (P := test881) (by decide +kernel)

def selector882 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,79,161,7,45,10,11,12,18,14]

def test882 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node882 : Proves ledger selector882 :=
  PaidTree.accepted (P := test882) (by decide +kernel)

def selector883 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,79,161,45,9,10,11,12,18,14]

def test883 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node883 : Proves ledger selector883 :=
  PaidTree.accepted (P := test883) (by decide +kernel)

def selector884 : Fin 15 → Fin 191 := ![16,168,2,45,3,15,79,161,7,9,10,11,12,18,14]

def test884 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node884 : Proves ledger selector884 :=
  PaidTree.accepted (P := test884) (by decide +kernel)

def selector885 : Fin 15 → Fin 191 := ![0,168,16,45,3,15,79,161,7,9,10,11,12,18,14]

def test885 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node885 : Proves ledger selector885 :=
  PaidTree.accepted (P := test885) (by decide +kernel)

def selector886 : Fin 15 → Fin 191 := ![0,168,2,45,3,15,79,161,7,16,10,11,12,18,14]

def test886 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node886 : Proves ledger selector886 :=
  PaidTree.accepted (P := test886) (by decide +kernel)

def selector887 : Fin 15 → Fin 191 := ![0,168,2,45,3,16,79,161,7,9,10,11,12,18,14]

def test887 : PaidTree.Plan ledger 15 :=
  (.fork r98 3 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r155 5 7 (.endCut face574) (.fork r11 5 11 (.endCut face136) (.endCut face663))))) (.fork r97 3 11 (.fork r11 5 11 (.endCut face574) (.endCut face576)) (.fork r156 3 7 (.endCut face576) (.endCut face663))))

theorem node887 : Proves ledger selector887 :=
  PaidTree.accepted (P := test887) (by decide +kernel)

def selector888 : Fin 15 → Fin 191 := ![0,168,2,45,3,15,79,161,16,9,10,11,12,18,14]

def test888 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node888 : Proves ledger selector888 :=
  PaidTree.accepted (P := test888) (by decide +kernel)

def selector889 : Fin 15 → Fin 191 := ![0,168,2,45,3,15,79,161,7,9,10,11,12,18,14]

theorem node889 : Proves ledger selector889 := by
  refine divide (g := {0,2,9,5,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node884 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node885 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node886 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node887 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node888 (by decide +kernel)

def selector890 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,79,161,7,9,10,11,12,18,14]

theorem node890 : Proves ledger selector890 := by
  refine divide (g := {0,2,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node880 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node881 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node882 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node883 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node889 (by decide +kernel)

def selector891 : Fin 15 → Fin 191 := ![0,168,2,43,3,15,79,6,7,9,10,11,12,13,14]

def test891 : PaidTree.Plan ledger 15 :=
  (.fork r132 6 7 (.proved selector879 node879) (.fork r4 0 13 (.endCut face88) (.proved selector890 node890)))

theorem node891 : Proves ledger selector891 :=
  PaidTree.accepted (P := test891) (by decide +kernel)

def selector892 : Fin 15 → Fin 191 := ![0,1,45,43,3,15,79,168,7,9,10,11,12,13,14]

def test892 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node892 : Proves ledger selector892 :=
  PaidTree.accepted (P := test892) (by decide +kernel)

def selector893 : Fin 15 → Fin 191 := ![45,1,2,43,3,15,79,168,7,9,10,11,12,13,14]

def test893 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node893 : Proves ledger selector893 :=
  PaidTree.accepted (P := test893) (by decide +kernel)

def selector894 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,168,7,45,10,11,12,13,14]

def test894 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node894 : Proves ledger selector894 :=
  PaidTree.accepted (P := test894) (by decide +kernel)

def selector895 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,168,45,9,10,11,12,13,14]

def test895 : PaidTree.Plan ledger 15 :=
  (.fork r31 8 1 (.endCut face29) (.endCut face573))

theorem node895 : Proves ledger selector895 :=
  PaidTree.accepted (P := test895) (by decide +kernel)

def selector896 : Fin 15 → Fin 191 := ![16,1,2,45,3,15,79,168,7,9,10,11,12,13,14]

def test896 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node896 : Proves ledger selector896 :=
  PaidTree.accepted (P := test896) (by decide +kernel)

def selector897 : Fin 15 → Fin 191 := ![0,1,16,45,3,15,79,168,7,9,10,11,12,13,14]

def test897 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node897 : Proves ledger selector897 :=
  PaidTree.accepted (P := test897) (by decide +kernel)

def selector898 : Fin 15 → Fin 191 := ![0,1,2,45,3,15,79,168,7,16,10,11,12,13,14]

def test898 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node898 : Proves ledger selector898 :=
  PaidTree.accepted (P := test898) (by decide +kernel)

def selector899 : Fin 15 → Fin 191 := ![0,1,2,45,3,15,79,168,16,9,10,11,12,13,14]

def test899 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.fork r31 3 1 (.endCut face29) (.endCut face573)) (.fork r15 8 13 (.endCut face573) (.endCut face222)))

theorem node899 : Proves ledger selector899 :=
  PaidTree.accepted (P := test899) (by decide +kernel)

def selector900 : Fin 15 → Fin 191 := ![141,1,2,122,3,16,79,168,7,9,10,11,12,27,14]

def test900 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node900 : Proves ledger selector900 :=
  PaidTree.accepted (P := test900) (by decide +kernel)

def selector901 : Fin 15 → Fin 191 := ![0,1,141,122,3,16,79,168,7,9,10,11,12,27,14]

def test901 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node901 : Proves ledger selector901 :=
  PaidTree.accepted (P := test901) (by decide +kernel)

def selector902 : Fin 15 → Fin 191 := ![0,1,2,122,3,16,79,168,7,141,10,11,12,27,14]

def test902 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node902 : Proves ledger selector902 :=
  PaidTree.accepted (P := test902) (by decide +kernel)

def selector903 : Fin 15 → Fin 191 := ![0,1,2,122,3,16,141,168,7,9,10,11,12,27,14]

def test903 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node903 : Proves ledger selector903 :=
  PaidTree.accepted (P := test903) (by decide +kernel)

def selector904 : Fin 15 → Fin 191 := ![0,1,2,122,3,16,79,168,141,9,10,11,12,27,14]

def test904 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node904 : Proves ledger selector904 :=
  PaidTree.accepted (P := test904) (by decide +kernel)

def selector905 : Fin 15 → Fin 191 := ![0,141,2,122,3,16,79,168,7,9,10,11,12,27,14]

def test905 : PaidTree.Plan ledger 15 :=
  (.fork r94 0 11 (.endCut face465) (.fork r159 13 11 (.endCut face663) (.fork r157 0 13 (.endCut face465) (.endCut face663))))

theorem node905 : Proves ledger selector905 :=
  PaidTree.accepted (P := test905) (by decide +kernel)

def selector906 : Fin 15 → Fin 191 := ![0,1,2,122,3,16,79,168,7,9,10,11,12,27,14]

theorem node906 : Proves ledger selector906 := by
  refine divide (g := {0,2,9,6,8,1}) (t := 141) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 141) node900 (by decide +kernel)
  · exact take_child (i := 2) (t := 141) node901 (by decide +kernel)
  · exact take_child (i := 9) (t := 141) node902 (by decide +kernel)
  · exact take_child (i := 6) (t := 141) node903 (by decide +kernel)
  · exact take_child (i := 8) (t := 141) node904 (by decide +kernel)
  · exact take_child (i := 1) (t := 141) node905 (by decide +kernel)

def selector907 : Fin 15 → Fin 191 := ![0,1,2,45,3,16,79,168,7,9,10,11,12,13,14]

def test907 : PaidTree.Plan ledger 15 :=
  (.fork r163 3 13 (.fork r15 5 13 (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r158 0 3 (.endCut face465) (.fork r157 0 5 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r95 0 3 (.endCut face465) (.fork r78 0 5 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))))))))) (.fork r158 0 3 (.endCut face465) (.proved selector906 node906))) (.fork r162 3 13 (.fork r160 5 13 (.fork r158 0 13 (.endCut face465) (.fork r95 0 13 (.endCut face465) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r31 3 1 (.fork r161 5 13 (.endCut face505) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r97 3 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face663)))))

theorem node907 : Proves ledger selector907 :=
  PaidTree.accepted (P := test907) (by decide +kernel)

def selector908 : Fin 15 → Fin 191 := ![0,1,2,45,3,15,79,168,7,9,10,11,12,13,14]

theorem node908 : Proves ledger selector908 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node896 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node897 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node898 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node899 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node907 (by decide +kernel)

def selector909 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,168,7,9,10,11,12,13,14]

theorem node909 : Proves ledger selector909 := by
  refine divide (g := {2,0,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node892 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node893 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node894 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node895 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node908 (by decide +kernel)

def selector910 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,6,7,9,10,11,12,13,14]

theorem node910 : Proves ledger selector910 := by
  refine divide (g := {0,2,9,8,6,3,1,7}) (t := 168) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 168) node853 (by decide +kernel)
  · exact take_child (i := 2) (t := 168) node854 (by decide +kernel)
  · exact take_child (i := 9) (t := 168) node855 (by decide +kernel)
  · exact take_child (i := 8) (t := 168) node856 (by decide +kernel)
  · exact take_child (i := 6) (t := 168) node862 (by decide +kernel)
  · exact take_child (i := 3) (t := 168) node868 (by decide +kernel)
  · exact take_child (i := 1) (t := 168) node891 (by decide +kernel)
  · exact take_child (i := 7) (t := 168) node909 (by decide +kernel)

def selector911 : Fin 15 → Fin 191 := ![53,1,2,43,79,15,48,6,7,9,10,11,12,13,14]

def test911 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node911 : Proves ledger selector911 :=
  PaidTree.accepted (P := test911) (by decide +kernel)

def selector912 : Fin 15 → Fin 191 := ![0,1,53,43,79,15,48,6,7,9,10,11,12,13,14]

def test912 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node912 : Proves ledger selector912 :=
  PaidTree.accepted (P := test912) (by decide +kernel)

def selector913 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,6,7,53,10,11,12,13,14]

def test913 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node913 : Proves ledger selector913 :=
  PaidTree.accepted (P := test913) (by decide +kernel)

def selector914 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,6,53,9,10,11,12,13,14]

def test914 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node914 : Proves ledger selector914 :=
  PaidTree.accepted (P := test914) (by decide +kernel)

def selector915 : Fin 15 → Fin 191 := ![117,1,2,43,79,15,53,6,7,9,10,11,12,13,14]

def test915 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node915 : Proves ledger selector915 :=
  PaidTree.accepted (P := test915) (by decide +kernel)

def selector916 : Fin 15 → Fin 191 := ![0,1,117,43,79,15,53,6,7,9,10,11,12,13,14]

def test916 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node916 : Proves ledger selector916 :=
  PaidTree.accepted (P := test916) (by decide +kernel)

def selector917 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,53,6,7,117,10,11,12,13,14]

def test917 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node917 : Proves ledger selector917 :=
  PaidTree.accepted (P := test917) (by decide +kernel)

def selector918 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,53,6,117,9,10,11,12,13,14]

def test918 : PaidTree.Plan ledger 15 :=
  (.endCut face590)

theorem node918 : Proves ledger selector918 :=
  PaidTree.accepted (P := test918) (by decide +kernel)

def selector919 : Fin 15 → Fin 191 := ![0,1,16,43,175,15,53,6,7,9,10,11,12,13,14]

def test919 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node919 : Proves ledger selector919 :=
  PaidTree.accepted (P := test919) (by decide +kernel)

def selector920 : Fin 15 → Fin 191 := ![0,1,2,43,175,16,53,6,7,9,10,11,12,13,14]

def test920 : PaidTree.Plan ledger 15 :=
  (.endCut face592)

theorem node920 : Proves ledger selector920 :=
  PaidTree.accepted (P := test920) (by decide +kernel)

def selector921 : Fin 15 → Fin 191 := ![16,1,2,43,175,15,53,6,7,9,10,11,12,13,14]

def test921 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node921 : Proves ledger selector921 :=
  PaidTree.accepted (P := test921) (by decide +kernel)

def selector922 : Fin 15 → Fin 191 := ![0,1,2,43,175,15,53,6,7,16,10,11,12,13,14]

def test922 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node922 : Proves ledger selector922 :=
  PaidTree.accepted (P := test922) (by decide +kernel)

def selector923 : Fin 15 → Fin 191 := ![0,1,2,43,175,15,53,6,16,9,10,11,12,13,14]

def test923 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node923 : Proves ledger selector923 :=
  PaidTree.accepted (P := test923) (by decide +kernel)

def selector924 : Fin 15 → Fin 191 := ![0,1,2,43,175,15,53,6,7,9,10,11,12,13,14]

theorem node924 : Proves ledger selector924 := by
  refine divide (g := {2,5,0,9,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node919 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node920 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node921 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node922 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node923 (by decide +kernel)

def selector925 : Fin 15 → Fin 191 := ![0,1,2,43,169,16,53,6,7,9,10,11,12,13,175]

def test925 : PaidTree.Plan ledger 15 :=
  (.endCut face592)

theorem node925 : Proves ledger selector925 :=
  PaidTree.accepted (P := test925) (by decide +kernel)

def selector926 : Fin 15 → Fin 191 := ![0,1,16,43,169,15,53,6,7,9,10,11,12,13,175]

def test926 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node926 : Proves ledger selector926 :=
  PaidTree.accepted (P := test926) (by decide +kernel)

def selector927 : Fin 15 → Fin 191 := ![16,1,2,43,169,15,53,6,7,9,10,11,12,13,175]

def test927 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node927 : Proves ledger selector927 :=
  PaidTree.accepted (P := test927) (by decide +kernel)

def selector928 : Fin 15 → Fin 191 := ![0,1,2,43,169,15,53,6,7,16,10,11,12,13,175]

def test928 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node928 : Proves ledger selector928 :=
  PaidTree.accepted (P := test928) (by decide +kernel)

def selector929 : Fin 15 → Fin 191 := ![0,1,2,43,169,15,53,6,16,9,10,11,12,13,175]

def test929 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node929 : Proves ledger selector929 :=
  PaidTree.accepted (P := test929) (by decide +kernel)

def selector930 : Fin 15 → Fin 191 := ![0,1,2,43,169,15,53,6,7,9,10,11,12,13,175]

theorem node930 : Proves ledger selector930 := by
  refine divide (g := {5,2,0,9,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 16) node925 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node926 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node927 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node928 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node929 (by decide +kernel)

def selector931 : Fin 15 → Fin 191 := ![0,1,2,43,149,17,53,169,7,9,10,11,12,13,175]

def test931 : PaidTree.Plan ledger 15 :=
  (.endCut face272)

theorem node931 : Proves ledger selector931 :=
  PaidTree.accepted (P := test931) (by decide +kernel)

def selector932 : Fin 15 → Fin 191 := ![0,1,17,43,149,15,53,169,7,9,10,11,12,13,175]

def test932 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node932 : Proves ledger selector932 :=
  PaidTree.accepted (P := test932) (by decide +kernel)

def selector933 : Fin 15 → Fin 191 := ![17,1,2,43,149,15,53,169,7,9,10,11,12,13,175]

def test933 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node933 : Proves ledger selector933 :=
  PaidTree.accepted (P := test933) (by decide +kernel)

def selector934 : Fin 15 → Fin 191 := ![0,1,2,43,149,15,53,169,7,17,10,11,12,13,175]

def test934 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node934 : Proves ledger selector934 :=
  PaidTree.accepted (P := test934) (by decide +kernel)

def selector935 : Fin 15 → Fin 191 := ![0,1,2,43,149,15,53,169,17,9,10,11,12,13,175]

def test935 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node935 : Proves ledger selector935 :=
  PaidTree.accepted (P := test935) (by decide +kernel)

def selector936 : Fin 15 → Fin 191 := ![0,17,2,43,149,15,53,169,7,9,10,11,12,13,175]

def test936 : PaidTree.Plan ledger 15 :=
  (.endCut face596)

theorem node936 : Proves ledger selector936 :=
  PaidTree.accepted (P := test936) (by decide +kernel)

def selector937 : Fin 15 → Fin 191 := ![0,1,2,43,149,15,53,169,7,9,10,11,12,13,175]

theorem node937 : Proves ledger selector937 := by
  refine divide (g := {5,2,0,9,8,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node931 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node932 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node933 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node934 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node935 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node936 (by decide +kernel)

def selector938 : Fin 15 → Fin 191 := ![0,1,17,43,121,15,53,169,7,9,10,11,12,149,175]

def test938 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node938 : Proves ledger selector938 :=
  PaidTree.accepted (P := test938) (by decide +kernel)

def selector939 : Fin 15 → Fin 191 := ![0,1,2,43,121,17,53,169,7,9,10,11,12,149,175]

def test939 : PaidTree.Plan ledger 15 :=
  (.endCut face272)

theorem node939 : Proves ledger selector939 :=
  PaidTree.accepted (P := test939) (by decide +kernel)

def selector940 : Fin 15 → Fin 191 := ![17,1,2,43,121,15,53,169,7,9,10,11,12,149,175]

def test940 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node940 : Proves ledger selector940 :=
  PaidTree.accepted (P := test940) (by decide +kernel)

def selector941 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,53,169,7,17,10,11,12,149,175]

def test941 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node941 : Proves ledger selector941 :=
  PaidTree.accepted (P := test941) (by decide +kernel)

def selector942 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,53,169,17,9,10,11,12,149,175]

def test942 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node942 : Proves ledger selector942 :=
  PaidTree.accepted (P := test942) (by decide +kernel)

def selector943 : Fin 15 → Fin 191 := ![0,17,2,43,121,15,53,169,7,9,10,11,12,149,175]

def test943 : PaidTree.Plan ledger 15 :=
  (.endCut face596)

theorem node943 : Proves ledger selector943 :=
  PaidTree.accepted (P := test943) (by decide +kernel)

def selector944 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,53,169,7,9,10,11,12,149,175]

theorem node944 : Proves ledger selector944 := by
  refine divide (g := {2,5,0,9,8,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node938 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node939 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node940 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node941 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node942 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node943 (by decide +kernel)

def selector945 : Fin 15 → Fin 191 := ![0,1,2,43,117,15,53,6,7,9,10,11,12,13,14]

def test945 : PaidTree.Plan ledger 15 :=
  (.fork r167 4 14 (.proved selector924 node924) (.fork r166 4 7 (.proved selector930 node930) (.fork r165 4 13 (.proved selector937 node937) (.fork r164 1 4 (.endCut face597) (.proved selector944 node944)))))

theorem node945 : Proves ledger selector945 :=
  PaidTree.accepted (P := test945) (by decide +kernel)

def selector946 : Fin 15 → Fin 191 := ![16,1,2,117,79,15,53,6,7,9,10,11,12,13,14]

def test946 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node946 : Proves ledger selector946 :=
  PaidTree.accepted (P := test946) (by decide +kernel)

def selector947 : Fin 15 → Fin 191 := ![0,1,16,117,79,15,53,6,7,9,10,11,12,13,14]

def test947 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node947 : Proves ledger selector947 :=
  PaidTree.accepted (P := test947) (by decide +kernel)

def selector948 : Fin 15 → Fin 191 := ![0,1,2,117,79,15,53,6,7,16,10,11,12,13,14]

def test948 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node948 : Proves ledger selector948 :=
  PaidTree.accepted (P := test948) (by decide +kernel)

def selector949 : Fin 15 → Fin 191 := ![0,1,2,117,79,15,53,6,16,9,10,11,12,13,14]

def test949 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face590) (.fork r168 6 11 (.fork r15 8 13 (.endCut face573) (.endCut face222)) (.endCut face600)))

theorem node949 : Proves ledger selector949 :=
  PaidTree.accepted (P := test949) (by decide +kernel)

def selector950 : Fin 15 → Fin 191 := ![141,1,2,149,79,16,53,28,7,9,10,11,12,177,14]

def test950 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node950 : Proves ledger selector950 :=
  PaidTree.accepted (P := test950) (by decide +kernel)

def selector951 : Fin 15 → Fin 191 := ![0,1,141,149,79,16,53,28,7,9,10,11,12,177,14]

def test951 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node951 : Proves ledger selector951 :=
  PaidTree.accepted (P := test951) (by decide +kernel)

def selector952 : Fin 15 → Fin 191 := ![0,1,2,149,79,16,53,28,7,141,10,11,12,177,14]

def test952 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node952 : Proves ledger selector952 :=
  PaidTree.accepted (P := test952) (by decide +kernel)

def selector953 : Fin 15 → Fin 191 := ![0,1,2,149,79,16,53,28,141,9,10,11,12,177,14]

def test953 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node953 : Proves ledger selector953 :=
  PaidTree.accepted (P := test953) (by decide +kernel)

def selector954 : Fin 15 → Fin 191 := ![0,1,2,149,141,16,53,28,7,9,10,11,12,177,14]

def test954 : PaidTree.Plan ledger 15 :=
  (.endCut face478)

theorem node954 : Proves ledger selector954 :=
  PaidTree.accepted (P := test954) (by decide +kernel)

def selector955 : Fin 15 → Fin 191 := ![0,141,2,149,79,16,53,28,7,9,10,11,12,177,14]

def test955 : PaidTree.Plan ledger 15 :=
  (.fork r172 6 3 (.fork r170 0 3 (.endCut face465) (.fork r11 5 11 (.endCut face614) (.endCut face663))) (.fork r171 6 13 (.fork r11 5 11 (.endCut face614) (.endCut face663)) (.fork r168 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face627))))

theorem node955 : Proves ledger selector955 :=
  PaidTree.accepted (P := test955) (by decide +kernel)

def selector956 : Fin 15 → Fin 191 := ![0,1,2,149,79,16,53,28,7,9,10,11,12,177,14]

theorem node956 : Proves ledger selector956 := by
  refine divide (g := {0,2,9,8,4,1}) (t := 141) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 141) node950 (by decide +kernel)
  · exact take_child (i := 2) (t := 141) node951 (by decide +kernel)
  · exact take_child (i := 9) (t := 141) node952 (by decide +kernel)
  · exact take_child (i := 8) (t := 141) node953 (by decide +kernel)
  · exact take_child (i := 4) (t := 141) node954 (by decide +kernel)
  · exact take_child (i := 1) (t := 141) node955 (by decide +kernel)

def selector957 : Fin 15 → Fin 191 := ![0,1,2,117,79,16,53,6,7,9,10,11,12,13,14]

def test957 : PaidTree.Plan ledger 15 :=
  (.fork r165 3 13 (.fork r173 6 13 (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r140 7 5 (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r170 0 3 (.endCut face465) (.fork r169 0 6 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face234))))) (.fork r170 0 3 (.endCut face465) (.fork r169 0 6 (.endCut face465) (.fork r11 5 11 (.endCut face234) (.endCut face627))))) (.fork r132 4 7 (.endCut face9) (.fork r39 0 13 (.endCut face465) (.fork r170 0 3 (.endCut face465) (.fork r169 0 6 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face234))))))))) (.fork r140 7 5 (.proved selector956 node956) (.fork r172 6 3 (.fork r132 4 7 (.endCut face9) (.fork r170 0 3 (.endCut face465) (.fork r169 0 13 (.endCut face465) (.endCut face234)))) (.fork r171 6 13 (.fork r132 4 7 (.endCut face9) (.fork r169 0 13 (.endCut face465) (.endCut face505))) (.fork r132 4 7 (.endCut face478) (.endCut face623)))))) (.fork r177 7 3 (.fork r175 3 13 (.fork r170 0 13 (.endCut face465) (.fork r168 6 11 (.fork r11 5 11 (.endCut face234) (.endCut face627)) (.endCut face627))) (.fork r167 3 14 (.fork r168 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face627)) (.fork r174 3 11 (.fork r168 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face627)) (.endCut face628)))) (.fork r140 7 5 (.fork r172 6 13 (.fork r176 5 13 (.fork r170 0 13 (.endCut face465) (.endCut face234)) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r11 5 11 (.endCut face623) (.endCut face627))) (.fork r132 4 7 (.endCut face478) (.fork r172 6 13 (.fork r170 0 13 (.endCut face465) (.endCut face234)) (.endCut face623))))))

theorem node957 : Proves ledger selector957 :=
  PaidTree.accepted (P := test957) (by decide +kernel)

def selector958 : Fin 15 → Fin 191 := ![0,1,2,117,79,15,53,6,7,9,10,11,12,13,14]

theorem node958 : Proves ledger selector958 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node946 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node947 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node948 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node949 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node957 (by decide +kernel)

def selector959 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,53,6,7,9,10,11,12,13,14]

theorem node959 : Proves ledger selector959 := by
  refine divide (g := {0,2,9,8,4,3}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 117) node915 (by decide +kernel)
  · exact take_child (i := 2) (t := 117) node916 (by decide +kernel)
  · exact take_child (i := 9) (t := 117) node917 (by decide +kernel)
  · exact take_child (i := 8) (t := 117) node918 (by decide +kernel)
  · exact take_child (i := 4) (t := 117) node945 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node958 (by decide +kernel)

def selector960 : Fin 15 → Fin 191 := ![16,1,2,53,79,15,73,6,7,9,10,11,12,18,14]

def test960 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node960 : Proves ledger selector960 :=
  PaidTree.accepted (P := test960) (by decide +kernel)

def selector961 : Fin 15 → Fin 191 := ![0,1,16,53,79,15,73,6,7,9,10,11,12,18,14]

def test961 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node961 : Proves ledger selector961 :=
  PaidTree.accepted (P := test961) (by decide +kernel)

def selector962 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,73,6,7,16,10,11,12,18,14]

def test962 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node962 : Proves ledger selector962 :=
  PaidTree.accepted (P := test962) (by decide +kernel)

def selector963 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,73,6,16,9,10,11,12,18,14]

def test963 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.endCut face222))

theorem node963 : Proves ledger selector963 :=
  PaidTree.accepted (P := test963) (by decide +kernel)

def selector964 : Fin 15 → Fin 191 := ![85,1,2,183,79,28,73,6,7,9,10,11,12,26,14]

def test964 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node964 : Proves ledger selector964 :=
  PaidTree.accepted (P := test964) (by decide +kernel)

def selector965 : Fin 15 → Fin 191 := ![0,1,2,183,79,28,73,6,7,85,10,11,12,26,14]

def test965 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node965 : Proves ledger selector965 :=
  PaidTree.accepted (P := test965) (by decide +kernel)

def selector966 : Fin 15 → Fin 191 := ![0,1,85,183,79,28,73,6,7,9,10,11,12,26,14]

def test966 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node966 : Proves ledger selector966 :=
  PaidTree.accepted (P := test966) (by decide +kernel)

def selector967 : Fin 15 → Fin 191 := ![0,1,2,183,85,28,73,6,7,9,10,11,12,26,14]

def test967 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node967 : Proves ledger selector967 :=
  PaidTree.accepted (P := test967) (by decide +kernel)

def selector968 : Fin 15 → Fin 191 := ![0,1,2,183,79,28,73,6,85,9,10,11,12,26,14]

def test968 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node968 : Proves ledger selector968 :=
  PaidTree.accepted (P := test968) (by decide +kernel)

def selector969 : Fin 15 → Fin 191 := ![0,1,2,183,79,28,73,6,7,9,10,11,12,26,14]

theorem node969 : Proves ledger selector969 := by
  refine divide (g := {0,9,2,4,8}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node964 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node965 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node966 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node967 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node968 (by decide +kernel)

def selector970 : Fin 15 → Fin 191 := ![0,1,2,53,79,16,73,6,7,9,10,11,12,18,14]

def test970 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.fork r140 7 5 (.fork r178 3 13 (.fork r39 0 13 (.endCut face465) (.fork r64 5 13 (.fork r38 2 13 (.endCut face101) (.endCut face505)) (.fork r5 5 1 (.endCut face505) (.fork r11 5 11 (.endCut face505) (.endCut face627))))) (.fork r168 3 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face627))) (.fork r178 3 13 (.proved selector969 node969) (.fork r132 4 7 (.endCut face478) (.endCut face623)))))

theorem node970 : Proves ledger selector970 :=
  PaidTree.accepted (P := test970) (by decide +kernel)

def selector971 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,73,6,7,9,10,11,12,18,14]

theorem node971 : Proves ledger selector971 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node960 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node961 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node962 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node963 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node970 (by decide +kernel)

def selector972 : Fin 15 → Fin 191 := ![16,1,2,53,79,15,48,6,7,9,10,73,12,18,14]

def test972 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node972 : Proves ledger selector972 :=
  PaidTree.accepted (P := test972) (by decide +kernel)

def selector973 : Fin 15 → Fin 191 := ![0,1,16,53,79,15,48,6,7,9,10,73,12,18,14]

def test973 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node973 : Proves ledger selector973 :=
  PaidTree.accepted (P := test973) (by decide +kernel)

def selector974 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,48,6,7,16,10,73,12,18,14]

def test974 : PaidTree.Plan ledger 15 :=
  (.endCut face642)

theorem node974 : Proves ledger selector974 :=
  PaidTree.accepted (P := test974) (by decide +kernel)

def selector975 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,48,6,16,9,10,73,12,18,14]

def test975 : PaidTree.Plan ledger 15 :=
  (.fork r5 8 1 (.endCut face29) (.fork r77 8 11 (.endCut face29) (.endCut face171)))

theorem node975 : Proves ledger selector975 :=
  PaidTree.accepted (P := test975) (by decide +kernel)

def selector976 : Fin 15 → Fin 191 := ![49,1,2,53,79,16,48,6,7,9,10,73,12,18,14]

def test976 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node976 : Proves ledger selector976 :=
  PaidTree.accepted (P := test976) (by decide +kernel)

def selector977 : Fin 15 → Fin 191 := ![0,1,2,53,79,16,48,6,7,49,10,73,12,18,14]

def test977 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node977 : Proves ledger selector977 :=
  PaidTree.accepted (P := test977) (by decide +kernel)

def selector978 : Fin 15 → Fin 191 := ![0,1,49,53,79,16,48,6,7,9,10,73,12,18,14]

def test978 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face101) (.endCut face643))

theorem node978 : Proves ledger selector978 :=
  PaidTree.accepted (P := test978) (by decide +kernel)

def selector979 : Fin 15 → Fin 191 := ![0,1,2,53,79,16,48,6,49,9,10,73,12,18,14]

def test979 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.fork r30 8 12 (.endCut face29) (.endCut face644)) (.fork r50 8 11 (.fork r77 5 11 (.endCut face29) (.endCut face174)) (.endCut face174)))

theorem node979 : Proves ledger selector979 :=
  PaidTree.accepted (P := test979) (by decide +kernel)

def selector980 : Fin 15 → Fin 191 := ![85,17,2,178,79,16,98,6,7,9,10,73,12,18,14]

def test980 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node980 : Proves ledger selector980 :=
  PaidTree.accepted (P := test980) (by decide +kernel)

def selector981 : Fin 15 → Fin 191 := ![0,17,85,178,79,16,98,6,7,9,10,73,12,18,14]

def test981 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node981 : Proves ledger selector981 :=
  PaidTree.accepted (P := test981) (by decide +kernel)

def selector982 : Fin 15 → Fin 191 := ![0,17,2,178,79,16,98,6,7,85,10,73,12,18,14]

def test982 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node982 : Proves ledger selector982 :=
  PaidTree.accepted (P := test982) (by decide +kernel)

def selector983 : Fin 15 → Fin 191 := ![0,17,2,178,79,16,98,6,85,9,10,73,12,18,14]

def test983 : PaidTree.Plan ledger 15 :=
  (.endCut face647)

theorem node983 : Proves ledger selector983 :=
  PaidTree.accepted (P := test983) (by decide +kernel)

def selector984 : Fin 15 → Fin 191 := ![0,17,2,178,85,16,98,6,7,9,10,73,12,18,14]

def test984 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node984 : Proves ledger selector984 :=
  PaidTree.accepted (P := test984) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
