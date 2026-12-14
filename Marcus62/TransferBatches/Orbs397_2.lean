module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_2` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_2_s0 : OrbTree :=
  .node 91 (1, 0, 3, 16, 20, 17)
  (.node 90 (1, 0, 3, 16, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s0_ok : Orbs397_2_s0.allOk = true := by decide
private theorem Orbs397_2_s0_sz : Orbs397_2_s0.size = 2 := by decide

def Orbs397_2_s1 : OrbTree :=
  .node 94 (1, 0, 15, 15, 20, 20)
  (.node 93 (1, 0, 3, 20, 17, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s1_ok : Orbs397_2_s1.allOk = true := by decide
private theorem Orbs397_2_s1_sz : Orbs397_2_s1.size = 2 := by decide

private theorem Orbs397_2_n2_vok : checkOrbRep (1, 0, 3, 20, 16, 17) = true := by decide
def Orbs397_2_n2 : OrbTree := .node 92 (1, 0, 3, 20, 16, 17) Orbs397_2_s0 Orbs397_2_s1
theorem Orbs397_2_n2_ok : Orbs397_2_n2.allOk = true := by simp [Orbs397_2_n2, OrbTree.allOk, Orbs397_2_n2_vok, Orbs397_2_s0_ok, Orbs397_2_s1_ok]
theorem Orbs397_2_n2_sz : Orbs397_2_n2.size = 5 := by simp [Orbs397_2_n2, OrbTree.size, Orbs397_2_s0_sz, Orbs397_2_s1_sz]

def Orbs397_2_s3 : OrbTree :=
  .node 97 (1, 0, 15, 18, 20, 17)
  (.node 96 (1, 0, 15, 16, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s3_ok : Orbs397_2_s3.allOk = true := by decide
private theorem Orbs397_2_s3_sz : Orbs397_2_s3.size = 2 := by decide

def Orbs397_2_s4 : OrbTree :=
  .node 100 (1, 0, 18, 17, 17, 18)
  (.node 99 (1, 0, 15, 20, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s4_ok : Orbs397_2_s4.allOk = true := by decide
private theorem Orbs397_2_s4_sz : Orbs397_2_s4.size = 2 := by decide

private theorem Orbs397_2_n5_vok : checkOrbRep (1, 0, 15, 20, 15, 20) = true := by decide
def Orbs397_2_n5 : OrbTree := .node 98 (1, 0, 15, 20, 15, 20) Orbs397_2_s3 Orbs397_2_s4
theorem Orbs397_2_n5_ok : Orbs397_2_n5.allOk = true := by simp [Orbs397_2_n5, OrbTree.allOk, Orbs397_2_n5_vok, Orbs397_2_s3_ok, Orbs397_2_s4_ok]
theorem Orbs397_2_n5_sz : Orbs397_2_n5.size = 5 := by simp [Orbs397_2_n5, OrbTree.size, Orbs397_2_s3_sz, Orbs397_2_s4_sz]

private theorem Orbs397_2_n6_vok : checkOrbRep (1, 0, 15, 16, 19, 20) = true := by decide
def Orbs397_2_n6 : OrbTree := .node 95 (1, 0, 15, 16, 19, 20) Orbs397_2_n2 Orbs397_2_n5
theorem Orbs397_2_n6_ok : Orbs397_2_n6.allOk = true := by simp [Orbs397_2_n6, OrbTree.allOk, Orbs397_2_n6_vok, Orbs397_2_n2_ok, Orbs397_2_n5_ok]
theorem Orbs397_2_n6_sz : Orbs397_2_n6.size = 11 := by simp [Orbs397_2_n6, OrbTree.size, Orbs397_2_n2_sz, Orbs397_2_n5_sz]

def Orbs397_2_s7 : OrbTree :=
  .node 103 (1, 2, 0, 4, 19, 19)
  (.node 102 (1, 2, 0, 4, 5, 3) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s7_ok : Orbs397_2_s7.allOk = true := by decide
private theorem Orbs397_2_s7_sz : Orbs397_2_s7.size = 2 := by decide

def Orbs397_2_s8 : OrbTree :=
  .node 106 (1, 2, 0, 20, 19, 18)
  (.node 105 (1, 2, 0, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s8_ok : Orbs397_2_s8.allOk = true := by decide
private theorem Orbs397_2_s8_sz : Orbs397_2_s8.size = 2 := by decide

private theorem Orbs397_2_n9_vok : checkOrbRep (1, 2, 0, 18, 19, 20) = true := by decide
def Orbs397_2_n9 : OrbTree := .node 104 (1, 2, 0, 18, 19, 20) Orbs397_2_s7 Orbs397_2_s8
theorem Orbs397_2_n9_ok : Orbs397_2_n9.allOk = true := by simp [Orbs397_2_n9, OrbTree.allOk, Orbs397_2_n9_vok, Orbs397_2_s7_ok, Orbs397_2_s8_ok]
theorem Orbs397_2_n9_sz : Orbs397_2_n9.size = 5 := by simp [Orbs397_2_n9, OrbTree.size, Orbs397_2_s7_sz, Orbs397_2_s8_sz]

def Orbs397_2_s10 : OrbTree :=
  .node 109 (1, 2, 3, 4, 10, 10)
  (.node 108 (1, 2, 3, 4, 5, 0) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s10_ok : Orbs397_2_s10.allOk = true := by decide
private theorem Orbs397_2_s10_sz : Orbs397_2_s10.size = 2 := by decide

def Orbs397_2_s11 : OrbTree :=
  .node 111 (1, 2, 3, 9, 10, 20) .leaf .leaf
private theorem Orbs397_2_s11_ok : Orbs397_2_s11.allOk = true := by decide
private theorem Orbs397_2_s11_sz : Orbs397_2_s11.size = 1 := by decide

private theorem Orbs397_2_n12_vok : checkOrbRep (1, 2, 3, 9, 5, 9) = true := by decide
def Orbs397_2_n12 : OrbTree := .node 110 (1, 2, 3, 9, 5, 9) Orbs397_2_s10 Orbs397_2_s11
theorem Orbs397_2_n12_ok : Orbs397_2_n12.allOk = true := by simp [Orbs397_2_n12, OrbTree.allOk, Orbs397_2_n12_vok, Orbs397_2_s10_ok, Orbs397_2_s11_ok]
theorem Orbs397_2_n12_sz : Orbs397_2_n12.size = 4 := by simp [Orbs397_2_n12, OrbTree.size, Orbs397_2_s10_sz, Orbs397_2_s11_sz]

private theorem Orbs397_2_n13_vok : checkOrbRep (1, 2, 3, 0, 20, 20) = true := by decide
def Orbs397_2_n13 : OrbTree := .node 107 (1, 2, 3, 0, 20, 20) Orbs397_2_n9 Orbs397_2_n12
theorem Orbs397_2_n13_ok : Orbs397_2_n13.allOk = true := by simp [Orbs397_2_n13, OrbTree.allOk, Orbs397_2_n13_vok, Orbs397_2_n9_ok, Orbs397_2_n12_ok]
theorem Orbs397_2_n13_sz : Orbs397_2_n13.size = 10 := by simp [Orbs397_2_n13, OrbTree.size, Orbs397_2_n9_sz, Orbs397_2_n12_sz]

private theorem Orbs397_2_n14_vok : checkOrbRep (1, 0, 18, 17, 19, 16) = true := by decide
def Orbs397_2_n14 : OrbTree := .node 101 (1, 0, 18, 17, 19, 16) Orbs397_2_n6 Orbs397_2_n13
theorem Orbs397_2_n14_ok : Orbs397_2_n14.allOk = true := by simp [Orbs397_2_n14, OrbTree.allOk, Orbs397_2_n14_vok, Orbs397_2_n6_ok, Orbs397_2_n13_ok]
theorem Orbs397_2_n14_sz : Orbs397_2_n14.size = 22 := by simp [Orbs397_2_n14, OrbTree.size, Orbs397_2_n6_sz, Orbs397_2_n13_sz]

def Orbs397_2_s15 : OrbTree :=
  .node 114 (1, 2, 3, 20, 10, 9)
  (.node 113 (1, 2, 3, 20, 9, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s15_ok : Orbs397_2_s15.allOk = true := by decide
private theorem Orbs397_2_s15_sz : Orbs397_2_s15.size = 2 := by decide

def Orbs397_2_s16 : OrbTree :=
  .node 117 (1, 2, 8, 4, 19, 10)
  (.node 116 (1, 2, 8, 4, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s16_ok : Orbs397_2_s16.allOk = true := by decide
private theorem Orbs397_2_s16_sz : Orbs397_2_s16.size = 2 := by decide

private theorem Orbs397_2_n17_vok : checkOrbRep (1, 2, 8, 4, 5, 8) = true := by decide
def Orbs397_2_n17 : OrbTree := .node 115 (1, 2, 8, 4, 5, 8) Orbs397_2_s15 Orbs397_2_s16
theorem Orbs397_2_n17_ok : Orbs397_2_n17.allOk = true := by simp [Orbs397_2_n17, OrbTree.allOk, Orbs397_2_n17_vok, Orbs397_2_s15_ok, Orbs397_2_s16_ok]
theorem Orbs397_2_n17_sz : Orbs397_2_n17.size = 5 := by simp [Orbs397_2_n17, OrbTree.size, Orbs397_2_s15_sz, Orbs397_2_s16_sz]

def Orbs397_2_s18 : OrbTree :=
  .node 120 (1, 2, 8, 9, 19, 20)
  (.node 119 (1, 2, 8, 9, 5, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s18_ok : Orbs397_2_s18.allOk = true := by decide
private theorem Orbs397_2_s18_sz : Orbs397_2_s18.size = 2 := by decide

def Orbs397_2_s19 : OrbTree :=
  .node 122 (1, 2, 8, 18, 5, 9) .leaf .leaf
private theorem Orbs397_2_s19_ok : Orbs397_2_s19.allOk = true := by decide
private theorem Orbs397_2_s19_sz : Orbs397_2_s19.size = 1 := by decide

private theorem Orbs397_2_n20_vok : checkOrbRep (1, 2, 8, 9, 20, 19) = true := by decide
def Orbs397_2_n20 : OrbTree := .node 121 (1, 2, 8, 9, 20, 19) Orbs397_2_s18 Orbs397_2_s19
theorem Orbs397_2_n20_ok : Orbs397_2_n20.allOk = true := by simp [Orbs397_2_n20, OrbTree.allOk, Orbs397_2_n20_vok, Orbs397_2_s18_ok, Orbs397_2_s19_ok]
theorem Orbs397_2_n20_sz : Orbs397_2_n20.size = 4 := by simp [Orbs397_2_n20, OrbTree.size, Orbs397_2_s18_sz, Orbs397_2_s19_sz]

private theorem Orbs397_2_n21_vok : checkOrbRep (1, 2, 8, 8, 20, 20) = true := by decide
def Orbs397_2_n21 : OrbTree := .node 118 (1, 2, 8, 8, 20, 20) Orbs397_2_n17 Orbs397_2_n20
theorem Orbs397_2_n21_ok : Orbs397_2_n21.allOk = true := by simp [Orbs397_2_n21, OrbTree.allOk, Orbs397_2_n21_vok, Orbs397_2_n17_ok, Orbs397_2_n20_ok]
theorem Orbs397_2_n21_sz : Orbs397_2_n21.size = 10 := by simp [Orbs397_2_n21, OrbTree.size, Orbs397_2_n17_sz, Orbs397_2_n20_sz]

def Orbs397_2_s22 : OrbTree :=
  .node 125 (1, 2, 8, 20, 8, 20)
  (.node 124 (1, 2, 8, 18, 20, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s22_ok : Orbs397_2_s22.allOk = true := by decide
private theorem Orbs397_2_s22_sz : Orbs397_2_s22.size = 2 := by decide

def Orbs397_2_s23 : OrbTree :=
  .node 128 (1, 2, 18, 5, 8, 9)
  (.node 127 (1, 2, 8, 20, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s23_ok : Orbs397_2_s23.allOk = true := by decide
private theorem Orbs397_2_s23_sz : Orbs397_2_s23.size = 2 := by decide

private theorem Orbs397_2_n24_vok : checkOrbRep (1, 2, 8, 20, 9, 19) = true := by decide
def Orbs397_2_n24 : OrbTree := .node 126 (1, 2, 8, 20, 9, 19) Orbs397_2_s22 Orbs397_2_s23
theorem Orbs397_2_n24_ok : Orbs397_2_n24.allOk = true := by simp [Orbs397_2_n24, OrbTree.allOk, Orbs397_2_n24_vok, Orbs397_2_s22_ok, Orbs397_2_s23_ok]
theorem Orbs397_2_n24_sz : Orbs397_2_n24.size = 5 := by simp [Orbs397_2_n24, OrbTree.size, Orbs397_2_s22_sz, Orbs397_2_s23_sz]

def Orbs397_2_s25 : OrbTree :=
  .node 131 (1, 2, 18, 8, 20, 10)
  (.node 130 (1, 2, 18, 8, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_2_s25_ok : Orbs397_2_s25.allOk = true := by decide
private theorem Orbs397_2_s25_sz : Orbs397_2_s25.size = 2 := by decide

def Orbs397_2_s26 : OrbTree :=
  .node 133 (1, 2, 18, 9, 19, 10) .leaf .leaf
private theorem Orbs397_2_s26_ok : Orbs397_2_s26.allOk = true := by decide
private theorem Orbs397_2_s26_sz : Orbs397_2_s26.size = 1 := by decide

private theorem Orbs397_2_n27_vok : checkOrbRep (1, 2, 18, 9, 10, 19) = true := by decide
def Orbs397_2_n27 : OrbTree := .node 132 (1, 2, 18, 9, 10, 19) Orbs397_2_s25 Orbs397_2_s26
theorem Orbs397_2_n27_ok : Orbs397_2_n27.allOk = true := by simp [Orbs397_2_n27, OrbTree.allOk, Orbs397_2_n27_vok, Orbs397_2_s25_ok, Orbs397_2_s26_ok]
theorem Orbs397_2_n27_sz : Orbs397_2_n27.size = 4 := by simp [Orbs397_2_n27, OrbTree.size, Orbs397_2_s25_sz, Orbs397_2_s26_sz]

private theorem Orbs397_2_n28_vok : checkOrbRep (1, 2, 18, 5, 9, 8) = true := by decide
def Orbs397_2_n28 : OrbTree := .node 129 (1, 2, 18, 5, 9, 8) Orbs397_2_n24 Orbs397_2_n27
theorem Orbs397_2_n28_ok : Orbs397_2_n28.allOk = true := by simp [Orbs397_2_n28, OrbTree.allOk, Orbs397_2_n28_vok, Orbs397_2_n24_ok, Orbs397_2_n27_ok]
theorem Orbs397_2_n28_sz : Orbs397_2_n28.size = 10 := by simp [Orbs397_2_n28, OrbTree.size, Orbs397_2_n24_sz, Orbs397_2_n27_sz]

private theorem Orbs397_2_n29_vok : checkOrbRep (1, 2, 8, 18, 10, 20) = true := by decide
def Orbs397_2_n29 : OrbTree := .node 123 (1, 2, 8, 18, 10, 20) Orbs397_2_n21 Orbs397_2_n28
theorem Orbs397_2_n29_ok : Orbs397_2_n29.allOk = true := by simp [Orbs397_2_n29, OrbTree.allOk, Orbs397_2_n29_vok, Orbs397_2_n21_ok, Orbs397_2_n28_ok]
theorem Orbs397_2_n29_sz : Orbs397_2_n29.size = 21 := by simp [Orbs397_2_n29, OrbTree.size, Orbs397_2_n21_sz, Orbs397_2_n28_sz]

private theorem Orbs397_2_n30_vok : checkOrbRep (1, 2, 3, 9, 20, 10) = true := by decide
def Orbs397_2_n30 : OrbTree := .node 112 (1, 2, 3, 9, 20, 10) Orbs397_2_n14 Orbs397_2_n29
theorem Orbs397_2_n30_ok : Orbs397_2_n30.allOk = true := by simp [Orbs397_2_n30, OrbTree.allOk, Orbs397_2_n30_vok, Orbs397_2_n14_ok, Orbs397_2_n29_ok]
theorem Orbs397_2_n30_sz : Orbs397_2_n30.size = 44 := by simp [Orbs397_2_n30, OrbTree.size, Orbs397_2_n14_sz, Orbs397_2_n29_sz]

def orbTree_2 : OrbTree := Orbs397_2_n30
theorem orbTree_2_ok : orbTree_2.allOk = true := Orbs397_2_n30_ok
theorem orbTree_2_sz : orbTree_2.size = 44 := Orbs397_2_n30_sz

end Marcus62
