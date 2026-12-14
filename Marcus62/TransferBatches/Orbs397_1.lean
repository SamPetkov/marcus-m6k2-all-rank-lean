module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_1` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_1_s0 : OrbTree :=
  .node 46 (0, 2, 12, 20, 12, 20)
  (.node 45 (0, 2, 12, 18, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s0_ok : Orbs397_1_s0.allOk = true := by decide
private theorem Orbs397_1_s0_sz : Orbs397_1_s0.size = 2 := by decide

def Orbs397_1_s1 : OrbTree :=
  .node 49 (0, 2, 18, 5, 12, 13)
  (.node 48 (0, 2, 12, 20, 14, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s1_ok : Orbs397_1_s1.allOk = true := by decide
private theorem Orbs397_1_s1_sz : Orbs397_1_s1.size = 2 := by decide

private theorem Orbs397_1_n2_vok : checkOrbRep (0, 2, 12, 20, 13, 19) = true := by decide
def Orbs397_1_n2 : OrbTree := .node 47 (0, 2, 12, 20, 13, 19) Orbs397_1_s0 Orbs397_1_s1
theorem Orbs397_1_n2_ok : Orbs397_1_n2.allOk = true := by simp [Orbs397_1_n2, OrbTree.allOk, Orbs397_1_n2_vok, Orbs397_1_s0_ok, Orbs397_1_s1_ok]
theorem Orbs397_1_n2_sz : Orbs397_1_n2.size = 5 := by simp [Orbs397_1_n2, OrbTree.size, Orbs397_1_s0_sz, Orbs397_1_s1_sz]

def Orbs397_1_s3 : OrbTree :=
  .node 52 (0, 2, 18, 13, 14, 19)
  (.node 51 (0, 2, 18, 12, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s3_ok : Orbs397_1_s3.allOk = true := by decide
private theorem Orbs397_1_s3_sz : Orbs397_1_s3.size = 2 := by decide

def Orbs397_1_s4 : OrbTree :=
  .node 55 (0, 2, 18, 14, 18, 14)
  (.node 54 (0, 2, 18, 14, 14, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s4_ok : Orbs397_1_s4.allOk = true := by decide
private theorem Orbs397_1_s4_sz : Orbs397_1_s4.size = 2 := by decide

private theorem Orbs397_1_n5_vok : checkOrbRep (0, 2, 18, 13, 19, 14) = true := by decide
def Orbs397_1_n5 : OrbTree := .node 53 (0, 2, 18, 13, 19, 14) Orbs397_1_s3 Orbs397_1_s4
theorem Orbs397_1_n5_ok : Orbs397_1_n5.allOk = true := by simp [Orbs397_1_n5, OrbTree.allOk, Orbs397_1_n5_vok, Orbs397_1_s3_ok, Orbs397_1_s4_ok]
theorem Orbs397_1_n5_sz : Orbs397_1_n5.size = 5 := by simp [Orbs397_1_n5, OrbTree.size, Orbs397_1_s3_sz, Orbs397_1_s4_sz]

private theorem Orbs397_1_n6_vok : checkOrbRep (0, 2, 18, 12, 14, 20) = true := by decide
def Orbs397_1_n6 : OrbTree := .node 50 (0, 2, 18, 12, 14, 20) Orbs397_1_n2 Orbs397_1_n5
theorem Orbs397_1_n6_ok : Orbs397_1_n6.allOk = true := by simp [Orbs397_1_n6, OrbTree.allOk, Orbs397_1_n6_vok, Orbs397_1_n2_ok, Orbs397_1_n5_ok]
theorem Orbs397_1_n6_sz : Orbs397_1_n6.size = 11 := by simp [Orbs397_1_n6, OrbTree.size, Orbs397_1_n2_sz, Orbs397_1_n5_sz]

def Orbs397_1_s7 : OrbTree :=
  .node 58 (0, 11, 11, 18, 19, 20)
  (.node 57 (0, 2, 18, 14, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s7_ok : Orbs397_1_s7.allOk = true := by decide
private theorem Orbs397_1_s7_sz : Orbs397_1_s7.size = 2 := by decide

def Orbs397_1_s8 : OrbTree :=
  .node 61 (0, 11, 12, 16, 19, 20)
  (.node 60 (0, 11, 11, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s8_ok : Orbs397_1_s8.allOk = true := by decide
private theorem Orbs397_1_s8_sz : Orbs397_1_s8.size = 2 := by decide

private theorem Orbs397_1_n9_vok : checkOrbRep (0, 11, 11, 18, 20, 19) = true := by decide
def Orbs397_1_n9 : OrbTree := .node 59 (0, 11, 11, 18, 20, 19) Orbs397_1_s7 Orbs397_1_s8
theorem Orbs397_1_n9_ok : Orbs397_1_n9.allOk = true := by simp [Orbs397_1_n9, OrbTree.allOk, Orbs397_1_n9_vok, Orbs397_1_s7_ok, Orbs397_1_s8_ok]
theorem Orbs397_1_n9_sz : Orbs397_1_n9.size = 5 := by simp [Orbs397_1_n9, OrbTree.size, Orbs397_1_s7_sz, Orbs397_1_s8_sz]

def Orbs397_1_s10 : OrbTree :=
  .node 64 (0, 11, 12, 18, 20, 17)
  (.node 63 (0, 11, 12, 18, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s10_ok : Orbs397_1_s10.allOk = true := by decide
private theorem Orbs397_1_s10_sz : Orbs397_1_s10.size = 2 := by decide

def Orbs397_1_s11 : OrbTree :=
  .node 66 (0, 11, 12, 20, 17, 18) .leaf .leaf
private theorem Orbs397_1_s11_ok : Orbs397_1_s11.allOk = true := by decide
private theorem Orbs397_1_s11_sz : Orbs397_1_s11.size = 1 := by decide

private theorem Orbs397_1_n12_vok : checkOrbRep (0, 11, 12, 20, 15, 20) = true := by decide
def Orbs397_1_n12 : OrbTree := .node 65 (0, 11, 12, 20, 15, 20) Orbs397_1_s10 Orbs397_1_s11
theorem Orbs397_1_n12_ok : Orbs397_1_n12.allOk = true := by simp [Orbs397_1_n12, OrbTree.allOk, Orbs397_1_n12_vok, Orbs397_1_s10_ok, Orbs397_1_s11_ok]
theorem Orbs397_1_n12_sz : Orbs397_1_n12.size = 4 := by simp [Orbs397_1_n12, OrbTree.size, Orbs397_1_s10_sz, Orbs397_1_s11_sz]

private theorem Orbs397_1_n13_vok : checkOrbRep (0, 11, 12, 16, 20, 19) = true := by decide
def Orbs397_1_n13 : OrbTree := .node 62 (0, 11, 12, 16, 20, 19) Orbs397_1_n9 Orbs397_1_n12
theorem Orbs397_1_n13_ok : Orbs397_1_n13.allOk = true := by simp [Orbs397_1_n13, OrbTree.allOk, Orbs397_1_n13_vok, Orbs397_1_n9_ok, Orbs397_1_n12_ok]
theorem Orbs397_1_n13_sz : Orbs397_1_n13.size = 10 := by simp [Orbs397_1_n13, OrbTree.size, Orbs397_1_n9_sz, Orbs397_1_n12_sz]

private theorem Orbs397_1_n14_vok : checkOrbRep (0, 2, 18, 14, 19, 13) = true := by decide
def Orbs397_1_n14 : OrbTree := .node 56 (0, 2, 18, 14, 19, 13) Orbs397_1_n6 Orbs397_1_n13
theorem Orbs397_1_n14_ok : Orbs397_1_n14.allOk = true := by simp [Orbs397_1_n14, OrbTree.allOk, Orbs397_1_n14_vok, Orbs397_1_n6_ok, Orbs397_1_n13_ok]
theorem Orbs397_1_n14_sz : Orbs397_1_n14.size = 22 := by simp [Orbs397_1_n14, OrbTree.size, Orbs397_1_n6_sz, Orbs397_1_n13_sz]

def Orbs397_1_s15 : OrbTree :=
  .node 69 (0, 11, 15, 20, 12, 20)
  (.node 68 (0, 11, 15, 18, 20, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s15_ok : Orbs397_1_s15.allOk = true := by decide
private theorem Orbs397_1_s15_sz : Orbs397_1_s15.size = 2 := by decide

def Orbs397_1_s16 : OrbTree :=
  .node 72 (0, 11, 18, 13, 19, 17)
  (.node 71 (0, 11, 18, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s16_ok : Orbs397_1_s16.allOk = true := by decide
private theorem Orbs397_1_s16_sz : Orbs397_1_s16.size = 2 := by decide

private theorem Orbs397_1_n17_vok : checkOrbRep (0, 11, 15, 20, 14, 18) = true := by decide
def Orbs397_1_n17 : OrbTree := .node 70 (0, 11, 15, 20, 14, 18) Orbs397_1_s15 Orbs397_1_s16
theorem Orbs397_1_n17_ok : Orbs397_1_n17.allOk = true := by simp [Orbs397_1_n17, OrbTree.allOk, Orbs397_1_n17_vok, Orbs397_1_s15_ok, Orbs397_1_s16_ok]
theorem Orbs397_1_n17_sz : Orbs397_1_n17.size = 5 := by simp [Orbs397_1_n17, OrbTree.size, Orbs397_1_s15_sz, Orbs397_1_s16_sz]

def Orbs397_1_s18 : OrbTree :=
  .node 75 (0, 11, 18, 14, 18, 17)
  (.node 74 (0, 11, 18, 14, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s18_ok : Orbs397_1_s18.allOk = true := by decide
private theorem Orbs397_1_s18_sz : Orbs397_1_s18.size = 2 := by decide

def Orbs397_1_s19 : OrbTree :=
  .node 77 (0, 11, 18, 17, 19, 13) .leaf .leaf
private theorem Orbs397_1_s19_ok : Orbs397_1_s19.allOk = true := by decide
private theorem Orbs397_1_s19_sz : Orbs397_1_s19.size = 1 := by decide

private theorem Orbs397_1_n20_vok : checkOrbRep (0, 11, 18, 14, 19, 16) = true := by decide
def Orbs397_1_n20 : OrbTree := .node 76 (0, 11, 18, 14, 19, 16) Orbs397_1_s18 Orbs397_1_s19
theorem Orbs397_1_n20_ok : Orbs397_1_n20.allOk = true := by simp [Orbs397_1_n20, OrbTree.allOk, Orbs397_1_n20_vok, Orbs397_1_s18_ok, Orbs397_1_s19_ok]
theorem Orbs397_1_n20_sz : Orbs397_1_n20.size = 4 := by simp [Orbs397_1_n20, OrbTree.size, Orbs397_1_s18_sz, Orbs397_1_s19_sz]

private theorem Orbs397_1_n21_vok : checkOrbRep (0, 11, 18, 14, 15, 20) = true := by decide
def Orbs397_1_n21 : OrbTree := .node 73 (0, 11, 18, 14, 15, 20) Orbs397_1_n17 Orbs397_1_n20
theorem Orbs397_1_n21_ok : Orbs397_1_n21.allOk = true := by simp [Orbs397_1_n21, OrbTree.allOk, Orbs397_1_n21_vok, Orbs397_1_n17_ok, Orbs397_1_n20_ok]
theorem Orbs397_1_n21_sz : Orbs397_1_n21.size = 10 := by simp [Orbs397_1_n21, OrbTree.size, Orbs397_1_n17_sz, Orbs397_1_n20_sz]

def Orbs397_1_s22 : OrbTree :=
  .node 80 (0, 15, 12, 20, 14, 16)
  (.node 79 (0, 11, 18, 20, 19, 11) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s22_ok : Orbs397_1_s22.allOk = true := by decide
private theorem Orbs397_1_s22_sz : Orbs397_1_s22.size = 2 := by decide

def Orbs397_1_s23 : OrbTree :=
  .node 83 (0, 15, 13, 17, 19, 13)
  (.node 82 (0, 15, 13, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s23_ok : Orbs397_1_s23.allOk = true := by decide
private theorem Orbs397_1_s23_sz : Orbs397_1_s23.size = 2 := by decide

private theorem Orbs397_1_n24_vok : checkOrbRep (0, 15, 13, 14, 17, 18) = true := by decide
def Orbs397_1_n24 : OrbTree := .node 81 (0, 15, 13, 14, 17, 18) Orbs397_1_s22 Orbs397_1_s23
theorem Orbs397_1_n24_ok : Orbs397_1_n24.allOk = true := by simp [Orbs397_1_n24, OrbTree.allOk, Orbs397_1_n24_vok, Orbs397_1_s22_ok, Orbs397_1_s23_ok]
theorem Orbs397_1_n24_sz : Orbs397_1_n24.size = 5 := by simp [Orbs397_1_n24, OrbTree.size, Orbs397_1_s22_sz, Orbs397_1_s23_sz]

def Orbs397_1_s25 : OrbTree :=
  .node 86 (1, 0, 3, 2, 20, 20)
  (.node 85 (1, 0, 3, 2, 5, 4) .leaf .leaf)
  (.leaf)
private theorem Orbs397_1_s25_ok : Orbs397_1_s25.allOk = true := by decide
private theorem Orbs397_1_s25_sz : Orbs397_1_s25.size = 2 := by decide

def Orbs397_1_s26 : OrbTree :=
  .node 88 (1, 0, 3, 4, 17, 17) .leaf .leaf
private theorem Orbs397_1_s26_ok : Orbs397_1_s26.allOk = true := by decide
private theorem Orbs397_1_s26_sz : Orbs397_1_s26.size = 1 := by decide

private theorem Orbs397_1_n27_vok : checkOrbRep (1, 0, 3, 4, 5, 2) = true := by decide
def Orbs397_1_n27 : OrbTree := .node 87 (1, 0, 3, 4, 5, 2) Orbs397_1_s25 Orbs397_1_s26
theorem Orbs397_1_n27_ok : Orbs397_1_n27.allOk = true := by simp [Orbs397_1_n27, OrbTree.allOk, Orbs397_1_n27_vok, Orbs397_1_s25_ok, Orbs397_1_s26_ok]
theorem Orbs397_1_n27_sz : Orbs397_1_n27.size = 4 := by simp [Orbs397_1_n27, OrbTree.size, Orbs397_1_s25_sz, Orbs397_1_s26_sz]

private theorem Orbs397_1_n28_vok : checkOrbRep (0, 15, 18, 20, 14, 11) = true := by decide
def Orbs397_1_n28 : OrbTree := .node 84 (0, 15, 18, 20, 14, 11) Orbs397_1_n24 Orbs397_1_n27
theorem Orbs397_1_n28_ok : Orbs397_1_n28.allOk = true := by simp [Orbs397_1_n28, OrbTree.allOk, Orbs397_1_n28_vok, Orbs397_1_n24_ok, Orbs397_1_n27_ok]
theorem Orbs397_1_n28_sz : Orbs397_1_n28.size = 10 := by simp [Orbs397_1_n28, OrbTree.size, Orbs397_1_n24_sz, Orbs397_1_n27_sz]

private theorem Orbs397_1_n29_vok : checkOrbRep (0, 11, 18, 17, 20, 12) = true := by decide
def Orbs397_1_n29 : OrbTree := .node 78 (0, 11, 18, 17, 20, 12) Orbs397_1_n21 Orbs397_1_n28
theorem Orbs397_1_n29_ok : Orbs397_1_n29.allOk = true := by simp [Orbs397_1_n29, OrbTree.allOk, Orbs397_1_n29_vok, Orbs397_1_n21_ok, Orbs397_1_n28_ok]
theorem Orbs397_1_n29_sz : Orbs397_1_n29.size = 21 := by simp [Orbs397_1_n29, OrbTree.size, Orbs397_1_n21_sz, Orbs397_1_n28_sz]

private theorem Orbs397_1_n30_vok : checkOrbRep (0, 11, 15, 13, 20, 19) = true := by decide
def Orbs397_1_n30 : OrbTree := .node 67 (0, 11, 15, 13, 20, 19) Orbs397_1_n14 Orbs397_1_n29
theorem Orbs397_1_n30_ok : Orbs397_1_n30.allOk = true := by simp [Orbs397_1_n30, OrbTree.allOk, Orbs397_1_n30_vok, Orbs397_1_n14_ok, Orbs397_1_n29_ok]
theorem Orbs397_1_n30_sz : Orbs397_1_n30.size = 44 := by simp [Orbs397_1_n30, OrbTree.size, Orbs397_1_n14_sz, Orbs397_1_n29_sz]

def orbTree_1 : OrbTree := Orbs397_1_n30
theorem orbTree_1_ok : orbTree_1.allOk = true := Orbs397_1_n30_ok
theorem orbTree_1_sz : orbTree_1.size = 44 := Orbs397_1_n30_sz

end Marcus62
