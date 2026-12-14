module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_0` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_0_s0 : OrbTree :=
  .node 1 (0, 1, 2, 3, 5, 4)
  (.node 0 (0, 1, 2, 3, 4, 5) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s0_ok : Orbs397_0_s0.allOk = true := by decide
private theorem Orbs397_0_s0_sz : Orbs397_0_s0.size = 2 := by decide

def Orbs397_0_s1 : OrbTree :=
  .node 4 (0, 1, 2, 4, 19, 19)
  (.node 3 (0, 1, 2, 4, 5, 3) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s1_ok : Orbs397_0_s1.allOk = true := by decide
private theorem Orbs397_0_s1_sz : Orbs397_0_s1.size = 2 := by decide

private theorem Orbs397_0_n2_vok : checkOrbRep (0, 1, 2, 3, 20, 20) = true := by decide
def Orbs397_0_n2 : OrbTree := .node 2 (0, 1, 2, 3, 20, 20) Orbs397_0_s0 Orbs397_0_s1
theorem Orbs397_0_n2_ok : Orbs397_0_n2.allOk = true := by simp [Orbs397_0_n2, OrbTree.allOk, Orbs397_0_n2_vok, Orbs397_0_s0_ok, Orbs397_0_s1_ok]
theorem Orbs397_0_n2_sz : Orbs397_0_n2.size = 5 := by simp [Orbs397_0_n2, OrbTree.size, Orbs397_0_s0_sz, Orbs397_0_s1_sz]

def Orbs397_0_s3 : OrbTree :=
  .node 7 (0, 1, 2, 20, 19, 18)
  (.node 6 (0, 1, 2, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s3_ok : Orbs397_0_s3.allOk = true := by decide
private theorem Orbs397_0_s3_sz : Orbs397_0_s3.size = 2 := by decide

def Orbs397_0_s4 : OrbTree :=
  .node 10 (0, 1, 3, 4, 5, 2)
  (.node 9 (0, 1, 3, 2, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s4_ok : Orbs397_0_s4.allOk = true := by decide
private theorem Orbs397_0_s4_sz : Orbs397_0_s4.size = 2 := by decide

private theorem Orbs397_0_n5_vok : checkOrbRep (0, 1, 3, 2, 5, 4) = true := by decide
def Orbs397_0_n5 : OrbTree := .node 8 (0, 1, 3, 2, 5, 4) Orbs397_0_s3 Orbs397_0_s4
theorem Orbs397_0_n5_ok : Orbs397_0_n5.allOk = true := by simp [Orbs397_0_n5, OrbTree.allOk, Orbs397_0_n5_vok, Orbs397_0_s3_ok, Orbs397_0_s4_ok]
theorem Orbs397_0_n5_sz : Orbs397_0_n5.size = 5 := by simp [Orbs397_0_n5, OrbTree.size, Orbs397_0_s3_sz, Orbs397_0_s4_sz]

private theorem Orbs397_0_n6_vok : checkOrbRep (0, 1, 2, 18, 19, 20) = true := by decide
def Orbs397_0_n6 : OrbTree := .node 5 (0, 1, 2, 18, 19, 20) Orbs397_0_n2 Orbs397_0_n5
theorem Orbs397_0_n6_ok : Orbs397_0_n6.allOk = true := by simp [Orbs397_0_n6, OrbTree.allOk, Orbs397_0_n6_vok, Orbs397_0_n2_ok, Orbs397_0_n5_ok]
theorem Orbs397_0_n6_sz : Orbs397_0_n6.size = 11 := by simp [Orbs397_0_n6, OrbTree.size, Orbs397_0_n2_sz, Orbs397_0_n5_sz]

def Orbs397_0_s7 : OrbTree :=
  .node 13 (0, 1, 3, 16, 17, 20)
  (.node 12 (0, 1, 3, 16, 5, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s7_ok : Orbs397_0_s7.allOk = true := by decide
private theorem Orbs397_0_s7_sz : Orbs397_0_s7.size = 2 := by decide

def Orbs397_0_s8 : OrbTree :=
  .node 16 (0, 1, 3, 20, 17, 16)
  (.node 15 (0, 1, 3, 20, 16, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s8_ok : Orbs397_0_s8.allOk = true := by decide
private theorem Orbs397_0_s8_sz : Orbs397_0_s8.size = 2 := by decide

private theorem Orbs397_0_n9_vok : checkOrbRep (0, 1, 3, 16, 20, 17) = true := by decide
def Orbs397_0_n9 : OrbTree := .node 14 (0, 1, 3, 16, 20, 17) Orbs397_0_s7 Orbs397_0_s8
theorem Orbs397_0_n9_ok : Orbs397_0_n9.allOk = true := by simp [Orbs397_0_n9, OrbTree.allOk, Orbs397_0_n9_vok, Orbs397_0_s7_ok, Orbs397_0_s8_ok]
theorem Orbs397_0_n9_sz : Orbs397_0_n9.size = 5 := by simp [Orbs397_0_n9, OrbTree.size, Orbs397_0_s7_sz, Orbs397_0_s8_sz]

def Orbs397_0_s10 : OrbTree :=
  .node 19 (0, 1, 15, 16, 20, 19)
  (.node 18 (0, 1, 15, 16, 19, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s10_ok : Orbs397_0_s10.allOk = true := by decide
private theorem Orbs397_0_s10_sz : Orbs397_0_s10.size = 2 := by decide

def Orbs397_0_s11 : OrbTree :=
  .node 21 (0, 1, 15, 20, 15, 20) .leaf .leaf
private theorem Orbs397_0_s11_ok : Orbs397_0_s11.allOk = true := by decide
private theorem Orbs397_0_s11_sz : Orbs397_0_s11.size = 1 := by decide

private theorem Orbs397_0_n12_vok : checkOrbRep (0, 1, 15, 18, 20, 17) = true := by decide
def Orbs397_0_n12 : OrbTree := .node 20 (0, 1, 15, 18, 20, 17) Orbs397_0_s10 Orbs397_0_s11
theorem Orbs397_0_n12_ok : Orbs397_0_n12.allOk = true := by simp [Orbs397_0_n12, OrbTree.allOk, Orbs397_0_n12_vok, Orbs397_0_s10_ok, Orbs397_0_s11_ok]
theorem Orbs397_0_n12_sz : Orbs397_0_n12.size = 4 := by simp [Orbs397_0_n12, OrbTree.size, Orbs397_0_s10_sz, Orbs397_0_s11_sz]

private theorem Orbs397_0_n13_vok : checkOrbRep (0, 1, 15, 15, 20, 20) = true := by decide
def Orbs397_0_n13 : OrbTree := .node 17 (0, 1, 15, 15, 20, 20) Orbs397_0_n9 Orbs397_0_n12
theorem Orbs397_0_n13_ok : Orbs397_0_n13.allOk = true := by simp [Orbs397_0_n13, OrbTree.allOk, Orbs397_0_n13_vok, Orbs397_0_n9_ok, Orbs397_0_n12_ok]
theorem Orbs397_0_n13_sz : Orbs397_0_n13.size = 10 := by simp [Orbs397_0_n13, OrbTree.size, Orbs397_0_n9_sz, Orbs397_0_n12_sz]

private theorem Orbs397_0_n14_vok : checkOrbRep (0, 1, 3, 4, 17, 17) = true := by decide
def Orbs397_0_n14 : OrbTree := .node 11 (0, 1, 3, 4, 17, 17) Orbs397_0_n6 Orbs397_0_n13
theorem Orbs397_0_n14_ok : Orbs397_0_n14.allOk = true := by simp [Orbs397_0_n14, OrbTree.allOk, Orbs397_0_n14_vok, Orbs397_0_n6_ok, Orbs397_0_n13_ok]
theorem Orbs397_0_n14_sz : Orbs397_0_n14.size = 22 := by simp [Orbs397_0_n14, OrbTree.size, Orbs397_0_n6_sz, Orbs397_0_n13_sz]

def Orbs397_0_s15 : OrbTree :=
  .node 24 (0, 1, 18, 17, 19, 16)
  (.node 23 (0, 1, 18, 17, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s15_ok : Orbs397_0_s15.allOk = true := by decide
private theorem Orbs397_0_s15_sz : Orbs397_0_s15.size = 2 := by decide

def Orbs397_0_s16 : OrbTree :=
  .node 27 (0, 2, 1, 18, 19, 20)
  (.node 26 (0, 2, 1, 4, 19, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s16_ok : Orbs397_0_s16.allOk = true := by decide
private theorem Orbs397_0_s16_sz : Orbs397_0_s16.size = 2 := by decide

private theorem Orbs397_0_n17_vok : checkOrbRep (0, 2, 1, 4, 5, 3) = true := by decide
def Orbs397_0_n17 : OrbTree := .node 25 (0, 2, 1, 4, 5, 3) Orbs397_0_s15 Orbs397_0_s16
theorem Orbs397_0_n17_ok : Orbs397_0_n17.allOk = true := by simp [Orbs397_0_n17, OrbTree.allOk, Orbs397_0_n17_vok, Orbs397_0_s15_ok, Orbs397_0_s16_ok]
theorem Orbs397_0_n17_sz : Orbs397_0_n17.size = 5 := by simp [Orbs397_0_n17, OrbTree.size, Orbs397_0_s15_sz, Orbs397_0_s16_sz]

def Orbs397_0_s18 : OrbTree :=
  .node 30 (0, 2, 3, 1, 20, 20)
  (.node 29 (0, 2, 1, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s18_ok : Orbs397_0_s18.allOk = true := by decide
private theorem Orbs397_0_s18_sz : Orbs397_0_s18.size = 2 := by decide

def Orbs397_0_s19 : OrbTree :=
  .node 32 (0, 2, 3, 4, 14, 14) .leaf .leaf
private theorem Orbs397_0_s19_ok : Orbs397_0_s19.allOk = true := by decide
private theorem Orbs397_0_s19_sz : Orbs397_0_s19.size = 1 := by decide

private theorem Orbs397_0_n20_vok : checkOrbRep (0, 2, 3, 4, 5, 1) = true := by decide
def Orbs397_0_n20 : OrbTree := .node 31 (0, 2, 3, 4, 5, 1) Orbs397_0_s18 Orbs397_0_s19
theorem Orbs397_0_n20_ok : Orbs397_0_n20.allOk = true := by simp [Orbs397_0_n20, OrbTree.allOk, Orbs397_0_n20_vok, Orbs397_0_s18_ok, Orbs397_0_s19_ok]
theorem Orbs397_0_n20_sz : Orbs397_0_n20.size = 4 := by simp [Orbs397_0_n20, OrbTree.size, Orbs397_0_s18_sz, Orbs397_0_s19_sz]

private theorem Orbs397_0_n21_vok : checkOrbRep (0, 2, 1, 18, 20, 19) = true := by decide
def Orbs397_0_n21 : OrbTree := .node 28 (0, 2, 1, 18, 20, 19) Orbs397_0_n17 Orbs397_0_n20
theorem Orbs397_0_n21_ok : Orbs397_0_n21.allOk = true := by simp [Orbs397_0_n21, OrbTree.allOk, Orbs397_0_n21_vok, Orbs397_0_n17_ok, Orbs397_0_n20_ok]
theorem Orbs397_0_n21_sz : Orbs397_0_n21.size = 10 := by simp [Orbs397_0_n21, OrbTree.size, Orbs397_0_n17_sz, Orbs397_0_n20_sz]

def Orbs397_0_s22 : OrbTree :=
  .node 35 (0, 2, 3, 13, 20, 14)
  (.node 34 (0, 2, 3, 13, 14, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s22_ok : Orbs397_0_s22.allOk = true := by decide
private theorem Orbs397_0_s22_sz : Orbs397_0_s22.size = 2 := by decide

def Orbs397_0_s23 : OrbTree :=
  .node 38 (0, 2, 12, 4, 14, 19)
  (.node 37 (0, 2, 3, 20, 14, 13) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s23_ok : Orbs397_0_s23.allOk = true := by decide
private theorem Orbs397_0_s23_sz : Orbs397_0_s23.size = 2 := by decide

private theorem Orbs397_0_n24_vok : checkOrbRep (0, 2, 3, 20, 13, 14) = true := by decide
def Orbs397_0_n24 : OrbTree := .node 36 (0, 2, 3, 20, 13, 14) Orbs397_0_s22 Orbs397_0_s23
theorem Orbs397_0_n24_ok : Orbs397_0_n24.allOk = true := by simp [Orbs397_0_n24, OrbTree.allOk, Orbs397_0_n24_vok, Orbs397_0_s22_ok, Orbs397_0_s23_ok]
theorem Orbs397_0_n24_sz : Orbs397_0_n24.size = 5 := by simp [Orbs397_0_n24, OrbTree.size, Orbs397_0_s22_sz, Orbs397_0_s23_sz]

def Orbs397_0_s25 : OrbTree :=
  .node 41 (0, 2, 12, 13, 5, 18)
  (.node 40 (0, 2, 12, 12, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_0_s25_ok : Orbs397_0_s25.allOk = true := by decide
private theorem Orbs397_0_s25_sz : Orbs397_0_s25.size = 2 := by decide

def Orbs397_0_s26 : OrbTree :=
  .node 43 (0, 2, 12, 13, 20, 19) .leaf .leaf
private theorem Orbs397_0_s26_ok : Orbs397_0_s26.allOk = true := by decide
private theorem Orbs397_0_s26_sz : Orbs397_0_s26.size = 1 := by decide

private theorem Orbs397_0_n27_vok : checkOrbRep (0, 2, 12, 13, 19, 20) = true := by decide
def Orbs397_0_n27 : OrbTree := .node 42 (0, 2, 12, 13, 19, 20) Orbs397_0_s25 Orbs397_0_s26
theorem Orbs397_0_n27_ok : Orbs397_0_n27.allOk = true := by simp [Orbs397_0_n27, OrbTree.allOk, Orbs397_0_n27_vok, Orbs397_0_s25_ok, Orbs397_0_s26_ok]
theorem Orbs397_0_n27_sz : Orbs397_0_n27.size = 4 := by simp [Orbs397_0_n27, OrbTree.size, Orbs397_0_s25_sz, Orbs397_0_s26_sz]

private theorem Orbs397_0_n28_vok : checkOrbRep (0, 2, 12, 4, 19, 14) = true := by decide
def Orbs397_0_n28 : OrbTree := .node 39 (0, 2, 12, 4, 19, 14) Orbs397_0_n24 Orbs397_0_n27
theorem Orbs397_0_n28_ok : Orbs397_0_n28.allOk = true := by simp [Orbs397_0_n28, OrbTree.allOk, Orbs397_0_n28_vok, Orbs397_0_n24_ok, Orbs397_0_n27_ok]
theorem Orbs397_0_n28_sz : Orbs397_0_n28.size = 10 := by simp [Orbs397_0_n28, OrbTree.size, Orbs397_0_n24_sz, Orbs397_0_n27_sz]

private theorem Orbs397_0_n29_vok : checkOrbRep (0, 2, 3, 13, 5, 13) = true := by decide
def Orbs397_0_n29 : OrbTree := .node 33 (0, 2, 3, 13, 5, 13) Orbs397_0_n21 Orbs397_0_n28
theorem Orbs397_0_n29_ok : Orbs397_0_n29.allOk = true := by simp [Orbs397_0_n29, OrbTree.allOk, Orbs397_0_n29_vok, Orbs397_0_n21_ok, Orbs397_0_n28_ok]
theorem Orbs397_0_n29_sz : Orbs397_0_n29.size = 21 := by simp [Orbs397_0_n29, OrbTree.size, Orbs397_0_n21_sz, Orbs397_0_n28_sz]

private theorem Orbs397_0_n30_vok : checkOrbRep (0, 1, 15, 20, 17, 18) = true := by decide
def Orbs397_0_n30 : OrbTree := .node 22 (0, 1, 15, 20, 17, 18) Orbs397_0_n14 Orbs397_0_n29
theorem Orbs397_0_n30_ok : Orbs397_0_n30.allOk = true := by simp [Orbs397_0_n30, OrbTree.allOk, Orbs397_0_n30_vok, Orbs397_0_n14_ok, Orbs397_0_n29_ok]
theorem Orbs397_0_n30_sz : Orbs397_0_n30.size = 44 := by simp [Orbs397_0_n30, OrbTree.size, Orbs397_0_n14_sz, Orbs397_0_n29_sz]

def orbTree_0 : OrbTree := Orbs397_0_n30
theorem orbTree_0_ok : orbTree_0.allOk = true := Orbs397_0_n30_ok
theorem orbTree_0_sz : orbTree_0.size = 44 := Orbs397_0_n30_sz

end Marcus62
