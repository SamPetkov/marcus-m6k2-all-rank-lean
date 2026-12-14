module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_4` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_4_s0 : OrbTree :=
  .node 181 (1, 7, 18, 8, 20, 17)
  (.node 180 (1, 7, 18, 8, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s0_ok : Orbs397_4_s0.allOk = true := by decide
private theorem Orbs397_4_s0_sz : Orbs397_4_s0.size = 2 := by decide

def Orbs397_4_s1 : OrbTree :=
  .node 184 (1, 7, 18, 10, 15, 20)
  (.node 183 (1, 7, 18, 9, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s1_ok : Orbs397_4_s1.allOk = true := by decide
private theorem Orbs397_4_s1_sz : Orbs397_4_s1.size = 2 := by decide

private theorem Orbs397_4_n2_vok : checkOrbRep (1, 7, 18, 9, 17, 19) = true := by decide
def Orbs397_4_n2 : OrbTree := .node 182 (1, 7, 18, 9, 17, 19) Orbs397_4_s0 Orbs397_4_s1
theorem Orbs397_4_n2_ok : Orbs397_4_n2.allOk = true := by simp [Orbs397_4_n2, OrbTree.allOk, Orbs397_4_n2_vok, Orbs397_4_s0_ok, Orbs397_4_s1_ok]
theorem Orbs397_4_n2_sz : Orbs397_4_n2.size = 5 := by simp [Orbs397_4_n2, OrbTree.size, Orbs397_4_s0_sz, Orbs397_4_s1_sz]

def Orbs397_4_s3 : OrbTree :=
  .node 187 (1, 7, 18, 10, 18, 17)
  (.node 186 (1, 7, 18, 10, 17, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s3_ok : Orbs397_4_s3.allOk = true := by decide
private theorem Orbs397_4_s3_sz : Orbs397_4_s3.size = 2 := by decide

def Orbs397_4_s4 : OrbTree :=
  .node 190 (1, 7, 18, 15, 20, 10)
  (.node 189 (1, 7, 18, 10, 20, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s4_ok : Orbs397_4_s4.allOk = true := by decide
private theorem Orbs397_4_s4_sz : Orbs397_4_s4.size = 2 := by decide

private theorem Orbs397_4_n5_vok : checkOrbRep (1, 7, 18, 10, 19, 16) = true := by decide
def Orbs397_4_n5 : OrbTree := .node 188 (1, 7, 18, 10, 19, 16) Orbs397_4_s3 Orbs397_4_s4
theorem Orbs397_4_n5_ok : Orbs397_4_n5.allOk = true := by simp [Orbs397_4_n5, OrbTree.allOk, Orbs397_4_n5_vok, Orbs397_4_s3_ok, Orbs397_4_s4_ok]
theorem Orbs397_4_n5_sz : Orbs397_4_n5.size = 5 := by simp [Orbs397_4_n5, OrbTree.size, Orbs397_4_s3_sz, Orbs397_4_s4_sz]

private theorem Orbs397_4_n6_vok : checkOrbRep (1, 7, 18, 10, 16, 19) = true := by decide
def Orbs397_4_n6 : OrbTree := .node 185 (1, 7, 18, 10, 16, 19) Orbs397_4_n2 Orbs397_4_n5
theorem Orbs397_4_n6_ok : Orbs397_4_n6.allOk = true := by simp [Orbs397_4_n6, OrbTree.allOk, Orbs397_4_n6_vok, Orbs397_4_n2_ok, Orbs397_4_n5_ok]
theorem Orbs397_4_n6_sz : Orbs397_4_n6.size = 11 := by simp [Orbs397_4_n6, OrbTree.size, Orbs397_4_n2_sz, Orbs397_4_n5_sz]

def Orbs397_4_s7 : OrbTree :=
  .node 193 (1, 7, 18, 17, 19, 9)
  (.node 192 (1, 7, 18, 17, 18, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s7_ok : Orbs397_4_s7.allOk = true := by decide
private theorem Orbs397_4_s7_sz : Orbs397_4_s7.size = 2 := by decide

def Orbs397_4_s8 : OrbTree :=
  .node 196 (1, 7, 18, 20, 19, 7)
  (.node 195 (1, 7, 18, 19, 20, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s8_ok : Orbs397_4_s8.allOk = true := by decide
private theorem Orbs397_4_s8_sz : Orbs397_4_s8.size = 2 := by decide

private theorem Orbs397_4_n9_vok : checkOrbRep (1, 7, 18, 17, 20, 8) = true := by decide
def Orbs397_4_n9 : OrbTree := .node 194 (1, 7, 18, 17, 20, 8) Orbs397_4_s7 Orbs397_4_s8
theorem Orbs397_4_n9_ok : Orbs397_4_n9.allOk = true := by simp [Orbs397_4_n9, OrbTree.allOk, Orbs397_4_n9_vok, Orbs397_4_s7_ok, Orbs397_4_s8_ok]
theorem Orbs397_4_n9_sz : Orbs397_4_n9.size = 5 := by simp [Orbs397_4_n9, OrbTree.size, Orbs397_4_s7_sz, Orbs397_4_s8_sz]

def Orbs397_4_s10 : OrbTree :=
  .node 199 (1, 15, 4, 7, 19, 10)
  (.node 198 (1, 15, 4, 7, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s10_ok : Orbs397_4_s10.allOk = true := by decide
private theorem Orbs397_4_s10_sz : Orbs397_4_s10.size = 2 := by decide

def Orbs397_4_s11 : OrbTree :=
  .node 201 (1, 15, 4, 10, 8, 17) .leaf .leaf
private theorem Orbs397_4_s11_ok : Orbs397_4_s11.allOk = true := by decide
private theorem Orbs397_4_s11_sz : Orbs397_4_s11.size = 1 := by decide

private theorem Orbs397_4_n12_vok : checkOrbRep (1, 15, 4, 8, 10, 17) = true := by decide
def Orbs397_4_n12 : OrbTree := .node 200 (1, 15, 4, 8, 10, 17) Orbs397_4_s10 Orbs397_4_s11
theorem Orbs397_4_n12_ok : Orbs397_4_n12.allOk = true := by simp [Orbs397_4_n12, OrbTree.allOk, Orbs397_4_n12_vok, Orbs397_4_s10_ok, Orbs397_4_s11_ok]
theorem Orbs397_4_n12_sz : Orbs397_4_n12.size = 4 := by simp [Orbs397_4_n12, OrbTree.size, Orbs397_4_s10_sz, Orbs397_4_s11_sz]

private theorem Orbs397_4_n13_vok : checkOrbRep (1, 15, 4, 5, 8, 7) = true := by decide
def Orbs397_4_n13 : OrbTree := .node 197 (1, 15, 4, 5, 8, 7) Orbs397_4_n9 Orbs397_4_n12
theorem Orbs397_4_n13_ok : Orbs397_4_n13.allOk = true := by simp [Orbs397_4_n13, OrbTree.allOk, Orbs397_4_n13_vok, Orbs397_4_n9_ok, Orbs397_4_n12_ok]
theorem Orbs397_4_n13_sz : Orbs397_4_n13.size = 10 := by simp [Orbs397_4_n13, OrbTree.size, Orbs397_4_n9_sz, Orbs397_4_n12_sz]

private theorem Orbs397_4_n14_vok : checkOrbRep (1, 7, 18, 16, 19, 10) = true := by decide
def Orbs397_4_n14 : OrbTree := .node 191 (1, 7, 18, 16, 19, 10) Orbs397_4_n6 Orbs397_4_n13
theorem Orbs397_4_n14_ok : Orbs397_4_n14.allOk = true := by simp [Orbs397_4_n14, OrbTree.allOk, Orbs397_4_n14_vok, Orbs397_4_n6_ok, Orbs397_4_n13_ok]
theorem Orbs397_4_n14_sz : Orbs397_4_n14.size = 22 := by simp [Orbs397_4_n14, OrbTree.size, Orbs397_4_n6_sz, Orbs397_4_n13_sz]

def Orbs397_4_s15 : OrbTree :=
  .node 204 (1, 15, 4, 15, 10, 10)
  (.node 203 (1, 15, 4, 10, 19, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s15_ok : Orbs397_4_s15.allOk = true := by decide
private theorem Orbs397_4_s15_sz : Orbs397_4_s15.size = 2 := by decide

def Orbs397_4_s16 : OrbTree :=
  .node 207 (1, 15, 7, 9, 19, 20)
  (.node 206 (1, 15, 7, 8, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s16_ok : Orbs397_4_s16.allOk = true := by decide
private theorem Orbs397_4_s16_sz : Orbs397_4_s16.size = 2 := by decide

private theorem Orbs397_4_n17_vok : checkOrbRep (1, 15, 4, 17, 10, 8) = true := by decide
def Orbs397_4_n17 : OrbTree := .node 205 (1, 15, 4, 17, 10, 8) Orbs397_4_s15 Orbs397_4_s16
theorem Orbs397_4_n17_ok : Orbs397_4_n17.allOk = true := by simp [Orbs397_4_n17, OrbTree.allOk, Orbs397_4_n17_vok, Orbs397_4_s15_ok, Orbs397_4_s16_ok]
theorem Orbs397_4_n17_sz : Orbs397_4_n17.size = 5 := by simp [Orbs397_4_n17, OrbTree.size, Orbs397_4_s15_sz, Orbs397_4_s16_sz]

def Orbs397_4_s18 : OrbTree :=
  .node 210 (1, 15, 7, 18, 20, 10)
  (.node 209 (1, 15, 7, 18, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s18_ok : Orbs397_4_s18.allOk = true := by decide
private theorem Orbs397_4_s18_sz : Orbs397_4_s18.size = 2 := by decide

def Orbs397_4_s19 : OrbTree :=
  .node 212 (1, 15, 7, 20, 9, 19) .leaf .leaf
private theorem Orbs397_4_s19_ok : Orbs397_4_s19.allOk = true := by decide
private theorem Orbs397_4_s19_sz : Orbs397_4_s19.size = 1 := by decide

private theorem Orbs397_4_n20_vok : checkOrbRep (1, 15, 7, 20, 8, 20) = true := by decide
def Orbs397_4_n20 : OrbTree := .node 211 (1, 15, 7, 20, 8, 20) Orbs397_4_s18 Orbs397_4_s19
theorem Orbs397_4_n20_ok : Orbs397_4_n20.allOk = true := by simp [Orbs397_4_n20, OrbTree.allOk, Orbs397_4_n20_vok, Orbs397_4_s18_ok, Orbs397_4_s19_ok]
theorem Orbs397_4_n20_sz : Orbs397_4_n20.size = 4 := by simp [Orbs397_4_n20, OrbTree.size, Orbs397_4_s18_sz, Orbs397_4_s19_sz]

private theorem Orbs397_4_n21_vok : checkOrbRep (1, 15, 7, 9, 20, 19) = true := by decide
def Orbs397_4_n21 : OrbTree := .node 208 (1, 15, 7, 9, 20, 19) Orbs397_4_n17 Orbs397_4_n20
theorem Orbs397_4_n21_ok : Orbs397_4_n21.allOk = true := by simp [Orbs397_4_n21, OrbTree.allOk, Orbs397_4_n21_vok, Orbs397_4_n17_ok, Orbs397_4_n20_ok]
theorem Orbs397_4_n21_sz : Orbs397_4_n21.size = 10 := by simp [Orbs397_4_n21, OrbTree.size, Orbs397_4_n17_sz, Orbs397_4_n20_sz]

def Orbs397_4_s22 : OrbTree :=
  .node 215 (1, 15, 8, 9, 17, 20)
  (.node 214 (1, 15, 8, 7, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s22_ok : Orbs397_4_s22.allOk = true := by decide
private theorem Orbs397_4_s22_sz : Orbs397_4_s22.size = 2 := by decide

def Orbs397_4_s23 : OrbTree :=
  .node 218 (1, 15, 8, 16, 20, 10)
  (.node 217 (1, 15, 8, 16, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s23_ok : Orbs397_4_s23.allOk = true := by decide
private theorem Orbs397_4_s23_sz : Orbs397_4_s23.size = 2 := by decide

private theorem Orbs397_4_n24_vok : checkOrbRep (1, 15, 8, 9, 20, 17) = true := by decide
def Orbs397_4_n24 : OrbTree := .node 216 (1, 15, 8, 9, 20, 17) Orbs397_4_s22 Orbs397_4_s23
theorem Orbs397_4_n24_ok : Orbs397_4_n24.allOk = true := by simp [Orbs397_4_n24, OrbTree.allOk, Orbs397_4_n24_vok, Orbs397_4_s22_ok, Orbs397_4_s23_ok]
theorem Orbs397_4_n24_sz : Orbs397_4_n24.size = 5 := by simp [Orbs397_4_n24, OrbTree.size, Orbs397_4_s22_sz, Orbs397_4_s23_sz]

def Orbs397_4_s25 : OrbTree :=
  .node 221 (1, 15, 8, 20, 10, 16)
  (.node 220 (1, 15, 8, 20, 9, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_4_s25_ok : Orbs397_4_s25.allOk = true := by decide
private theorem Orbs397_4_s25_sz : Orbs397_4_s25.size = 2 := by decide

def Orbs397_4_s26 : OrbTree :=
  .node 223 (1, 15, 9, 9, 17, 19) .leaf .leaf
private theorem Orbs397_4_s26_ok : Orbs397_4_s26.allOk = true := by decide
private theorem Orbs397_4_s26_sz : Orbs397_4_s26.size = 1 := by decide

private theorem Orbs397_4_n27_vok : checkOrbRep (1, 15, 9, 9, 5, 15) = true := by decide
def Orbs397_4_n27 : OrbTree := .node 222 (1, 15, 9, 9, 5, 15) Orbs397_4_s25 Orbs397_4_s26
theorem Orbs397_4_n27_ok : Orbs397_4_n27.allOk = true := by simp [Orbs397_4_n27, OrbTree.allOk, Orbs397_4_n27_vok, Orbs397_4_s25_ok, Orbs397_4_s26_ok]
theorem Orbs397_4_n27_sz : Orbs397_4_n27.size = 4 := by simp [Orbs397_4_n27, OrbTree.size, Orbs397_4_s25_sz, Orbs397_4_s26_sz]

private theorem Orbs397_4_n28_vok : checkOrbRep (1, 15, 8, 20, 7, 20) = true := by decide
def Orbs397_4_n28 : OrbTree := .node 219 (1, 15, 8, 20, 7, 20) Orbs397_4_n24 Orbs397_4_n27
theorem Orbs397_4_n28_ok : Orbs397_4_n28.allOk = true := by simp [Orbs397_4_n28, OrbTree.allOk, Orbs397_4_n28_vok, Orbs397_4_n24_ok, Orbs397_4_n27_ok]
theorem Orbs397_4_n28_sz : Orbs397_4_n28.size = 10 := by simp [Orbs397_4_n28, OrbTree.size, Orbs397_4_n24_sz, Orbs397_4_n27_sz]

private theorem Orbs397_4_n29_vok : checkOrbRep (1, 15, 7, 20, 10, 18) = true := by decide
def Orbs397_4_n29 : OrbTree := .node 213 (1, 15, 7, 20, 10, 18) Orbs397_4_n21 Orbs397_4_n28
theorem Orbs397_4_n29_ok : Orbs397_4_n29.allOk = true := by simp [Orbs397_4_n29, OrbTree.allOk, Orbs397_4_n29_vok, Orbs397_4_n21_ok, Orbs397_4_n28_ok]
theorem Orbs397_4_n29_sz : Orbs397_4_n29.size = 21 := by simp [Orbs397_4_n29, OrbTree.size, Orbs397_4_n21_sz, Orbs397_4_n28_sz]

private theorem Orbs397_4_n30_vok : checkOrbRep (1, 15, 4, 10, 10, 15) = true := by decide
def Orbs397_4_n30 : OrbTree := .node 202 (1, 15, 4, 10, 10, 15) Orbs397_4_n14 Orbs397_4_n29
theorem Orbs397_4_n30_ok : Orbs397_4_n30.allOk = true := by simp [Orbs397_4_n30, OrbTree.allOk, Orbs397_4_n30_vok, Orbs397_4_n14_ok, Orbs397_4_n29_ok]
theorem Orbs397_4_n30_sz : Orbs397_4_n30.size = 44 := by simp [Orbs397_4_n30, OrbTree.size, Orbs397_4_n14_sz, Orbs397_4_n29_sz]

def orbTree_4 : OrbTree := Orbs397_4_n30
theorem orbTree_4_ok : orbTree_4.allOk = true := Orbs397_4_n30_ok
theorem orbTree_4_sz : orbTree_4.size = 44 := Orbs397_4_n30_sz

end Marcus62
