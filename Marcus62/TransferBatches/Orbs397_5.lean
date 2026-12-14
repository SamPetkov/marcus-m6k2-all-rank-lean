module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_5` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_5_s0 : OrbTree :=
  .node 226 (1, 15, 9, 10, 17, 18)
  (.node 225 (1, 15, 9, 10, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s0_ok : Orbs397_5_s0.allOk = true := by decide
private theorem Orbs397_5_s0_sz : Orbs397_5_s0.size = 2 := by decide

def Orbs397_5_s1 : OrbTree :=
  .node 229 (1, 15, 9, 15, 10, 20)
  (.node 228 (1, 15, 9, 10, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s1_ok : Orbs397_5_s1.allOk = true := by decide
private theorem Orbs397_5_s1_sz : Orbs397_5_s1.size = 2 := by decide

private theorem Orbs397_5_n2_vok : checkOrbRep (1, 15, 9, 10, 18, 17) = true := by decide
def Orbs397_5_n2 : OrbTree := .node 227 (1, 15, 9, 10, 18, 17) Orbs397_5_s0 Orbs397_5_s1
theorem Orbs397_5_n2_ok : Orbs397_5_n2.allOk = true := by simp [Orbs397_5_n2, OrbTree.allOk, Orbs397_5_n2_vok, Orbs397_5_s0_ok, Orbs397_5_s1_ok]
theorem Orbs397_5_n2_sz : Orbs397_5_n2.size = 5 := by simp [Orbs397_5_n2, OrbTree.size, Orbs397_5_s0_sz, Orbs397_5_s1_sz]

def Orbs397_5_s3 : OrbTree :=
  .node 232 (1, 15, 9, 16, 19, 10)
  (.node 231 (1, 15, 9, 16, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s3_ok : Orbs397_5_s3.allOk = true := by decide
private theorem Orbs397_5_s3_sz : Orbs397_5_s3.size = 2 := by decide

def Orbs397_5_s4 : OrbTree :=
  .node 235 (1, 15, 9, 17, 10, 18)
  (.node 234 (1, 15, 9, 17, 9, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s4_ok : Orbs397_5_s4.allOk = true := by decide
private theorem Orbs397_5_s4_sz : Orbs397_5_s4.size = 2 := by decide

private theorem Orbs397_5_n5_vok : checkOrbRep (1, 15, 9, 17, 8, 20) = true := by decide
def Orbs397_5_n5 : OrbTree := .node 233 (1, 15, 9, 17, 8, 20) Orbs397_5_s3 Orbs397_5_s4
theorem Orbs397_5_n5_ok : Orbs397_5_n5.allOk = true := by simp [Orbs397_5_n5, OrbTree.allOk, Orbs397_5_n5_vok, Orbs397_5_s3_ok, Orbs397_5_s4_ok]
theorem Orbs397_5_n5_sz : Orbs397_5_n5.size = 5 := by simp [Orbs397_5_n5, OrbTree.size, Orbs397_5_s3_sz, Orbs397_5_s4_sz]

private theorem Orbs397_5_n6_vok : checkOrbRep (1, 15, 9, 15, 20, 10) = true := by decide
def Orbs397_5_n6 : OrbTree := .node 230 (1, 15, 9, 15, 20, 10) Orbs397_5_n2 Orbs397_5_n5
theorem Orbs397_5_n6_ok : Orbs397_5_n6.allOk = true := by simp [Orbs397_5_n6, OrbTree.allOk, Orbs397_5_n6_vok, Orbs397_5_n2_ok, Orbs397_5_n5_ok]
theorem Orbs397_5_n6_sz : Orbs397_5_n6.size = 11 := by simp [Orbs397_5_n6, OrbTree.size, Orbs397_5_n2_sz, Orbs397_5_n5_sz]

def Orbs397_5_s7 : OrbTree :=
  .node 238 (1, 15, 9, 17, 20, 8)
  (.node 237 (1, 15, 9, 17, 19, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s7_ok : Orbs397_5_s7.allOk = true := by decide
private theorem Orbs397_5_s7_sz : Orbs397_5_s7.size = 2 := by decide

def Orbs397_5_s8 : OrbTree :=
  .node 241 (1, 15, 9, 19, 7, 20)
  (.node 240 (1, 15, 9, 18, 17, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s8_ok : Orbs397_5_s8.allOk = true := by decide
private theorem Orbs397_5_s8_sz : Orbs397_5_s8.size = 2 := by decide

private theorem Orbs397_5_n9_vok : checkOrbRep (1, 15, 9, 18, 10, 17) = true := by decide
def Orbs397_5_n9 : OrbTree := .node 239 (1, 15, 9, 18, 10, 17) Orbs397_5_s7 Orbs397_5_s8
theorem Orbs397_5_n9_ok : Orbs397_5_n9.allOk = true := by simp [Orbs397_5_n9, OrbTree.allOk, Orbs397_5_n9_vok, Orbs397_5_s7_ok, Orbs397_5_s8_ok]
theorem Orbs397_5_n9_sz : Orbs397_5_n9.size = 5 := by simp [Orbs397_5_n9, OrbTree.size, Orbs397_5_s7_sz, Orbs397_5_s8_sz]

def Orbs397_5_s10 : OrbTree :=
  .node 244 (1, 15, 9, 19, 16, 10)
  (.node 243 (1, 15, 9, 19, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s10_ok : Orbs397_5_s10.allOk = true := by decide
private theorem Orbs397_5_s10_sz : Orbs397_5_s10.size = 2 := by decide

def Orbs397_5_s11 : OrbTree :=
  .node 246 (1, 15, 9, 19, 20, 7) .leaf .leaf
private theorem Orbs397_5_s11_ok : Orbs397_5_s11.allOk = true := by decide
private theorem Orbs397_5_s11_sz : Orbs397_5_s11.size = 1 := by decide

private theorem Orbs397_5_n12_vok : checkOrbRep (1, 15, 9, 19, 17, 9) = true := by decide
def Orbs397_5_n12 : OrbTree := .node 245 (1, 15, 9, 19, 17, 9) Orbs397_5_s10 Orbs397_5_s11
theorem Orbs397_5_n12_ok : Orbs397_5_n12.allOk = true := by simp [Orbs397_5_n12, OrbTree.allOk, Orbs397_5_n12_vok, Orbs397_5_s10_ok, Orbs397_5_s11_ok]
theorem Orbs397_5_n12_sz : Orbs397_5_n12.size = 4 := by simp [Orbs397_5_n12, OrbTree.size, Orbs397_5_s10_sz, Orbs397_5_s11_sz]

private theorem Orbs397_5_n13_vok : checkOrbRep (1, 15, 9, 19, 9, 17) = true := by decide
def Orbs397_5_n13 : OrbTree := .node 242 (1, 15, 9, 19, 9, 17) Orbs397_5_n9 Orbs397_5_n12
theorem Orbs397_5_n13_ok : Orbs397_5_n13.allOk = true := by simp [Orbs397_5_n13, OrbTree.allOk, Orbs397_5_n13_vok, Orbs397_5_n9_ok, Orbs397_5_n12_ok]
theorem Orbs397_5_n13_sz : Orbs397_5_n13.size = 10 := by simp [Orbs397_5_n13, OrbTree.size, Orbs397_5_n9_sz, Orbs397_5_n12_sz]

private theorem Orbs397_5_n14_vok : checkOrbRep (1, 15, 9, 17, 18, 10) = true := by decide
def Orbs397_5_n14 : OrbTree := .node 236 (1, 15, 9, 17, 18, 10) Orbs397_5_n6 Orbs397_5_n13
theorem Orbs397_5_n14_ok : Orbs397_5_n14.allOk = true := by simp [Orbs397_5_n14, OrbTree.allOk, Orbs397_5_n14_vok, Orbs397_5_n6_ok, Orbs397_5_n13_ok]
theorem Orbs397_5_n14_sz : Orbs397_5_n14.size = 22 := by simp [Orbs397_5_n14, OrbTree.size, Orbs397_5_n6_sz, Orbs397_5_n13_sz]

def Orbs397_5_s15 : OrbTree :=
  .node 249 (1, 15, 9, 20, 10, 15)
  (.node 248 (1, 15, 9, 20, 8, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s15_ok : Orbs397_5_s15.allOk = true := by decide
private theorem Orbs397_5_s15_sz : Orbs397_5_s15.size = 2 := by decide

def Orbs397_5_s16 : OrbTree :=
  .node 252 (1, 15, 9, 20, 19, 7)
  (.node 251 (1, 15, 9, 20, 17, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s16_ok : Orbs397_5_s16.allOk = true := by decide
private theorem Orbs397_5_s16_sz : Orbs397_5_s16.size = 2 := by decide

private theorem Orbs397_5_n17_vok : checkOrbRep (1, 15, 9, 20, 15, 10) = true := by decide
def Orbs397_5_n17 : OrbTree := .node 250 (1, 15, 9, 20, 15, 10) Orbs397_5_s15 Orbs397_5_s16
theorem Orbs397_5_n17_ok : Orbs397_5_n17.allOk = true := by simp [Orbs397_5_n17, OrbTree.allOk, Orbs397_5_n17_vok, Orbs397_5_s15_ok, Orbs397_5_s16_ok]
theorem Orbs397_5_n17_sz : Orbs397_5_n17.size = 5 := by simp [Orbs397_5_n17, OrbTree.size, Orbs397_5_s15_sz, Orbs397_5_s16_sz]

def Orbs397_5_s18 : OrbTree :=
  .node 255 (1, 15, 16, 18, 10, 10)
  (.node 254 (1, 15, 15, 20, 10, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s18_ok : Orbs397_5_s18.allOk = true := by decide
private theorem Orbs397_5_s18_sz : Orbs397_5_s18.size = 2 := by decide

def Orbs397_5_s19 : OrbTree :=
  .node 257 (1, 15, 16, 19, 10, 9) .leaf .leaf
private theorem Orbs397_5_s19_ok : Orbs397_5_s19.allOk = true := by decide
private theorem Orbs397_5_s19_sz : Orbs397_5_s19.size = 1 := by decide

private theorem Orbs397_5_n20_vok : checkOrbRep (1, 15, 16, 19, 9, 10) = true := by decide
def Orbs397_5_n20 : OrbTree := .node 256 (1, 15, 16, 19, 9, 10) Orbs397_5_s18 Orbs397_5_s19
theorem Orbs397_5_n20_ok : Orbs397_5_n20.allOk = true := by simp [Orbs397_5_n20, OrbTree.allOk, Orbs397_5_n20_vok, Orbs397_5_s18_ok, Orbs397_5_s19_ok]
theorem Orbs397_5_n20_sz : Orbs397_5_n20.size = 4 := by simp [Orbs397_5_n20, OrbTree.size, Orbs397_5_s18_sz, Orbs397_5_s19_sz]

private theorem Orbs397_5_n21_vok : checkOrbRep (1, 15, 15, 20, 9, 10) = true := by decide
def Orbs397_5_n21 : OrbTree := .node 253 (1, 15, 15, 20, 9, 10) Orbs397_5_n17 Orbs397_5_n20
theorem Orbs397_5_n21_ok : Orbs397_5_n21.allOk = true := by simp [Orbs397_5_n21, OrbTree.allOk, Orbs397_5_n21_vok, Orbs397_5_n17_ok, Orbs397_5_n20_ok]
theorem Orbs397_5_n21_sz : Orbs397_5_n21.size = 10 := by simp [Orbs397_5_n21, OrbTree.size, Orbs397_5_n17_sz, Orbs397_5_n20_sz]

def Orbs397_5_s22 : OrbTree :=
  .node 260 (1, 15, 18, 16, 10, 10)
  (.node 259 (1, 15, 16, 20, 10, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s22_ok : Orbs397_5_s22.allOk = true := by decide
private theorem Orbs397_5_s22_sz : Orbs397_5_s22.size = 2 := by decide

def Orbs397_5_s23 : OrbTree :=
  .node 263 (1, 15, 18, 20, 7, 10)
  (.node 262 (1, 15, 18, 17, 10, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s23_ok : Orbs397_5_s23.allOk = true := by decide
private theorem Orbs397_5_s23_sz : Orbs397_5_s23.size = 2 := by decide

private theorem Orbs397_5_n24_vok : checkOrbRep (1, 15, 18, 17, 9, 10) = true := by decide
def Orbs397_5_n24 : OrbTree := .node 261 (1, 15, 18, 17, 9, 10) Orbs397_5_s22 Orbs397_5_s23
theorem Orbs397_5_n24_ok : Orbs397_5_n24.allOk = true := by simp [Orbs397_5_n24, OrbTree.allOk, Orbs397_5_n24_vok, Orbs397_5_s22_ok, Orbs397_5_s23_ok]
theorem Orbs397_5_n24_sz : Orbs397_5_n24.size = 5 := by simp [Orbs397_5_n24, OrbTree.size, Orbs397_5_s22_sz, Orbs397_5_s23_sz]

def Orbs397_5_s25 : OrbTree :=
  .node 266 (6, 6, 15, 15, 20, 20)
  (.node 265 (1, 15, 20, 20, 7, 8) .leaf .leaf)
  (.leaf)
private theorem Orbs397_5_s25_ok : Orbs397_5_s25.allOk = true := by decide
private theorem Orbs397_5_s25_sz : Orbs397_5_s25.size = 2 := by decide

def Orbs397_5_s26 : OrbTree :=
  .node 268 (6, 6, 15, 16, 20, 19) .leaf .leaf
private theorem Orbs397_5_s26_ok : Orbs397_5_s26.allOk = true := by decide
private theorem Orbs397_5_s26_sz : Orbs397_5_s26.size = 1 := by decide

private theorem Orbs397_5_n27_vok : checkOrbRep (6, 6, 15, 16, 19, 20) = true := by decide
def Orbs397_5_n27 : OrbTree := .node 267 (6, 6, 15, 16, 19, 20) Orbs397_5_s25 Orbs397_5_s26
theorem Orbs397_5_n27_ok : Orbs397_5_n27.allOk = true := by simp [Orbs397_5_n27, OrbTree.allOk, Orbs397_5_n27_vok, Orbs397_5_s25_ok, Orbs397_5_s26_ok]
theorem Orbs397_5_n27_sz : Orbs397_5_n27.size = 4 := by simp [Orbs397_5_n27, OrbTree.size, Orbs397_5_s25_sz, Orbs397_5_s26_sz]

private theorem Orbs397_5_n28_vok : checkOrbRep (1, 15, 18, 20, 10, 7) = true := by decide
def Orbs397_5_n28 : OrbTree := .node 264 (1, 15, 18, 20, 10, 7) Orbs397_5_n24 Orbs397_5_n27
theorem Orbs397_5_n28_ok : Orbs397_5_n28.allOk = true := by simp [Orbs397_5_n28, OrbTree.allOk, Orbs397_5_n28_vok, Orbs397_5_n24_ok, Orbs397_5_n27_ok]
theorem Orbs397_5_n28_sz : Orbs397_5_n28.size = 10 := by simp [Orbs397_5_n28, OrbTree.size, Orbs397_5_n24_sz, Orbs397_5_n27_sz]

private theorem Orbs397_5_n29_vok : checkOrbRep (1, 15, 16, 20, 8, 10) = true := by decide
def Orbs397_5_n29 : OrbTree := .node 258 (1, 15, 16, 20, 8, 10) Orbs397_5_n21 Orbs397_5_n28
theorem Orbs397_5_n29_ok : Orbs397_5_n29.allOk = true := by simp [Orbs397_5_n29, OrbTree.allOk, Orbs397_5_n29_vok, Orbs397_5_n21_ok, Orbs397_5_n28_ok]
theorem Orbs397_5_n29_sz : Orbs397_5_n29.size = 21 := by simp [Orbs397_5_n29, OrbTree.size, Orbs397_5_n21_sz, Orbs397_5_n28_sz]

private theorem Orbs397_5_n30_vok : checkOrbRep (1, 15, 9, 20, 7, 19) = true := by decide
def Orbs397_5_n30 : OrbTree := .node 247 (1, 15, 9, 20, 7, 19) Orbs397_5_n14 Orbs397_5_n29
theorem Orbs397_5_n30_ok : Orbs397_5_n30.allOk = true := by simp [Orbs397_5_n30, OrbTree.allOk, Orbs397_5_n30_vok, Orbs397_5_n14_ok, Orbs397_5_n29_ok]
theorem Orbs397_5_n30_sz : Orbs397_5_n30.size = 44 := by simp [Orbs397_5_n30, OrbTree.size, Orbs397_5_n14_sz, Orbs397_5_n29_sz]

def orbTree_5 : OrbTree := Orbs397_5_n30
theorem orbTree_5_ok : orbTree_5.allOk = true := Orbs397_5_n30_ok
theorem orbTree_5_sz : orbTree_5.size = 44 := Orbs397_5_n30_sz

end Marcus62
