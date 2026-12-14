module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_6` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_6_s0 : OrbTree :=
  .node 271 (6, 6, 15, 20, 17, 18)
  (.node 270 (6, 6, 15, 20, 15, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s0_ok : Orbs397_6_s0.allOk = true := by decide
private theorem Orbs397_6_s0_sz : Orbs397_6_s0.size = 2 := by decide

def Orbs397_6_s1 : OrbTree :=
  .node 274 (6, 7, 11, 18, 19, 20)
  (.node 273 (6, 6, 18, 17, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s1_ok : Orbs397_6_s1.allOk = true := by decide
private theorem Orbs397_6_s1_sz : Orbs397_6_s1.size = 2 := by decide

private theorem Orbs397_6_n2_vok : checkOrbRep (6, 6, 18, 17, 17, 18) = true := by decide
def Orbs397_6_n2 : OrbTree := .node 272 (6, 6, 18, 17, 17, 18) Orbs397_6_s0 Orbs397_6_s1
theorem Orbs397_6_n2_ok : Orbs397_6_n2.allOk = true := by simp [Orbs397_6_n2, OrbTree.allOk, Orbs397_6_n2_vok, Orbs397_6_s0_ok, Orbs397_6_s1_ok]
theorem Orbs397_6_n2_sz : Orbs397_6_n2.size = 5 := by simp [Orbs397_6_n2, OrbTree.size, Orbs397_6_s0_sz, Orbs397_6_s1_sz]

def Orbs397_6_s3 : OrbTree :=
  .node 277 (6, 7, 12, 16, 19, 20)
  (.node 276 (6, 7, 11, 20, 19, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s3_ok : Orbs397_6_s3.allOk = true := by decide
private theorem Orbs397_6_s3_sz : Orbs397_6_s3.size = 2 := by decide

def Orbs397_6_s4 : OrbTree :=
  .node 280 (6, 7, 12, 18, 20, 17)
  (.node 279 (6, 7, 12, 18, 17, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s4_ok : Orbs397_6_s4.allOk = true := by decide
private theorem Orbs397_6_s4_sz : Orbs397_6_s4.size = 2 := by decide

private theorem Orbs397_6_n5_vok : checkOrbRep (6, 7, 12, 16, 20, 19) = true := by decide
def Orbs397_6_n5 : OrbTree := .node 278 (6, 7, 12, 16, 20, 19) Orbs397_6_s3 Orbs397_6_s4
theorem Orbs397_6_n5_ok : Orbs397_6_n5.allOk = true := by simp [Orbs397_6_n5, OrbTree.allOk, Orbs397_6_n5_vok, Orbs397_6_s3_ok, Orbs397_6_s4_ok]
theorem Orbs397_6_n5_sz : Orbs397_6_n5.size = 5 := by simp [Orbs397_6_n5, OrbTree.size, Orbs397_6_s3_sz, Orbs397_6_s4_sz]

private theorem Orbs397_6_n6_vok : checkOrbRep (6, 7, 11, 18, 20, 19) = true := by decide
def Orbs397_6_n6 : OrbTree := .node 275 (6, 7, 11, 18, 20, 19) Orbs397_6_n2 Orbs397_6_n5
theorem Orbs397_6_n6_ok : Orbs397_6_n6.allOk = true := by simp [Orbs397_6_n6, OrbTree.allOk, Orbs397_6_n6_vok, Orbs397_6_n2_ok, Orbs397_6_n5_ok]
theorem Orbs397_6_n6_sz : Orbs397_6_n6.size = 11 := by simp [Orbs397_6_n6, OrbTree.size, Orbs397_6_n2_sz, Orbs397_6_n5_sz]

def Orbs397_6_s7 : OrbTree :=
  .node 283 (6, 7, 12, 20, 17, 18)
  (.node 282 (6, 7, 12, 20, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s7_ok : Orbs397_6_s7.allOk = true := by decide
private theorem Orbs397_6_s7_sz : Orbs397_6_s7.size = 2 := by decide

def Orbs397_6_s8 : OrbTree :=
  .node 286 (6, 7, 15, 18, 20, 14)
  (.node 285 (6, 7, 15, 18, 14, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s8_ok : Orbs397_6_s8.allOk = true := by decide
private theorem Orbs397_6_s8_sz : Orbs397_6_s8.size = 2 := by decide

private theorem Orbs397_6_n9_vok : checkOrbRep (6, 7, 15, 13, 20, 19) = true := by decide
def Orbs397_6_n9 : OrbTree := .node 284 (6, 7, 15, 13, 20, 19) Orbs397_6_s7 Orbs397_6_s8
theorem Orbs397_6_n9_ok : Orbs397_6_n9.allOk = true := by simp [Orbs397_6_n9, OrbTree.allOk, Orbs397_6_n9_vok, Orbs397_6_s7_ok, Orbs397_6_s8_ok]
theorem Orbs397_6_n9_sz : Orbs397_6_n9.size = 5 := by simp [Orbs397_6_n9, OrbTree.size, Orbs397_6_s7_sz, Orbs397_6_s8_sz]

def Orbs397_6_s10 : OrbTree :=
  .node 289 (6, 7, 15, 20, 14, 18)
  (.node 288 (6, 7, 15, 20, 13, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s10_ok : Orbs397_6_s10.allOk = true := by decide
private theorem Orbs397_6_s10_sz : Orbs397_6_s10.size = 2 := by decide

def Orbs397_6_s11 : OrbTree :=
  .node 291 (6, 7, 18, 11, 20, 19) .leaf .leaf
private theorem Orbs397_6_s11_ok : Orbs397_6_s11.allOk = true := by decide
private theorem Orbs397_6_s11_sz : Orbs397_6_s11.size = 1 := by decide

private theorem Orbs397_6_n12_vok : checkOrbRep (6, 7, 18, 11, 19, 20) = true := by decide
def Orbs397_6_n12 : OrbTree := .node 290 (6, 7, 18, 11, 19, 20) Orbs397_6_s10 Orbs397_6_s11
theorem Orbs397_6_n12_ok : Orbs397_6_n12.allOk = true := by simp [Orbs397_6_n12, OrbTree.allOk, Orbs397_6_n12_vok, Orbs397_6_s10_ok, Orbs397_6_s11_ok]
theorem Orbs397_6_n12_sz : Orbs397_6_n12.size = 4 := by simp [Orbs397_6_n12, OrbTree.size, Orbs397_6_s10_sz, Orbs397_6_s11_sz]

private theorem Orbs397_6_n13_vok : checkOrbRep (6, 7, 15, 20, 12, 20) = true := by decide
def Orbs397_6_n13 : OrbTree := .node 287 (6, 7, 15, 20, 12, 20) Orbs397_6_n9 Orbs397_6_n12
theorem Orbs397_6_n13_ok : Orbs397_6_n13.allOk = true := by simp [Orbs397_6_n13, OrbTree.allOk, Orbs397_6_n13_vok, Orbs397_6_n9_ok, Orbs397_6_n12_ok]
theorem Orbs397_6_n13_sz : Orbs397_6_n13.size = 10 := by simp [Orbs397_6_n13, OrbTree.size, Orbs397_6_n9_sz, Orbs397_6_n12_sz]

private theorem Orbs397_6_n14_vok : checkOrbRep (6, 7, 12, 20, 15, 20) = true := by decide
def Orbs397_6_n14 : OrbTree := .node 281 (6, 7, 12, 20, 15, 20) Orbs397_6_n6 Orbs397_6_n13
theorem Orbs397_6_n14_ok : Orbs397_6_n14.allOk = true := by simp [Orbs397_6_n14, OrbTree.allOk, Orbs397_6_n14_vok, Orbs397_6_n6_ok, Orbs397_6_n13_ok]
theorem Orbs397_6_n14_sz : Orbs397_6_n14.size = 22 := by simp [Orbs397_6_n14, OrbTree.size, Orbs397_6_n6_sz, Orbs397_6_n13_sz]

def Orbs397_6_s15 : OrbTree :=
  .node 294 (6, 7, 18, 13, 19, 17)
  (.node 293 (6, 7, 18, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s15_ok : Orbs397_6_s15.allOk = true := by decide
private theorem Orbs397_6_s15_sz : Orbs397_6_s15.size = 2 := by decide

def Orbs397_6_s16 : OrbTree :=
  .node 297 (6, 7, 18, 14, 17, 18)
  (.node 296 (6, 7, 18, 14, 16, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s16_ok : Orbs397_6_s16.allOk = true := by decide
private theorem Orbs397_6_s16_sz : Orbs397_6_s16.size = 2 := by decide

private theorem Orbs397_6_n17_vok : checkOrbRep (6, 7, 18, 14, 15, 20) = true := by decide
def Orbs397_6_n17 : OrbTree := .node 295 (6, 7, 18, 14, 15, 20) Orbs397_6_s15 Orbs397_6_s16
theorem Orbs397_6_n17_ok : Orbs397_6_n17.allOk = true := by simp [Orbs397_6_n17, OrbTree.allOk, Orbs397_6_n17_vok, Orbs397_6_s15_ok, Orbs397_6_s16_ok]
theorem Orbs397_6_n17_sz : Orbs397_6_n17.size = 5 := by simp [Orbs397_6_n17, OrbTree.size, Orbs397_6_s15_sz, Orbs397_6_s16_sz]

def Orbs397_6_s18 : OrbTree :=
  .node 300 (6, 7, 18, 14, 20, 15)
  (.node 299 (6, 7, 18, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s18_ok : Orbs397_6_s18.allOk = true := by decide
private theorem Orbs397_6_s18_sz : Orbs397_6_s18.size = 2 := by decide

def Orbs397_6_s19 : OrbTree :=
  .node 302 (6, 7, 18, 17, 18, 14) .leaf .leaf
private theorem Orbs397_6_s19_ok : Orbs397_6_s19.allOk = true := by decide
private theorem Orbs397_6_s19_sz : Orbs397_6_s19.size = 1 := by decide

private theorem Orbs397_6_n20_vok : checkOrbRep (6, 7, 18, 16, 19, 14) = true := by decide
def Orbs397_6_n20 : OrbTree := .node 301 (6, 7, 18, 16, 19, 14) Orbs397_6_s18 Orbs397_6_s19
theorem Orbs397_6_n20_ok : Orbs397_6_n20.allOk = true := by simp [Orbs397_6_n20, OrbTree.allOk, Orbs397_6_n20_vok, Orbs397_6_s18_ok, Orbs397_6_s19_ok]
theorem Orbs397_6_n20_sz : Orbs397_6_n20.size = 4 := by simp [Orbs397_6_n20, OrbTree.size, Orbs397_6_s18_sz, Orbs397_6_s19_sz]

private theorem Orbs397_6_n21_vok : checkOrbRep (6, 7, 18, 14, 18, 17) = true := by decide
def Orbs397_6_n21 : OrbTree := .node 298 (6, 7, 18, 14, 18, 17) Orbs397_6_n17 Orbs397_6_n20
theorem Orbs397_6_n21_ok : Orbs397_6_n21.allOk = true := by simp [Orbs397_6_n21, OrbTree.allOk, Orbs397_6_n21_vok, Orbs397_6_n17_ok, Orbs397_6_n20_ok]
theorem Orbs397_6_n21_sz : Orbs397_6_n21.size = 10 := by simp [Orbs397_6_n21, OrbTree.size, Orbs397_6_n17_sz, Orbs397_6_n20_sz]

def Orbs397_6_s22 : OrbTree :=
  .node 305 (6, 7, 18, 19, 20, 11)
  (.node 304 (6, 7, 18, 17, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s22_ok : Orbs397_6_s22.allOk = true := by decide
private theorem Orbs397_6_s22_sz : Orbs397_6_s22.size = 2 := by decide

def Orbs397_6_s23 : OrbTree :=
  .node 308 (6, 11, 7, 20, 19, 18)
  (.node 307 (6, 11, 7, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s23_ok : Orbs397_6_s23.allOk = true := by decide
private theorem Orbs397_6_s23_sz : Orbs397_6_s23.size = 2 := by decide

private theorem Orbs397_6_n24_vok : checkOrbRep (6, 7, 18, 20, 19, 11) = true := by decide
def Orbs397_6_n24 : OrbTree := .node 306 (6, 7, 18, 20, 19, 11) Orbs397_6_s22 Orbs397_6_s23
theorem Orbs397_6_n24_ok : Orbs397_6_n24.allOk = true := by simp [Orbs397_6_n24, OrbTree.allOk, Orbs397_6_n24_vok, Orbs397_6_s22_ok, Orbs397_6_s23_ok]
theorem Orbs397_6_n24_sz : Orbs397_6_n24.size = 5 := by simp [Orbs397_6_n24, OrbTree.size, Orbs397_6_s22_sz, Orbs397_6_s23_sz]

def Orbs397_6_s25 : OrbTree :=
  .node 311 (6, 11, 8, 20, 15, 20)
  (.node 310 (6, 11, 8, 18, 20, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_6_s25_ok : Orbs397_6_s25.allOk = true := by decide
private theorem Orbs397_6_s25_sz : Orbs397_6_s25.size = 2 := by decide

def Orbs397_6_s26 : OrbTree :=
  .node 313 (6, 11, 15, 18, 20, 10) .leaf .leaf
private theorem Orbs397_6_s26_ok : Orbs397_6_s26.allOk = true := by decide
private theorem Orbs397_6_s26_sz : Orbs397_6_s26.size = 1 := by decide

private theorem Orbs397_6_n27_vok : checkOrbRep (6, 11, 8, 20, 17, 18) = true := by decide
def Orbs397_6_n27 : OrbTree := .node 312 (6, 11, 8, 20, 17, 18) Orbs397_6_s25 Orbs397_6_s26
theorem Orbs397_6_n27_ok : Orbs397_6_n27.allOk = true := by simp [Orbs397_6_n27, OrbTree.allOk, Orbs397_6_n27_vok, Orbs397_6_s25_ok, Orbs397_6_s26_ok]
theorem Orbs397_6_n27_sz : Orbs397_6_n27.size = 4 := by simp [Orbs397_6_n27, OrbTree.size, Orbs397_6_s25_sz, Orbs397_6_s26_sz]

private theorem Orbs397_6_n28_vok : checkOrbRep (6, 11, 8, 16, 20, 19) = true := by decide
def Orbs397_6_n28 : OrbTree := .node 309 (6, 11, 8, 16, 20, 19) Orbs397_6_n24 Orbs397_6_n27
theorem Orbs397_6_n28_ok : Orbs397_6_n28.allOk = true := by simp [Orbs397_6_n28, OrbTree.allOk, Orbs397_6_n28_vok, Orbs397_6_n24_ok, Orbs397_6_n27_ok]
theorem Orbs397_6_n28_sz : Orbs397_6_n28.size = 10 := by simp [Orbs397_6_n28, OrbTree.size, Orbs397_6_n24_sz, Orbs397_6_n27_sz]

private theorem Orbs397_6_n29_vok : checkOrbRep (6, 7, 18, 17, 19, 13) = true := by decide
def Orbs397_6_n29 : OrbTree := .node 303 (6, 7, 18, 17, 19, 13) Orbs397_6_n21 Orbs397_6_n28
theorem Orbs397_6_n29_ok : Orbs397_6_n29.allOk = true := by simp [Orbs397_6_n29, OrbTree.allOk, Orbs397_6_n29_vok, Orbs397_6_n21_ok, Orbs397_6_n28_ok]
theorem Orbs397_6_n29_sz : Orbs397_6_n29.size = 21 := by simp [Orbs397_6_n29, OrbTree.size, Orbs397_6_n21_sz, Orbs397_6_n28_sz]

private theorem Orbs397_6_n30_vok : checkOrbRep (6, 7, 18, 12, 20, 17) = true := by decide
def Orbs397_6_n30 : OrbTree := .node 292 (6, 7, 18, 12, 20, 17) Orbs397_6_n14 Orbs397_6_n29
theorem Orbs397_6_n30_ok : Orbs397_6_n30.allOk = true := by simp [Orbs397_6_n30, OrbTree.allOk, Orbs397_6_n30_vok, Orbs397_6_n14_ok, Orbs397_6_n29_ok]
theorem Orbs397_6_n30_sz : Orbs397_6_n30.size = 44 := by simp [Orbs397_6_n30, OrbTree.size, Orbs397_6_n14_sz, Orbs397_6_n29_sz]

def orbTree_6 : OrbTree := Orbs397_6_n30
theorem orbTree_6_ok : orbTree_6.allOk = true := Orbs397_6_n30_ok
theorem orbTree_6_sz : orbTree_6.size = 44 := Orbs397_6_n30_sz

end Marcus62
