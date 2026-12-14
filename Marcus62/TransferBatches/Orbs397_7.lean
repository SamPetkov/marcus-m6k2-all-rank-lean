module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_7` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_7_s0 : OrbTree :=
  .node 316 (6, 11, 18, 7, 20, 19)
  (.node 315 (6, 11, 15, 20, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s0_ok : Orbs397_7_s0.allOk = true := by decide
private theorem Orbs397_7_s0_sz : Orbs397_7_s0.size = 2 := by decide

def Orbs397_7_s1 : OrbTree :=
  .node 319 (6, 11, 18, 10, 15, 20)
  (.node 318 (6, 11, 18, 9, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s1_ok : Orbs397_7_s1.allOk = true := by decide
private theorem Orbs397_7_s1_sz : Orbs397_7_s1.size = 2 := by decide

private theorem Orbs397_7_n2_vok : checkOrbRep (6, 11, 18, 9, 17, 19) = true := by decide
def Orbs397_7_n2 : OrbTree := .node 317 (6, 11, 18, 9, 17, 19) Orbs397_7_s0 Orbs397_7_s1
theorem Orbs397_7_n2_ok : Orbs397_7_n2.allOk = true := by simp [Orbs397_7_n2, OrbTree.allOk, Orbs397_7_n2_vok, Orbs397_7_s0_ok, Orbs397_7_s1_ok]
theorem Orbs397_7_n2_sz : Orbs397_7_n2.size = 5 := by simp [Orbs397_7_n2, OrbTree.size, Orbs397_7_s0_sz, Orbs397_7_s1_sz]

def Orbs397_7_s3 : OrbTree :=
  .node 322 (6, 11, 18, 10, 19, 16)
  (.node 321 (6, 11, 18, 10, 18, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s3_ok : Orbs397_7_s3.allOk = true := by decide
private theorem Orbs397_7_s3_sz : Orbs397_7_s3.size = 2 := by decide

def Orbs397_7_s4 : OrbTree :=
  .node 325 (6, 11, 18, 17, 20, 8)
  (.node 324 (6, 11, 18, 17, 19, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s4_ok : Orbs397_7_s4.allOk = true := by decide
private theorem Orbs397_7_s4_sz : Orbs397_7_s4.size = 2 := by decide

private theorem Orbs397_7_n5_vok : checkOrbRep (6, 11, 18, 10, 20, 15) = true := by decide
def Orbs397_7_n5 : OrbTree := .node 323 (6, 11, 18, 10, 20, 15) Orbs397_7_s3 Orbs397_7_s4
theorem Orbs397_7_n5_ok : Orbs397_7_n5.allOk = true := by simp [Orbs397_7_n5, OrbTree.allOk, Orbs397_7_n5_vok, Orbs397_7_s3_ok, Orbs397_7_s4_ok]
theorem Orbs397_7_n5_sz : Orbs397_7_n5.size = 5 := by simp [Orbs397_7_n5, OrbTree.size, Orbs397_7_s3_sz, Orbs397_7_s4_sz]

private theorem Orbs397_7_n6_vok : checkOrbRep (6, 11, 18, 10, 17, 18) = true := by decide
def Orbs397_7_n6 : OrbTree := .node 320 (6, 11, 18, 10, 17, 18) Orbs397_7_n2 Orbs397_7_n5
theorem Orbs397_7_n6_ok : Orbs397_7_n6.allOk = true := by simp [Orbs397_7_n6, OrbTree.allOk, Orbs397_7_n6_vok, Orbs397_7_n2_ok, Orbs397_7_n5_ok]
theorem Orbs397_7_n6_sz : Orbs397_7_n6.size = 11 := by simp [Orbs397_7_n6, OrbTree.size, Orbs397_7_n2_sz, Orbs397_7_n5_sz]

def Orbs397_7_s7 : OrbTree :=
  .node 328 (6, 15, 6, 20, 15, 20)
  (.node 327 (6, 11, 18, 20, 19, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s7_ok : Orbs397_7_s7.allOk = true := by decide
private theorem Orbs397_7_s7_sz : Orbs397_7_s7.size = 2 := by decide

def Orbs397_7_s8 : OrbTree :=
  .node 331 (6, 15, 8, 20, 13, 17)
  (.node 330 (6, 15, 8, 20, 11, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s8_ok : Orbs397_7_s8.allOk = true := by decide
private theorem Orbs397_7_s8_sz : Orbs397_7_s8.size = 2 := by decide

private theorem Orbs397_7_n9_vok : checkOrbRep (6, 15, 6, 20, 17, 18) = true := by decide
def Orbs397_7_n9 : OrbTree := .node 329 (6, 15, 6, 20, 17, 18) Orbs397_7_s7 Orbs397_7_s8
theorem Orbs397_7_n9_ok : Orbs397_7_n9.allOk = true := by simp [Orbs397_7_n9, OrbTree.allOk, Orbs397_7_n9_vok, Orbs397_7_s7_ok, Orbs397_7_s8_ok]
theorem Orbs397_7_n9_sz : Orbs397_7_n9.size = 5 := by simp [Orbs397_7_n9, OrbTree.size, Orbs397_7_s7_sz, Orbs397_7_s8_sz]

def Orbs397_7_s10 : OrbTree :=
  .node 334 (6, 15, 9, 13, 19, 17)
  (.node 333 (6, 15, 9, 13, 17, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s10_ok : Orbs397_7_s10.allOk = true := by decide
private theorem Orbs397_7_s10_sz : Orbs397_7_s10.size = 2 := by decide

def Orbs397_7_s11 : OrbTree :=
  .node 336 (6, 15, 9, 14, 17, 18) .leaf .leaf
private theorem Orbs397_7_s11_ok : Orbs397_7_s11.allOk = true := by decide
private theorem Orbs397_7_s11_sz : Orbs397_7_s11.size = 1 := by decide

private theorem Orbs397_7_n12_vok : checkOrbRep (6, 15, 9, 14, 15, 20) = true := by decide
def Orbs397_7_n12 : OrbTree := .node 335 (6, 15, 9, 14, 15, 20) Orbs397_7_s10 Orbs397_7_s11
theorem Orbs397_7_n12_ok : Orbs397_7_n12.allOk = true := by simp [Orbs397_7_n12, OrbTree.allOk, Orbs397_7_n12_vok, Orbs397_7_s10_ok, Orbs397_7_s11_ok]
theorem Orbs397_7_n12_sz : Orbs397_7_n12.size = 4 := by simp [Orbs397_7_n12, OrbTree.size, Orbs397_7_s10_sz, Orbs397_7_s11_sz]

private theorem Orbs397_7_n13_vok : checkOrbRep (6, 15, 8, 20, 14, 16) = true := by decide
def Orbs397_7_n13 : OrbTree := .node 332 (6, 15, 8, 20, 14, 16) Orbs397_7_n9 Orbs397_7_n12
theorem Orbs397_7_n13_ok : Orbs397_7_n13.allOk = true := by simp [Orbs397_7_n13, OrbTree.allOk, Orbs397_7_n13_vok, Orbs397_7_n9_ok, Orbs397_7_n12_ok]
theorem Orbs397_7_n13_sz : Orbs397_7_n13.size = 10 := by simp [Orbs397_7_n13, OrbTree.size, Orbs397_7_n9_sz, Orbs397_7_n12_sz]

private theorem Orbs397_7_n14_vok : checkOrbRep (6, 11, 18, 19, 20, 7) = true := by decide
def Orbs397_7_n14 : OrbTree := .node 326 (6, 11, 18, 19, 20, 7) Orbs397_7_n6 Orbs397_7_n13
theorem Orbs397_7_n14_ok : Orbs397_7_n14.allOk = true := by simp [Orbs397_7_n14, OrbTree.allOk, Orbs397_7_n14_vok, Orbs397_7_n6_ok, Orbs397_7_n13_ok]
theorem Orbs397_7_n14_sz : Orbs397_7_n14.size = 22 := by simp [Orbs397_7_n14, OrbTree.size, Orbs397_7_n6_sz, Orbs397_7_n13_sz]

def Orbs397_7_s15 : OrbTree :=
  .node 339 (6, 15, 9, 14, 20, 15)
  (.node 338 (6, 15, 9, 14, 19, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s15_ok : Orbs397_7_s15.allOk = true := by decide
private theorem Orbs397_7_s15_sz : Orbs397_7_s15.size = 2 := by decide

def Orbs397_7_s16 : OrbTree :=
  .node 342 (6, 15, 9, 17, 14, 18)
  (.node 341 (6, 15, 9, 16, 19, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s16_ok : Orbs397_7_s16.allOk = true := by decide
private theorem Orbs397_7_s16_sz : Orbs397_7_s16.size = 2 := by decide

private theorem Orbs397_7_n17_vok : checkOrbRep (6, 15, 9, 16, 14, 19) = true := by decide
def Orbs397_7_n17 : OrbTree := .node 340 (6, 15, 9, 16, 14, 19) Orbs397_7_s15 Orbs397_7_s16
theorem Orbs397_7_n17_ok : Orbs397_7_n17.allOk = true := by simp [Orbs397_7_n17, OrbTree.allOk, Orbs397_7_n17_vok, Orbs397_7_s15_ok, Orbs397_7_s16_ok]
theorem Orbs397_7_n17_sz : Orbs397_7_n17.size = 5 := by simp [Orbs397_7_n17, OrbTree.size, Orbs397_7_s15_sz, Orbs397_7_s16_sz]

def Orbs397_7_s18 : OrbTree :=
  .node 345 (6, 15, 9, 18, 14, 17)
  (.node 344 (6, 15, 9, 17, 20, 12) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s18_ok : Orbs397_7_s18.allOk = true := by decide
private theorem Orbs397_7_s18_sz : Orbs397_7_s18.size = 2 := by decide

def Orbs397_7_s19 : OrbTree :=
  .node 347 (6, 15, 9, 19, 14, 16) .leaf .leaf
private theorem Orbs397_7_s19_ok : Orbs397_7_s19.allOk = true := by decide
private theorem Orbs397_7_s19_sz : Orbs397_7_s19.size = 1 := by decide

private theorem Orbs397_7_n20_vok : checkOrbRep (6, 15, 9, 18, 17, 14) = true := by decide
def Orbs397_7_n20 : OrbTree := .node 346 (6, 15, 9, 18, 17, 14) Orbs397_7_s18 Orbs397_7_s19
theorem Orbs397_7_n20_ok : Orbs397_7_n20.allOk = true := by simp [Orbs397_7_n20, OrbTree.allOk, Orbs397_7_n20_vok, Orbs397_7_s18_ok, Orbs397_7_s19_ok]
theorem Orbs397_7_n20_sz : Orbs397_7_n20.size = 4 := by simp [Orbs397_7_n20, OrbTree.size, Orbs397_7_s18_sz, Orbs397_7_s19_sz]

private theorem Orbs397_7_n21_vok : checkOrbRep (6, 15, 9, 17, 19, 13) = true := by decide
def Orbs397_7_n21 : OrbTree := .node 343 (6, 15, 9, 17, 19, 13) Orbs397_7_n17 Orbs397_7_n20
theorem Orbs397_7_n21_ok : Orbs397_7_n21.allOk = true := by simp [Orbs397_7_n21, OrbTree.allOk, Orbs397_7_n21_vok, Orbs397_7_n17_ok, Orbs397_7_n20_ok]
theorem Orbs397_7_n21_sz : Orbs397_7_n21.size = 10 := by simp [Orbs397_7_n21, OrbTree.size, Orbs397_7_n17_sz, Orbs397_7_n20_sz]

def Orbs397_7_s22 : OrbTree :=
  .node 350 (6, 15, 9, 20, 15, 14)
  (.node 349 (6, 15, 9, 20, 14, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s22_ok : Orbs397_7_s22.allOk = true := by decide
private theorem Orbs397_7_s22_sz : Orbs397_7_s22.size = 2 := by decide

def Orbs397_7_s23 : OrbTree :=
  .node 353 (6, 15, 12, 20, 7, 20)
  (.node 352 (6, 15, 9, 20, 19, 11) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s23_ok : Orbs397_7_s23.allOk = true := by decide
private theorem Orbs397_7_s23_sz : Orbs397_7_s23.size = 2 := by decide

private theorem Orbs397_7_n24_vok : checkOrbRep (6, 15, 9, 20, 17, 12) = true := by decide
def Orbs397_7_n24 : OrbTree := .node 351 (6, 15, 9, 20, 17, 12) Orbs397_7_s22 Orbs397_7_s23
theorem Orbs397_7_n24_ok : Orbs397_7_n24.allOk = true := by simp [Orbs397_7_n24, OrbTree.allOk, Orbs397_7_n24_vok, Orbs397_7_s22_ok, Orbs397_7_s23_ok]
theorem Orbs397_7_n24_sz : Orbs397_7_n24.size = 5 := by simp [Orbs397_7_n24, OrbTree.size, Orbs397_7_s22_sz, Orbs397_7_s23_sz]

def Orbs397_7_s25 : OrbTree :=
  .node 356 (6, 15, 13, 17, 19, 9)
  (.node 355 (6, 15, 13, 17, 10, 18) .leaf .leaf)
  (.leaf)
private theorem Orbs397_7_s25_ok : Orbs397_7_s25.allOk = true := by decide
private theorem Orbs397_7_s25_sz : Orbs397_7_s25.size = 2 := by decide

def Orbs397_7_s26 : OrbTree :=
  .node 358 (6, 15, 13, 19, 17, 9) .leaf .leaf
private theorem Orbs397_7_s26_ok : Orbs397_7_s26.allOk = true := by decide
private theorem Orbs397_7_s26_sz : Orbs397_7_s26.size = 1 := by decide

private theorem Orbs397_7_n27_vok : checkOrbRep (6, 15, 13, 17, 20, 8) = true := by decide
def Orbs397_7_n27 : OrbTree := .node 357 (6, 15, 13, 17, 20, 8) Orbs397_7_s25 Orbs397_7_s26
theorem Orbs397_7_n27_ok : Orbs397_7_n27.allOk = true := by simp [Orbs397_7_n27, OrbTree.allOk, Orbs397_7_n27_vok, Orbs397_7_s25_ok, Orbs397_7_s26_ok]
theorem Orbs397_7_n27_sz : Orbs397_7_n27.size = 4 := by simp [Orbs397_7_n27, OrbTree.size, Orbs397_7_s25_sz, Orbs397_7_s26_sz]

private theorem Orbs397_7_n28_vok : checkOrbRep (6, 15, 12, 20, 10, 16) = true := by decide
def Orbs397_7_n28 : OrbTree := .node 354 (6, 15, 12, 20, 10, 16) Orbs397_7_n24 Orbs397_7_n27
theorem Orbs397_7_n28_ok : Orbs397_7_n28.allOk = true := by simp [Orbs397_7_n28, OrbTree.allOk, Orbs397_7_n28_vok, Orbs397_7_n24_ok, Orbs397_7_n27_ok]
theorem Orbs397_7_n28_sz : Orbs397_7_n28.size = 10 := by simp [Orbs397_7_n28, OrbTree.size, Orbs397_7_n24_sz, Orbs397_7_n27_sz]

private theorem Orbs397_7_n29_vok : checkOrbRep (6, 15, 9, 20, 12, 17) = true := by decide
def Orbs397_7_n29 : OrbTree := .node 348 (6, 15, 9, 20, 12, 17) Orbs397_7_n21 Orbs397_7_n28
theorem Orbs397_7_n29_ok : Orbs397_7_n29.allOk = true := by simp [Orbs397_7_n29, OrbTree.allOk, Orbs397_7_n29_vok, Orbs397_7_n21_ok, Orbs397_7_n28_ok]
theorem Orbs397_7_n29_sz : Orbs397_7_n29.size = 21 := by simp [Orbs397_7_n29, OrbTree.size, Orbs397_7_n21_sz, Orbs397_7_n28_sz]

private theorem Orbs397_7_n30_vok : checkOrbRep (6, 15, 9, 14, 18, 17) = true := by decide
def Orbs397_7_n30 : OrbTree := .node 337 (6, 15, 9, 14, 18, 17) Orbs397_7_n14 Orbs397_7_n29
theorem Orbs397_7_n30_ok : Orbs397_7_n30.allOk = true := by simp [Orbs397_7_n30, OrbTree.allOk, Orbs397_7_n30_vok, Orbs397_7_n14_ok, Orbs397_7_n29_ok]
theorem Orbs397_7_n30_sz : Orbs397_7_n30.size = 44 := by simp [Orbs397_7_n30, OrbTree.size, Orbs397_7_n14_sz, Orbs397_7_n29_sz]

def orbTree_7 : OrbTree := Orbs397_7_n30
theorem orbTree_7_ok : orbTree_7.allOk = true := Orbs397_7_n30_ok
theorem orbTree_7_sz : orbTree_7.size = 44 := Orbs397_7_n30_sz

end Marcus62
