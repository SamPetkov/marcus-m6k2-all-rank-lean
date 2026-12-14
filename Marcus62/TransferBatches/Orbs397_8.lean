module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_8` (37 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_8_s0 : OrbTree :=
  .node 361 (6, 15, 13, 20, 17, 8)
  (.node 360 (6, 15, 13, 20, 10, 15) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s0_ok : Orbs397_8_s0.allOk = true := by decide
private theorem Orbs397_8_s0_sz : Orbs397_8_s0.size = 2 := by decide

def Orbs397_8_s1 : OrbTree :=
  .node 363 (6, 15, 15, 20, 6, 20) .leaf .leaf
private theorem Orbs397_8_s1_ok : Orbs397_8_s1.allOk = true := by decide
private theorem Orbs397_8_s1_sz : Orbs397_8_s1.size = 1 := by decide

private theorem Orbs397_8_n2_vok : checkOrbRep (6, 15, 13, 20, 19, 7) = true := by decide
def Orbs397_8_n2 : OrbTree := .node 362 (6, 15, 13, 20, 19, 7) Orbs397_8_s0 Orbs397_8_s1
theorem Orbs397_8_n2_ok : Orbs397_8_n2.allOk = true := by simp [Orbs397_8_n2, OrbTree.allOk, Orbs397_8_n2_vok, Orbs397_8_s0_ok, Orbs397_8_s1_ok]
theorem Orbs397_8_n2_sz : Orbs397_8_n2.size = 4 := by simp [Orbs397_8_n2, OrbTree.size, Orbs397_8_s0_sz, Orbs397_8_s1_sz]

def Orbs397_8_s3 : OrbTree :=
  .node 366 (6, 15, 16, 20, 10, 12)
  (.node 365 (6, 15, 16, 18, 10, 14) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s3_ok : Orbs397_8_s3.allOk = true := by decide
private theorem Orbs397_8_s3_sz : Orbs397_8_s3.size = 2 := by decide

def Orbs397_8_s4 : OrbTree :=
  .node 368 (6, 15, 18, 17, 10, 13) .leaf .leaf
private theorem Orbs397_8_s4_ok : Orbs397_8_s4.allOk = true := by decide
private theorem Orbs397_8_s4_sz : Orbs397_8_s4.size = 1 := by decide

private theorem Orbs397_8_n5_vok : checkOrbRep (6, 15, 18, 16, 10, 14) = true := by decide
def Orbs397_8_n5 : OrbTree := .node 367 (6, 15, 18, 16, 10, 14) Orbs397_8_s3 Orbs397_8_s4
theorem Orbs397_8_n5_ok : Orbs397_8_n5.allOk = true := by simp [Orbs397_8_n5, OrbTree.allOk, Orbs397_8_n5_vok, Orbs397_8_s3_ok, Orbs397_8_s4_ok]
theorem Orbs397_8_n5_sz : Orbs397_8_n5.size = 4 := by simp [Orbs397_8_n5, OrbTree.size, Orbs397_8_s3_sz, Orbs397_8_s4_sz]

private theorem Orbs397_8_n6_vok : checkOrbRep (6, 15, 15, 20, 10, 13) = true := by decide
def Orbs397_8_n6 : OrbTree := .node 364 (6, 15, 15, 20, 10, 13) Orbs397_8_n2 Orbs397_8_n5
theorem Orbs397_8_n6_ok : Orbs397_8_n6.allOk = true := by simp [Orbs397_8_n6, OrbTree.allOk, Orbs397_8_n6_vok, Orbs397_8_n2_ok, Orbs397_8_n5_ok]
theorem Orbs397_8_n6_sz : Orbs397_8_n6.size = 9 := by simp [Orbs397_8_n6, OrbTree.size, Orbs397_8_n2_sz, Orbs397_8_n5_sz]

def Orbs397_8_s7 : OrbTree :=
  .node 371 (6, 15, 18, 20, 17, 6)
  (.node 370 (6, 15, 18, 20, 14, 7) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s7_ok : Orbs397_8_s7.allOk = true := by decide
private theorem Orbs397_8_s7_sz : Orbs397_8_s7.size = 2 := by decide

def Orbs397_8_s8 : OrbTree :=
  .node 373 (6, 15, 20, 20, 7, 12) .leaf .leaf
private theorem Orbs397_8_s8_ok : Orbs397_8_s8.allOk = true := by decide
private theorem Orbs397_8_s8_sz : Orbs397_8_s8.size = 1 := by decide

private theorem Orbs397_8_n9_vok : checkOrbRep (6, 15, 20, 20, 6, 15) = true := by decide
def Orbs397_8_n9 : OrbTree := .node 372 (6, 15, 20, 20, 6, 15) Orbs397_8_s7 Orbs397_8_s8
theorem Orbs397_8_n9_ok : Orbs397_8_n9.allOk = true := by simp [Orbs397_8_n9, OrbTree.allOk, Orbs397_8_n9_vok, Orbs397_8_s7_ok, Orbs397_8_s8_ok]
theorem Orbs397_8_n9_sz : Orbs397_8_n9.size = 4 := by simp [Orbs397_8_n9, OrbTree.size, Orbs397_8_s7_sz, Orbs397_8_s8_sz]

def Orbs397_8_s10 : OrbTree :=
  .node 375 (11, 7, 8, 20, 14, 18) .leaf .leaf
private theorem Orbs397_8_s10_ok : Orbs397_8_s10.allOk = true := by decide
private theorem Orbs397_8_s10_sz : Orbs397_8_s10.size = 1 := by decide

def Orbs397_8_s11 : OrbTree :=
  .node 377 (11, 7, 18, 10, 19, 13) .leaf .leaf
private theorem Orbs397_8_s11_ok : Orbs397_8_s11.allOk = true := by decide
private theorem Orbs397_8_s11_sz : Orbs397_8_s11.size = 1 := by decide

private theorem Orbs397_8_n12_vok : checkOrbRep (11, 7, 18, 10, 14, 18) = true := by decide
def Orbs397_8_n12 : OrbTree := .node 376 (11, 7, 18, 10, 14, 18) Orbs397_8_s10 Orbs397_8_s11
theorem Orbs397_8_n12_ok : Orbs397_8_n12.allOk = true := by simp [Orbs397_8_n12, OrbTree.allOk, Orbs397_8_n12_vok, Orbs397_8_s10_ok, Orbs397_8_s11_ok]
theorem Orbs397_8_n12_sz : Orbs397_8_n12.size = 3 := by simp [Orbs397_8_n12, OrbTree.size, Orbs397_8_s10_sz, Orbs397_8_s11_sz]

private theorem Orbs397_8_n13_vok : checkOrbRep (11, 7, 6, 20, 19, 18) = true := by decide
def Orbs397_8_n13 : OrbTree := .node 374 (11, 7, 6, 20, 19, 18) Orbs397_8_n9 Orbs397_8_n12
theorem Orbs397_8_n13_ok : Orbs397_8_n13.allOk = true := by simp [Orbs397_8_n13, OrbTree.allOk, Orbs397_8_n13_vok, Orbs397_8_n9_ok, Orbs397_8_n12_ok]
theorem Orbs397_8_n13_sz : Orbs397_8_n13.size = 8 := by simp [Orbs397_8_n13, OrbTree.size, Orbs397_8_n9_sz, Orbs397_8_n12_sz]

private theorem Orbs397_8_n14_vok : checkOrbRep (6, 15, 18, 20, 10, 11) = true := by decide
def Orbs397_8_n14 : OrbTree := .node 369 (6, 15, 18, 20, 10, 11) Orbs397_8_n6 Orbs397_8_n13
theorem Orbs397_8_n14_ok : Orbs397_8_n14.allOk = true := by simp [Orbs397_8_n14, OrbTree.allOk, Orbs397_8_n14_vok, Orbs397_8_n6_ok, Orbs397_8_n13_ok]
theorem Orbs397_8_n14_sz : Orbs397_8_n14.size = 18 := by simp [Orbs397_8_n14, OrbTree.size, Orbs397_8_n6_sz, Orbs397_8_n13_sz]

def Orbs397_8_s15 : OrbTree :=
  .node 380 (11, 8, 9, 14, 17, 18)
  (.node 379 (11, 8, 8, 20, 14, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s15_ok : Orbs397_8_s15.allOk = true := by decide
private theorem Orbs397_8_s15_sz : Orbs397_8_s15.size = 2 := by decide

def Orbs397_8_s16 : OrbTree :=
  .node 382 (11, 8, 9, 17, 14, 18) .leaf .leaf
private theorem Orbs397_8_s16_ok : Orbs397_8_s16.allOk = true := by decide
private theorem Orbs397_8_s16_sz : Orbs397_8_s16.size = 1 := by decide

private theorem Orbs397_8_n17_vok : checkOrbRep (11, 8, 9, 14, 19, 16) = true := by decide
def Orbs397_8_n17 : OrbTree := .node 381 (11, 8, 9, 14, 19, 16) Orbs397_8_s15 Orbs397_8_s16
theorem Orbs397_8_n17_ok : Orbs397_8_n17.allOk = true := by simp [Orbs397_8_n17, OrbTree.allOk, Orbs397_8_n17_vok, Orbs397_8_s15_ok, Orbs397_8_s16_ok]
theorem Orbs397_8_n17_sz : Orbs397_8_n17.size = 4 := by simp [Orbs397_8_n17, OrbTree.size, Orbs397_8_s15_sz, Orbs397_8_s16_sz]

def Orbs397_8_s18 : OrbTree :=
  .node 385 (11, 8, 13, 10, 19, 16)
  (.node 384 (11, 8, 12, 20, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s18_ok : Orbs397_8_s18.allOk = true := by decide
private theorem Orbs397_8_s18_sz : Orbs397_8_s18.size = 2 := by decide

def Orbs397_8_s19 : OrbTree :=
  .node 387 (11, 8, 13, 20, 17, 8) .leaf .leaf
private theorem Orbs397_8_s19_ok : Orbs397_8_s19.allOk = true := by decide
private theorem Orbs397_8_s19_sz : Orbs397_8_s19.size = 1 := by decide

private theorem Orbs397_8_n20_vok : checkOrbRep (11, 8, 13, 17, 19, 9) = true := by decide
def Orbs397_8_n20 : OrbTree := .node 386 (11, 8, 13, 17, 19, 9) Orbs397_8_s18 Orbs397_8_s19
theorem Orbs397_8_n20_ok : Orbs397_8_n20.allOk = true := by simp [Orbs397_8_n20, OrbTree.allOk, Orbs397_8_n20_vok, Orbs397_8_s18_ok, Orbs397_8_s19_ok]
theorem Orbs397_8_n20_sz : Orbs397_8_n20.size = 4 := by simp [Orbs397_8_n20, OrbTree.size, Orbs397_8_s18_sz, Orbs397_8_s19_sz]

private theorem Orbs397_8_n21_vok : checkOrbRep (11, 8, 9, 17, 19, 13) = true := by decide
def Orbs397_8_n21 : OrbTree := .node 383 (11, 8, 9, 17, 19, 13) Orbs397_8_n17 Orbs397_8_n20
theorem Orbs397_8_n21_ok : Orbs397_8_n21.allOk = true := by simp [Orbs397_8_n21, OrbTree.allOk, Orbs397_8_n21_vok, Orbs397_8_n17_ok, Orbs397_8_n20_ok]
theorem Orbs397_8_n21_sz : Orbs397_8_n21.size = 9 := by simp [Orbs397_8_n21, OrbTree.size, Orbs397_8_n17_sz, Orbs397_8_n20_sz]

def Orbs397_8_s22 : OrbTree :=
  .node 390 (11, 8, 18, 20, 10, 11)
  (.node 389 (11, 8, 18, 17, 14, 9) .leaf .leaf)
  (.leaf)
private theorem Orbs397_8_s22_ok : Orbs397_8_s22.allOk = true := by decide
private theorem Orbs397_8_s22_sz : Orbs397_8_s22.size = 2 := by decide

def Orbs397_8_s23 : OrbTree :=
  .node 392 (11, 8, 20, 20, 8, 11) .leaf .leaf
private theorem Orbs397_8_s23_ok : Orbs397_8_s23.allOk = true := by decide
private theorem Orbs397_8_s23_sz : Orbs397_8_s23.size = 1 := by decide

private theorem Orbs397_8_n24_vok : checkOrbRep (11, 8, 18, 20, 14, 7) = true := by decide
def Orbs397_8_n24 : OrbTree := .node 391 (11, 8, 18, 20, 14, 7) Orbs397_8_s22 Orbs397_8_s23
theorem Orbs397_8_n24_ok : Orbs397_8_n24.allOk = true := by simp [Orbs397_8_n24, OrbTree.allOk, Orbs397_8_n24_vok, Orbs397_8_s22_ok, Orbs397_8_s23_ok]
theorem Orbs397_8_n24_sz : Orbs397_8_n24.size = 4 := by simp [Orbs397_8_n24, OrbTree.size, Orbs397_8_s22_sz, Orbs397_8_s23_sz]

def Orbs397_8_s25 : OrbTree :=
  .node 394 (11, 15, 20, 9, 10, 12) .leaf .leaf
private theorem Orbs397_8_s25_ok : Orbs397_8_s25.allOk = true := by decide
private theorem Orbs397_8_s25_sz : Orbs397_8_s25.size = 1 := by decide

def Orbs397_8_s26 : OrbTree :=
  .node 396 (11, 18, 18, 10, 10, 11) .leaf .leaf
private theorem Orbs397_8_s26_ok : Orbs397_8_s26.allOk = true := by decide
private theorem Orbs397_8_s26_sz : Orbs397_8_s26.size = 1 := by decide

private theorem Orbs397_8_n27_vok : checkOrbRep (11, 15, 20, 9, 14, 8) = true := by decide
def Orbs397_8_n27 : OrbTree := .node 395 (11, 15, 20, 9, 14, 8) Orbs397_8_s25 Orbs397_8_s26
theorem Orbs397_8_n27_ok : Orbs397_8_n27.allOk = true := by simp [Orbs397_8_n27, OrbTree.allOk, Orbs397_8_n27_vok, Orbs397_8_s25_ok, Orbs397_8_s26_ok]
theorem Orbs397_8_n27_sz : Orbs397_8_n27.size = 3 := by simp [Orbs397_8_n27, OrbTree.size, Orbs397_8_s25_sz, Orbs397_8_s26_sz]

private theorem Orbs397_8_n28_vok : checkOrbRep (11, 15, 18, 20, 10, 6) = true := by decide
def Orbs397_8_n28 : OrbTree := .node 393 (11, 15, 18, 20, 10, 6) Orbs397_8_n24 Orbs397_8_n27
theorem Orbs397_8_n28_ok : Orbs397_8_n28.allOk = true := by simp [Orbs397_8_n28, OrbTree.allOk, Orbs397_8_n28_vok, Orbs397_8_n24_ok, Orbs397_8_n27_ok]
theorem Orbs397_8_n28_sz : Orbs397_8_n28.size = 8 := by simp [Orbs397_8_n28, OrbTree.size, Orbs397_8_n24_sz, Orbs397_8_n27_sz]

private theorem Orbs397_8_n29_vok : checkOrbRep (11, 8, 18, 17, 10, 13) = true := by decide
def Orbs397_8_n29 : OrbTree := .node 388 (11, 8, 18, 17, 10, 13) Orbs397_8_n21 Orbs397_8_n28
theorem Orbs397_8_n29_ok : Orbs397_8_n29.allOk = true := by simp [Orbs397_8_n29, OrbTree.allOk, Orbs397_8_n29_vok, Orbs397_8_n21_ok, Orbs397_8_n28_ok]
theorem Orbs397_8_n29_sz : Orbs397_8_n29.size = 18 := by simp [Orbs397_8_n29, OrbTree.size, Orbs397_8_n21_sz, Orbs397_8_n28_sz]

private theorem Orbs397_8_n30_vok : checkOrbRep (11, 7, 18, 20, 19, 6) = true := by decide
def Orbs397_8_n30 : OrbTree := .node 378 (11, 7, 18, 20, 19, 6) Orbs397_8_n14 Orbs397_8_n29
theorem Orbs397_8_n30_ok : Orbs397_8_n30.allOk = true := by simp [Orbs397_8_n30, OrbTree.allOk, Orbs397_8_n30_vok, Orbs397_8_n14_ok, Orbs397_8_n29_ok]
theorem Orbs397_8_n30_sz : Orbs397_8_n30.size = 37 := by simp [Orbs397_8_n30, OrbTree.size, Orbs397_8_n14_sz, Orbs397_8_n29_sz]

def orbTree_8 : OrbTree := Orbs397_8_n30
theorem orbTree_8_ok : orbTree_8.allOk = true := Orbs397_8_n30_ok
theorem orbTree_8_sz : orbTree_8.size = 37 := Orbs397_8_n30_sz

end Marcus62
