module

public import Marcus62.TransferBatches.Orbs397Core

@[expose] public section

/- Pure-kernel verification batch `Orbs397_3` (44 pure `S_6`-orbit representatives). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

def Orbs397_3_s0 : OrbTree :=
  .node 136 (1, 2, 18, 10, 19, 9)
  (.node 135 (1, 2, 18, 10, 18, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s0_ok : Orbs397_3_s0.allOk = true := by decide
private theorem Orbs397_3_s0_sz : Orbs397_3_s0.size = 2 := by decide

def Orbs397_3_s1 : OrbTree :=
  .node 139 (1, 7, 3, 9, 5, 16)
  (.node 138 (1, 7, 3, 7, 20, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s1_ok : Orbs397_3_s1.allOk = true := by decide
private theorem Orbs397_3_s1_sz : Orbs397_3_s1.size = 2 := by decide

private theorem Orbs397_3_n2_vok : checkOrbRep (1, 2, 18, 10, 20, 8) = true := by decide
def Orbs397_3_n2 : OrbTree := .node 137 (1, 2, 18, 10, 20, 8) Orbs397_3_s0 Orbs397_3_s1
theorem Orbs397_3_n2_ok : Orbs397_3_n2.allOk = true := by simp [Orbs397_3_n2, OrbTree.allOk, Orbs397_3_n2_vok, Orbs397_3_s0_ok, Orbs397_3_s1_ok]
theorem Orbs397_3_n2_sz : Orbs397_3_n2.size = 5 := by simp [Orbs397_3_n2, OrbTree.size, Orbs397_3_s0_sz, Orbs397_3_s1_sz]

def Orbs397_3_s3 : OrbTree :=
  .node 142 (1, 7, 3, 16, 5, 9)
  (.node 141 (1, 7, 3, 9, 20, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s3_ok : Orbs397_3_s3.allOk = true := by decide
private theorem Orbs397_3_s3_sz : Orbs397_3_s3.size = 2 := by decide

def Orbs397_3_s4 : OrbTree :=
  .node 145 (1, 7, 3, 20, 7, 20)
  (.node 144 (1, 7, 3, 16, 20, 10) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s4_ok : Orbs397_3_s4.allOk = true := by decide
private theorem Orbs397_3_s4_sz : Orbs397_3_s4.size = 2 := by decide

private theorem Orbs397_3_n5_vok : checkOrbRep (1, 7, 3, 16, 10, 20) = true := by decide
def Orbs397_3_n5 : OrbTree := .node 143 (1, 7, 3, 16, 10, 20) Orbs397_3_s3 Orbs397_3_s4
theorem Orbs397_3_n5_ok : Orbs397_3_n5.allOk = true := by simp [Orbs397_3_n5, OrbTree.allOk, Orbs397_3_n5_vok, Orbs397_3_s3_ok, Orbs397_3_s4_ok]
theorem Orbs397_3_n5_sz : Orbs397_3_n5.size = 5 := by simp [Orbs397_3_n5, OrbTree.size, Orbs397_3_s3_sz, Orbs397_3_s4_sz]

private theorem Orbs397_3_n6_vok : checkOrbRep (1, 7, 3, 9, 17, 20) = true := by decide
def Orbs397_3_n6 : OrbTree := .node 140 (1, 7, 3, 9, 17, 20) Orbs397_3_n2 Orbs397_3_n5
theorem Orbs397_3_n6_ok : Orbs397_3_n6.allOk = true := by simp [Orbs397_3_n6, OrbTree.allOk, Orbs397_3_n6_vok, Orbs397_3_n2_ok, Orbs397_3_n5_ok]
theorem Orbs397_3_n6_sz : Orbs397_3_n6.size = 11 := by simp [Orbs397_3_n6, OrbTree.size, Orbs397_3_n2_sz, Orbs397_3_n5_sz]

def Orbs397_3_s7 : OrbTree :=
  .node 148 (1, 7, 7, 4, 19, 19)
  (.node 147 (1, 7, 3, 20, 10, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s7_ok : Orbs397_3_s7.allOk = true := by decide
private theorem Orbs397_3_s7_sz : Orbs397_3_s7.size = 2 := by decide

def Orbs397_3_s8 : OrbTree :=
  .node 151 (1, 7, 7, 20, 19, 18)
  (.node 150 (1, 7, 7, 18, 20, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s8_ok : Orbs397_3_s8.allOk = true := by decide
private theorem Orbs397_3_s8_sz : Orbs397_3_s8.size = 2 := by decide

private theorem Orbs397_3_n9_vok : checkOrbRep (1, 7, 7, 18, 19, 20) = true := by decide
def Orbs397_3_n9 : OrbTree := .node 149 (1, 7, 7, 18, 19, 20) Orbs397_3_s7 Orbs397_3_s8
theorem Orbs397_3_n9_ok : Orbs397_3_n9.allOk = true := by simp [Orbs397_3_n9, OrbTree.allOk, Orbs397_3_n9_vok, Orbs397_3_s7_ok, Orbs397_3_s8_ok]
theorem Orbs397_3_n9_sz : Orbs397_3_n9.size = 5 := by simp [Orbs397_3_n9, OrbTree.size, Orbs397_3_s7_sz, Orbs397_3_s8_sz]

def Orbs397_3_s10 : OrbTree :=
  .node 154 (1, 7, 8, 15, 20, 20)
  (.node 153 (1, 7, 8, 4, 19, 17) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s10_ok : Orbs397_3_s10.allOk = true := by decide
private theorem Orbs397_3_s10_sz : Orbs397_3_s10.size = 2 := by decide

def Orbs397_3_s11 : OrbTree :=
  .node 156 (1, 7, 8, 16, 19, 20) .leaf .leaf
private theorem Orbs397_3_s11_ok : Orbs397_3_s11.allOk = true := by decide
private theorem Orbs397_3_s11_sz : Orbs397_3_s11.size = 1 := by decide

private theorem Orbs397_3_n12_vok : checkOrbRep (1, 7, 8, 16, 5, 18) = true := by decide
def Orbs397_3_n12 : OrbTree := .node 155 (1, 7, 8, 16, 5, 18) Orbs397_3_s10 Orbs397_3_s11
theorem Orbs397_3_n12_ok : Orbs397_3_n12.allOk = true := by simp [Orbs397_3_n12, OrbTree.allOk, Orbs397_3_n12_vok, Orbs397_3_s10_ok, Orbs397_3_s11_ok]
theorem Orbs397_3_n12_sz : Orbs397_3_n12.size = 4 := by simp [Orbs397_3_n12, OrbTree.size, Orbs397_3_s10_sz, Orbs397_3_s11_sz]

private theorem Orbs397_3_n13_vok : checkOrbRep (1, 7, 8, 4, 17, 19) = true := by decide
def Orbs397_3_n13 : OrbTree := .node 152 (1, 7, 8, 4, 17, 19) Orbs397_3_n9 Orbs397_3_n12
theorem Orbs397_3_n13_ok : Orbs397_3_n13.allOk = true := by simp [Orbs397_3_n13, OrbTree.allOk, Orbs397_3_n13_vok, Orbs397_3_n9_ok, Orbs397_3_n12_ok]
theorem Orbs397_3_n13_sz : Orbs397_3_n13.size = 10 := by simp [Orbs397_3_n13, OrbTree.size, Orbs397_3_n9_sz, Orbs397_3_n12_sz]

private theorem Orbs397_3_n14_vok : checkOrbRep (1, 7, 3, 20, 9, 17) = true := by decide
def Orbs397_3_n14 : OrbTree := .node 146 (1, 7, 3, 20, 9, 17) Orbs397_3_n6 Orbs397_3_n13
theorem Orbs397_3_n14_ok : Orbs397_3_n14.allOk = true := by simp [Orbs397_3_n14, OrbTree.allOk, Orbs397_3_n14_vok, Orbs397_3_n6_ok, Orbs397_3_n13_ok]
theorem Orbs397_3_n14_sz : Orbs397_3_n14.size = 22 := by simp [Orbs397_3_n14, OrbTree.size, Orbs397_3_n6_sz, Orbs397_3_n13_sz]

def Orbs397_3_s15 : OrbTree :=
  .node 159 (1, 7, 8, 18, 17, 20)
  (.node 158 (1, 7, 8, 18, 5, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s15_ok : Orbs397_3_s15.allOk = true := by decide
private theorem Orbs397_3_s15_sz : Orbs397_3_s15.size = 2 := by decide

def Orbs397_3_s16 : OrbTree :=
  .node 162 (1, 7, 8, 20, 16, 19)
  (.node 161 (1, 7, 8, 20, 15, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s16_ok : Orbs397_3_s16.allOk = true := by decide
private theorem Orbs397_3_s16_sz : Orbs397_3_s16.size = 2 := by decide

private theorem Orbs397_3_n17_vok : checkOrbRep (1, 7, 8, 18, 20, 17) = true := by decide
def Orbs397_3_n17 : OrbTree := .node 160 (1, 7, 8, 18, 20, 17) Orbs397_3_s15 Orbs397_3_s16
theorem Orbs397_3_n17_ok : Orbs397_3_n17.allOk = true := by simp [Orbs397_3_n17, OrbTree.allOk, Orbs397_3_n17_vok, Orbs397_3_s15_ok, Orbs397_3_s16_ok]
theorem Orbs397_3_n17_sz : Orbs397_3_n17.size = 5 := by simp [Orbs397_3_n17, OrbTree.size, Orbs397_3_s15_sz, Orbs397_3_s16_sz]

def Orbs397_3_s18 : OrbTree :=
  .node 165 (1, 7, 15, 4, 19, 10)
  (.node 164 (1, 7, 15, 4, 10, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s18_ok : Orbs397_3_s18.allOk = true := by decide
private theorem Orbs397_3_s18_sz : Orbs397_3_s18.size = 2 := by decide

def Orbs397_3_s19 : OrbTree :=
  .node 167 (1, 7, 15, 9, 19, 20) .leaf .leaf
private theorem Orbs397_3_s19_ok : Orbs397_3_s19.allOk = true := by decide
private theorem Orbs397_3_s19_sz : Orbs397_3_s19.size = 1 := by decide

private theorem Orbs397_3_n20_vok : checkOrbRep (1, 7, 15, 8, 20, 20) = true := by decide
def Orbs397_3_n20 : OrbTree := .node 166 (1, 7, 15, 8, 20, 20) Orbs397_3_s18 Orbs397_3_s19
theorem Orbs397_3_n20_ok : Orbs397_3_n20.allOk = true := by simp [Orbs397_3_n20, OrbTree.allOk, Orbs397_3_n20_vok, Orbs397_3_s18_ok, Orbs397_3_s19_ok]
theorem Orbs397_3_n20_sz : Orbs397_3_n20.size = 4 := by simp [Orbs397_3_n20, OrbTree.size, Orbs397_3_s18_sz, Orbs397_3_s19_sz]

private theorem Orbs397_3_n21_vok : checkOrbRep (1, 7, 8, 20, 17, 18) = true := by decide
def Orbs397_3_n21 : OrbTree := .node 163 (1, 7, 8, 20, 17, 18) Orbs397_3_n17 Orbs397_3_n20
theorem Orbs397_3_n21_ok : Orbs397_3_n21.allOk = true := by simp [Orbs397_3_n21, OrbTree.allOk, Orbs397_3_n21_vok, Orbs397_3_n17_ok, Orbs397_3_n20_ok]
theorem Orbs397_3_n21_sz : Orbs397_3_n21.size = 10 := by simp [Orbs397_3_n21, OrbTree.size, Orbs397_3_n17_sz, Orbs397_3_n20_sz]

def Orbs397_3_s22 : OrbTree :=
  .node 170 (1, 7, 15, 18, 20, 10)
  (.node 169 (1, 7, 15, 18, 10, 20) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s22_ok : Orbs397_3_s22.allOk = true := by decide
private theorem Orbs397_3_s22_sz : Orbs397_3_s22.size = 2 := by decide

def Orbs397_3_s23 : OrbTree :=
  .node 173 (1, 7, 15, 20, 10, 18)
  (.node 172 (1, 7, 15, 20, 9, 19) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s23_ok : Orbs397_3_s23.allOk = true := by decide
private theorem Orbs397_3_s23_sz : Orbs397_3_s23.size = 2 := by decide

private theorem Orbs397_3_n24_vok : checkOrbRep (1, 7, 15, 20, 8, 20) = true := by decide
def Orbs397_3_n24 : OrbTree := .node 171 (1, 7, 15, 20, 8, 20) Orbs397_3_s22 Orbs397_3_s23
theorem Orbs397_3_n24_ok : Orbs397_3_n24.allOk = true := by simp [Orbs397_3_n24, OrbTree.allOk, Orbs397_3_n24_vok, Orbs397_3_s22_ok, Orbs397_3_s23_ok]
theorem Orbs397_3_n24_sz : Orbs397_3_n24.size = 5 := by simp [Orbs397_3_n24, OrbTree.size, Orbs397_3_s22_sz, Orbs397_3_s23_sz]

def Orbs397_3_s25 : OrbTree :=
  .node 176 (1, 7, 18, 5, 15, 9)
  (.node 175 (1, 7, 18, 5, 8, 16) .leaf .leaf)
  (.leaf)
private theorem Orbs397_3_s25_ok : Orbs397_3_s25.allOk = true := by decide
private theorem Orbs397_3_s25_sz : Orbs397_3_s25.size = 2 := by decide

def Orbs397_3_s26 : OrbTree :=
  .node 178 (1, 7, 18, 7, 19, 20) .leaf .leaf
private theorem Orbs397_3_s26_ok : Orbs397_3_s26.allOk = true := by decide
private theorem Orbs397_3_s26_sz : Orbs397_3_s26.size = 1 := by decide

private theorem Orbs397_3_n27_vok : checkOrbRep (1, 7, 18, 5, 18, 7) = true := by decide
def Orbs397_3_n27 : OrbTree := .node 177 (1, 7, 18, 5, 18, 7) Orbs397_3_s25 Orbs397_3_s26
theorem Orbs397_3_n27_ok : Orbs397_3_n27.allOk = true := by simp [Orbs397_3_n27, OrbTree.allOk, Orbs397_3_n27_vok, Orbs397_3_s25_ok, Orbs397_3_s26_ok]
theorem Orbs397_3_n27_sz : Orbs397_3_n27.size = 4 := by simp [Orbs397_3_n27, OrbTree.size, Orbs397_3_s25_sz, Orbs397_3_s26_sz]

private theorem Orbs397_3_n28_vok : checkOrbRep (1, 7, 18, 5, 7, 18) = true := by decide
def Orbs397_3_n28 : OrbTree := .node 174 (1, 7, 18, 5, 7, 18) Orbs397_3_n24 Orbs397_3_n27
theorem Orbs397_3_n28_ok : Orbs397_3_n28.allOk = true := by simp [Orbs397_3_n28, OrbTree.allOk, Orbs397_3_n28_vok, Orbs397_3_n24_ok, Orbs397_3_n27_ok]
theorem Orbs397_3_n28_sz : Orbs397_3_n28.size = 10 := by simp [Orbs397_3_n28, OrbTree.size, Orbs397_3_n24_sz, Orbs397_3_n27_sz]

private theorem Orbs397_3_n29_vok : checkOrbRep (1, 7, 15, 9, 20, 19) = true := by decide
def Orbs397_3_n29 : OrbTree := .node 168 (1, 7, 15, 9, 20, 19) Orbs397_3_n21 Orbs397_3_n28
theorem Orbs397_3_n29_ok : Orbs397_3_n29.allOk = true := by simp [Orbs397_3_n29, OrbTree.allOk, Orbs397_3_n29_vok, Orbs397_3_n21_ok, Orbs397_3_n28_ok]
theorem Orbs397_3_n29_sz : Orbs397_3_n29.size = 21 := by simp [Orbs397_3_n29, OrbTree.size, Orbs397_3_n21_sz, Orbs397_3_n28_sz]

private theorem Orbs397_3_n30_vok : checkOrbRep (1, 7, 8, 16, 20, 19) = true := by decide
def Orbs397_3_n30 : OrbTree := .node 157 (1, 7, 8, 16, 20, 19) Orbs397_3_n14 Orbs397_3_n29
theorem Orbs397_3_n30_ok : Orbs397_3_n30.allOk = true := by simp [Orbs397_3_n30, OrbTree.allOk, Orbs397_3_n30_vok, Orbs397_3_n14_ok, Orbs397_3_n29_ok]
theorem Orbs397_3_n30_sz : Orbs397_3_n30.size = 44 := by simp [Orbs397_3_n30, OrbTree.size, Orbs397_3_n14_sz, Orbs397_3_n29_sz]

def orbTree_3 : OrbTree := Orbs397_3_n30
theorem orbTree_3_ok : orbTree_3.allOk = true := Orbs397_3_n30_ok
theorem orbTree_3_sz : orbTree_3.size = 44 := Orbs397_3_n30_sz

end Marcus62
