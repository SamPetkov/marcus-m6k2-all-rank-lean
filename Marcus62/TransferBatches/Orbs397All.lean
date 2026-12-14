module

public import Marcus62.TransferBatches.Orbs397Core
public import Marcus62.TransferBatches.Orbs397_0
public import Marcus62.TransferBatches.Orbs397_1
public import Marcus62.TransferBatches.Orbs397_2
public import Marcus62.TransferBatches.Orbs397_3
public import Marcus62.TransferBatches.Orbs397_4
public import Marcus62.TransferBatches.Orbs397_5
public import Marcus62.TransferBatches.Orbs397_6
public import Marcus62.TransferBatches.Orbs397_7
public import Marcus62.TransferBatches.Orbs397_8

@[expose] public section

/-
  Aggregates all 9 pure-kernel `Orbs397_{0..8}` batches + 8 pivot nodes into the balanced BST
  `pureOrbs397Tree` covering ALL `397` pure `S_6`-conjugation orbits of `M_6`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Marcus62

private theorem piv397_0_ok : checkOrbRep (0, 2, 12, 18, 14, 20) = true := by decide
private theorem piv397_1_ok : checkOrbRep (1, 0, 3, 16, 5, 16) = true := by decide
private theorem piv397_2_ok : checkOrbRep (1, 2, 18, 10, 10, 18) = true := by decide
private theorem piv397_3_ok : checkOrbRep (1, 7, 18, 7, 20, 19) = true := by decide
private theorem piv397_4_ok : checkOrbRep (1, 15, 9, 10, 15, 20) = true := by decide
private theorem piv397_5_ok : checkOrbRep (6, 6, 15, 18, 20, 17) = true := by decide
private theorem piv397_6_ok : checkOrbRep (6, 11, 15, 20, 8, 20) = true := by decide
private theorem piv397_7_ok : checkOrbRep (6, 15, 13, 20, 8, 17) = true := by decide

def pureOrbs397Tree : OrbTree :=
  .node 179 (1, 7, 18, 7, 20, 19)
    (.node 89 (1, 0, 3, 16, 5, 16)
      (.node 44 (0, 2, 12, 18, 14, 20) orbTree_0 orbTree_1)
      (.node 134 (1, 2, 18, 10, 10, 18) orbTree_2 orbTree_3))
    (.node 269 (6, 6, 15, 18, 20, 17)
      (.node 224 (1, 15, 9, 10, 15, 20) orbTree_4 orbTree_5)
      (.node 314 (6, 11, 15, 20, 8, 20) orbTree_6
        (.node 359 (6, 15, 13, 20, 8, 17) orbTree_7 orbTree_8)))

theorem pureOrbs397Tree_allOk : pureOrbs397Tree.allOk = true := by
  simp [pureOrbs397Tree, OrbTree.allOk,
    piv397_0_ok, piv397_1_ok, piv397_2_ok, piv397_3_ok,
    piv397_4_ok, piv397_5_ok, piv397_6_ok, piv397_7_ok,
    orbTree_0_ok, orbTree_1_ok, orbTree_2_ok, orbTree_3_ok,
    orbTree_4_ok, orbTree_5_ok, orbTree_6_ok, orbTree_7_ok, orbTree_8_ok]

theorem pureOrbs397Tree_size : pureOrbs397Tree.size = 397 := by
  simp [pureOrbs397Tree, OrbTree.size,
    orbTree_0_sz, orbTree_1_sz, orbTree_2_sz, orbTree_3_sz,
    orbTree_4_sz, orbTree_5_sz, orbTree_6_sz, orbTree_7_sz, orbTree_8_sz]

end Marcus62
