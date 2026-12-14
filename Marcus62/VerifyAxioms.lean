module

public import Marcus62.Definitions
public import Marcus62.TransferCore
public import Marcus62.TransferBatches.Orbs397All
public import Marcus62.TransferBatches.CoverAll202410
public import Marcus62.ThreeChannelTransfer
public import Marcus62.LDLtCore
public import Marcus62.LDLtCertificates
public import Marcus62.PieriAndEquality

public section

/-
# Complete Axiom Audit for Marcus Block-Permanent Conjecture at (m = 6, k = 2)

Verifies via `#print axioms` that EVERY ONE of the 100 exported theorems across
all modules depends strictly on a subset of the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` — with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`), and ZERO custom axioms.
-/

open Marcus62

-- Module 1: Definitions (15 theorems)
#print axioms Marcus62.permanent_fin2
#print axioms Marcus62.posSemidef_exists_gram
#print axioms Marcus62.posSemidef_exists_gram12
#print axioms Marcus62.gram_col_ne_zero_of_noZeroRow12
#print axioms Marcus62.diagBlocksPosDef6x2_imp_noZeroRow12
#print axioms Marcus62.noZeroRow12_iff_diagBlockPerm_pos
#print axioms Marcus62.factorial_mul_permanent_gram
#print axioms Marcus62.permanent_posSemidef_im_eq_zero
#print axioms Marcus62.permanent_posSemidef_re_nonneg
#print axioms Marcus62.blockPerm6x2_gram_eq
#print axioms Marcus62.posSemidef_conjTranspose_mul_self_complex
#print axioms Marcus62.blockPerm6x2_posSemidef
#print axioms Marcus62.blockPerm6x2_permanent_im_eq_zero
#print axioms Marcus62.blockPerm6x2_permanent_re_nonneg
#print axioms Marcus62.permanent_eq_blockPerm6x2_of_isBlockDiag

-- Module 2a: TransferCore (19 theorems)
#print axioms Marcus62.halfKey_splitInv
#print axioms Marcus62.orbitKey_splitInv
#print axioms Marcus62.orbitKey_transpose
#print axioms Marcus62.q51_zero_cap
#print axioms Marcus62.q42_zero_cap
#print axioms Marcus62.q33_zero_cap
#print axioms Marcus62.q51_inv
#print axioms Marcus62.q42_inv
#print axioms Marcus62.q33_inv
#print axioms Marcus62.q51_transpose
#print axioms Marcus62.q42_transpose
#print axioms Marcus62.q33_transpose
#print axioms Marcus62.avgS6_eq_twelve_mul_avg41
#print axioms Marcus62.avgS6_conjPerm
#print axioms Marcus62.avg41_conjPerm
#print axioms Marcus62.avg41_transpose
#print axioms Marcus62.orbitReps51_verified
#print axioms Marcus62.orbitReps42_verified
#print axioms Marcus62.orbitReps33_verified

-- Module 2b: TransferBatches.Orbs397All & CoverAll202410 (4 theorems)
#print axioms Marcus62.pureOrbs397Tree_allOk
#print axioms Marcus62.pureOrbs397Tree_size
#print axioms Marcus62.avg41_eq_72M_splitInd
#print axioms Marcus62.avgS6_eq_864M_splitInd

-- Module 2c: ThreeChannelTransfer (12 theorems)
#print axioms Marcus62.permForm_sixPacket_eq
#print axioms Marcus62.sum_biinvariant_permForm_sixPacket
#print axioms Marcus62.permanent_sub_blockPerm6x2_eq_sum_split
#print axioms Marcus62.bentChannelForm_hermitian
#print axioms Marcus62.bentChannelForm_actAB
#print axioms Marcus62.bentChannelForm_symAB
#print axioms Marcus62.bentForm51_hermitian
#print axioms Marcus62.bentForm42_hermitian
#print axioms Marcus62.bentForm33_hermitian
#print axioms Marcus62.transfer_identity_72M
#print axioms Marcus62.transfer_identity_864M
#print axioms Marcus62.transfer_identity_864M_S6

-- Module 3a: LDLtCore (5 theorems)
#print axioms Marcus62.isScaledLDLT_posDef
#print axioms Marcus62.isScaledPivotedLDLT_posDef
#print axioms Marcus62.isScaledPivotedLDLT_posSemidef
#print axioms Marcus62.checkBlock_sound_zero
#print axioms Marcus62.checkBlock_sound_active

-- Module 3b: LDLtCertificates (22 theorems covering ALL 858 blocks)
#print axioms Marcus62.hwBlocks51_all_verified
#print axioms Marcus62.hwBlocks51_summary_counts
#print axioms Marcus62.hwBlocks51_weyl_dim_sum
#print axioms Marcus62.hwBlocks51_all_active_posDef
#print axioms Marcus62.hwBlocks51_all_zero_eq_zero
#print axioms Marcus62.hwBlocks51_all_psd
#print axioms Marcus62.hwBlocks51_zero_iff_kernel
#print axioms Marcus62.hwBlocks42_all_verified
#print axioms Marcus62.hwBlocks42_summary_counts
#print axioms Marcus62.hwBlocks42_weyl_dim_sum
#print axioms Marcus62.hwBlocks42_all_active_posDef
#print axioms Marcus62.hwBlocks42_all_zero_eq_zero
#print axioms Marcus62.hwBlocks42_all_psd
#print axioms Marcus62.hwBlocks42_zero_iff_kernel
#print axioms Marcus62.hwBlocks33_all_verified
#print axioms Marcus62.hwBlocks33_summary_counts
#print axioms Marcus62.hwBlocks33_weyl_dim_sum
#print axioms Marcus62.hwBlocks33_all_active_posDef
#print axioms Marcus62.hwBlocks33_all_zero_eq_zero
#print axioms Marcus62.hwBlocks33_all_psd
#print axioms Marcus62.hwBlocks33_zero_iff_kernel
#print axioms Marcus62.hwBlocks858_grand_summary

-- Module 4: PieriAndEquality (23 theorems including all Master Theorems)
#print axioms Marcus62.horizStrip_length_le
#print axioms Marcus62.pieri_k_strips_length_le
#print axioms Marcus62.pieri_five_strips_length_le_5
#print axioms Marcus62.pieri_four_strips_length_le_4
#print axioms Marcus62.pieri_three_strips_length_le_3
#print axioms Marcus62.even_partition_length_le
#print axioms Marcus62.pieri_plethysm_row_bound
#print axioms Marcus62.pieri_all_plethysm_partitions_verified
#print axioms Marcus62.pieri_universal_dim_identity_33
#print axioms Marcus62.pieri_universal_dim_identity_42
#print axioms Marcus62.pieri_universal_dim_identity_51
#print axioms Marcus62.pieri_dim_matches_all3
#print axioms Marcus62.contraction_negWeightSum_ge_neg
#print axioms Marcus62.contraction_negWeightSum_ge_neg1_51
#print axioms Marcus62.exists_avoid_hyperplanes_V2
#print axioms Marcus62.poly_X_prime_cancel
#print axioms Marcus62.quadPacket_ne_zero_of_atoms_ne_zero
#print axioms Marcus62.singleWireContractionZero_implies_each_zero
#print axioms Marcus62.singleWireForm_zero_implies_block_zero
#print axioms Marcus62.all_bent_contraction_zero_implies_isBlockDiag6x2
#print axioms Marcus62.marcus_m6k2_all_rank
#print axioms Marcus62.marcus_m6k2_equality_no_zero_row
#print axioms Marcus62.marcus_m6k2_equality_diagBlocksPosDef
