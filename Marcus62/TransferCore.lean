module

public import Marcus62.Definitions

@[expose] public section

/-
# Core 3-Channel Transfer Weights, Double-Coset Invariance, and Coset Decompositions (Marcus m = 6, k = 2)

This module proves unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. Routing matrix infrastructure for `(m = 6, k = 2)` (`IsRouting6`, `isUnsplit`, `splitInd`,
   `conjPerm`, `liftBlockPerm`, `routingOfPerm`, and all wreath/block-local equivariance lemmas).
2. Unified parametric `(S_A × S_B)^2 ⋊ ℤ_2`-invariant `orbitKey a M` separating ALL `387` double-coset+transpose
   orbits across all three channels (`45` in `(5+1*)`, `142` in `(4+2*)`, `200` in `(3+3*)`) with ZERO collisions.
3. Exact 387-coefficient integer weights `1,200,000 * Q*_{5+1*}`, `1,200,000 * Q*_{4+2*}`, `1,200,000 * Q*_{3+3*}`
   matching `anc/marcus_m6k2_q.txt`, with:
   - `q51_zero_cap`, `q42_zero_cap`, `q33_zero_cap` (all `26/26` zero-cap orbits identically `0`),
   - `q51_inv`, `q42_inv`, `q33_inv` (exact `(S_A × S_B)^2` double-coset invariance),
   - `q51_transpose`, `q42_transpose`, `q33_transpose` (exact transpose invariance),
   - Pure-kernel `decide` verification of all `387/387` orbit representatives.
4. Exact coset decompositions for `S_6 / (S_5 × S_1)` (`6` subsets), `S_6 / (S_4 × S_2)` (`15` subsets),
   and `S_6 / (S_3 × S_3)` (`20` subsets), proving `avgS6 M = 12 * avg41 M`, `avg41_conjPerm`, and `avg41_transpose`.
5. Ultra-fast flat-`ℕ` kernel evaluator `avg41Flat` with exact equivalence `avg41Flat_eq_avg41`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix
open Equiv Finset Matrix

namespace Marcus62

/-! ## Section 1: `(6, 2)` Routing Matrices, Block Permutations, and `routingOfPerm` -/

/-- A `6 × 6` natural-number matrix is a `(6, 2)`-routing matrix if all row and column sums equal `2`. -/
def IsRouting6 (M : Matrix (Fin 6) (Fin 6) ℕ) : Prop :=
  (∀ i : Fin 6, ∑ j : Fin 6, M i j = 2) ∧ (∀ j : Fin 6, ∑ i : Fin 6, M i j = 2)

/-- A routing matrix is unsplit iff every row contains a `2` (equivalently `2 * P` for some `P ∈ S_6`). -/
def isUnsplit (M : Matrix (Fin 6) (Fin 6) ℕ) : Prop :=
  ∀ i : Fin 6, ∃ j : Fin 6, M i j = 2

instance (M : Matrix (Fin 6) (Fin 6) ℕ) : Decidable (isUnsplit M) :=
  decidable_of_iff
    (((List.finRange 6).all fun i => (List.finRange 6).any fun j => decide (M i j = 2)) = true)
    (by simp [isUnsplit])

/-- Split indicator `1_{b(M) > 0}` as an integer (`0` if unsplit, `1` if split). -/
def splitInd (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if isUnsplit M then 0 else 1

/-- Conjugate a `6 × 6` matrix by a permutation `π ∈ Perm (Fin 6)`. -/
def conjPerm (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) : Matrix (Fin 6) (Fin 6) ℕ :=
  M.submatrix π π

lemma conjPerm_mul (π₁ π₂ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    conjPerm π₁ (conjPerm π₂ M) = conjPerm (π₂ * π₁) M := rfl

lemma conjPerm_transpose (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (conjPerm π M)ᵀ = conjPerm π Mᵀ := rfl

lemma isRouting6_conjPerm {π : Perm (Fin 6)} {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    IsRouting6 (conjPerm π M) := by
  constructor
  · intro i
    simpa [conjPerm, submatrix_apply] using
      (Equiv.sum_comp π (fun j => M (π i) j)).trans (hM.1 (π i))
  · intro j
    simpa [conjPerm, submatrix_apply] using
      (Equiv.sum_comp π (fun i => M i (π j))).trans (hM.2 (π j))

lemma isRouting6_transpose {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    IsRouting6 Mᵀ := ⟨hM.2, hM.1⟩

lemma isUnsplit_conjPerm_iff (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    isUnsplit (conjPerm π M) ↔ isUnsplit M := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h (π.symm i)
    exact ⟨π j, by simpa [conjPerm, submatrix_apply] using hj⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (π i)
    exact ⟨π.symm j, by simpa [conjPerm, submatrix_apply] using hj⟩

lemma splitInd_conjPerm (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    splitInd (conjPerm π M) = splitInd M := by
  simp [splitInd, isUnsplit_conjPerm_iff]

lemma isUnsplit_transpose_of_isRouting6 {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M)
    (hu : isUnsplit M) : isUnsplit Mᵀ := by
  choose f hf using hu
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_contra hne
    have hcol : ∑ i : Fin 6, M i (f i₁) = 2 := hM.2 (f i₁)
    have hsub : ({i₁, i₂} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i => M i (f i₁)) hsub
    rw [Finset.sum_pair hne, hf i₁, hEq, hf i₂] at hle
    rw [hEq] at hcol
    omega
  have hsurj := (Finite.injective_iff_surjective.mp hfinj)
  intro j
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, by simpa [transpose_apply, hi] using hf i⟩

lemma isUnsplit_transpose_iff {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    isUnsplit Mᵀ ↔ isUnsplit M :=
  ⟨fun h => isUnsplit_transpose_of_isRouting6 (isRouting6_transpose hM) h,
   isUnsplit_transpose_of_isRouting6 hM⟩

lemma splitInd_transpose {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    splitInd Mᵀ = splitInd M := by
  simp [splitInd, isUnsplit_transpose_iff hM]

/-- Lift a block permutation `π ∈ Perm (Fin 6)` to `Perm (Fin 12)` acting on the 6 blocks of size 2. -/
def liftBlockPerm (π : Perm (Fin 6)) : Perm (Fin 12) where
  toFun i := blockIdx (π (blockIdx.symm i).1, (blockIdx.symm i).2)
  invFun i := blockIdx (π.symm (blockIdx.symm i).1, (blockIdx.symm i).2)
  left_inv i := by simp
  right_inv i := by simp

@[simp]
lemma liftBlockPerm_apply (π : Perm (Fin 6)) (a : Fin 6) (p : Fin 2) :
    liftBlockPerm π (blockIdx (a, p)) = blockIdx (π a, p) := by
  simp [liftBlockPerm]

lemma liftBlockPerm_symm (π : Perm (Fin 6)) :
    (liftBlockPerm π).symm = liftBlockPerm π.symm := rfl

lemma liftBlockPerm_mul (π₁ π₂ : Perm (Fin 6)) :
    liftBlockPerm (π₁ * π₂) = liftBlockPerm π₁ * liftBlockPerm π₂ := by
  refine Equiv.ext fun i => ?_
  obtain ⟨⟨a, p⟩, rfl⟩ := blockIdx.surjective i
  simp [Perm.mul_apply]

/-- The `6 × 6` routing matrix `M(σ)` of a permutation `σ ∈ Perm (Fin 12)`:
    `M(σ)_{a, b} = #{p ∈ Fin 2 | blk(σ(2a + p)) = b}`. -/
def routingOfPerm (σ : Perm (Fin 12)) : Matrix (Fin 6) (Fin 6) ℕ :=
  fun a b => ∑ p : Fin 2, if (blockIdx.symm (σ (blockIdx (a, p)))).1 = b then 1 else 0

lemma isRouting6_routingOfPerm (σ : Perm (Fin 12)) : IsRouting6 (routingOfPerm σ) := by
  constructor
  · intro a
    simp only [routingOfPerm]
    rw [Finset.sum_comm]
    simp
  · intro b
    simp only [routingOfPerm]
    rw [← Fintype.sum_prod_type', Equiv.sum_comp blockIdx
      (fun i : Fin 12 => if (blockIdx.symm (σ i)).1 = b then (1 : ℕ) else 0)]
    rw [Equiv.sum_comp σ (fun j : Fin 12 => if (blockIdx.symm j).1 = b then (1 : ℕ) else 0)]
    rw [← Equiv.sum_comp blockIdx (fun j : Fin 12 => if (blockIdx.symm j).1 = b then (1 : ℕ) else 0)]
    rw [Fintype.sum_prod_type]
    simp

lemma routingOfPerm_inv (σ : Perm (Fin 12)) :
    routingOfPerm σ⁻¹ = (routingOfPerm σ)ᵀ := by
  ext a b
  simp only [routingOfPerm, transpose_apply]
  have hL :
      (∑ p : Fin 2, if (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).1 = b then (1 : ℕ) else 0) =
      ∑ p : Fin 2, ∑ q : Fin 2, if σ⁻¹ (blockIdx (a, p)) = blockIdx (b, q) then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).1 = b
    · rw [ite_eq_left h]
      set q0 := (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).2
      rw [Finset.sum_eq_single q0]
      · have hEq : σ⁻¹ (blockIdx (a, p)) = blockIdx (b, q0) := by
          conv_lhs => rw [← blockIdx.apply_symm_apply (σ⁻¹ (blockIdx (a, p)))]
          exact congr_arg blockIdx (Prod.ext h rfl)
        rw [ite_eq_left hEq]
      · intro q _ hq
        rw [ite_eq_right]
        intro hEq
        have := congr_arg (fun z => (blockIdx.symm z).2) hEq
        exact hq (by simpa [q0] using this.symm)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hEq => h ?_
      have := congr_arg (fun z => (blockIdx.symm z).1) hEq
      simpa using this
  have hR :
      (∑ q : Fin 2, if (blockIdx.symm (σ (blockIdx (b, q)))).1 = a then (1 : ℕ) else 0) =
      ∑ q : Fin 2, ∑ p : Fin 2, if σ (blockIdx (b, q)) = blockIdx (a, p) then 1 else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : (blockIdx.symm (σ (blockIdx (b, q)))).1 = a
    · rw [ite_eq_left h]
      set p0 := (blockIdx.symm (σ (blockIdx (b, q)))).2
      rw [Finset.sum_eq_single p0]
      · have hEq : σ (blockIdx (b, q)) = blockIdx (a, p0) := by
          conv_lhs => rw [← blockIdx.apply_symm_apply (σ (blockIdx (b, q)))]
          exact congr_arg blockIdx (Prod.ext h rfl)
        rw [ite_eq_left hEq]
      · intro p _ hp
        rw [ite_eq_right]
        intro hEq
        have := congr_arg (fun z => (blockIdx.symm z).2) hEq
        exact hp (by simpa [p0] using this.symm)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun p _ => ite_eq_right fun hEq => h ?_
      have := congr_arg (fun z => (blockIdx.symm z).1) hEq
      simpa using this
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have hiff : σ.symm (blockIdx (a, p)) = blockIdx (b, q) ↔ σ (blockIdx (b, q)) = blockIdx (a, p) :=
    ⟨fun h => by rw [← h, Equiv.apply_symm_apply], fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  change (if σ.symm (blockIdx (a, p)) = blockIdx (b, q) then 1 else 0) =
    if σ (blockIdx (b, q)) = blockIdx (a, p) then 1 else 0
  simp only [hiff]

lemma routingOfPerm_blockLocalPerm_left (τ : Fin 6 → Perm (Fin 2)) (σ : Perm (Fin 12)) :
    routingOfPerm (blockLocalPerm τ * σ) = routingOfPerm σ := by
  ext a b
  simp only [routingOfPerm, Perm.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hblk : (blockIdx.symm (blockLocalPerm τ (σ (blockIdx (a, p))))).1 =
      (blockIdx.symm (σ (blockIdx (a, p)))).1 := by
    obtain ⟨⟨c, q⟩, hz⟩ := blockIdx.surjective (σ (blockIdx (a, p)))
    rw [← hz]
    simp [blockLocalPerm_apply]
  simp only [hblk]

lemma routingOfPerm_blockLocalPerm_right (σ : Perm (Fin 12)) (τ : Fin 6 → Perm (Fin 2)) :
    routingOfPerm (σ * blockLocalPerm τ) = routingOfPerm σ := by
  ext a b
  simp only [routingOfPerm, Perm.mul_apply, blockLocalPerm_apply]
  exact Equiv.sum_comp (τ a) (fun p : Fin 2 => if (blockIdx.symm (σ (blockIdx (a, p)))).1 = b then 1 else 0)

lemma routingOfPerm_liftBlockPerm (πL πR : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    routingOfPerm (liftBlockPerm πL * σ * liftBlockPerm πR) =
      (routingOfPerm σ).submatrix πR πL.symm := by
  ext a b
  simp only [routingOfPerm, submatrix_apply, Perm.mul_apply, liftBlockPerm_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hblk : (blockIdx.symm (liftBlockPerm πL (σ (blockIdx (πR a, p))))).1 =
      πL (blockIdx.symm (σ (blockIdx (πR a, p)))).1 := by
    obtain ⟨⟨c, q⟩, hz⟩ := blockIdx.surjective (σ (blockIdx (πR a, p)))
    rw [← hz]
    simp [liftBlockPerm_apply]
  have hiff : πL (blockIdx.symm (σ (blockIdx (πR a, p)))).1 = b ↔
      (blockIdx.symm (σ (blockIdx (πR a, p)))).1 = πL.symm b :=
    ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  simp only [hblk, hiff]

lemma routingOfPerm_conj_block (π : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    routingOfPerm ((liftBlockPerm π)⁻¹ * σ * liftBlockPerm π) =
      conjPerm π (routingOfPerm σ) := by
  have hinv : (liftBlockPerm π)⁻¹ = liftBlockPerm π.symm := rfl
  rw [hinv, routingOfPerm_liftBlockPerm]
  rfl

/-! ## Section 2: Unified Parametric `(S_A × S_B)^2 ⋊ ℤ_2`-Invariant Orbit Key & Exact 3-Channel BSTs -/

/-- Unrolled sum over `Fin 6`. -/
@[inline] def sum6 (f : Fin 6 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

lemma sum6_eq (f : Fin 6 → ℕ) : sum6 f = ∑ i : Fin 6, f i := by
  simp only [sum6, Fin.sum_univ_six]

/-- Prime modulus `2^31 - 1` used in the collision-free orbit key. -/
def keyMod : ℕ := 2147483647

/-- Split-block color weight: `1` for covariant indices `< a`, `3` for bent indices `≥ a`. -/
@[inline] def colorA (a : ℕ) (k : Fin 6) : ℕ :=
  if k.val < a then 1 else 3

/-- A permutation `π ∈ Perm (Fin 6)` preserves the `(a, 6 - a)` split iff it maps `< a` to `< a`. -/
def IsSplitPerm (a : ℕ) (π : Perm (Fin 6)) : Prop :=
  ∀ k : Fin 6, (π k).val < a ↔ k.val < a

lemma isSplitPerm_symm {a : ℕ} {π : Perm (Fin 6)} (h : IsSplitPerm a π) :
    IsSplitPerm a π.symm := fun k => by
  have := h (π.symm k)
  simpa using this.symm

lemma colorA_splitPerm {a : ℕ} {π : Perm (Fin 6)} (h : IsSplitPerm a π) (k : Fin 6) :
    colorA a (π k) = colorA a k := by
  simp only [colorA, h k]

/-- Total crossing edge weight between `{i | i < a}` and `{j | j ≥ a}` (`0` iff zero-cap!). -/
def crossCap (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  sum6 fun i => sum6 fun j => if (decide (i.val < a) != decide (j.val < a)) then M i j else 0

lemma crossCap_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    crossCap a (M.submatrix πL πR) = crossCap a M := by
  simp only [crossCap, sum6_eq, submatrix_apply]
  have hdec : ∀ i j : Fin 6,
      (decide (i.val < a) != decide (j.val < a)) = (decide ((πL i).val < a) != decide ((πR j).val < a)) := by
    intro i j
    have h1 : decide ((πL i).val < a) = decide (i.val < a) := by simp [hL i]
    have h2 : decide ((πR j).val < a) = decide (j.val < a) := by simp [hR j]
    rw [h1, h2]
  trans (∑ i : Fin 6, ∑ j : Fin 6,
      if (decide ((πL i).val < a) != decide ((πR j).val < a)) then M (πL i) (πR j) else 0)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdec i j]
  trans (∑ i : Fin 6, ∑ j : Fin 6,
      if (decide ((πL i).val < a) != decide (j.val < a)) then M (πL i) j else 0)
  · refine Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp πR (fun j => if (decide ((πL i).val < a) != decide (j.val < a)) then M (πL i) j else 0)
  exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, if (decide (i.val < a) != decide (j.val < a)) then M i j else 0)

lemma crossCap_transpose (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    crossCap a Mᵀ = crossCap a M := by
  simp only [crossCap, sum6_eq, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [bne_comm]

/-! ### Unified `halfKey` and `orbitKey` (One Definition, One Proof for All 3 Channels!) -/

def hk_v (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  colorA a i + 5 * sum6 fun j => M i j * (colorA a j + 7 * M i j)

def hk_W (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i k : Fin 6) : ℕ :=
  M i k * (colorA a i * colorA a k + 2 * M i k)

def hk_G (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i j : Fin 6) : ℕ :=
  sum6 fun k => hk_W a M i k * hk_W a M j k

def hk_g1 (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  sum6 fun j => colorA a j * hk_G a M i j

def hk_g2 (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  sum6 fun j => hk_v a M j * hk_G a M i j

/-- One-sided `(S_a × S_b)^2`-invariant hash `halfKey a M` (combined with `halfKey a Mᵀ` for transpose symmetry). -/
def halfKey (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  let f1 := (sum6 fun i => colorA a i * hk_v a M i * hk_v a M i) % keyMod
  let f2 := (sum6 fun i => hk_g1 a M i * hk_g1 a M i) % keyMod
  let f3 := (sum6 fun i => colorA a i * hk_g2 a M i) % keyMod
  let f4 := (sum6 fun i => hk_g2 a M i * hk_g2 a M i) % keyMod
  let f5 := (sum6 fun i => sum6 fun j => hk_G a M i j * hk_G a M i j) % keyMod
  let f6 := (sum6 fun i => sum6 fun j => colorA a i * colorA a j * hk_G a M i j * hk_G a M i j) % keyMod
  let tr3 :=
    if a == 4 then
      (sum6 fun i => sum6 fun j => sum6 fun k => hk_G a M i j * hk_G a M j k * hk_G a M k i) % keyMod
    else 0
  (f1 + 1000003 * f2 + 1000033 * f3 + 1000037 * f4 + 1000039 * f5 + 1000081 * f6 + 1000099 * tr3) % keyMod

/-- Manifestly `(S_a × S_b)^2 ⋊ ℤ_2`-invariant orbit key separating all 45 `(51)`, 142 `(42)`,
    and 200 `(33)` double-coset+transpose orbits with zero collisions. -/
def orbitKey (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  let x := halfKey a M
  let y := halfKey a Mᵀ
  ((x + y) + 1000117 * ((x * y) % keyMod)) % keyMod

lemma hk_v_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hk_v a (M.submatrix πL πR) i = hk_v a M (πL i) := by
  simp only [hk_v, sum6_eq, submatrix_apply, ← colorA_splitPerm hL i]
  congr 2
  trans (∑ j : Fin 6, M (πL i) (πR j) * (colorA a (πR j) + 7 * M (πL i) (πR j)))
  · refine Finset.sum_congr rfl fun j _ => by rw [colorA_splitPerm hR j]
  exact Equiv.sum_comp πR (fun j => M (πL i) j * (colorA a j + 7 * M (πL i) j))

lemma hk_W_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i k : Fin 6) :
    hk_W a (M.submatrix πL πR) i k = hk_W a M (πL i) (πR k) := by
  simp only [hk_W, submatrix_apply, colorA_splitPerm hL i, colorA_splitPerm hR k]

lemma hk_G_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i j : Fin 6) :
    hk_G a (M.submatrix πL πR) i j = hk_G a M (πL i) (πL j) := by
  simp only [hk_G, sum6_eq, hk_W_splitInv a M hL hR]
  exact Equiv.sum_comp πR (fun k => hk_W a M (πL i) k * hk_W a M (πL j) k)

lemma hk_g1_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hk_g1 a (M.submatrix πL πR) i = hk_g1 a M (πL i) := by
  simp only [hk_g1, sum6_eq, hk_G_splitInv a M hL hR]
  trans (∑ j : Fin 6, colorA a (πL j) * hk_G a M (πL i) (πL j))
  · refine Finset.sum_congr rfl fun j _ => by rw [colorA_splitPerm hL j]
  exact Equiv.sum_comp πL (fun j => colorA a j * hk_G a M (πL i) j)

lemma hk_g2_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hk_g2 a (M.submatrix πL πR) i = hk_g2 a M (πL i) := by
  simp only [hk_g2, sum6_eq, hk_v_splitInv a M hL hR, hk_G_splitInv a M hL hR]
  exact Equiv.sum_comp πL (fun j => hk_v a M j * hk_G a M (πL i) j)

theorem halfKey_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    halfKey a (M.submatrix πL πR) = halfKey a M := by
  unfold halfKey
  have hf1 : (sum6 fun i => colorA a i * hk_v a (M.submatrix πL πR) i * hk_v a (M.submatrix πL πR) i) =
      sum6 fun i => colorA a i * hk_v a M i * hk_v a M i := by
    simp only [sum6_eq, hk_v_splitInv a M hL hR]
    trans (∑ i : Fin 6, colorA a (πL i) * hk_v a M (πL i) * hk_v a M (πL i))
    · refine Finset.sum_congr rfl fun i _ => by rw [colorA_splitPerm hL i]
    exact Equiv.sum_comp πL (fun i => colorA a i * hk_v a M i * hk_v a M i)
  have hf2 : (sum6 fun i => hk_g1 a (M.submatrix πL πR) i * hk_g1 a (M.submatrix πL πR) i) =
      sum6 fun i => hk_g1 a M i * hk_g1 a M i := by
    simp only [sum6_eq, hk_g1_splitInv a M hL hR]
    exact Equiv.sum_comp πL (fun i => hk_g1 a M i * hk_g1 a M i)
  have hf3 : (sum6 fun i => colorA a i * hk_g2 a (M.submatrix πL πR) i) =
      sum6 fun i => colorA a i * hk_g2 a M i := by
    simp only [sum6_eq, hk_g2_splitInv a M hL hR]
    trans (∑ i : Fin 6, colorA a (πL i) * hk_g2 a M (πL i))
    · refine Finset.sum_congr rfl fun i _ => by rw [colorA_splitPerm hL i]
    exact Equiv.sum_comp πL (fun i => colorA a i * hk_g2 a M i)
  have hf4 : (sum6 fun i => hk_g2 a (M.submatrix πL πR) i * hk_g2 a (M.submatrix πL πR) i) =
      sum6 fun i => hk_g2 a M i * hk_g2 a M i := by
    simp only [sum6_eq, hk_g2_splitInv a M hL hR]
    exact Equiv.sum_comp πL (fun i => hk_g2 a M i * hk_g2 a M i)
  have hf5 : (sum6 fun i => sum6 fun j => hk_G a (M.submatrix πL πR) i j * hk_G a (M.submatrix πL πR) i j) =
      sum6 fun i => sum6 fun j => hk_G a M i j * hk_G a M i j := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, hk_G a M (πL i) j * hk_G a M (πL i) j)
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => hk_G a M (πL i) j * hk_G a M (πL i) j)
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, hk_G a M i j * hk_G a M i j)
  have hf6 : (sum6 fun i => sum6 fun j => colorA a i * colorA a j *
      hk_G a (M.submatrix πL πR) i j * hk_G a (M.submatrix πL πR) i j) =
      sum6 fun i => sum6 fun j => colorA a i * colorA a j * hk_G a M i j * hk_G a M i j := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, colorA a (πL i) * colorA a (πL j) * hk_G a M (πL i) (πL j) * hk_G a M (πL i) (πL j))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [colorA_splitPerm hL i, colorA_splitPerm hL j]
    trans (∑ i : Fin 6, ∑ j : Fin 6, colorA a (πL i) * colorA a j * hk_G a M (πL i) j * hk_G a M (πL i) j)
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => colorA a (πL i) * colorA a j * hk_G a M (πL i) j * hk_G a M (πL i) j)
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, colorA a i * colorA a j * hk_G a M i j * hk_G a M i j)
  have htr3 : (sum6 fun i => sum6 fun j => sum6 fun k =>
      hk_G a (M.submatrix πL πR) i j * hk_G a (M.submatrix πL πR) j k * hk_G a (M.submatrix πL πR) k i) =
      sum6 fun i => sum6 fun j => sum6 fun k => hk_G a M i j * hk_G a M j k * hk_G a M k i := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, hk_G a M (πL i) (πL j) * hk_G a M (πL j) k * hk_G a M k (πL i))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Equiv.sum_comp πL (fun k => hk_G a M (πL i) (πL j) * hk_G a M (πL j) k * hk_G a M k (πL i))
    trans (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, hk_G a M (πL i) j * hk_G a M j k * hk_G a M k (πL i))
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => ∑ k : Fin 6, hk_G a M (πL i) j * hk_G a M j k * hk_G a M k (πL i))
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, ∑ k : Fin 6, hk_G a M i j * hk_G a M j k * hk_G a M k i)
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, htr3]

theorem orbitKey_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    orbitKey a (M.submatrix πL πR) = orbitKey a M := by
  unfold orbitKey
  have ht : (M.submatrix πL πR)ᵀ = Mᵀ.submatrix πR πL := rfl
  rw [ht, halfKey_splitInv a M hL hR, halfKey_splitInv a Mᵀ hR hL]

theorem orbitKey_transpose (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    orbitKey a Mᵀ = orbitKey a M := by
  unfold orbitKey
  simp only [Matrix.transpose_transpose]
  rw [add_comm (halfKey a Mᵀ) (halfKey a M), mul_comm (halfKey a Mᵀ) (halfKey a M)]

/-! ### Balanced Signed-Integer BSTs for `1,200,000 * (Q*_{5+1*}, Q*_{4+2*}, Q*_{3+3*})` -/

inductive QTree where
  | leaf : QTree
  | node : ℕ → ℤ → QTree → QTree → QTree

def QTree.lookup (key : ℕ) : QTree → ℤ
  | .leaf => 0
  | .node k v l r =>
      if key < k then l.lookup key
      else if k < key then r.lookup key
      else v

/-- Exact 38-node BST for `1,200,000 * Q*_{5+1*}` (range `[-416760, +1803432]`). -/
def q51BST : QTree :=
  .node 1338602990 939120
    (.node 841408307 1195602
      (.node 472966122 1207056
        (.node 264543209 1164672
          (.node 213471713 1208520
            (.node 42248922 1188162 .leaf .leaf)
            (.leaf))
          (.node 291945361 965784 .leaf .leaf))
        (.node 738250421 951024
          (.node 624446742 607488
            (.node 599121125 917736 .leaf .leaf)
            (.leaf))
          (.node 760972352 1076664 .leaf .leaf)))
      (.node 1049595905 1052832
        (.node 952444758 1803432
          (.node 918560425 1129446
            (.node 917998595 1034808 .leaf .leaf)
            (.leaf))
          (.node 994332641 953952 .leaf .leaf))
        (.node 1191085543 1206660
          (.node 1136356924 1016268
            (.node 1122097429 1199160 .leaf .leaf)
            (.leaf))
          (.node 1226608241 1191564 .leaf .leaf))))
    (.node 1774299062 836052
      (.node 1494392073 1175136
        (.node 1459012746 1132344
          (.node 1408811183 1050954
            (.node 1369475919 1220952 .leaf .leaf)
            (.leaf))
          (.node 1478769105 958176 .leaf .leaf))
        (.node 1753765260 1213752
          (.node 1653383006 1203012
            (.node 1515513672 961854 .leaf .leaf)
            (.leaf))
          (.node 1773997993 992424 .leaf .leaf)))
      (.node 1933741568 999936
        (.node 1829290076 1196184
          (.node 1809664634 (-416760)
            (.node 1788719192 1199142 .leaf .leaf)
            (.leaf))
          (.node 1902043094 1083036 .leaf .leaf))
        (.node 2065615026 1093680
          (.node 1950030422 1104180 .leaf .leaf)
          (.node 2144304328 1095408 .leaf .leaf))))

/-- Exact 132-node BST for `1,200,000 * Q*_{4+2*}` (range `[-306240, +788790]`). -/
def q42BST : QTree :=
  .node 1251773014 (-113160)
    (.node 511834496 91920
      (.node 216034152 (-131520)
        (.node 145599726 99750
          (.node 94856169 61440
            (.node 53186674 40650
              (.node 52735434 (-1080)
                (.node 38101632 94440 .leaf .leaf)
                (.leaf))
              (.node 70625181 44490 .leaf .leaf))
            (.node 131161471 29880
              (.node 124575501 123450 .leaf .leaf)
              (.node 145365970 (-82320) .leaf .leaf)))
          (.node 190415410 (-69360)
            (.node 173133720 (-44640)
              (.node 167650860 94560 .leaf .leaf)
              (.node 181405899 140595 .leaf .leaf))
            (.node 198352948 (-20160)
              (.node 196723844 223800 .leaf .leaf)
              (.node 201688987 26040 .leaf .leaf))))
        (.node 378396063 91560
          (.node 289977091 (-60600)
            (.node 268436566 (-8880)
              (.node 245030414 23280
                (.node 230198342 (-71280) .leaf .leaf)
                (.leaf))
              (.node 289443201 (-229440) .leaf .leaf))
            (.node 334540484 44745
              (.node 300303163 168900 .leaf .leaf)
              (.node 356199284 209520 .leaf .leaf)))
          (.node 462422309 203070
            (.node 398998370 176700
              (.node 378982618 (-175560) .leaf .leaf)
              (.node 402080291 213360 .leaf .leaf))
            (.node 479593441 121320
              (.node 473286894 260160 .leaf .leaf)
              (.node 483274763 75240 .leaf .leaf)))))
      (.node 974800860 152280
        (.node 791510142 (-85800)
          (.node 676662819 (-108480)
            (.node 622413961 18840
              (.node 598356682 (-62760)
                (.node 566161359 243795 .leaf .leaf)
                (.leaf))
              (.node 637008023 185880 .leaf .leaf))
            (.node 692011738 6225
              (.node 682910890 (-26520) .leaf .leaf)
              (.node 742456708 92880 .leaf .leaf)))
          (.node 897544056 (-240)
            (.node 857930000 94440
              (.node 801798839 (-35040) .leaf .leaf)
              (.node 886123372 146430 .leaf .leaf))
            (.node 959336109 (-59280)
              (.node 920189754 (-165600) .leaf .leaf)
              (.node 966259234 (-238800) .leaf .leaf))))
        (.node 1116689776 106590
          (.node 1017380995 89520
            (.node 992709227 137880
              (.node 987657048 58440 .leaf .leaf)
              (.node 1012286316 167760 .leaf .leaf))
            (.node 1113685747 215760
              (.node 1032966823 68520 .leaf .leaf)
              (.node 1115080769 163950 .leaf .leaf)))
          (.node 1187234315 (-172680)
            (.node 1145195543 (-186720)
              (.node 1126694979 (-151080) .leaf .leaf)
              (.node 1182546827 27720 .leaf .leaf))
            (.node 1209853004 83160
              (.node 1203566432 12480 .leaf .leaf)
              (.node 1237917487 125760 .leaf .leaf))))))
    (.node 1682995778 (-56760)
      (.node 1471912547 162765
        (.node 1361306145 105240
          (.node 1329758445 162420
            (.node 1295937326 259020
              (.node 1267847514 25920
                (.node 1254357889 129900 .leaf .leaf)
                (.leaf))
              (.node 1296461120 (-9900) .leaf .leaf))
            (.node 1351707393 281490
              (.node 1344588134 73920 .leaf .leaf)
              (.node 1351887418 120690 .leaf .leaf)))
          (.node 1434342925 117960
            (.node 1394897571 153840
              (.node 1382186061 133260 .leaf .leaf)
              (.node 1401878740 36360 .leaf .leaf))
            (.node 1446001319 (-115920)
              (.node 1444211948 87360 .leaf .leaf)
              (.node 1470285628 295065 .leaf .leaf))))
        (.node 1540998551 290640
          (.node 1511339111 196440
            (.node 1481657947 85425
              (.node 1477811959 133680 .leaf .leaf)
              (.node 1491695428 37620 .leaf .leaf))
            (.node 1522984406 141300
              (.node 1516172213 (-54720) .leaf .leaf)
              (.node 1531725379 8640 .leaf .leaf)))
          (.node 1611394241 313410
            (.node 1571126723 208020
              (.node 1542077649 (-4560) .leaf .leaf)
              (.node 1572724527 (-144960) .leaf .leaf))
            (.node 1652700783 171120
              (.node 1626441710 53280 .leaf .leaf)
              (.node 1652843013 63120 .leaf .leaf)))))
      (.node 1896266277 64320
        (.node 1818198334 123075
          (.node 1780761573 (-306240)
            (.node 1754370653 (-247680)
              (.node 1753140977 (-39840)
                (.node 1715827156 (-18120) .leaf .leaf)
                (.leaf))
              (.node 1779643191 134820 .leaf .leaf))
            (.node 1793652733 36360
              (.node 1783024532 10200 .leaf .leaf)
              (.node 1814477884 (-114480) .leaf .leaf)))
          (.node 1854944369 67440
            (.node 1835080811 511170
              (.node 1834940476 10080 .leaf .leaf)
              (.node 1851885666 124710 .leaf .leaf))
            (.node 1870999923 (-10680)
              (.node 1865829228 123600 .leaf .leaf)
              (.node 1879332014 98040 .leaf .leaf))))
        (.node 1983888690 788790
          (.node 1920912275 47280
            (.node 1910270635 322500
              (.node 1909336862 26280 .leaf .leaf)
              (.node 1920661748 22800 .leaf .leaf))
            (.node 1929017503 145215
              (.node 1927762063 69900 .leaf .leaf)
              (.node 1977617998 (-6600) .leaf .leaf)))
          (.node 2072536500 52770
            (.node 2042893161 161310
              (.node 2003302724 (-32640) .leaf .leaf)
              (.node 2045120878 74520 .leaf .leaf))
            (.node 2141880491 34560
              (.node 2132738006 124830 .leaf .leaf)
              (.node 2145093108 55560 .leaf .leaf))))))

/-- Exact 191-node BST for `1,200,000 * Q*_{3+3*}` (range `[-263640, +543720]`). -/
def q33BST : QTree :=
  .node 1059913672 213360
    (.node 636222286 295800
      (.node 269523085 (-84240)
        (.node 152328923 543720
          (.node 81890321 74760
            (.node 35019110 202170
              (.node 28508880 136920
                (.node 683797 (-39720) .leaf .leaf)
                (.leaf))
              (.node 62238367 48600
                (.node 41417497 190560 .leaf .leaf)
                (.leaf)))
            (.node 140739391 10320
              (.node 121294808 960
                (.node 119007434 200640 .leaf .leaf)
                (.leaf))
              (.node 151129740 127320
                (.node 141786982 181080 .leaf .leaf)
                (.leaf))))
          (.node 225483389 (-16440)
            (.node 193399951 (-90960)
              (.node 173005906 14760
                (.node 157353333 (-49320) .leaf .leaf)
                (.leaf))
              (.node 216913449 (-147480)
                (.node 209642576 24720 .leaf .leaf)
                (.leaf)))
            (.node 245503101 5160
              (.node 244287608 87240
                (.node 244209208 393720 .leaf .leaf)
                (.leaf))
              (.node 258318912 132720
                (.node 252650272 135240 .leaf .leaf)
                (.leaf)))))
        (.node 518078100 168900
          (.node 401580772 16920
            (.node 355046937 135960
              (.node 299899494 118800
                (.node 299558649 320160 .leaf .leaf)
                (.leaf))
              (.node 389004797 159240
                (.node 377472053 (-61320) .leaf .leaf)
                (.leaf)))
            (.node 490029302 142920
              (.node 477580754 218520
                (.node 446953138 344280 .leaf .leaf)
                (.leaf))
              (.node 507376832 (-51600)
                (.node 498119145 285240 .leaf .leaf)
                (.leaf))))
          (.node 569011429 112440
            (.node 536655486 76920
              (.node 524379789 47640
                (.node 520791930 (-9960) .leaf .leaf)
                (.leaf))
              (.node 558213894 83640
                (.node 541055401 (-68280) .leaf .leaf)
                (.leaf)))
            (.node 581366298 (-15720)
              (.node 579627599 185760
                (.node 575637931 205320 .leaf .leaf)
                (.leaf))
              (.node 627994653 340560
                (.node 608567318 (-54480) .leaf .leaf)
                (.leaf))))))
      (.node 867124582 168480
        (.node 728923971 (-96960)
          (.node 697852308 25440
            (.node 663201243 168360
              (.node 662808106 6960
                (.node 659640297 312240 .leaf .leaf)
                (.leaf))
              (.node 696801938 (-263640)
                (.node 671901225 135120 .leaf .leaf)
                (.leaf)))
            (.node 714255471 50640
              (.node 705747733 64200
                (.node 701867615 (-60360) .leaf .leaf)
                (.leaf))
              (.node 726708571 960
                (.node 716623005 54120 .leaf .leaf)
                (.leaf))))
          (.node 812505742 149400
            (.node 768547723 188280
              (.node 752418468 (-58680)
                (.node 741785413 325440 .leaf .leaf)
                (.leaf))
              (.node 795609489 263340
                (.node 793594437 (-55320) .leaf .leaf)
                (.leaf)))
            (.node 836512264 61680
              (.node 832233476 (-114840)
                (.node 813433491 220560 .leaf .leaf)
                (.leaf))
              (.node 856339718 (-42840)
                (.node 846068103 58320 .leaf .leaf)
                (.leaf)))))
        (.node 956551934 78960
          (.node 894863702 41880
            (.node 879164618 (-63720)
              (.node 874585750 307680
                (.node 870255567 219360 .leaf .leaf)
                (.leaf))
              (.node 891112737 162480
                (.node 884614481 (-84960) .leaf .leaf)
                (.leaf)))
            (.node 937556427 181320
              (.node 926368638 371040
                (.node 897163829 124440 .leaf .leaf)
                (.leaf))
              (.node 953706617 172800
                (.node 941908028 82320 .leaf .leaf)
                (.leaf))))
          (.node 1006298598 164160
            (.node 989388401 301200
              (.node 988918545 (-44040)
                (.node 968121466 127080 .leaf .leaf)
                (.leaf))
              (.node 999707410 122280
                (.node 997051631 (-134640) .leaf .leaf)
                (.leaf)))
            (.node 1037821706 (-6360)
              (.node 1037489035 179400
                (.node 1025008689 (-126960) .leaf .leaf)
                (.leaf))
              (.node 1042133186 151440
                (.node 1041475004 (-57240) .leaf .leaf)
                (.leaf)))))))
    (.node 1556766604 228960
      (.node 1339129350 (-124080)
        (.node 1184200908 299400
          (.node 1140112929 (-33840)
            (.node 1095274893 194280
              (.node 1084500006 58200
                (.node 1067036999 312720 .leaf .leaf)
                (.leaf))
              (.node 1118724368 86640
                (.node 1096378914 310920 .leaf .leaf)
                (.leaf)))
            (.node 1149184123 10080
              (.node 1148468817 20160
                (.node 1140988354 130680 .leaf .leaf)
                (.leaf))
              (.node 1181640216 147840
                (.node 1163184131 241680 .leaf .leaf)
                (.leaf))))
          (.node 1262059027 286680
            (.node 1235649296 126840
              (.node 1219623308 45840
                (.node 1198103889 177240 .leaf .leaf)
                (.leaf))
              (.node 1259228399 55440
                (.node 1254798927 23400 .leaf .leaf)
                (.leaf)))
            (.node 1290499314 (-57600)
              (.node 1290379219 102000
                (.node 1271622562 61560 .leaf .leaf)
                (.leaf))
              (.node 1308972619 213480
                (.node 1303315357 220320 .leaf .leaf)
                (.leaf)))))
        (.node 1417966664 155400
          (.node 1393676136 (-11880)
            (.node 1352060523 (-11280)
              (.node 1351455233 404160
                (.node 1343733391 (-24960) .leaf .leaf)
                (.leaf))
              (.node 1368558734 (-149520)
                (.node 1362694181 442680 .leaf .leaf)
                (.leaf)))
            (.node 1405662159 93120
              (.node 1403271456 87840
                (.node 1398670326 18000 .leaf .leaf)
                (.leaf))
              (.node 1414520630 111900
                (.node 1405979010 451320 .leaf .leaf)
                (.leaf))))
          (.node 1477310191 242040
            (.node 1460818948 172320
              (.node 1439062930 32640
                (.node 1419034104 42720 .leaf .leaf)
                (.leaf))
              (.node 1468978651 11760
                (.node 1465478146 114720 .leaf .leaf)
                (.leaf)))
            (.node 1506800826 264480
              (.node 1500497284 141600
                (.node 1495293229 65400 .leaf .leaf)
                (.leaf))
              (.node 1550304964 169320
                (.node 1518609712 190680 .leaf .leaf)
                (.leaf))))))
      (.node 1807772605 (-118920)
        (.node 1695022410 116160
          (.node 1623416633 225840
            (.node 1587804772 19440
              (.node 1578644580 80640
                (.node 1565653177 (-29760) .leaf .leaf)
                (.leaf))
              (.node 1622427800 60120
                (.node 1619069925 (-33720) .leaf .leaf)
                (.leaf)))
            (.node 1674641882 150840
              (.node 1669592959 (-31440)
                (.node 1632889706 242640 .leaf .leaf)
                (.leaf))
              (.node 1693014064 (-125280)
                (.node 1692108340 102480 .leaf .leaf)
                (.leaf))))
          (.node 1730947257 104640
            (.node 1715650211 14400
              (.node 1703971748 14400
                (.node 1700121038 85520 .leaf .leaf)
                (.leaf))
              (.node 1730520786 127920
                (.node 1718833163 (-15480) .leaf .leaf)
                (.leaf)))
            (.node 1766635931 29040
              (.node 1758719722 89160
                (.node 1757744152 173640 .leaf .leaf)
                (.leaf))
              (.node 1805277219 112200
                (.node 1784218238 136200 .leaf .leaf)
                (.leaf)))))
        (.node 1950798860 83760
          (.node 1888723871 352680
            (.node 1856592138 (-75840)
              (.node 1849728347 69120
                (.node 1820649520 (-9120) .leaf .leaf)
                (.leaf))
              (.node 1872099844 (-117000)
                (.node 1868379773 46920 .leaf .leaf)
                (.leaf)))
            (.node 1934632417 205540
              (.node 1929251458 51000
                (.node 1907412838 (-48120) .leaf .leaf)
                (.leaf))
              (.node 1939667986 184440
                (.node 1934771332 34320 .leaf .leaf)
                (.leaf))))
          (.node 2031192917 216960
            (.node 2006349629 (-105000)
              (.node 1989049363 257280
                (.node 1969131957 195400 .leaf .leaf)
                (.leaf))
              (.node 2015374099 218640
                (.node 2006850496 206760 .leaf .leaf)
                (.leaf)))
            (.node 2109616866 21240
              (.node 2106199953 278160
                (.node 2067897799 308520 .leaf .leaf)
                (.leaf))
              (.node 2110818051 (-100200)
                (.node 2110571565 71160 .leaf .leaf)
                (.leaf)))))))

/-- Exact integer weight `1,200,000 * q*_{5+1*}(M)`, manifestly `0` on all 7 zero-cap orbits. -/
def q51 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 5 M = 0 then 0 else q51BST.lookup (orbitKey 5 M)

/-- Exact integer weight `1,200,000 * q*_{4+2*}(M)`, manifestly `0` on all 10 zero-cap orbits. -/
def q42 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 4 M = 0 then 0 else q42BST.lookup (orbitKey 4 M)

/-- Exact integer weight `1,200,000 * q*_{3+3*}(M)`, manifestly `0` on all 9 zero-cap orbits. -/
def q33 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 3 M = 0 then 0 else q33BST.lookup (orbitKey 3 M)

theorem q51_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 5 M = 0) : q51 M = 0 := by
  simp [q51, h]

theorem q42_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 4 M = 0) : q42 M = 0 := by
  simp [q42, h]

theorem q33_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 3 M = 0) : q33 M = 0 := by
  simp [q33, h]

theorem q51_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 5 πL) (hR : IsSplitPerm 5 πR) :
    q51 (M.submatrix πL πR) = q51 M := by
  simp only [q51, crossCap_splitInv 5 M hL hR, orbitKey_splitInv 5 M hL hR]

theorem q42_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 4 πL) (hR : IsSplitPerm 4 πR) :
    q42 (M.submatrix πL πR) = q42 M := by
  simp only [q42, crossCap_splitInv 4 M hL hR, orbitKey_splitInv 4 M hL hR]

theorem q33_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 3 πL) (hR : IsSplitPerm 3 πR) :
    q33 (M.submatrix πL πR) = q33 M := by
  simp only [q33, crossCap_splitInv 3 M hL hR, orbitKey_splitInv 3 M hL hR]

theorem q51_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q51 Mᵀ = q51 M := by
  simp only [q51, crossCap_transpose 5 M, orbitKey_transpose 5 M]

theorem q42_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q42 Mᵀ = q42 M := by
  simp only [q42, crossCap_transpose 4 M, orbitKey_transpose 4 M]

theorem q33_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q33 Mᵀ = q33 M := by
  simp only [q33, crossCap_transpose 3 M, orbitKey_transpose 3 M]

/-! ## Section 3: The 21 Valid Rows & Fast Flat-`ℕ` Kernel Evaluator -/

/-- The 21 valid rows of a `(6, 2)`-routing matrix (`0..5` have a `2`; `6..20` have two `1`s). -/
def row21 (r : Fin 21) (j : Fin 6) : ℕ :=
  match r.val, j.val with
  | 0, 0 => 2 | 1, 1 => 2 | 2, 2 => 2 | 3, 3 => 2 | 4, 4 => 2 | 5, 5 => 2
  | 6, 0 => 1 | 6, 1 => 1
  | 7, 0 => 1 | 7, 2 => 1
  | 8, 0 => 1 | 8, 3 => 1
  | 9, 0 => 1 | 9, 4 => 1
  | 10, 0 => 1 | 10, 5 => 1
  | 11, 1 => 1 | 11, 2 => 1
  | 12, 1 => 1 | 12, 3 => 1
  | 13, 1 => 1 | 13, 4 => 1
  | 14, 1 => 1 | 14, 5 => 1
  | 15, 2 => 1 | 15, 3 => 1
  | 16, 2 => 1 | 16, 4 => 1
  | 17, 2 => 1 | 17, 5 => 1
  | 18, 3 => 1 | 18, 4 => 1
  | 19, 3 => 1 | 19, 5 => 1
  | 20, 4 => 1 | 20, 5 => 1
  | _, _ => 0

def matOfRows6 (r0 r1 r2 r3 r4 r5 : Fin 21) : Matrix (Fin 6) (Fin 6) ℕ :=
  fun i j =>
    match i.val with
    | 0 => row21 r0 j
    | 1 => row21 r1 j
    | 2 => row21 r2 j
    | 3 => row21 r3 j
    | 4 => row21 r4 j
    | _ => row21 r5 j

def findRow21 (a0 a1 a2 a3 a4 a5 : ℕ) : Fin 21 :=
  if a0 = 2 then 0 else if a1 = 2 then 1 else if a2 = 2 then 2
  else if a3 = 2 then 3 else if a4 = 2 then 4 else if a5 = 2 then 5
  else if a0 = 1 && a1 = 1 then 6 else if a0 = 1 && a2 = 1 then 7
  else if a0 = 1 && a3 = 1 then 8 else if a0 = 1 && a4 = 1 then 9
  else if a0 = 1 && a5 = 1 then 10 else if a1 = 1 && a2 = 1 then 11
  else if a1 = 1 && a3 = 1 then 12 else if a1 = 1 && a4 = 1 then 13
  else if a1 = 1 && a5 = 1 then 14 else if a2 = 1 && a3 = 1 then 15
  else if a2 = 1 && a4 = 1 then 16 else if a2 = 1 && a5 = 1 then 17
  else if a3 = 1 && a4 = 1 then 18 else if a3 = 1 && a5 = 1 then 19
  else 20

lemma findRow21_spec (a0 a1 a2 a3 a4 a5 : Fin 3)
    (hsum : a0.val + a1.val + a2.val + a3.val + a4.val + a5.val = 2) :
    let r := findRow21 a0.val a1.val a2.val a3.val a4.val a5.val
    row21 r 0 = a0.val ∧ row21 r 1 = a1.val ∧ row21 r 2 = a2.val ∧
      row21 r 3 = a3.val ∧ row21 r 4 = a4.val ∧ row21 r 5 = a5.val := by
  revert a0 a1 a2 a3 a4 a5 hsum; decide

lemma exists_row21_of_sum_eq_two (f : Fin 6 → ℕ) (hf : ∑ j : Fin 6, f j = 2) :
    ∃ r : Fin 21, ∀ j : Fin 6, row21 r j = f j := by
  rw [Fin.sum_univ_six] at hf
  have hspec := findRow21_spec ⟨f 0, by omega⟩ ⟨f 1, by omega⟩ ⟨f 2, by omega⟩
    ⟨f 3, by omega⟩ ⟨f 4, by omega⟩ ⟨f 5, by omega⟩ hf
  refine ⟨findRow21 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5), fun j => ?_⟩
  rcases hspec with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases j <;> assumption

lemma row21_has_two_iff (r : Fin 21) : (∃ j : Fin 6, row21 r j = 2) ↔ r.val < 6 := by
  revert r; decide

/-! ### Explicit Coset Representatives `subset51` (6), `subset42` (15), `subset33` (20) & Exact `S_6` Identity -/

def subset51Fn (k : Fin 6) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 4 | 3, 4 => 5 | 3, 5 => 3
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 5 | 4, 5 => 4
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 3 | 5, 4 => 4 | 5, 5 => 5
  | _, _ => 0

def subset51InvFn (k : Fin 6) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 5 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4
  | 1, 0 => 0 | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 4
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 5 | 3, 4 => 3 | 3, 5 => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 5 | 4, 5 => 4
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 3 | 5, 4 => 4 | 5, 5 => 5
  | _, _ => 0

lemma subset51_left_inv (k : Fin 6) (x : Fin 6) : subset51InvFn k (subset51Fn k x) = x := by
  revert k x; decide

lemma subset51_right_inv (k : Fin 6) (x : Fin 6) : subset51Fn k (subset51InvFn k x) = x := by
  revert k x; decide

def subset51 (k : Fin 6) : Perm (Fin 6) :=
  ⟨subset51Fn k, subset51InvFn k, subset51_left_inv k, subset51_right_inv k⟩

def subset42Fn (k : Fin 15) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 4 | 0, 3 => 5 | 0, 4 => 0 | 0, 5 => 1
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 0 | 1, 5 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 4 | 2, 3 => 5 | 2, 4 => 0 | 2, 5 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 5 | 3, 4 => 0 | 3, 5 => 4
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 5
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 1 | 5, 5 => 2
  | 6, 0 => 0 | 6, 1 => 2 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 1 | 6, 5 => 3
  | 7, 0 => 0 | 7, 1 => 2 | 7, 2 => 3 | 7, 3 => 5 | 7, 4 => 1 | 7, 5 => 4
  | 8, 0 => 0 | 8, 1 => 2 | 8, 2 => 3 | 8, 3 => 4 | 8, 4 => 1 | 8, 5 => 5
  | 9, 0 => 0 | 9, 1 => 1 | 9, 2 => 4 | 9, 3 => 5 | 9, 4 => 2 | 9, 5 => 3
  | 10, 0 => 0 | 10, 1 => 1 | 10, 2 => 3 | 10, 3 => 5 | 10, 4 => 2 | 10, 5 => 4
  | 11, 0 => 0 | 11, 1 => 1 | 11, 2 => 3 | 11, 3 => 4 | 11, 4 => 2 | 11, 5 => 5
  | 12, 0 => 0 | 12, 1 => 1 | 12, 2 => 2 | 12, 3 => 5 | 12, 4 => 3 | 12, 5 => 4
  | 13, 0 => 0 | 13, 1 => 1 | 13, 2 => 2 | 13, 3 => 4 | 13, 4 => 3 | 13, 5 => 5
  | 14, 0 => 0 | 14, 1 => 1 | 14, 2 => 2 | 14, 3 => 3 | 14, 4 => 4 | 14, 5 => 5
  | _, _ => 0

def subset42InvFn (k : Fin 15) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 3
  | 1, 0 => 4 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 4 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 2 | 2, 5 => 3
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 5 | 3, 5 => 3
  | 4, 0 => 4 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 3 | 4, 5 => 5
  | 5, 0 => 0 | 5, 1 => 4 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 3
  | 6, 0 => 0 | 6, 1 => 4 | 6, 2 => 1 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3
  | 7, 0 => 0 | 7, 1 => 4 | 7, 2 => 1 | 7, 3 => 2 | 7, 4 => 5 | 7, 5 => 3
  | 8, 0 => 0 | 8, 1 => 4 | 8, 2 => 1 | 8, 3 => 2 | 8, 4 => 3 | 8, 5 => 5
  | 9, 0 => 0 | 9, 1 => 1 | 9, 2 => 4 | 9, 3 => 5 | 9, 4 => 2 | 9, 5 => 3
  | 10, 0 => 0 | 10, 1 => 1 | 10, 2 => 4 | 10, 3 => 2 | 10, 4 => 5 | 10, 5 => 3
  | 11, 0 => 0 | 11, 1 => 1 | 11, 2 => 4 | 11, 3 => 2 | 11, 4 => 3 | 11, 5 => 5
  | 12, 0 => 0 | 12, 1 => 1 | 12, 2 => 2 | 12, 3 => 4 | 12, 4 => 5 | 12, 5 => 3
  | 13, 0 => 0 | 13, 1 => 1 | 13, 2 => 2 | 13, 3 => 4 | 13, 4 => 3 | 13, 5 => 5
  | 14, 0 => 0 | 14, 1 => 1 | 14, 2 => 2 | 14, 3 => 3 | 14, 4 => 4 | 14, 5 => 5
  | _, _ => 0

lemma subset42_left_inv (k : Fin 15) (x : Fin 6) : subset42InvFn k (subset42Fn k x) = x := by
  revert k x; decide

lemma subset42_right_inv (k : Fin 15) (x : Fin 6) : subset42Fn k (subset42InvFn k x) = x := by
  revert k x; decide

def subset42 (k : Fin 15) : Perm (Fin 6) :=
  ⟨subset42Fn k, subset42InvFn k, subset42_left_inv k, subset42_right_inv k⟩

def subset33Fn (k : Fin 20) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 2
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 4
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 5
  | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 2 | 4, 5 => 3
  | 5, 0 => 1 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 0 | 5, 4 => 2 | 5, 5 => 4
  | 6, 0 => 1 | 6, 1 => 3 | 6, 2 => 4 | 6, 3 => 0 | 6, 4 => 2 | 6, 5 => 5
  | 7, 0 => 1 | 7, 1 => 2 | 7, 2 => 5 | 7, 3 => 0 | 7, 4 => 3 | 7, 5 => 4
  | 8, 0 => 1 | 8, 1 => 2 | 8, 2 => 4 | 8, 3 => 0 | 8, 4 => 3 | 8, 5 => 5
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 3 | 9, 3 => 0 | 9, 4 => 4 | 9, 5 => 5
  | 10, 0 => 0 | 10, 1 => 4 | 10, 2 => 5 | 10, 3 => 1 | 10, 4 => 2 | 10, 5 => 3
  | 11, 0 => 0 | 11, 1 => 3 | 11, 2 => 5 | 11, 3 => 1 | 11, 4 => 2 | 11, 5 => 4
  | 12, 0 => 0 | 12, 1 => 3 | 12, 2 => 4 | 12, 3 => 1 | 12, 4 => 2 | 12, 5 => 5
  | 13, 0 => 0 | 13, 1 => 2 | 13, 2 => 5 | 13, 3 => 1 | 13, 4 => 3 | 13, 5 => 4
  | 14, 0 => 0 | 14, 1 => 2 | 14, 2 => 4 | 14, 3 => 1 | 14, 4 => 3 | 14, 5 => 5
  | 15, 0 => 0 | 15, 1 => 2 | 15, 2 => 3 | 15, 3 => 1 | 15, 4 => 4 | 15, 5 => 5
  | 16, 0 => 0 | 16, 1 => 1 | 16, 2 => 5 | 16, 3 => 2 | 16, 4 => 3 | 16, 5 => 4
  | 17, 0 => 0 | 17, 1 => 1 | 17, 2 => 4 | 17, 3 => 2 | 17, 4 => 3 | 17, 5 => 5
  | 18, 0 => 0 | 18, 1 => 1 | 18, 2 => 3 | 18, 3 => 2 | 18, 4 => 4 | 18, 5 => 5
  | 19, 0 => 0 | 19, 1 => 1 | 19, 2 => 2 | 19, 3 => 3 | 19, 4 => 4 | 19, 5 => 5
  | _, _ => 0

def subset33InvFn (k : Fin 20) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 0 | 0, 4 => 1 | 0, 5 => 2
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 1 | 1, 5 => 2
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 2
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 2 | 3, 5 => 5
  | 4, 0 => 3 | 4, 1 => 0 | 4, 2 => 4 | 4, 3 => 5 | 4, 4 => 1 | 4, 5 => 2
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 5 | 5, 5 => 2
  | 6, 0 => 3 | 6, 1 => 0 | 6, 2 => 4 | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 5
  | 7, 0 => 3 | 7, 1 => 0 | 7, 2 => 1 | 7, 3 => 4 | 7, 4 => 5 | 7, 5 => 2
  | 8, 0 => 3 | 8, 1 => 0 | 8, 2 => 1 | 8, 3 => 4 | 8, 4 => 2 | 8, 5 => 5
  | 9, 0 => 3 | 9, 1 => 0 | 9, 2 => 1 | 9, 3 => 2 | 9, 4 => 4 | 9, 5 => 5
  | 10, 0 => 0 | 10, 1 => 3 | 10, 2 => 4 | 10, 3 => 5 | 10, 4 => 1 | 10, 5 => 2
  | 11, 0 => 0 | 11, 1 => 3 | 11, 2 => 4 | 11, 3 => 1 | 11, 4 => 5 | 11, 5 => 2
  | 12, 0 => 0 | 12, 1 => 3 | 12, 2 => 4 | 12, 3 => 1 | 12, 4 => 2 | 12, 5 => 5
  | 13, 0 => 0 | 13, 1 => 3 | 13, 2 => 1 | 13, 3 => 4 | 13, 4 => 5 | 13, 5 => 2
  | 14, 0 => 0 | 14, 1 => 3 | 14, 2 => 1 | 14, 3 => 4 | 14, 4 => 2 | 14, 5 => 5
  | 15, 0 => 0 | 15, 1 => 3 | 15, 2 => 1 | 15, 3 => 2 | 15, 4 => 4 | 15, 5 => 5
  | 16, 0 => 0 | 16, 1 => 1 | 16, 2 => 3 | 16, 3 => 4 | 16, 4 => 5 | 16, 5 => 2
  | 17, 0 => 0 | 17, 1 => 1 | 17, 2 => 3 | 17, 3 => 4 | 17, 4 => 2 | 17, 5 => 5
  | 18, 0 => 0 | 18, 1 => 1 | 18, 2 => 3 | 18, 3 => 2 | 18, 4 => 4 | 18, 5 => 5
  | 19, 0 => 0 | 19, 1 => 1 | 19, 2 => 2 | 19, 3 => 3 | 19, 4 => 4 | 19, 5 => 5
  | _, _ => 0

lemma subset33_left_inv (k : Fin 20) (x : Fin 6) : subset33InvFn k (subset33Fn k x) = x := by
  revert k x; decide

lemma subset33_right_inv (k : Fin 20) (x : Fin 6) : subset33Fn k (subset33InvFn k x) = x := by
  revert k x; decide

def subset33 (k : Fin 20) : Perm (Fin 6) :=
  ⟨subset33Fn k, subset33InvFn k, subset33_left_inv k, subset33_right_inv k⟩


/-- Build an element of `S_a × S_{6 - a} ⊆ Perm (Fin 6)` for any split `a + b = 6`. -/
def splitPerm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a)) (σB : Perm (Fin b)) : Perm (Fin 6) where
  toFun k :=
    if h : k.val < a then ⟨(σA ⟨k.val, h⟩).val, by omega⟩
    else ⟨a + (σB ⟨k.val - a, by omega⟩).val, by omega⟩
  invFun k :=
    if h : k.val < a then ⟨(σA.symm ⟨k.val, h⟩).val, by omega⟩
    else ⟨a + (σB.symm ⟨k.val - a, by omega⟩).val, by omega⟩
  left_inv k := by
    by_cases h : k.val < a
    · simp only [dite_eq_left h]
      have h' : (σA ⟨k.val, h⟩).val < a := (σA ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h']
      exact Fin.ext (by simp)
    · simp only [dite_eq_right h]
      have h' : ¬ (a + (σB ⟨k.val - a, by omega⟩).val < a) := by omega
      simp only [dite_eq_right h']
      apply Fin.ext; dsimp
      have hsub : (⟨a + (σB ⟨k.val - a, by omega⟩).val - a, by omega⟩ : Fin b) = σB ⟨k.val - a, by omega⟩ := by
        ext; dsimp; omega
      have heq : (σB.symm ⟨a + (σB ⟨k.val - a, by omega⟩).val - a, by omega⟩).val = k.val - a := by
        rw [hsub, Equiv.symm_apply_apply]
      omega
  right_inv k := by
    by_cases h : k.val < a
    · simp only [dite_eq_left h]
      have h' : (σA.symm ⟨k.val, h⟩).val < a := (σA.symm ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h']
      exact Fin.ext (by simp)
    · simp only [dite_eq_right h]
      have h' : ¬ (a + (σB.symm ⟨k.val - a, by omega⟩).val < a) := by omega
      simp only [dite_eq_right h']
      apply Fin.ext; dsimp
      have hsub : (⟨a + (σB.symm ⟨k.val - a, by omega⟩).val - a, by omega⟩ : Fin b) = σB.symm ⟨k.val - a, by omega⟩ := by
        ext; dsimp; omega
      have heq : (σB ⟨a + (σB.symm ⟨k.val - a, by omega⟩).val - a, by omega⟩).val = k.val - a := by
        rw [hsub, Equiv.apply_symm_apply]
      omega

lemma isSplitPerm_splitPerm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    IsSplitPerm a (splitPerm hab σA σB) := by
  intro k
  by_cases h : k.val < a
  · simp [splitPerm, h, (σA ⟨k.val, h⟩).isLt]
  · simp only [splitPerm, Equiv.coe_fn_mk, dite_eq_right h]
    constructor <;> intro h' <;> omega

lemma splitPerm_symm {a b : ℕ} (hab : a + b = 6) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    (splitPerm hab σA σB).symm = splitPerm hab σA.symm σB.symm := rfl

lemma splitPerm_injective {a b : ℕ} (hab : a + b = 6) :
    Function.Injective (fun p : Perm (Fin a) × Perm (Fin b) => splitPerm hab p.1 p.2) := by
  rintro ⟨σA, σB⟩ ⟨τA, τB⟩ hEq
  have hA : σA = τA := by
    refine Equiv.ext fun x => ?_
    have h := congr_arg (fun π : Perm (Fin 6) => (π ⟨x.val, by omega⟩).val) hEq
    exact Fin.ext (by simpa [splitPerm, x.isLt] using h)
  have hB : σB = τB := by
    refine Equiv.ext fun y => ?_
    have h := congr_arg (fun π : Perm (Fin 6) => (π ⟨a + y.val, by omega⟩).val) hEq
    have hnot : ¬ (a + y.val < a) := by omega
    simp only [splitPerm, Equiv.coe_fn_mk, dite_eq_right hnot] at h
    have hsub : (⟨a + y.val - a, by omega⟩ : Fin b) = y := Fin.ext (by dsimp; omega)
    rw [hsub] at h
    exact Fin.ext (by omega)
  exact Prod.ext hA hB

/-- Bitmask identifying the image of the bent indices `{j | a ≤ j}` under `π ∈ Perm (Fin 6)`. -/
def bentMask (a : ℕ) (π : Perm (Fin 6)) : ℕ :=
  ∑ j : Fin 6, if a ≤ j.val then 2 ^ (π j).val else 0

lemma bentMask_mul_splitPerm {a : ℕ} (π σ : Perm (Fin 6)) (hσ : IsSplitPerm a σ) :
    bentMask a (π * σ) = bentMask a π := by
  unfold bentMask
  have hiff : ∀ j : Fin 6, a ≤ j.val ↔ a ≤ (σ j).val := fun j => by
    have := hσ j; omega
  trans (∑ j : Fin 6, if a ≤ (σ j).val then 2 ^ (π (σ j)).val else 0)
  · refine Finset.sum_congr rfl fun j _ => by simp only [Perm.mul_apply, hiff j]
  exact Equiv.sum_comp σ (fun j => if a ≤ j.val then 2 ^ (π j).val else 0)

lemma subset51_bentMask_inj : ∀ k l : Fin 6,
    (sum6 fun j => if 5 ≤ j.val then 2 ^ (subset51Fn k j).val else 0) =
    (sum6 fun j => if 5 ≤ j.val then 2 ^ (subset51Fn l j).val else 0) → k = l := by
  decide

lemma subset42_bentMask_inj : ∀ k l : Fin 15,
    (sum6 fun j => if 4 ≤ j.val then 2 ^ (subset42Fn k j).val else 0) =
    (sum6 fun j => if 4 ≤ j.val then 2 ^ (subset42Fn l j).val else 0) → k = l := by
  decide

lemma subset33_bentMask_inj : ∀ k l : Fin 20,
    (sum6 fun j => if 3 ≤ j.val then 2 ^ (subset33Fn k j).val else 0) =
    (sum6 fun j => if 3 ≤ j.val then 2 ^ (subset33Fn l j).val else 0) → k = l := by
  decide

noncomputable def perm6Decomp51 : (Perm (Fin 5) × Perm (Fin 1)) × Fin 6 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset51 p.2 * splitPerm (by omega : 5 + 1 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 5) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset51_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

noncomputable def perm6Decomp42 : (Perm (Fin 4) × Perm (Fin 2)) × Fin 15 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset42 p.2 * splitPerm (by omega : 4 + 2 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 4) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset42_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

noncomputable def perm6Decomp33 : (Perm (Fin 3) × Perm (Fin 3)) × Fin 20 ≃ Perm (Fin 6) :=
  Equiv.ofBijective
    (fun p => subset33 p.2 * splitPerm (by omega : 3 + 3 = 6) p.1.1 p.1.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨p1, k⟩ ⟨p2, l⟩ hEq
      have hm := congr_arg (bentMask 3) hEq
      rw [bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _),
          bentMask_mul_splitPerm _ _ (isSplitPerm_splitPerm _ _ _)] at hm
      simp only [bentMask, ← sum6_eq] at hm
      have hkl : k = l := subset33_bentMask_inj k l hm
      subst hkl
      exact Prod.ext (splitPerm_injective _ (mul_left_cancel hEq)) rfl, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

/-- Weighted 41-subset sum `10 * ∑_6 q51 + 4 * ∑_15 q42 + 3 * ∑_20 q33` (`= avgS6 M / 12`). -/
def avg41 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  10 * (∑ k : Fin 6, q51 (conjPerm (subset51 k) M)) +
  4 * (∑ k : Fin 15, q42 (conjPerm (subset42 k) M)) +
  3 * (∑ k : Fin 20, q33 (conjPerm (subset33 k) M))

/-- Full 720-element pure `S_6`-conjugation sum `∑_{π ∈ S_6} (q51 + q42 + q33)(P_π M P_πᵀ)`. -/
def avgS6 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  ∑ π : Perm (Fin 6), (q51 (conjPerm π M) + q42 (conjPerm π M) + q33 (conjPerm π M))

lemma sumS6_q51_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q51 (conjPerm π M)) = 120 * ∑ k : Fin 6, q51 (conjPerm (subset51 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp51, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 5) × Perm (Fin 1),
      q51 (conjPerm (perm6Decomp51 (p, k)) M) = q51 (conjPerm (subset51 k) M) := by
    rintro ⟨σA, σB⟩
    change q51 (conjPerm (subset51 k * splitPerm (by omega : 5 + 1 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q51_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 5) × Perm (Fin 1)) = 120 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

lemma sumS6_q42_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q42 (conjPerm π M)) = 48 * ∑ k : Fin 15, q42 (conjPerm (subset42 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp42, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 4) × Perm (Fin 2),
      q42 (conjPerm (perm6Decomp42 (p, k)) M) = q42 (conjPerm (subset42 k) M) := by
    rintro ⟨σA, σB⟩
    change q42 (conjPerm (subset42 k * splitPerm (by omega : 4 + 2 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q42_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 4) × Perm (Fin 2)) = 48 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

lemma sumS6_q33_eq (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (∑ π : Perm (Fin 6), q33 (conjPerm π M)) = 36 * ∑ k : Fin 20, q33 (conjPerm (subset33 k) M) := by
  rw [← Equiv.sum_comp perm6Decomp33, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ p : Perm (Fin 3) × Perm (Fin 3),
      q33 (conjPerm (perm6Decomp33 (p, k)) M) = q33 (conjPerm (subset33 k) M) := by
    rintro ⟨σA, σB⟩
    change q33 (conjPerm (subset33 k * splitPerm (by omega : 3 + 3 = 6) σA σB) M) = _
    rw [← conjPerm_mul]
    exact q33_inv _ (isSplitPerm_splitPerm _ _ _) (isSplitPerm_splitPerm _ _ _)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Perm (Fin 3) × Perm (Fin 3)) = 36 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc, nsmul_eq_mul]; norm_num

/-- Exact coset relation: `avgS6 M = 12 * avg41 M`. -/
theorem avgS6_eq_twelve_mul_avg41 (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avgS6 M = 12 * avg41 M := by
  unfold avgS6 avg41
  simp only [Finset.sum_add_distrib, sumS6_q51_eq, sumS6_q42_eq, sumS6_q33_eq]
  ring

theorem avgS6_conjPerm (τ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avgS6 (conjPerm τ M) = avgS6 M := by
  unfold avgS6
  simp_rw [conjPerm_mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π => q51 (conjPerm π M) + q42 (conjPerm π M) + q33 (conjPerm π M))

theorem avg41_conjPerm (τ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avg41 (conjPerm τ M) = avg41 M := by
  have h := avgS6_conjPerm τ M
  rw [avgS6_eq_twelve_mul_avg41, avgS6_eq_twelve_mul_avg41] at h
  omega

theorem avg41_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) :
    avg41 Mᵀ = avg41 M := by
  unfold avg41
  have h51 : ∀ k : Fin 6, q51 (conjPerm (subset51 k) Mᵀ) = q51 (conjPerm (subset51 k) M) := fun k => by
    rw [← conjPerm_transpose, q51_transpose]
  have h42 : ∀ k : Fin 15, q42 (conjPerm (subset42 k) Mᵀ) = q42 (conjPerm (subset42 k) M) := fun k => by
    rw [← conjPerm_transpose, q42_transpose]
  have h33 : ∀ k : Fin 20, q33 (conjPerm (subset33 k) Mᵀ) = q33 (conjPerm (subset33 k) M) := fun k => by
    rw [← conjPerm_transpose, q33_transpose]
  simp_rw [h51, h42, h33]

/-! ## Section 4: Fast Flat-`ℕ` Kernel Evaluator (`avg41Fast`) & All 387 Orbit Representatives -/

/-- Flat 6-vector of naturals for O(1) memoized kernel reduction (zero `Fin` proof overhead). -/
structure V6 where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  x4 : ℕ
  x5 : ℕ

/-- Flat 6×6 matrix of naturals. -/
structure M6 where
  r0 : V6
  r1 : V6
  r2 : V6
  r3 : V6
  r4 : V6
  r5 : V6

@[inline] def V6.ofRow21 (r : Fin 21) : V6 :=
  match r.val with
  | 0 => ⟨2,0,0,0,0,0⟩ | 1 => ⟨0,2,0,0,0,0⟩ | 2 => ⟨0,0,2,0,0,0⟩
  | 3 => ⟨0,0,0,2,0,0⟩ | 4 => ⟨0,0,0,0,2,0⟩ | 5 => ⟨0,0,0,0,0,2⟩
  | 6 => ⟨1,1,0,0,0,0⟩ | 7 => ⟨1,0,1,0,0,0⟩ | 8 => ⟨1,0,0,1,0,0⟩ | 9 => ⟨1,0,0,0,1,0⟩ | 10 => ⟨1,0,0,0,0,1⟩
  | 11 => ⟨0,1,1,0,0,0⟩ | 12 => ⟨0,1,0,1,0,0⟩ | 13 => ⟨0,1,0,0,1,0⟩ | 14 => ⟨0,1,0,0,0,1⟩
  | 15 => ⟨0,0,1,1,0,0⟩ | 16 => ⟨0,0,1,0,1,0⟩ | 17 => ⟨0,0,1,0,0,1⟩
  | 18 => ⟨0,0,0,1,1,0⟩ | 19 => ⟨0,0,0,1,0,1⟩ | _ => ⟨0,0,0,0,1,1⟩

@[inline] def V6.get (v : V6) (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4 | _ => v.x5

@[inline] def M6.get (M : M6) (i j : Fin 6) : ℕ :=
  match i.val with
  | 0 => M.r0.get j | 1 => M.r1.get j | 2 => M.r2.get j
  | 3 => M.r3.get j | 4 => M.r4.get j | _ => M.r5.get j

@[inline] def M6.ofRows6 (r0 r1 r2 r3 r4 r5 : Fin 21) : M6 :=
  ⟨V6.ofRow21 r0, V6.ofRow21 r1, V6.ofRow21 r2, V6.ofRow21 r3, V6.ofRow21 r4, V6.ofRow21 r5⟩

lemma V6_ofRow21_get (r : Fin 21) (j : Fin 6) : (V6.ofRow21 r).get j = row21 r j := by
  revert r j; decide

lemma M6_ofRows6_get (r0 r1 r2 r3 r4 r5 : Fin 21) (i j : Fin 6) :
    (M6.ofRows6 r0 r1 r2 r3 r4 r5).get i j = matOfRows6 r0 r1 r2 r3 r4 r5 i j := by
  fin_cases i <;> simp [M6.ofRows6, M6.get, matOfRows6, V6_ofRow21_get]

@[inline] def M6.transp (M : M6) : M6 :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0, M.r4.x0, M.r5.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1, M.r4.x1, M.r5.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2, M.r4.x2, M.r5.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3, M.r4.x3, M.r5.x3⟩,
   ⟨M.r0.x4, M.r1.x4, M.r2.x4, M.r3.x4, M.r4.x4, M.r5.x4⟩,
   ⟨M.r0.x5, M.r1.x5, M.r2.x5, M.r3.x5, M.r4.x5, M.r5.x5⟩⟩

@[inline] def M6.row (M : M6) (i : Fin 6) : V6 :=
  match i.val with
  | 0 => M.r0 | 1 => M.r1 | 2 => M.r2 | 3 => M.r3 | 4 => M.r4 | _ => M.r5

lemma M6_row_get (M : M6) (i j : Fin 6) : (M.row i).get j = M.get i j := by
  fin_cases i <;> rfl

@[inline] def M6.conjFn (p : Fin 6 → Fin 6) (M : M6) : M6 :=
  let row := fun i =>
    let r := M.row (p i)
    V6.mk (r.get (p 0)) (r.get (p 1)) (r.get (p 2)) (r.get (p 3)) (r.get (p 4)) (r.get (p 5))
  ⟨row 0, row 1, row 2, row 3, row 4, row 5⟩

lemma M6_transp_get (M : M6) (i j : Fin 6) : M.transp.get i j = M.get j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma M6_conjFn_get (p : Fin 6 → Fin 6) (M : M6) (i j : Fin 6) :
    (M.conjFn p).get i j = M.get (p i) (p j) := by
  rw [← M6_row_get, ← M6_row_get]
  fin_cases i <;> fin_cases j <;> rfl

/-- Fast flat `crossCap` directly on `M6` for `a ∈ {5, 4, 3}`. -/
def crossCapFast (a : ℕ) (M : M6) : ℕ :=
  match a with
  | 5 => (M.r0.x5 + M.r1.x5 + M.r2.x5 + M.r3.x5 + M.r4.x5) +
         (M.r5.x0 + M.r5.x1 + M.r5.x2 + M.r5.x3 + M.r5.x4)
  | 4 => (M.r0.x4 + M.r0.x5 + M.r1.x4 + M.r1.x5 + M.r2.x4 + M.r2.x5 + M.r3.x4 + M.r3.x5) +
         (M.r4.x0 + M.r4.x1 + M.r4.x2 + M.r4.x3 + M.r5.x0 + M.r5.x1 + M.r5.x2 + M.r5.x3)
  | 3 => (M.r0.x3 + M.r0.x4 + M.r0.x5 + M.r1.x3 + M.r1.x4 + M.r1.x5 + M.r2.x3 + M.r2.x4 + M.r2.x5) +
         (M.r3.x0 + M.r3.x1 + M.r3.x2 + M.r4.x0 + M.r4.x1 + M.r4.x2 + M.r5.x0 + M.r5.x1 + M.r5.x2)
  | _ => 0

lemma crossCapFast_eq_5 (M : M6) : crossCapFast 5 M = crossCap 5 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]

lemma crossCapFast_eq_4 (M : M6) : crossCapFast 4 M = crossCap 4 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]; ring

lemma crossCapFast_eq_3 (M : M6) : crossCapFast 3 M = crossCap 3 M.get := by
  rcases M with ⟨⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩, ⟨_,_,_,_,_,_⟩⟩
  simp [crossCapFast, crossCap, sum6, M6.get, V6.get]; ring

/-- Memoized flat `halfKey` on `M6` using symmetric Gram entries `g00..g55` and 56-term `Tr(G^3)` for `a = 4`. -/
def halfKeyFast (a : ℕ) (M : M6) : ℕ :=
  let c0 := if 0 < a then 1 else 3
  let c1 := if 1 < a then 1 else 3
  let c2 := if 2 < a then 1 else 3
  let c3 := if 3 < a then 1 else 3
  let c4 := if 4 < a then 1 else 3
  let c5 := if 5 < a then 1 else 3
  let vOf := fun (ci : ℕ) (r : V6) =>
    ci + 5 * (r.x0 * (c0 + 7 * r.x0) + r.x1 * (c1 + 7 * r.x1) + r.x2 * (c2 + 7 * r.x2) +
              r.x3 * (c3 + 7 * r.x3) + r.x4 * (c4 + 7 * r.x4) + r.x5 * (c5 + 7 * r.x5))
  let v0 := vOf c0 M.r0; let v1 := vOf c1 M.r1; let v2 := vOf c2 M.r2
  let v3 := vOf c3 M.r3; let v4 := vOf c4 M.r4; let v5 := vOf c5 M.r5
  let wOf := fun (ci : ℕ) (r : V6) =>
    V6.mk (r.x0 * (ci * c0 + 2 * r.x0)) (r.x1 * (ci * c1 + 2 * r.x1)) (r.x2 * (ci * c2 + 2 * r.x2))
          (r.x3 * (ci * c3 + 2 * r.x3)) (r.x4 * (ci * c4 + 2 * r.x4)) (r.x5 * (ci * c5 + 2 * r.x5))
  let w0 := wOf c0 M.r0; let w1 := wOf c1 M.r1; let w2 := wOf c2 M.r2
  let w3 := wOf c3 M.r3; let w4 := wOf c4 M.r4; let w5 := wOf c5 M.r5
  let dot := fun (u v : V6) =>
    u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4 + u.x5 * v.x5
  let g00 := dot w0 w0; let g01 := dot w0 w1; let g02 := dot w0 w2
  let g03 := dot w0 w3; let g04 := dot w0 w4; let g05 := dot w0 w5
  let g11 := dot w1 w1; let g12 := dot w1 w2; let g13 := dot w1 w3
  let g14 := dot w1 w4; let g15 := dot w1 w5
  let g22 := dot w2 w2; let g23 := dot w2 w3; let g24 := dot w2 w4; let g25 := dot w2 w5
  let g33 := dot w3 w3; let g34 := dot w3 w4; let g35 := dot w3 w5
  let g44 := dot w4 w4; let g45 := dot w4 w5; let g55 := dot w5 w5
  let g1_0 := c0*g00 + c1*g01 + c2*g02 + c3*g03 + c4*g04 + c5*g05
  let g1_1 := c0*g01 + c1*g11 + c2*g12 + c3*g13 + c4*g14 + c5*g15
  let g1_2 := c0*g02 + c1*g12 + c2*g22 + c3*g23 + c4*g24 + c5*g25
  let g1_3 := c0*g03 + c1*g13 + c2*g23 + c3*g33 + c4*g34 + c5*g35
  let g1_4 := c0*g04 + c1*g14 + c2*g24 + c3*g34 + c4*g44 + c5*g45
  let g1_5 := c0*g05 + c1*g15 + c2*g25 + c3*g35 + c4*g45 + c5*g55
  let g2_0 := v0*g00 + v1*g01 + v2*g02 + v3*g03 + v4*g04 + v5*g05
  let g2_1 := v0*g01 + v1*g11 + v2*g12 + v3*g13 + v4*g14 + v5*g15
  let g2_2 := v0*g02 + v1*g12 + v2*g22 + v3*g23 + v4*g24 + v5*g25
  let g2_3 := v0*g03 + v1*g13 + v2*g23 + v3*g33 + v4*g34 + v5*g35
  let g2_4 := v0*g04 + v1*g14 + v2*g24 + v3*g34 + v4*g44 + v5*g45
  let g2_5 := v0*g05 + v1*g15 + v2*g25 + v3*g35 + v4*g45 + v5*g55
  let f1 := (c0*v0*v0 + c1*v1*v1 + c2*v2*v2 + c3*v3*v3 + c4*v4*v4 + c5*v5*v5) % keyMod
  let f2 := (g1_0*g1_0 + g1_1*g1_1 + g1_2*g1_2 + g1_3*g1_3 + g1_4*g1_4 + g1_5*g1_5) % keyMod
  let f3 := (c0*g2_0 + c1*g2_1 + c2*g2_2 + c3*g2_3 + c4*g2_4 + c5*g2_5) % keyMod
  let f4 := (g2_0*g2_0 + g2_1*g2_1 + g2_2*g2_2 + g2_3*g2_3 + g2_4*g2_4 + g2_5*g2_5) % keyMod
  let f5 := (g00*g00 + g11*g11 + g22*g22 + g33*g33 + g44*g44 + g55*g55 +
             2 * (g01*g01 + g02*g02 + g03*g03 + g04*g04 + g05*g05 +
                  g12*g12 + g13*g13 + g14*g14 + g15*g15 +
                  g23*g23 + g24*g24 + g25*g25 +
                  g34*g34 + g35*g35 + g45*g45)) % keyMod
  let f6 := (c0*c0*g00*g00 + c1*c1*g11*g11 + c2*c2*g22*g22 +
             c3*c3*g33*g33 + c4*c4*g44*g44 + c5*c5*g55*g55 +
             2 * (c0*c1*g01*g01 + c0*c2*g02*g02 + c0*c3*g03*g03 + c0*c4*g04*g04 + c0*c5*g05*g05 +
                  c1*c2*g12*g12 + c1*c3*g13*g13 + c1*c4*g14*g14 + c1*c5*g15*g15 +
                  c2*c3*g23*g23 + c2*c4*g24*g24 + c2*c5*g25*g25 +
                  c3*c4*g34*g34 + c3*c5*g35*g35 + c4*c5*g45*g45)) % keyMod
  let tr3 :=
    if a == 4 then
      let d3 := g00*g00*g00 + g11*g11*g11 + g22*g22*g22 + g33*g33*g33 + g44*g44*g44 + g55*g55*g55
      let p2 :=
        g00*(g01*g01 + g02*g02 + g03*g03 + g04*g04 + g05*g05) +
        g11*(g01*g01 + g12*g12 + g13*g13 + g14*g14 + g15*g15) +
        g22*(g02*g02 + g12*g12 + g23*g23 + g24*g24 + g25*g25) +
        g33*(g03*g03 + g13*g13 + g23*g23 + g34*g34 + g35*g35) +
        g44*(g04*g04 + g14*g14 + g24*g24 + g34*g34 + g45*g45) +
        g55*(g05*g05 + g15*g15 + g25*g25 + g35*g35 + g45*g45)
      let t3 :=
        g01*g12*g02 + g01*g13*g03 + g01*g14*g04 + g01*g15*g05 +
        g02*g23*g03 + g02*g24*g04 + g02*g25*g05 +
        g03*g34*g04 + g03*g35*g05 + g04*g45*g05 +
        g12*g23*g13 + g12*g24*g14 + g12*g25*g15 +
        g13*g34*g14 + g13*g35*g15 + g14*g45*g15 +
        g23*g34*g24 + g23*g35*g25 + g24*g45*g25 + g34*g45*g35
      (d3 + 3 * p2 + 6 * t3) % keyMod
    else 0
  (f1 + 1000003 * f2 + 1000033 * f3 + 1000037 * f4 + 1000039 * f5 + 1000081 * f6 + 1000099 * tr3) % keyMod

lemma symm_tr3_eq (g : Fin 6 → Fin 6 → ℕ) (hsym : ∀ i j, g j i = g i j) :
    (sum6 fun i => sum6 fun j => sum6 fun k => g i j * g j k * g k i) =
    (g 0 0*g 0 0*g 0 0 + g 1 1*g 1 1*g 1 1 + g 2 2*g 2 2*g 2 2 +
     g 3 3*g 3 3*g 3 3 + g 4 4*g 4 4*g 4 4 + g 5 5*g 5 5*g 5 5) +
    3 * (g 0 0*(g 0 1*g 0 1 + g 0 2*g 0 2 + g 0 3*g 0 3 + g 0 4*g 0 4 + g 0 5*g 0 5) +
         g 1 1*(g 0 1*g 0 1 + g 1 2*g 1 2 + g 1 3*g 1 3 + g 1 4*g 1 4 + g 1 5*g 1 5) +
         g 2 2*(g 0 2*g 0 2 + g 1 2*g 1 2 + g 2 3*g 2 3 + g 2 4*g 2 4 + g 2 5*g 2 5) +
         g 3 3*(g 0 3*g 0 3 + g 1 3*g 1 3 + g 2 3*g 2 3 + g 3 4*g 3 4 + g 3 5*g 3 5) +
         g 4 4*(g 0 4*g 0 4 + g 1 4*g 1 4 + g 2 4*g 2 4 + g 3 4*g 3 4 + g 4 5*g 4 5) +
         g 5 5*(g 0 5*g 0 5 + g 1 5*g 1 5 + g 2 5*g 2 5 + g 3 5*g 3 5 + g 4 5*g 4 5)) +
    6 * (g 0 1*g 1 2*g 0 2 + g 0 1*g 1 3*g 0 3 + g 0 1*g 1 4*g 0 4 + g 0 1*g 1 5*g 0 5 +
         g 0 2*g 2 3*g 0 3 + g 0 2*g 2 4*g 0 4 + g 0 2*g 2 5*g 0 5 +
         g 0 3*g 3 4*g 0 4 + g 0 3*g 3 5*g 0 5 + g 0 4*g 4 5*g 0 5 +
         g 1 2*g 2 3*g 1 3 + g 1 2*g 2 4*g 1 4 + g 1 2*g 2 5*g 1 5 +
         g 1 3*g 3 4*g 1 4 + g 1 3*g 3 5*g 1 5 + g 1 4*g 4 5*g 1 5 +
         g 2 3*g 3 4*g 2 4 + g 2 3*g 3 5*g 2 5 + g 2 4*g 4 5*g 2 5 + g 3 4*g 4 5*g 3 5) := by
  simp only [sum6]
  have h10 := hsym 0 1; have h20 := hsym 0 2; have h30 := hsym 0 3; have h40 := hsym 0 4; have h50 := hsym 0 5
  have h21 := hsym 1 2; have h31 := hsym 1 3; have h41 := hsym 1 4; have h51 := hsym 1 5
  have h32 := hsym 2 3; have h42 := hsym 2 4; have h52 := hsym 2 5
  have h43 := hsym 3 4; have h53 := hsym 3 5; have h54 := hsym 4 5
  rw [h10, h20, h30, h40, h50, h21, h31, h41, h51, h32, h42, h52, h43, h53, h54]
  ring

lemma hk_G_symm (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i j : Fin 6) :
    hk_G a M j i = hk_G a M i j := by
  simp only [hk_G, sum6_eq]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma halfKeyFast_eq (a : ℕ) (M : M6) : halfKeyFast a M = halfKey a M.get := by
  unfold halfKeyFast halfKey
  have hsym := hk_G_symm a M.get
  have hv : ∀ i : Fin 6, hk_v a M.get i =
      colorA a i + 5 * (M.get i 0 * (colorA a 0 + 7 * M.get i 0) +
        M.get i 1 * (colorA a 1 + 7 * M.get i 1) + M.get i 2 * (colorA a 2 + 7 * M.get i 2) +
        M.get i 3 * (colorA a 3 + 7 * M.get i 3) + M.get i 4 * (colorA a 4 + 7 * M.get i 4) +
        M.get i 5 * (colorA a 5 + 7 * M.get i 5)) := fun _ => rfl
  have hG : ∀ i j : Fin 6, hk_G a M.get i j =
      hk_W a M.get i 0 * hk_W a M.get j 0 + hk_W a M.get i 1 * hk_W a M.get j 1 +
      hk_W a M.get i 2 * hk_W a M.get j 2 + hk_W a M.get i 3 * hk_W a M.get j 3 +
      hk_W a M.get i 4 * hk_W a M.get j 4 + hk_W a M.get i 5 * hk_W a M.get j 5 := fun _ _ => rfl
  -- Abstract out `g i j = hk_G a M.get i j`, `v i = hk_v a M.get i`, `c i = colorA a i`
  have hg1_eq : ∀ i : Fin 6, hk_g1 a M.get i =
      colorA a 0 * hk_G a M.get i 0 + colorA a 1 * hk_G a M.get i 1 +
      colorA a 2 * hk_G a M.get i 2 + colorA a 3 * hk_G a M.get i 3 +
      colorA a 4 * hk_G a M.get i 4 + colorA a 5 * hk_G a M.get i 5 := fun _ => rfl
  have hg2_eq : ∀ i : Fin 6, hk_g2 a M.get i =
      hk_v a M.get 0 * hk_G a M.get i 0 + hk_v a M.get 1 * hk_G a M.get i 1 +
      hk_v a M.get 2 * hk_G a M.get i 2 + hk_v a M.get 3 * hk_G a M.get i 3 +
      hk_v a M.get 4 * hk_G a M.get i 4 + hk_v a M.get 5 * hk_G a M.get i 5 := fun _ => rfl
  -- Prove each of the 7 pieces matches!
  have htr3 := symm_tr3_eq (hk_G a M.get) hsym
  have hf5 : (sum6 fun i => sum6 fun j => hk_G a M.get i j * hk_G a M.get i j) =
      hk_G a M.get 0 0 * hk_G a M.get 0 0 + hk_G a M.get 1 1 * hk_G a M.get 1 1 +
      hk_G a M.get 2 2 * hk_G a M.get 2 2 + hk_G a M.get 3 3 * hk_G a M.get 3 3 +
      hk_G a M.get 4 4 * hk_G a M.get 4 4 + hk_G a M.get 5 5 * hk_G a M.get 5 5 +
      2 * (hk_G a M.get 0 1 * hk_G a M.get 0 1 + hk_G a M.get 0 2 * hk_G a M.get 0 2 +
           hk_G a M.get 0 3 * hk_G a M.get 0 3 + hk_G a M.get 0 4 * hk_G a M.get 0 4 +
           hk_G a M.get 0 5 * hk_G a M.get 0 5 + hk_G a M.get 1 2 * hk_G a M.get 1 2 +
           hk_G a M.get 1 3 * hk_G a M.get 1 3 + hk_G a M.get 1 4 * hk_G a M.get 1 4 +
           hk_G a M.get 1 5 * hk_G a M.get 1 5 + hk_G a M.get 2 3 * hk_G a M.get 2 3 +
           hk_G a M.get 2 4 * hk_G a M.get 2 4 + hk_G a M.get 2 5 * hk_G a M.get 2 5 +
           hk_G a M.get 3 4 * hk_G a M.get 3 4 + hk_G a M.get 3 5 * hk_G a M.get 3 5 +
           hk_G a M.get 4 5 * hk_G a M.get 4 5) := by
    simp only [sum6]
    rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
        hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
    ring
  have hf6 : (sum6 fun i => sum6 fun j => colorA a i * colorA a j * hk_G a M.get i j * hk_G a M.get i j) =
      colorA a 0*colorA a 0*hk_G a M.get 0 0*hk_G a M.get 0 0 +
      colorA a 1*colorA a 1*hk_G a M.get 1 1*hk_G a M.get 1 1 +
      colorA a 2*colorA a 2*hk_G a M.get 2 2*hk_G a M.get 2 2 +
      colorA a 3*colorA a 3*hk_G a M.get 3 3*hk_G a M.get 3 3 +
      colorA a 4*colorA a 4*hk_G a M.get 4 4*hk_G a M.get 4 4 +
      colorA a 5*colorA a 5*hk_G a M.get 5 5*hk_G a M.get 5 5 +
      2 * (colorA a 0*colorA a 1*hk_G a M.get 0 1*hk_G a M.get 0 1 +
           colorA a 0*colorA a 2*hk_G a M.get 0 2*hk_G a M.get 0 2 +
           colorA a 0*colorA a 3*hk_G a M.get 0 3*hk_G a M.get 0 3 +
           colorA a 0*colorA a 4*hk_G a M.get 0 4*hk_G a M.get 0 4 +
           colorA a 0*colorA a 5*hk_G a M.get 0 5*hk_G a M.get 0 5 +
           colorA a 1*colorA a 2*hk_G a M.get 1 2*hk_G a M.get 1 2 +
           colorA a 1*colorA a 3*hk_G a M.get 1 3*hk_G a M.get 1 3 +
           colorA a 1*colorA a 4*hk_G a M.get 1 4*hk_G a M.get 1 4 +
           colorA a 1*colorA a 5*hk_G a M.get 1 5*hk_G a M.get 1 5 +
           colorA a 2*colorA a 3*hk_G a M.get 2 3*hk_G a M.get 2 3 +
           colorA a 2*colorA a 4*hk_G a M.get 2 4*hk_G a M.get 2 4 +
           colorA a 2*colorA a 5*hk_G a M.get 2 5*hk_G a M.get 2 5 +
           colorA a 3*colorA a 4*hk_G a M.get 3 4*hk_G a M.get 3 4 +
           colorA a 3*colorA a 5*hk_G a M.get 3 5*hk_G a M.get 3 5 +
           colorA a 4*colorA a 5*hk_G a M.get 4 5*hk_G a M.get 4 5) := by
    simp only [sum6]
    rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
        hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
    ring
  rw [hf5, hf6, htr3]
  simp only [sum6, hg1_eq, hg2_eq,
    hsym 0 1, hsym 0 2, hsym 0 3, hsym 0 4, hsym 0 5, hsym 1 2, hsym 1 3, hsym 1 4, hsym 1 5,
    hsym 2 3, hsym 2 4, hsym 2 5, hsym 3 4, hsym 3 5, hsym 4 5]
  rfl

def orbitKeyFast (a : ℕ) (M : M6) : ℕ :=
  let x := halfKeyFast a M
  let y := halfKeyFast a M.transp
  ((x + y) + 1000117 * ((x * y) % keyMod)) % keyMod

lemma orbitKeyFast_eq (a : ℕ) (M : M6) : orbitKeyFast a M = orbitKey a M.get := by
  have ht : M.transp.get = M.getᵀ := by ext i j; exact M6_transp_get M i j
  simp only [orbitKeyFast, orbitKey, halfKeyFast_eq, ht]

def q51Fast (M : M6) : ℤ :=
  if crossCapFast 5 M = 0 then 0 else q51BST.lookup (orbitKeyFast 5 M)

def q42Fast (M : M6) : ℤ :=
  if crossCapFast 4 M = 0 then 0 else q42BST.lookup (orbitKeyFast 4 M)

def q33Fast (M : M6) : ℤ :=
  if crossCapFast 3 M = 0 then 0 else q33BST.lookup (orbitKeyFast 3 M)

lemma q51Fast_eq (M : M6) : q51Fast M = q51 M.get := by
  simp only [q51Fast, q51, crossCapFast_eq_5, orbitKeyFast_eq]

lemma q42Fast_eq (M : M6) : q42Fast M = q42 M.get := by
  simp only [q42Fast, q42, crossCapFast_eq_4, orbitKeyFast_eq]

lemma q33Fast_eq (M : M6) : q33Fast M = q33 M.get := by
  simp only [q33Fast, q33, crossCapFast_eq_3, orbitKeyFast_eq]

/-- Fast flat-`ℕ` evaluator of `avg41` on `M6` (unrolled over all 6 + 15 + 20 = 41 subsets). -/
def avg41Fast (M : M6) : ℤ :=
  let s51 : ℤ :=
    ((List.finRange 6).map fun k => q51Fast (M.conjFn (subset51Fn k))).sum
  let s42 : ℤ :=
    ((List.finRange 15).map fun k => q42Fast (M.conjFn (subset42Fn k))).sum
  let s33 : ℤ :=
    ((List.finRange 20).map fun k => q33Fast (M.conjFn (subset33Fn k))).sum
  10 * s51 + 4 * s42 + 3 * s33

lemma list_sum_finRange_int {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [Fin.sum_univ_def]

lemma avg41Fast_eq_avg41 (M : M6) : avg41Fast M = avg41 M.get := by
  unfold avg41Fast avg41
  rw [list_sum_finRange_int, list_sum_finRange_int, list_sum_finRange_int]
  have h51 : ∀ k : Fin 6, q51Fast (M.conjFn (subset51Fn k)) = q51 (conjPerm (subset51 k) M.get) := fun k => by
    rw [q51Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset51Fn k) M i j
  have h42 : ∀ k : Fin 15, q42Fast (M.conjFn (subset42Fn k)) = q42 (conjPerm (subset42 k) M.get) := fun k => by
    rw [q42Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset42Fn k) M i j
  have h33 : ∀ k : Fin 20, q33Fast (M.conjFn (subset33Fn k)) = q33 (conjPerm (subset33 k) M.get) := fun k => by
    rw [q33Fast_eq]; congr 1; ext i j; exact M6_conjFn_get (subset33Fn k) M i j
  simp_rw [h51, h42, h33]

/-! ### Pure-Kernel Verification of All `387 = 45 + 142 + 200` Orbit Representatives & `26/26` Zero-Cap Orbits -/

def orbitReps51_c0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 5, 4, (-416760)),
  (0, 1, 2, 3, 20, 20, 1803432),
  (0, 1, 2, 5, 18, 18, 1129446),
  (0, 1, 2, 18, 18, 5, 0),
  (0, 1, 2, 18, 19, 20, 1083036),
  (0, 1, 2, 19, 20, 18, 1220952),
  (0, 1, 5, 15, 15, 4, 607488),
  (0, 1, 5, 15, 16, 18, 1104180),
  (0, 1, 15, 15, 20, 20, 1188162),
  (0, 1, 15, 16, 18, 5, 0),
  (0, 1, 15, 16, 19, 20, 1016268),
  (0, 1, 15, 17, 20, 18, 1191564),
  (0, 1, 15, 20, 20, 15, 1164672),
  (0, 5, 11, 11, 18, 18, 1095408),
  (0, 5, 11, 12, 15, 4, 836052),
  (0, 5, 11, 12, 16, 18, 1052832),
  (0, 11, 11, 18, 18, 5, 0),
  (0, 11, 11, 18, 19, 20, 992424),
  (0, 11, 11, 19, 20, 18, 1132344),
  (0, 11, 12, 15, 20, 20, 1034808),
  (0, 11, 12, 16, 18, 5, 0),
  (0, 11, 12, 16, 19, 20, 999936),
  (0, 11, 12, 17, 20, 18, 1203012),
  (0, 11, 12, 20, 20, 15, 1207056),
  (0, 11, 14, 18, 19, 16, 1199160),
  (5, 6, 6, 15, 15, 4, 917736),
  (5, 6, 6, 15, 16, 18, 1076664),
  (5, 6, 7, 11, 18, 18, 1093680),
  (5, 6, 7, 12, 15, 4, 958176),
  (5, 6, 7, 12, 16, 18, 1050954),
  (6, 6, 15, 15, 20, 20, 965784),
  (6, 6, 15, 16, 18, 5, 0),
  (6, 6, 15, 16, 19, 20, 953952),
  (6, 6, 15, 17, 20, 18, 1196184),
  (6, 6, 15, 20, 20, 15, 1213752),
  (6, 7, 11, 18, 19, 20, 951024),
  (6, 7, 11, 19, 20, 18, 1175136),
  (6, 7, 12, 15, 20, 20, 939120),
  (6, 7, 12, 16, 18, 5, 0),
  (6, 7, 12, 16, 19, 20, 961854),
  (6, 7, 12, 17, 20, 18, 1195602),
  (6, 7, 12, 20, 20, 15, 1208520),
  (6, 7, 14, 18, 19, 16, 1199142),
  (6, 7, 18, 19, 20, 11, 1206660)
]

private theorem orbitReps51_c0_ok :
    orbitReps51_c0.length = 45 ∧
    (orbitReps51_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q51Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps51_c0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 5 M = 0)).length = 7 ∧
    (orbitReps51_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 5 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps51 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps51_c0

theorem orbitReps51_verified :
    orbitReps51.length = 45 ∧
    (orbitReps51.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q51Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps51.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 5 M = 0)).length = 7 ∧
    (orbitReps51.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 5 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  exact orbitReps51_c0_ok

def orbitReps42_c0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 20, 20, 0),
  (0, 1, 2, 4, 3, 5, 40650),
  (0, 1, 2, 4, 19, 19, 295065),
  (0, 1, 2, 18, 5, 18, 511170),
  (0, 1, 2, 18, 19, 20, 313410),
  (0, 1, 2, 20, 18, 19, 788790),
  (0, 1, 4, 5, 2, 3, 223800),
  (0, 1, 4, 5, 15, 15, (-10680)),
  (0, 1, 4, 15, 5, 15, 152280),
  (0, 1, 4, 15, 17, 19, 67440),
  (0, 1, 4, 17, 3, 17, (-20160)),
  (0, 1, 4, 17, 15, 19, 34560),
  (0, 1, 15, 15, 4, 5, 0),
  (0, 1, 15, 15, 20, 20, 0),
  (0, 1, 15, 16, 5, 18, 322500),
  (0, 1, 15, 16, 19, 20, 290640),
  (0, 1, 15, 20, 15, 20, 123075),
  (0, 1, 15, 20, 16, 19, 281490),
  (0, 1, 16, 18, 5, 15, 168900),
  (0, 1, 16, 18, 17, 19, 23280),
  (0, 1, 16, 19, 16, 19, 208020),
  (0, 1, 16, 19, 17, 18, 37620),
  (0, 1, 16, 20, 15, 19, 129900),
  (0, 1, 20, 20, 15, 15, (-172680)),
  (0, 4, 5, 11, 3, 11, (-4560)),
  (0, 4, 5, 11, 12, 15, (-144960)),
  (0, 4, 11, 11, 3, 5, 106590),
  (0, 4, 11, 11, 19, 19, 99750),
  (0, 4, 11, 12, 5, 15, 117960),
  (0, 4, 11, 12, 17, 19, 61440),
  (0, 4, 11, 14, 3, 17, (-56760)),
  (0, 4, 11, 14, 15, 19, 91560),
  (0, 4, 11, 19, 11, 19, (-18120)),
  (0, 4, 11, 19, 12, 17, 58440),
  (0, 4, 14, 14, 15, 15, (-8880)),
  (0, 4, 14, 17, 3, 11, (-238800)),
  (0, 4, 14, 17, 12, 15, (-115920)),
  (0, 11, 11, 18, 5, 18, 243795),
  (0, 11, 11, 18, 19, 20, 176700),
  (0, 11, 11, 20, 18, 19, 133260),
  (0, 11, 12, 15, 4, 5, 0),
  (0, 11, 12, 15, 20, 20, 0),
  (0, 11, 12, 16, 5, 18, 259020),
  (0, 11, 12, 16, 19, 20, 203070)
]

private theorem orbitReps42_c0_ok :
    orbitReps42_c0.length = 45 ∧
    (orbitReps42_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42_c0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 6 ∧
    (orbitReps42_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps42_c1 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 11, 12, 20, 15, 20, 91920),
  (0, 11, 12, 20, 16, 19, 162765),
  (0, 11, 13, 18, 5, 15, 171120),
  (0, 11, 13, 18, 17, 19, 22800),
  (0, 11, 13, 19, 16, 19, 162420),
  (0, 11, 13, 19, 17, 18, 89520),
  (0, 11, 13, 20, 15, 19, 124710),
  (0, 11, 18, 18, 5, 11, 167760),
  (0, 11, 18, 18, 14, 17, 52770),
  (0, 11, 18, 19, 13, 17, 161310),
  (0, 11, 18, 20, 11, 19, 44490),
  (0, 11, 18, 20, 12, 17, 94560),
  (0, 11, 20, 20, 12, 15, (-165600)),
  (0, 13, 16, 19, 11, 19, 215760),
  (0, 13, 16, 19, 12, 17, 74520),
  (0, 13, 17, 20, 12, 15, (-151080)),
  (4, 5, 6, 6, 2, 3, 260160),
  (4, 5, 6, 6, 15, 15, (-82320)),
  (4, 5, 6, 7, 3, 11, (-39840)),
  (4, 5, 6, 7, 12, 15, (-35040)),
  (4, 5, 6, 15, 6, 15, (-131520)),
  (4, 5, 6, 15, 7, 12, (-175560)),
  (4, 6, 6, 15, 5, 15, 98040),
  (4, 6, 6, 15, 17, 19, 55560),
  (4, 6, 6, 17, 3, 17, (-60600)),
  (4, 6, 6, 17, 15, 19, 73920),
  (4, 6, 7, 11, 3, 5, 105240),
  (4, 6, 7, 11, 19, 19, 75240),
  (4, 6, 7, 12, 5, 15, 92880),
  (4, 6, 7, 12, 17, 19, 53280),
  (4, 6, 7, 14, 3, 17, (-54720)),
  (4, 6, 7, 14, 15, 19, 83160),
  (4, 6, 7, 19, 11, 19, 18840),
  (4, 6, 7, 19, 12, 17, (-1080)),
  (4, 6, 10, 14, 15, 15, (-114480)),
  (4, 6, 10, 15, 11, 19, 10200),
  (4, 6, 10, 15, 14, 15, (-240)),
  (4, 6, 10, 17, 3, 11, (-59280)),
  (4, 6, 10, 17, 12, 15, (-71280)),
  (4, 6, 17, 17, 3, 6, (-32640)),
  (4, 6, 17, 17, 8, 12, (-26520)),
  (4, 6, 17, 19, 6, 15, 8640),
  (4, 6, 17, 19, 7, 12, (-62760)),
  (6, 6, 15, 15, 4, 5, 0),
  (6, 6, 15, 15, 20, 20, 0)
]

private theorem orbitReps42_c1_ok :
    orbitReps42_c1.length = 45 ∧
    (orbitReps42_c1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42_c1.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 2 ∧
    (orbitReps42_c1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps42_c2 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 6, 15, 16, 5, 18, 196440),
  (6, 6, 15, 16, 19, 20, 141300),
  (6, 6, 15, 20, 15, 20, 44745),
  (6, 6, 15, 20, 16, 19, 134820),
  (6, 6, 16, 18, 5, 15, 94440),
  (6, 6, 16, 18, 17, 19, (-9900)),
  (6, 6, 16, 19, 16, 19, 133680),
  (6, 6, 16, 19, 17, 18, 69900),
  (6, 6, 16, 20, 15, 19, 213360),
  (6, 6, 20, 20, 15, 15, (-247680)),
  (6, 7, 11, 18, 5, 18, 185880),
  (6, 7, 11, 18, 19, 20, 146430),
  (6, 7, 11, 20, 18, 19, 163950),
  (6, 7, 12, 15, 4, 5, 0),
  (6, 7, 12, 15, 20, 20, 0),
  (6, 7, 12, 16, 5, 18, 209520),
  (6, 7, 12, 16, 19, 20, 145215),
  (6, 7, 12, 20, 15, 20, 64320),
  (6, 7, 12, 20, 16, 19, 124830),
  (6, 7, 13, 18, 5, 15, 123600),
  (6, 7, 13, 18, 17, 19, 6225),
  (6, 7, 13, 19, 16, 19, 125760),
  (6, 7, 13, 19, 17, 18, 85425),
  (6, 7, 13, 20, 15, 19, 140595),
  (6, 7, 18, 18, 5, 11, 137880),
  (6, 7, 18, 18, 14, 17, 25920),
  (6, 7, 18, 19, 11, 20, 36360),
  (6, 7, 18, 19, 13, 17, 123450),
  (6, 7, 18, 20, 11, 19, 68520),
  (6, 7, 18, 20, 12, 17, 94440),
  (6, 7, 20, 20, 12, 15, (-186720)),
  (6, 9, 15, 16, 5, 12, 153840),
  (6, 9, 15, 16, 14, 19, 29880),
  (6, 9, 15, 17, 13, 19, 121320),
  (6, 9, 15, 17, 14, 18, 120690),
  (6, 9, 15, 20, 11, 19, 63120),
  (6, 9, 15, 20, 14, 15, 47280),
  (6, 9, 16, 19, 11, 19, 87360),
  (6, 9, 16, 19, 12, 17, 27720),
  (6, 9, 16, 19, 14, 15, 36360),
  (6, 9, 17, 19, 13, 15, 26280),
  (6, 9, 17, 20, 12, 15, (-108480)),
  (6, 15, 20, 20, 6, 15, (-229440)),
  (6, 15, 20, 20, 7, 12, (-306240)),
  (6, 16, 16, 19, 6, 19, 26040)
]

private theorem orbitReps42_c2_ok :
    orbitReps42_c2.length = 45 ∧
    (orbitReps42_c2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42_c2.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 2 ∧
    (orbitReps42_c2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps42_c3 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 16, 16, 19, 8, 14, (-6600)),
  (6, 16, 17, 18, 8, 14, 12480),
  (6, 16, 17, 20, 8, 12, (-69360)),
  (6, 16, 19, 20, 6, 15, (-85800)),
  (6, 16, 19, 20, 7, 12, (-113160)),
  (9, 13, 17, 19, 6, 15, (-44640)),
  (9, 13, 17, 19, 7, 12, 10080)
]

private theorem orbitReps42_c3_ok :
    orbitReps42_c3.length = 7 ∧
    (orbitReps42_c3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42_c3.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 0 ∧
    (orbitReps42_c3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps42 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps42_c0 ++ orbitReps42_c1 ++ orbitReps42_c2 ++ orbitReps42_c3

theorem orbitReps42_verified :
    orbitReps42.length = 142 ∧
    (orbitReps42.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q42Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps42.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 4 M = 0)).length = 10 ∧
    (orbitReps42.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 4 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  obtain ⟨hL0, hQ0, hZ0, hZV0⟩ := orbitReps42_c0_ok
  obtain ⟨hL1, hQ1, hZ1, hZV1⟩ := orbitReps42_c1_ok
  obtain ⟨hL2, hQ2, hZ2, hZV2⟩ := orbitReps42_c2_ok
  obtain ⟨hL3, hQ3, hZ3, hZV3⟩ := orbitReps42_c3_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [orbitReps42, List.length_append, hL0, hL1, hL2, hL3]
  · simp only [orbitReps42, List.all_append, hQ0, hQ1, hQ2, hQ3, Bool.and_self]
  · simp only [orbitReps42, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3]
  · simp only [orbitReps42, List.all_append, hZV0, hZV1, hZV2, hZV3, Bool.and_self]

def orbitReps33_c0 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 1, 2, 3, 4, 5, 0),
  (0, 1, 2, 3, 20, 20, 0),
  (0, 1, 2, 18, 19, 20, 0),
  (0, 1, 3, 2, 4, 5, 195400),
  (0, 1, 3, 2, 20, 20, 172800),
  (0, 1, 3, 4, 17, 17, 190560),
  (0, 1, 3, 16, 17, 20, 205540),
  (0, 1, 15, 4, 5, 15, 543720),
  (0, 1, 15, 4, 17, 19, 442680),
  (0, 1, 15, 15, 20, 20, 263340),
  (0, 1, 15, 16, 19, 20, 310920),
  (0, 1, 18, 5, 15, 16, 340560),
  (0, 1, 18, 15, 17, 20, 286680),
  (0, 1, 18, 17, 17, 18, 225840),
  (0, 3, 4, 1, 2, 5, 295800),
  (0, 3, 4, 1, 17, 17, (-49320)),
  (0, 3, 4, 5, 11, 11, 312240),
  (0, 3, 4, 11, 14, 17, (-63720)),
  (0, 3, 11, 4, 5, 11, 220320),
  (0, 3, 11, 4, 14, 17, 169320),
  (0, 3, 11, 11, 20, 20, 127080),
  (0, 3, 11, 13, 17, 20, 155400),
  (0, 3, 13, 2, 5, 13, 242040),
  (0, 3, 13, 2, 14, 20, 181320),
  (0, 3, 13, 5, 11, 16, 218640),
  (0, 3, 13, 11, 17, 20, 87240),
  (0, 3, 13, 13, 17, 17, 25440),
  (0, 3, 13, 14, 16, 17, 41880),
  (0, 3, 20, 1, 16, 17, (-6360)),
  (0, 3, 20, 11, 11, 20, 50640),
  (0, 3, 20, 11, 13, 17, 24720),
  (0, 11, 11, 3, 4, 5, 0),
  (0, 11, 11, 3, 20, 20, 0),
  (0, 11, 11, 18, 19, 20, 0),
  (0, 11, 12, 4, 5, 15, 451320),
  (0, 11, 12, 4, 17, 19, 371040),
  (0, 11, 12, 15, 20, 20, 216960),
  (0, 11, 12, 16, 19, 20, 257280),
  (0, 11, 18, 5, 11, 18, 202170),
  (0, 11, 18, 5, 12, 16, 220560),
  (0, 11, 18, 11, 19, 20, 168480),
  (0, 11, 18, 12, 17, 20, 185760),
  (0, 11, 18, 14, 17, 18, 147840),
  (0, 12, 15, 4, 5, 11, 393720),
  (0, 12, 15, 4, 14, 17, 219360)
]

private theorem orbitReps33_c0_ok :
    orbitReps33_c0.length = 45 ∧
    (orbitReps33_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33_c0.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 6 ∧
    (orbitReps33_c0.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps33_c1 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (0, 12, 15, 11, 20, 20, 136200),
  (0, 12, 15, 13, 17, 20, 168900),
  (0, 12, 16, 5, 12, 16, 285240),
  (0, 12, 16, 5, 13, 15, 135960),
  (0, 12, 16, 12, 17, 20, 218520),
  (0, 12, 16, 13, 17, 19, 142920),
  (0, 12, 16, 14, 17, 18, 164160),
  (0, 12, 18, 5, 11, 16, 312720),
  (0, 12, 18, 11, 17, 20, 61560),
  (0, 12, 18, 13, 17, 17, 58320),
  (0, 12, 18, 14, 16, 17, 93120),
  (0, 12, 20, 12, 16, 17, 122280),
  (0, 12, 20, 13, 15, 17, 960),
  (0, 18, 18, 5, 11, 11, 404160),
  (0, 18, 18, 11, 14, 17, (-84240)),
  (0, 18, 19, 11, 13, 17, 83760),
  (3, 4, 5, 0, 1, 2, 301200),
  (3, 4, 5, 0, 11, 11, 352680),
  (3, 4, 5, 6, 7, 11, 299400),
  (3, 4, 6, 2, 5, 6, 241680),
  (3, 4, 6, 2, 10, 14, (-61320)),
  (3, 4, 6, 5, 7, 11, 159240),
  (3, 4, 6, 6, 17, 17, (-84960)),
  (3, 4, 6, 7, 14, 17, (-57240)),
  (3, 4, 10, 1, 2, 10, (-90960)),
  (3, 4, 10, 1, 7, 17, 6960),
  (3, 4, 10, 6, 11, 17, 960),
  (3, 4, 10, 10, 11, 11, (-33720)),
  (3, 6, 6, 2, 4, 5, 141600),
  (3, 6, 6, 2, 20, 20, 86640),
  (3, 6, 6, 4, 17, 17, 87840),
  (3, 6, 6, 16, 17, 20, 74760),
  (3, 6, 7, 4, 5, 11, 205320),
  (3, 6, 7, 4, 14, 17, 135120),
  (3, 6, 7, 11, 20, 20, 80640),
  (3, 6, 7, 13, 17, 20, 112200),
  (3, 6, 9, 2, 5, 13, 242640),
  (3, 6, 9, 2, 14, 20, 190680),
  (3, 6, 9, 5, 11, 16, 184440),
  (3, 6, 9, 11, 17, 20, 64200),
  (3, 6, 9, 13, 17, 17, 32640),
  (3, 6, 9, 14, 16, 17, 48600),
  (3, 6, 16, 5, 6, 16, 78960),
  (3, 6, 16, 5, 7, 13, 102480),
  (3, 6, 16, 6, 17, 20, 10080)
]

private theorem orbitReps33_c1_ok :
    orbitReps33_c1.length = 45 ∧
    (orbitReps33_c1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33_c1.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33_c1.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps33_c2 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (3, 6, 16, 7, 14, 20, 29040),
  (3, 6, 16, 9, 14, 17, (-15720)),
  (3, 6, 16, 10, 14, 16, (-11880)),
  (3, 6, 20, 2, 6, 20, (-24960)),
  (3, 6, 20, 2, 9, 14, (-147480)),
  (3, 6, 20, 6, 16, 17, (-57600)),
  (3, 6, 20, 7, 11, 20, (-55320)),
  (3, 6, 20, 7, 13, 17, (-58680)),
  (3, 9, 9, 5, 11, 11, 344280),
  (3, 9, 9, 11, 14, 17, (-54480)),
  (3, 9, 10, 11, 11, 20, 55440),
  (3, 9, 10, 11, 13, 17, (-44040)),
  (3, 9, 13, 2, 5, 6, 308520),
  (3, 9, 13, 2, 10, 14, (-48120)),
  (3, 9, 13, 5, 7, 11, 200640),
  (3, 9, 13, 6, 17, 17, (-96960)),
  (3, 9, 13, 7, 14, 17, (-31440)),
  (3, 9, 14, 2, 9, 14, (-117000)),
  (3, 9, 14, 2, 10, 13, (-263640)),
  (3, 9, 14, 6, 16, 17, (-149520)),
  (3, 9, 14, 7, 11, 20, 23400),
  (3, 9, 14, 7, 13, 17, (-124080)),
  (3, 9, 14, 7, 14, 16, (-126960)),
  (3, 9, 20, 1, 7, 17, 21240),
  (3, 9, 20, 6, 11, 17, 5160),
  (3, 9, 20, 10, 11, 11, (-9120)),
  (3, 20, 20, 0, 11, 11, 213480),
  (3, 20, 20, 6, 7, 11, (-75840)),
  (6, 6, 15, 4, 5, 15, 278160),
  (6, 6, 15, 4, 17, 19, 228960),
  (6, 6, 15, 15, 20, 20, 126840),
  (6, 6, 15, 16, 19, 20, 150840),
  (6, 6, 18, 5, 15, 16, 112440),
  (6, 6, 18, 15, 17, 20, 46920),
  (6, 6, 18, 17, 17, 18, (-9960)),
  (6, 7, 11, 3, 4, 5, 0),
  (6, 7, 11, 3, 20, 20, 0),
  (6, 7, 11, 18, 19, 20, 0),
  (6, 7, 12, 4, 5, 15, 320160),
  (6, 7, 12, 4, 17, 19, 264480),
  (6, 7, 12, 15, 20, 20, 149400),
  (6, 7, 12, 16, 19, 20, 177240),
  (6, 7, 18, 5, 11, 18, 127320),
  (6, 7, 18, 5, 12, 16, 151440),
  (6, 7, 18, 11, 19, 20, 85520)
]

private theorem orbitReps33_c2_ok :
    orbitReps33_c2.length = 45 ∧
    (orbitReps33_c2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33_c2.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 3 ∧
    (orbitReps33_c2.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps33_c3 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (6, 7, 18, 12, 17, 20, 102000),
  (6, 7, 18, 14, 17, 18, 65400),
  (6, 8, 15, 4, 5, 11, 325440),
  (6, 8, 15, 4, 14, 17, 179400),
  (6, 8, 15, 11, 20, 20, 58200),
  (6, 8, 15, 13, 17, 20, 116160),
  (6, 8, 16, 5, 12, 16, 206760),
  (6, 8, 16, 5, 13, 15, 132720),
  (6, 8, 16, 12, 17, 20, 130680),
  (6, 8, 16, 13, 17, 19, 111900),
  (6, 8, 16, 14, 16, 19, 168360),
  (6, 8, 16, 14, 17, 18, 114720),
  (6, 8, 18, 5, 11, 16, 213360),
  (6, 8, 18, 11, 17, 20, (-11280)),
  (6, 8, 18, 13, 17, 17, 18000),
  (6, 8, 18, 14, 16, 17, 54120),
  (6, 8, 20, 12, 16, 17, 71160),
  (6, 8, 20, 13, 15, 17, 19440),
  (6, 15, 15, 4, 5, 6, 307680),
  (6, 15, 15, 4, 10, 14, 181080),
  (6, 15, 15, 6, 20, 20, 45840),
  (6, 15, 15, 9, 14, 20, 118800),
  (6, 15, 16, 5, 8, 13, 173640),
  (6, 15, 16, 8, 14, 20, 136920),
  (6, 15, 16, 10, 14, 18, 124440),
  (6, 15, 18, 5, 6, 16, 135240),
  (6, 15, 18, 5, 7, 13, 172320),
  (6, 15, 18, 6, 17, 20, (-16440)),
  (6, 15, 18, 7, 14, 20, 14760),
  (6, 15, 18, 9, 14, 17, 16920),
  (6, 15, 18, 10, 14, 16, 20160),
  (6, 15, 20, 6, 15, 20, 61680),
  (6, 15, 20, 6, 16, 19, 82320),
  (6, 15, 20, 7, 12, 20, 89160),
  (6, 15, 20, 7, 13, 19, 104640),
  (6, 15, 20, 8, 13, 17, 34320),
  (6, 15, 20, 9, 14, 15, 69120),
  (6, 18, 18, 5, 7, 11, 188280),
  (6, 18, 18, 6, 17, 17, (-60360)),
  (6, 18, 18, 7, 14, 17, (-33840)),
  (6, 18, 19, 6, 16, 17, (-42840)),
  (6, 18, 19, 7, 11, 20, (-68280)),
  (6, 18, 19, 7, 13, 17, (-39720)),
  (8, 12, 16, 5, 6, 16, 194280),
  (8, 12, 16, 5, 7, 13, 83640)
]

private theorem orbitReps33_c3_ok :
    orbitReps33_c3.length = 45 ∧
    (orbitReps33_c3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33_c3.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33_c3.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps33_c4 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) := [
  (8, 12, 16, 6, 17, 20, 60120),
  (8, 12, 16, 7, 14, 20, 10320),
  (8, 12, 16, 9, 14, 17, 51000),
  (8, 12, 16, 10, 14, 16, 76920),
  (8, 12, 20, 6, 16, 17, (-15480)),
  (8, 12, 20, 7, 11, 20, (-125280)),
  (8, 12, 20, 7, 13, 17, (-105000)),
  (8, 13, 17, 8, 13, 17, 127920),
  (8, 13, 17, 8, 14, 16, 47640),
  (8, 13, 17, 9, 14, 15, 14400),
  (8, 13, 18, 5, 7, 11, 162480),
  (8, 13, 18, 7, 14, 17, (-51600)),
  (8, 13, 19, 7, 13, 17, (-134640)),
  (8, 13, 19, 7, 14, 16, (-114840)),
  (8, 13, 19, 9, 11, 17, (-118920)),
  (8, 13, 19, 10, 11, 16, (-100200)),
  (8, 18, 20, 6, 11, 17, 11760),
  (8, 18, 20, 10, 11, 11, 14400),
  (8, 20, 20, 8, 11, 11, (-29760)),
  (18, 19, 20, 6, 7, 11, 42720)
]

private theorem orbitReps33_c4_ok :
    orbitReps33_c4.length = 20 ∧
    (orbitReps33_c4.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33_c4.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 0 ∧
    (orbitReps33_c4.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  decide

def orbitReps33 : List (Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × Fin 21 × ℤ) :=
  orbitReps33_c0 ++ orbitReps33_c1 ++ orbitReps33_c2 ++ orbitReps33_c3 ++ orbitReps33_c4

theorem orbitReps33_verified :
    orbitReps33.length = 200 ∧
    (orbitReps33.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (q33Fast M = t.2.2.2.2.2.2)) = true ∧
    (orbitReps33.filter fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      decide (crossCapFast 3 M = 0)).length = 9 ∧
    (orbitReps33.all fun t =>
      let M := M6.ofRows6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      if crossCapFast 3 M = 0 then decide (t.2.2.2.2.2.2 = 0) else true) = true := by
  obtain ⟨hL0, hQ0, hZ0, hZV0⟩ := orbitReps33_c0_ok
  obtain ⟨hL1, hQ1, hZ1, hZV1⟩ := orbitReps33_c1_ok
  obtain ⟨hL2, hQ2, hZ2, hZV2⟩ := orbitReps33_c2_ok
  obtain ⟨hL3, hQ3, hZ3, hZV3⟩ := orbitReps33_c3_ok
  obtain ⟨hL4, hQ4, hZ4, hZV4⟩ := orbitReps33_c4_ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [orbitReps33, List.length_append, hL0, hL1, hL2, hL3, hL4]
  · simp only [orbitReps33, List.all_append, hQ0, hQ1, hQ2, hQ3, hQ4, Bool.and_self]
  · simp only [orbitReps33, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3, hZ4]
  · simp only [orbitReps33, List.all_append, hZV0, hZV1, hZV2, hZV3, hZV4, Bool.and_self]


end Marcus62
