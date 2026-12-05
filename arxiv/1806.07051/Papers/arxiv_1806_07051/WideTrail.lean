module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Saha, Krishnendu Rarhi, Abhishek
   Bhattacharya, "Systematization of a 256-bit lightweight block cipher Marvin",
   arXiv:1806.07051, https://arxiv.org/abs/1806.07051. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_07051.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The Wide Trail Four-Round Propagation Theorem (`main.tex:285-303`, Daemen–Rijmen [5])

This module formalizes the Wide Trail Strategy Four-Round Propagation Theorem cited in Section 3
(`main.tex:285-290`) of `arXiv:1806.07051` from Daemen and Rijmen (2001) [5], together with the
consequent four-round and `4k`-round differential and linear trail probability bounds
(`main.tex:294-303`).

## Main results

* `lsLBoxLayer_bundleBranchNumber_ge`: a rowwise linear layer `M.mulVec` with Hamming branch
  number `≥ B` induces bundle branch number `≥ B` on every `s × l` block.
* `wideTrail_fourRound_diff_active_sboxes_ge`: every nontrivial four-round differential trail
  over alternating rounds `ρᵇ = θ ∘ γ` and `ρᵃ = Θ ∘ γ` activates at least
  `B_θ * blockBranchNumber Θ` S-boxes.
* `wideTrail_fourRound_linear_active_sboxes_ge`: the dual four-round linear trail lower bound
  `B_θT * blockBranchNumber ΘT ≤ T.activeSBoxes`.
* `wideTrail_fourRound_diffProb_le`, `wideTrail_fourRound_linearCorr_le`: characteristic
  probability / correlation bounds `(maxDiffProb S) ^ (B_θ * blockBranchNumber Θ)` and
  `(maxLinearCorr S) ^ (B_θT * blockBranchNumber ΘT)`.
* `wideTrail_fourRound_marvin_params`, `wideTrail_28Round_marvin_params`: the exact parameter
  specializations (`8 × 5 = 40`, `2⁻⁴⁰`, `2⁻⁸⁰`, and `2⁻⁵⁶⁰` over 28 rounds) from
  `main.tex:294-303` under the true Wide Trail hypotheses.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1806_07051

/-! ### 1. Block bundle weight and rowwise linear layer bridge -/

/-- Number of active `s`-bit columns (bundles) in a single `s × l` block `B : LSState s l`. -/
def lsBundleWeight {s l : ℕ} (B : LSState s l) : ℕ :=
  (Finset.univ.filter fun c : Fin l ↦ lsColumn B c ≠ 0).card

theorem blockBundleWeight_eq_lsBundleWeight {b s l : ℕ} (X : XLSState b s l) (blk : Fin b) :
    blockBundleWeight X blk = lsBundleWeight (X blk) := by
  rw [blockBundleWeight_eq_card, lsBundleWeight]
  rfl

/-- Every row's Hamming weight is bounded above by the block's column (bundle) weight. -/
theorem hammingNorm_row_le_lsBundleWeight {s l : ℕ} (B : LSState s l) (r : Fin s) :
    hammingNorm (B r) ≤ lsBundleWeight B := by
  unfold hammingNorm lsBundleWeight
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  intro hcol
  exact hc (congrFun hcol r)

/-- **Rowwise-to-bundle branch number lift**: if `L : (Fin l → ZMod 2) → (Fin l → ZMod 2)` has
Hamming branch number `≥ B_L`, then applying `L` rowwise to an `s × l` block has bundle branch
number `≥ B_L` on every nonzero block. -/
theorem lsLBoxLayer_bundleBranchNumber_ge {s l B_L : ℕ}
    (L : (Fin l → ZMod 2) → (Fin l → ZMod 2))
    (hL : ∀ v : Fin l → ZMod 2, v ≠ 0 → B_L ≤ hammingNorm v + hammingNorm (L v))
    (B : LSState s l) (hB : B ≠ 0) :
    B_L ≤ lsBundleWeight B + lsBundleWeight (lsLBoxLayer L B) := by
  have hex : ∃ r : Fin s, B r ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (funext h)
  rcases hex with ⟨r₀, hr₀⟩
  have h1 : B_L ≤ hammingNorm (B r₀) + hammingNorm (L (B r₀)) := hL (B r₀) hr₀
  have h2 : hammingNorm (B r₀) ≤ lsBundleWeight B := hammingNorm_row_le_lsBundleWeight B r₀
  have h3 : hammingNorm (L (B r₀)) ≤ lsBundleWeight (lsLBoxLayer L B) :=
    hammingNorm_row_le_lsBundleWeight (lsLBoxLayer L B) r₀
  omega

/-! ### 2. S-box probability and correlation upper bounds (≤ 1) -/

theorem maxDiffProb_le_one {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxDiffProb S ≤ 1 := by
  rw [maxDiffProb_eq_div, div_le_one (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
  have hle : diffUniformity S ≤ 2 ^ n := by
    rw [diffUniformity_eq_sup]
    refine Finset.sup_le fun p _ ↦ ?_
    rw [ddtCount_eq_card]
    calc
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S (x + p.1) + S x = p.2).card
        ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact_mod_cast hle

theorem maxLinearCorr_le_one {n : ℕ} (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    maxLinearCorr S ≤ 1 := by
  rw [maxLinearCorr_eq_div, div_le_one (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
  have hle : maxAbsWalsh S ≤ 2 ^ n := by
    rw [maxAbsWalsh_eq_sup]
    refine Finset.sup_le fun p _ ↦ ?_
    have habs : (walshCoeff S p.1 p.2).natAbs ≤
        ∑ _x : Fin n → ZMod 2, (1 : ℕ) := by
      have h1 : |walshCoeff S p.1 p.2| ≤
          ∑ x : Fin n → ZMod 2, |(if p.1 ⬝ᵥ x + p.2 ⬝ᵥ S x = 0 then (1 : ℤ) else -1)| := by
        rw [walshCoeff_eq_sum]
        exact Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ x : Fin n → ZMod 2,
          |(if p.1 ⬝ᵥ x + p.2 ⬝ᵥ S x = 0 then (1 : ℤ) else -1)|) =
          ∑ _x : Fin n → ZMod 2, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> decide
      rw [h2, Int.abs_eq_natAbs] at h1
      have h3 : ((walshCoeff S p.1 p.2).natAbs : ℤ) ≤ ((∑ _x : Fin n → ZMod 2, (1 : ℕ)) : ℤ) := by
        simpa using h1
      exact_mod_cast h3
    simpa [Finset.sum_const, Fintype.card_fun, ZMod.card, Fintype.card_fin] using habs
  exact_mod_cast hle

/-! ### 3. Differential Four-Round Propagation Theorem (`main.tex:285-290`) -/

private lemma blockBundleWeight_eq_of_sbox {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {x y : XLSState b s l}
    (hsbox : ∀ blk c, 0 < ddtCount S (xlsBundle x blk c) (xlsBundle y blk c))
    (blk : Fin b) :
    blockBundleWeight x blk = blockBundleWeight y blk := by
  rw [blockBundleWeight_eq_card, blockBundleWeight_eq_card]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (ddtCount_pos_iff_zero_of_injective hS (hsbox blk c))

private lemma block_ne_zero_iff_of_sbox {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {x y : XLSState b s l}
    (hsbox : ∀ blk c, 0 < ddtCount S (xlsBundle x blk c) (xlsBundle y blk c))
    (blk : Fin b) :
    x blk ≠ 0 ↔ y blk ≠ 0 := by
  rw [← blockBundleWeight_pos_iff, ← blockBundleWeight_pos_iff,
    blockBundleWeight_eq_of_sbox hS hsbox blk]

private lemma two_round_bundle_ge {b s l B_θ : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → B_θ ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {x y x' : XLSState b s l}
    (hsbox : ∀ blk c, 0 < ddtCount S (xlsBundle x blk c) (xlsBundle y blk c))
    (hlin : x' = fun blk ↦ θ_blk (y blk)) :
    B_θ * blockWeight x' ≤ bundleWeight x + bundleWeight x' ∧
      B_θ * blockWeight x ≤ bundleWeight x + bundleWeight x' := by
  have hact : ∀ blk : Fin b, x' blk ≠ 0 ↔ x blk ≠ 0 := by
    intro blk
    rw [hlin, ne_eq, hθ_zero (y blk), ← ne_eq, ← block_ne_zero_iff_of_sbox hS hsbox blk]
  have hbw_eq : blockWeight x' = blockWeight x := by
    rw [blockWeight_eq_card, blockWeight_eq_card]
    congr 1
    ext blk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hact blk
  have hmain : B_θ * blockWeight x' ≤ bundleWeight x + bundleWeight x' := by
    rw [bundleWeight_eq_sum_blockBundleWeight, bundleWeight_eq_sum_blockBundleWeight,
      ← Finset.sum_add_distrib]
    let act : Finset (Fin b) := Finset.univ.filter fun blk : Fin b ↦ x' blk ≠ 0
    have hcard : blockWeight x' = act.card := blockWeight_eq_card x'
    rw [hcard, mul_comm]
    calc
      act.card * B_θ = ∑ _blk ∈ act, B_θ := by simp
      _ ≤ ∑ blk ∈ act, (blockBundleWeight x blk + blockBundleWeight x' blk) := by
        refine Finset.sum_le_sum fun blk hblk ↦ ?_
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hblk
        have hy_ne : y blk ≠ 0 := by
          rw [hlin] at hblk
          exact mt (hθ_zero (y blk)).mpr hblk
        have hstep := hθ_bn (y blk) hy_ne
        rw [blockBundleWeight_eq_of_sbox hS hsbox blk, blockBundleWeight_eq_lsBundleWeight,
          blockBundleWeight_eq_lsBundleWeight, hlin]
        exact hstep
      _ ≤ ∑ blk : Fin b, (blockBundleWeight x blk + blockBundleWeight x' blk) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact ⟨hmain, hbw_eq ▸ hmain⟩

/-- **Wide Trail Four-Round Propagation Theorem (Differential Trails; Daemen–Rijmen [5],
`main.tex:285-290`)**:
For any key-alternating cipher with injective S-box `S`, block-local diffusion `θ` of bundle
branch number `≥ B_θ` (fixing `0` uniquely), and cross-block diffusion `Θ` with block-partition
(`Ξ`) branch number `blockBranchNumber Θ`, every nontrivial four-round differential trail
`T : DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ` activates at least
`B_θ * blockBranchNumber Θ` S-boxes. -/
theorem wideTrail_fourRound_diff_active_sboxes_ge {b s l B_θ : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → B_θ ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {Θ : XLSState b s l → XLSState b s l}
    (T : DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ) :
    B_θ * blockBranchNumber Θ ≤ T.activeSBoxes := by
  have h12 := (two_round_bundle_ge hS hθ_zero hθ_bn T.sbox₀ T.lin₀).1
  have h34 := (two_round_bundle_ge hS hθ_zero hθ_bn T.sbox₂ T.lin₂).2
  have hbw_x1_y1 : blockWeight T.x₁ = blockWeight T.y₁ := by
    rw [blockWeight_eq_card, blockWeight_eq_card]
    congr 1
    ext blk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact block_ne_zero_iff_of_sbox hS T.sbox₁ blk
  have hy1_ne : T.y₁ ≠ 0 := by
    intro hy1
    apply T.nontrivial
    have hx1 : T.x₁ = 0 := by
      funext blk
      by_contra hblk
      have hy1_blk := (block_ne_zero_iff_of_sbox hS T.sbox₁ blk).mp hblk
      exact hy1_blk (congrFun hy1 blk)
    have hy0 : T.y₀ = 0 := by
      funext blk
      exact (hθ_zero (T.y₀ blk)).mp (by rw [← congrFun T.lin₀ blk, hx1]; rfl)
    funext blk
    by_contra hblk
    have hy0_blk := (block_ne_zero_iff_of_sbox hS T.sbox₀ blk).mp hblk
    exact hy0_blk (congrFun hy0 blk)
  have hmid : blockBranchNumber Θ ≤ blockWeight T.y₁ + blockWeight T.x₂ := by
    rw [T.lin₁, blockBranchNumber_eq]
    exact branchNumber_le blockWeight Θ hy1_ne
  rw [DiffTrail4.activeSBoxes_eq]
  rw [hbw_x1_y1] at h12
  calc
    B_θ * blockBranchNumber Θ
      ≤ B_θ * (blockWeight T.y₁ + blockWeight T.x₂) := Nat.mul_le_mul_left B_θ hmid
    _ = B_θ * blockWeight T.y₁ + B_θ * blockWeight T.x₂ := Nat.mul_add _ _ _
    _ ≤ (bundleWeight T.x₀ + bundleWeight T.x₁) + (bundleWeight T.x₂ + bundleWeight T.x₃) :=
      Nat.add_le_add h12 h34
    _ = bundleWeight T.x₀ + bundleWeight T.x₁ + bundleWeight T.x₂ + bundleWeight T.x₃ := by omega

theorem layerDiffProb_nonneg {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2)) (x y : XLSState b s l) :
    0 ≤ layerDiffProb S x y := by
  rw [layerDiffProb_eq_prod]
  exact Finset.prod_nonneg fun _ _ ↦ diffProb_nonneg S _ _

/-- Single-layer differential characteristic probability is bounded by
`(maxDiffProb S) ^ (bundleWeight x)`. -/
theorem layerDiffProb_le_pow {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {x y : XLSState b s l}
    (hsbox : ∀ blk c, 0 < ddtCount S (xlsBundle x blk c) (xlsBundle y blk c)) :
    layerDiffProb S x y ≤ (maxDiffProb S) ^ (bundleWeight x) := by
  rw [layerDiffProb_eq_prod, bundleWeight_eq_card]
  let act : Finset (Fin b × Fin l) := Finset.univ.filter fun p ↦ xlsBundle x p.1 p.2 ≠ 0
  have hsplit : (∏ p : Fin b × Fin l, diffProb S (xlsBundle x p.1 p.2) (xlsBundle y p.1 p.2)) =
      ∏ p ∈ act, diffProb S (xlsBundle x p.1 p.2) (xlsBundle y p.1 p.2) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    have hy0 : xlsBundle y p.1 p.2 = 0 :=
      (ddtCount_pos_iff_zero_of_injective hS (hsbox p.1 p.2)).mp hp
    rw [hp, hy0, diffProb_zero_zero]
  rw [hsplit]
  calc
    ∏ p ∈ act, diffProb S (xlsBundle x p.1 p.2) (xlsBundle y p.1 p.2)
      ≤ ∏ _p ∈ act, maxDiffProb S := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ diffProb_nonneg S _ _) fun p hp ↦ ?_
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact diffProb_le_maxDiffProb S hp _
    _ = (maxDiffProb S) ^ act.card := Finset.prod_const _

/-- Four-round differential characteristic probability is bounded by
`(maxDiffProb S) ^ T.activeSBoxes`. -/
theorem DiffTrail4.charProb_le_pow_activeSBoxes {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ Θ : XLSState b s l → XLSState b s l} (T : DiffTrail4 S θ Θ) :
    T.charProb ≤ (maxDiffProb S) ^ T.activeSBoxes := by
  rw [DiffTrail4.charProb_eq, DiffTrail4.activeSBoxes_eq]
  have h0 := layerDiffProb_le_pow hS T.sbox₀
  have h1 := layerDiffProb_le_pow hS T.sbox₁
  have h2 := layerDiffProb_le_pow hS T.sbox₂
  have h3 := layerDiffProb_le_pow hS T.sbox₃
  have hnn0 := layerDiffProb_nonneg S T.x₀ T.y₀
  have hnn1 := layerDiffProb_nonneg S T.x₁ T.y₁
  have hnn2 := layerDiffProb_nonneg S T.x₂ T.y₂
  have hnn3 := layerDiffProb_nonneg S T.x₃ T.y₃
  have hpnn : 0 ≤ maxDiffProb S := maxDiffProb_nonneg S
  calc
    layerDiffProb S T.x₀ T.y₀ * layerDiffProb S T.x₁ T.y₁ *
        layerDiffProb S T.x₂ T.y₂ * layerDiffProb S T.x₃ T.y₃
      ≤ (maxDiffProb S ^ bundleWeight T.x₀ * maxDiffProb S ^ bundleWeight T.x₁) *
          maxDiffProb S ^ bundleWeight T.x₂ * maxDiffProb S ^ bundleWeight T.x₃ := by
        gcongr
    _ = maxDiffProb S ^ (bundleWeight T.x₀ + bundleWeight T.x₁ +
          bundleWeight T.x₂ + bundleWeight T.x₃) := by
        simp only [pow_add]

/-- **Wide Trail Four-Round Differential Probability Bound (`main.tex:300`)**:
every nontrivial four-round differential trail has characteristic probability at most
`(maxDiffProb S) ^ (B_θ * blockBranchNumber Θ)`. -/
theorem wideTrail_fourRound_diffProb_le {b s l B_θ : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → B_θ ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {Θ : XLSState b s l → XLSState b s l}
    (T : DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ) :
    T.charProb ≤ (maxDiffProb S) ^ (B_θ * blockBranchNumber Θ) := by
  have hact := wideTrail_fourRound_diff_active_sboxes_ge hS hθ_zero hθ_bn T
  calc
    T.charProb ≤ (maxDiffProb S) ^ T.activeSBoxes := T.charProb_le_pow_activeSBoxes hS
    _ ≤ (maxDiffProb S) ^ (B_θ * blockBranchNumber Θ) :=
      pow_le_pow_of_le_one (maxDiffProb_nonneg S) (maxDiffProb_le_one S) hact

/-! ### 4. Linear Four-Round Propagation Theorem (`main.tex:285-290, 298`) -/

private lemma blockBundleWeight_eq_of_walsh {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {u v : XLSState b s l}
    (hsbox : ∀ blk c, walshCoeff S (xlsBundle u blk c) (xlsBundle v blk c) ≠ 0)
    (blk : Fin b) :
    blockBundleWeight u blk = blockBundleWeight v blk := by
  rw [blockBundleWeight_eq_card, blockBundleWeight_eq_card]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (walshCoeff_ne_zero_iff_zero_of_bijective hS (hsbox blk c))

private lemma block_ne_zero_iff_of_walsh {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {u v : XLSState b s l}
    (hsbox : ∀ blk c, walshCoeff S (xlsBundle u blk c) (xlsBundle v blk c) ≠ 0)
    (blk : Fin b) :
    u blk ≠ 0 ↔ v blk ≠ 0 := by
  rw [← blockBundleWeight_pos_iff, ← blockBundleWeight_pos_iff,
    blockBundleWeight_eq_of_walsh hS hsbox blk]

private lemma two_round_linear_bundle_ge {b s l B_θT : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {θT_blk : LSState s l → LSState s l}
    (hθT_zero : ∀ B : LSState s l, θT_blk B = 0 ↔ B = 0)
    (hθT_bn : ∀ B : LSState s l, B ≠ 0 → B_θT ≤ lsBundleWeight B + lsBundleWeight (θT_blk B))
    {u v u' : XLSState b s l}
    (hsbox : ∀ blk c, walshCoeff S (xlsBundle u blk c) (xlsBundle v blk c) ≠ 0)
    (hlin : v = fun blk ↦ θT_blk (u' blk)) :
    B_θT * blockWeight u' ≤ bundleWeight u + bundleWeight u' ∧
      B_θT * blockWeight u ≤ bundleWeight u + bundleWeight u' := by
  have hact : ∀ blk : Fin b, u' blk ≠ 0 ↔ u blk ≠ 0 := by
    intro blk
    rw [block_ne_zero_iff_of_walsh hS hsbox blk, hlin]
    dsimp
    exact not_congr (hθT_zero (u' blk)).symm
  have hbw_eq : blockWeight u' = blockWeight u := by
    rw [blockWeight_eq_card, blockWeight_eq_card]
    congr 1
    ext blk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hact blk
  have hmain : B_θT * blockWeight u' ≤ bundleWeight u + bundleWeight u' := by
    rw [bundleWeight_eq_sum_blockBundleWeight, bundleWeight_eq_sum_blockBundleWeight,
      ← Finset.sum_add_distrib]
    let act : Finset (Fin b) := Finset.univ.filter fun blk : Fin b ↦ u' blk ≠ 0
    have hcard : blockWeight u' = act.card := blockWeight_eq_card u'
    rw [hcard, mul_comm]
    calc
      act.card * B_θT = ∑ _blk ∈ act, B_θT := by simp
      _ ≤ ∑ blk ∈ act, (blockBundleWeight u blk + blockBundleWeight u' blk) := by
        refine Finset.sum_le_sum fun blk hblk ↦ ?_
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hblk
        have hstep := hθT_bn (u' blk) hblk
        rw [blockBundleWeight_eq_of_walsh hS hsbox blk, blockBundleWeight_eq_lsBundleWeight,
          blockBundleWeight_eq_lsBundleWeight, hlin, add_comm]
        exact hstep
      _ ≤ ∑ blk : Fin b, (blockBundleWeight u blk + blockBundleWeight u' blk) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact ⟨hmain, hbw_eq ▸ hmain⟩

/-- **Wide Trail Four-Round Propagation Theorem (Linear Trails; Daemen–Rijmen [5],
`main.tex:285-290`)**:
For any bijective S-box `S`, dual block-local diffusion `θT` of linear bundle branch number
`≥ B_θT`, and dual cross-block diffusion `ΘT` fixing `0`, every nontrivial four-round linear trail
`T : LinearTrail4 S (fun X blk ↦ θT_blk (X blk)) ΘT` activates at least
`B_θT * blockBranchNumber ΘT` S-boxes. -/
theorem wideTrail_fourRound_linear_active_sboxes_ge {b s l B_θT : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {θT_blk : LSState s l → LSState s l}
    (hθT_zero : ∀ B : LSState s l, θT_blk B = 0 ↔ B = 0)
    (hθT_bn : ∀ B : LSState s l, B ≠ 0 → B_θT ≤ lsBundleWeight B + lsBundleWeight (θT_blk B))
    {ΘT : XLSState b s l → XLSState b s l} (hΘT_zero : ΘT 0 = 0)
    (T : LinearTrail4 S (fun X blk ↦ θT_blk (X blk)) ΘT) :
    B_θT * blockBranchNumber ΘT ≤ T.activeSBoxes := by
  have h12 := (two_round_linear_bundle_ge hS hθT_zero hθT_bn T.sbox₀ T.lin₀).1
  have h34 := (two_round_linear_bundle_ge hS hθT_zero hθT_bn T.sbox₂ T.lin₂).2
  have hbw_u1_v1 : blockWeight T.u₁ = blockWeight T.v₁ := by
    rw [blockWeight_eq_card, blockWeight_eq_card]
    congr 1
    ext blk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact block_ne_zero_iff_of_walsh hS T.sbox₁ blk
  have hv0_ne : T.v₀ ≠ 0 := by
    intro hv0
    apply T.nontrivial
    funext blk
    by_contra hblk
    exact ((block_ne_zero_iff_of_walsh hS T.sbox₀ blk).mp hblk) (congrFun hv0 blk)
  have hu1_ne : T.u₁ ≠ 0 := by
    intro hu1
    apply hv0_ne
    funext blk
    rw [congrFun T.lin₀ blk, hu1]
    exact (hθT_zero 0).mpr rfl
  have hv1_ne : T.v₁ ≠ 0 := by
    intro hv1
    apply hu1_ne
    funext blk
    by_contra hblk
    exact ((block_ne_zero_iff_of_walsh hS T.sbox₁ blk).mp hblk) (congrFun hv1 blk)
  have hu2_ne : T.u₂ ≠ 0 := by
    intro hu2
    apply hv1_ne
    rw [T.lin₁, hu2, hΘT_zero]
  have hmid : blockBranchNumber ΘT ≤ blockWeight T.v₁ + blockWeight T.u₂ := by
    rw [T.lin₁, add_comm, blockBranchNumber_eq]
    exact branchNumber_le blockWeight ΘT hu2_ne
  rw [LinearTrail4.activeSBoxes_eq]
  rw [hbw_u1_v1] at h12
  calc
    B_θT * blockBranchNumber ΘT
      ≤ B_θT * (blockWeight T.v₁ + blockWeight T.u₂) := Nat.mul_le_mul_left B_θT hmid
    _ = B_θT * blockWeight T.v₁ + B_θT * blockWeight T.u₂ := Nat.mul_add _ _ _
    _ ≤ (bundleWeight T.u₀ + bundleWeight T.u₁) + (bundleWeight T.u₂ + bundleWeight T.u₃) :=
      Nat.add_le_add h12 h34
    _ = bundleWeight T.u₀ + bundleWeight T.u₁ + bundleWeight T.u₂ + bundleWeight T.u₃ := by omega

theorem layerLinearCorr_nonneg {b s l : ℕ}
    (S : (Fin s → ZMod 2) → (Fin s → ZMod 2)) (u v : XLSState b s l) :
    0 ≤ layerLinearCorr S u v := by
  rw [layerLinearCorr_eq_prod]
  exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

/-- Single-layer linear correlation magnitude is bounded by
`(maxLinearCorr S) ^ (bundleWeight u)`. -/
theorem layerLinearCorr_le_pow {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {u v : XLSState b s l}
    (hsbox : ∀ blk c, walshCoeff S (xlsBundle u blk c) (xlsBundle v blk c) ≠ 0) :
    layerLinearCorr S u v ≤ (maxLinearCorr S) ^ (bundleWeight u) := by
  rw [layerLinearCorr_eq_prod, bundleWeight_eq_card]
  let act : Finset (Fin b × Fin l) := Finset.univ.filter fun p ↦ xlsBundle u p.1 p.2 ≠ 0
  have hsplit :
      (∏ p : Fin b × Fin l, |linearCorr S (xlsBundle u p.1 p.2) (xlsBundle v p.1 p.2)|) =
        ∏ p ∈ act, |linearCorr S (xlsBundle u p.1 p.2) (xlsBundle v p.1 p.2)| := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    have hv0 : xlsBundle v p.1 p.2 = 0 :=
      (walshCoeff_ne_zero_iff_zero_of_bijective hS (hsbox p.1 p.2)).mp hp
    rw [hp, hv0, linearCorr_zero_zero, abs_one]
  rw [hsplit]
  calc
    ∏ p ∈ act, |linearCorr S (xlsBundle u p.1 p.2) (xlsBundle v p.1 p.2)|
      ≤ ∏ _p ∈ act, maxLinearCorr S := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦ ?_
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hv_ne : xlsBundle v p.1 p.2 ≠ 0 :=
          mt (walshCoeff_ne_zero_iff_zero_of_bijective hS (hsbox p.1 p.2)).mpr hp
        exact abs_linearCorr_le_maxLinearCorr S _ hv_ne
    _ = (maxLinearCorr S) ^ act.card := Finset.prod_const _

/-- Four-round linear trail correlation magnitude is bounded by
`(maxLinearCorr S) ^ T.activeSBoxes`. -/
theorem LinearTrail4.charCorr_le_pow_activeSBoxes {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {θT ΘT : XLSState b s l → XLSState b s l} (T : LinearTrail4 S θT ΘT) :
    T.charCorr ≤ (maxLinearCorr S) ^ T.activeSBoxes := by
  rw [LinearTrail4.charCorr_eq, LinearTrail4.activeSBoxes_eq]
  have h0 := layerLinearCorr_le_pow hS T.sbox₀
  have h1 := layerLinearCorr_le_pow hS T.sbox₁
  have h2 := layerLinearCorr_le_pow hS T.sbox₂
  have h3 := layerLinearCorr_le_pow hS T.sbox₃
  have hnn0 := layerLinearCorr_nonneg S T.u₀ T.v₀
  have hnn1 := layerLinearCorr_nonneg S T.u₁ T.v₁
  have hnn2 := layerLinearCorr_nonneg S T.u₂ T.v₂
  have hnn3 := layerLinearCorr_nonneg S T.u₃ T.v₃
  have hpnn : 0 ≤ maxLinearCorr S := maxLinearCorr_nonneg S
  calc
    layerLinearCorr S T.u₀ T.v₀ * layerLinearCorr S T.u₁ T.v₁ *
        layerLinearCorr S T.u₂ T.v₂ * layerLinearCorr S T.u₃ T.v₃
      ≤ (maxLinearCorr S ^ bundleWeight T.u₀ * maxLinearCorr S ^ bundleWeight T.u₁) *
          maxLinearCorr S ^ bundleWeight T.u₂ * maxLinearCorr S ^ bundleWeight T.u₃ := by
        gcongr
    _ = maxLinearCorr S ^ (bundleWeight T.u₀ + bundleWeight T.u₁ +
          bundleWeight T.u₂ + bundleWeight T.u₃) := by
        simp only [pow_add]

/-- **Wide Trail Four-Round Linear Correlation Bound (`main.tex:298`)**:
every nontrivial four-round linear trail has characteristic correlation magnitude at most
`(maxLinearCorr S) ^ (B_θT * blockBranchNumber ΘT)`. -/
theorem wideTrail_fourRound_linearCorr_le {b s l B_θT : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {θT_blk : LSState s l → LSState s l}
    (hθT_zero : ∀ B : LSState s l, θT_blk B = 0 ↔ B = 0)
    (hθT_bn : ∀ B : LSState s l, B ≠ 0 → B_θT ≤ lsBundleWeight B + lsBundleWeight (θT_blk B))
    {ΘT : XLSState b s l → XLSState b s l} (hΘT_zero : ΘT 0 = 0)
    (T : LinearTrail4 S (fun X blk ↦ θT_blk (X blk)) ΘT) :
    T.charCorr ≤ (maxLinearCorr S) ^ (B_θT * blockBranchNumber ΘT) := by
  have hact := wideTrail_fourRound_linear_active_sboxes_ge hS hθT_zero hθT_bn hΘT_zero T
  calc
    T.charCorr ≤ (maxLinearCorr S) ^ T.activeSBoxes := T.charCorr_le_pow_activeSBoxes hS
    _ ≤ (maxLinearCorr S) ^ (B_θT * blockBranchNumber ΘT) :=
      pow_le_pow_of_le_one (maxLinearCorr_nonneg S) (maxLinearCorr_le_one S) hact

/-! ### 5. Multi-super-round and parameter specializations (`main.tex:294-303`) -/

/-- **4k-round Wide Trail differential bound (`main.tex:302`)**:
a sequence of `k` consecutive nontrivial four-round differential trails activates at least
`k * (B_θ * blockBranchNumber Θ)` S-boxes and has product characteristic probability at most
`(maxDiffProb S) ^ (k * (B_θ * blockBranchNumber Θ))`. -/
theorem wideTrail_multiFourRound_diffProb_le {b s l B_θ k : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → B_θ ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {Θ : XLSState b s l → XLSState b s l}
    (Ts : Fin k → DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ) :
    k * (B_θ * blockBranchNumber Θ) ≤ (∑ i : Fin k, (Ts i).activeSBoxes) ∧
      (∏ i : Fin k, (Ts i).charProb) ≤ (maxDiffProb S) ^ (k * (B_θ * blockBranchNumber Θ)) := by
  constructor
  · calc
      k * (B_θ * blockBranchNumber Θ) = ∑ _i : Fin k, (B_θ * blockBranchNumber Θ) := by simp
      _ ≤ ∑ i : Fin k, (Ts i).activeSBoxes :=
        Finset.sum_le_sum fun i _ ↦
          wideTrail_fourRound_diff_active_sboxes_ge hS hθ_zero hθ_bn (Ts i)
  · calc
      ∏ i : Fin k, (Ts i).charProb
        ≤ ∏ _i : Fin k, (maxDiffProb S) ^ (B_θ * blockBranchNumber Θ) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦
            wideTrail_fourRound_diffProb_le hS hθ_zero hθ_bn (Ts i)
          rw [DiffTrail4.charProb_eq]
          have h0 := layerDiffProb_nonneg S (Ts i).x₀ (Ts i).y₀
          have h1 := layerDiffProb_nonneg S (Ts i).x₁ (Ts i).y₁
          have h2 := layerDiffProb_nonneg S (Ts i).x₂ (Ts i).y₂
          have h3 := layerDiffProb_nonneg S (Ts i).x₃ (Ts i).y₃
          positivity
      _ = ((maxDiffProb S) ^ (B_θ * blockBranchNumber Θ)) ^ k := by simp
      _ = (maxDiffProb S) ^ (k * (B_θ * blockBranchNumber Θ)) := by rw [← pow_mul, mul_comm]

/-- **Marvin target parameter specialization for 4 rounds (`main.tex:294-300`)**:
for any alternating-round cipher satisfying the Wide Trail hypotheses with `B_θ = 8`,
`blockBranchNumber Θ = 5`, `maxDiffProb S ≤ 2⁻²`, and `maxLinearCorr S ≤ 2⁻¹`, every
nontrivial 4-round trail activates at least `40` S-boxes, with differential characteristic
probability `≤ 2⁻⁸⁰` and linear correlation magnitude `≤ 2⁻⁴⁰`. -/
theorem wideTrail_fourRound_marvin_params {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Bijective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → 8 ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {Θ : XLSState b s l → XLSState b s l} (hΘ_zero : Θ 0 = 0)
    (hΘ_bn : 5 ≤ blockBranchNumber Θ)
    (hdiff : maxDiffProb S ≤ (2 : ℝ) ^ (-2 : ℤ))
    (hlin : maxLinearCorr S ≤ (2 : ℝ) ^ (-1 : ℤ))
    (Td : DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ)
    (Tl : LinearTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ) :
    40 ≤ Td.activeSBoxes ∧
      Td.charProb ≤ (2 : ℝ) ^ (-80 : ℤ) ∧
      40 ≤ Tl.activeSBoxes ∧
      Tl.charCorr ≤ (2 : ℝ) ^ (-40 : ℤ) := by
  have hd_act : 40 ≤ Td.activeSBoxes := by
    have h := wideTrail_fourRound_diff_active_sboxes_ge hS.injective hθ_zero hθ_bn Td
    have hm : 8 * 5 ≤ 8 * blockBranchNumber Θ := Nat.mul_le_mul_left 8 hΘ_bn
    omega
  have hl_act : 40 ≤ Tl.activeSBoxes := by
    have h := wideTrail_fourRound_linear_active_sboxes_ge hS hθ_zero hθ_bn hΘ_zero Tl
    have hm : 8 * 5 ≤ 8 * blockBranchNumber Θ := Nat.mul_le_mul_left 8 hΘ_bn
    omega
  refine ⟨hd_act, ?_, hl_act, ?_⟩
  · calc
      Td.charProb ≤ (maxDiffProb S) ^ Td.activeSBoxes :=
        Td.charProb_le_pow_activeSBoxes hS.injective
      _ ≤ (maxDiffProb S) ^ 40 :=
        pow_le_pow_of_le_one (maxDiffProb_nonneg S) (maxDiffProb_le_one S) hd_act
      _ ≤ ((2 : ℝ) ^ (-2 : ℤ)) ^ (40 : ℕ) :=
        pow_le_pow_left₀ (maxDiffProb_nonneg S) hdiff 40
      _ = (2 : ℝ) ^ (-80 : ℤ) := by norm_num
  · calc
      Tl.charCorr ≤ (maxLinearCorr S) ^ Tl.activeSBoxes :=
        Tl.charCorr_le_pow_activeSBoxes hS
      _ ≤ (maxLinearCorr S) ^ 40 :=
        pow_le_pow_of_le_one (maxLinearCorr_nonneg S) (maxLinearCorr_le_one S) hl_act
      _ ≤ ((2 : ℝ) ^ (-1 : ℤ)) ^ (40 : ℕ) :=
        pow_le_pow_left₀ (maxLinearCorr_nonneg S) hlin 40
      _ = (2 : ℝ) ^ (-40 : ℤ) := by norm_num

/-- **Marvin target parameter specialization for 28 rounds (`main.tex:302`)**:
7 consecutive four-round super-trails under the Wide Trail hypotheses (`B_θ = 8`,
`blockBranchNumber Θ = 5`, `maxDiffProb S ≤ 2⁻²`) activate at least `280` S-boxes and have
differential characteristic probability at most `2⁻⁵⁶⁰`. -/
theorem wideTrail_28Round_marvin_params {b s l : ℕ}
    {S : (Fin s → ZMod 2) → (Fin s → ZMod 2)} (hS : Function.Injective S)
    {θ_blk : LSState s l → LSState s l}
    (hθ_zero : ∀ B : LSState s l, θ_blk B = 0 ↔ B = 0)
    (hθ_bn : ∀ B : LSState s l, B ≠ 0 → 8 ≤ lsBundleWeight B + lsBundleWeight (θ_blk B))
    {Θ : XLSState b s l → XLSState b s l}
    (hΘ_bn : 5 ≤ blockBranchNumber Θ)
    (hdiff : maxDiffProb S ≤ (2 : ℝ) ^ (-2 : ℤ))
    (Ts : Fin 7 → DiffTrail4 S (fun X blk ↦ θ_blk (X blk)) Θ) :
    280 ≤ (∑ i : Fin 7, (Ts i).activeSBoxes) ∧
      (∏ i : Fin 7, (Ts i).charProb) ≤ (2 : ℝ) ^ (-560 : ℤ) := by
  have hm := wideTrail_multiFourRound_diffProb_le hS hθ_zero hθ_bn Ts
  have h280 : 280 ≤ 7 * (8 * blockBranchNumber Θ) := by
    have h1 : 8 * 5 ≤ 8 * blockBranchNumber Θ := Nat.mul_le_mul_left 8 hΘ_bn
    omega
  refine ⟨le_trans h280 hm.1, ?_⟩
  calc
    ∏ i : Fin 7, (Ts i).charProb
      ≤ (maxDiffProb S) ^ (7 * (8 * blockBranchNumber Θ)) := hm.2
    _ ≤ (maxDiffProb S) ^ 280 :=
      pow_le_pow_of_le_one (maxDiffProb_nonneg S) (maxDiffProb_le_one S) h280
    _ ≤ ((2 : ℝ) ^ (-2 : ℤ)) ^ (280 : ℕ) :=
      pow_le_pow_left₀ (maxDiffProb_nonneg S) hdiff 280
    _ = (2 : ℝ) ^ (-560 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num

end Papers.arxiv_1806_07051
