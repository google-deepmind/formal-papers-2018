module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06214.PowerLawMonomials
public import Papers.arxiv_1812_06214.ReactionNetworks

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Mass-Action Systems, Dynamical Equivalence, Steady States, and Virtual Sources

This module formalizes Euclidean mass-action kinetic systems, dynamical equivalence, stoichiometric
versus kinetic subspaces, positive/detailed-balanced/complex-balanced steady states, and virtual
source complexes from Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient Characterization
of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems* (`arXiv:1812.06214v4`):

1. **Mass-action systems (`MassActionSystem n`)**: weighted Euclidean reaction networks with
   strictly positive edge rates extended by zero outside `network.reactions`, equivalence
   `edgeRatesEquiv`, net rate-weighted reaction vectors `netReactionVector`, ODE vector field
   `vectorField` and its complex-wise sum decompositions, and the planar Lotka–Volterra system.
2. **Dynamical equivalence (`DynamicallyEquiv`)**: agreement of mass-action vector fields on
   `ℝⁿ_{>0}`, equivalence-relation structure, and linear vertex-wise characterizations over
   `V_G ∪ V_{G'}` (`dynamicallyEquiv_iff_forall_union_complexes`) and all `y₀ ∈ ℝⁿ`.
3. **Subspaces and planar benchmarks**: `kineticSubspace ≤ stoichiometricSubspace`, kinetic
   subspace invariance under `DynamicallyEquiv`, the two-species separation benchmark (`fig3MASA`,
   `fig3MASB`) with stoichiometric ranks `1 ≠ 2` and shared kinetic subspace `ℝ · (-1, 1)`, and
   mutually dynamically equivalent square-network realizations on `G`, `G'`, and `G*`.
4. **Steady states and virtual sources**: `IsPositiveSteadyState`, `IsDetailedBalancedSteadyState`,
   `IsComplexBalancedSteadyState`, `IsDetailedBalanced`, `IsComplexBalanced` (with reversibility,
   steady-state sufficiency of complex balance, and planar non-vacuity/separation witnesses), and
   `IsVirtualSource` (`isVirtualSource_fig3MASB`).

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

* `MassActionSystem`, `MassActionSystem.ofEdgeRates`, `MassActionSystem.edgeRate`,
  `MassActionSystem.edgeRatesEquiv`, `MassActionSystem.netReactionVector`,
  `MassActionSystem.vectorField`, `MassActionSystem.lotkaVolterraMAS`
* `MassActionSystem.DynamicallyEquiv`,
  `MassActionSystem.dynamicallyEquiv_iff_forall_union_complexes`,
  `MassActionSystem.dynamicallyEquiv_iff_forall_netReactionVector`
* `MassActionSystem.kineticSubspace`, `MassActionSystem.fig3NetworkA`,
  `MassActionSystem.fig3NetworkB`, `MassActionSystem.fig3MASA`, `MassActionSystem.fig3MASB`,
  `MassActionSystem.dynamicallyEquiv_twoTargetSquare_reversibleCompleteFour`,
  `MassActionSystem.twoTargetSquareMAS`, `MassActionSystem.reversibleCompleteFourMAS`,
  `MassActionSystem.twoTargetWeaklyReversibleMAS`
* `MassActionSystem.IsPositiveSteadyState`, `MassActionSystem.IsDetailedBalancedSteadyState`,
  `MassActionSystem.IsComplexBalancedSteadyState`, `MassActionSystem.IsDetailedBalanced`,
  `MassActionSystem.IsComplexBalanced`, `MassActionSystem.IsVirtualSource`

## Source correspondence (`arXiv:1812.06214v4`)

* Section 2 (Definition 2.4, Eq. (2), Example 2.5): `MassActionSystem`, `ofEdgeRates`,
  `edgeRatesEquiv`, `netReactionVector`, `vectorField`, `lotkaVolterraMAS`,
  `lotkaVolterraMAS_vectorField`.
* Section 2 (Definition 2.6, Eq. (3), Remark Eq. (4)): `DynamicallyEquiv`,
  `dynamicallyEquiv_iff_forall_union_complexes`, `dynamicallyEquiv_iff_forall_netReactionVector`.
* Section 2 (Kinetic subspace remark, Figure 3, Example 2.7):
  `vectorField_mem_stoichiometricSubspace`, `kineticSubspace`, `fig3NetworkA`, `fig3NetworkB`,
  `fig3MASA`, `fig3MASB`, `dynamicallyEquiv_twoTargetSquare_reversibleCompleteFour`,
  `twoTargetSquareMAS`, `reversibleCompleteFourMAS`, `twoTargetWeaklyReversibleMAS`.
* Section 2 (Definition 2.8, Eqs. (5)–(7)) and Section 3 (Lemma 3.5): `IsPositiveSteadyState`,
  `IsDetailedBalancedSteadyState`, `IsComplexBalancedSteadyState`, `IsDetailedBalanced`,
  `IsComplexBalanced`, `isComplexBalancedSteadyState_of_balance`.
* Section 4 (Definition 4.1, Eq. (12)): `IsVirtualSource`,
  `vectorField_eq_sum_of_nonVirtual_sourceComplexes`, `isVirtualSource_fig3MASB`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset ReactionNetwork

/-- A mass-action system `G_k` in `ℝⁿ`, consisting of a Euclidean-embedded reaction network
`G = (V, E)` together with a rate-constant function `rate` that is strictly positive on
`G.reactions` and `0` on all pairs outside `G.reactions`. -/
@[ext]
structure MassActionSystem (n : ℕ) where
  /-- Underlying Euclidean-embedded reaction network `G = (V, E)`. -/
  network : ReactionNetwork n
  /-- Rate constant `rate y y'`, positive on `network.reactions` and zero outside. -/
  rate : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- Every reaction in `network.reactions` has a strictly positive rate constant. -/
  rate_pos : ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ network.reactions → 0 < rate y y'
  /-- Pairs outside `network.reactions` carry rate constant `0`. -/
  rate_eq_zero_of_notMem : ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∉ network.reactions → rate y y' = 0

namespace MassActionSystem

section Basic
variable {n : ℕ}

/-- Every pair of vectors `(y, y')` has a nonnegative rate constant in `M`. -/
theorem rate_nonneg (M : MassActionSystem n) (y y' : Fin n → ℝ) : 0 ≤ M.rate y y' := by
  by_cases h : (y, y') ∈ M.network.reactions
  · exact (M.rate_pos h).le
  · rw [M.rate_eq_zero_of_notMem h]

/-- Looplessness of `M.network` forces every diagonal rate constant `M.rate y y` to vanish. -/
@[simp] theorem rate_self_eq_zero (M : MassActionSystem n) (y : Fin n → ℝ) : M.rate y y = 0 :=
  M.rate_eq_zero_of_notMem (M.network.not_mem_reactions_self y)

/-- A rate constant `M.rate y y'` is strictly positive iff `(y, y') ∈ M.network.reactions`. -/
@[simp, grind =] theorem rate_pos_iff_mem_reactions {M : MassActionSystem n} {y y' : Fin n → ℝ} :
    0 < M.rate y y' ↔ (y, y') ∈ M.network.reactions := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h ↦ M.rate_pos h⟩
  rw [M.rate_eq_zero_of_notMem hnot] at h; exact lt_irrefl 0 h

/-- A rate constant `M.rate y y'` is nonzero iff `(y, y') ∈ M.network.reactions`. -/
theorem rate_ne_zero_iff_mem_reactions {M : MassActionSystem n} {y y' : Fin n → ℝ} :
    M.rate y y' ≠ 0 ↔ (y, y') ∈ M.network.reactions :=
  ⟨fun h ↦ by_contra fun hnot ↦ h (M.rate_eq_zero_of_notMem hnot), fun h ↦ (M.rate_pos h).ne'⟩

/-- Constructs a mass-action system on `G` from strictly positive rate constants indexed by
`G.reactions`, extending by `0` outside `G.reactions`. -/
@[expose] noncomputable def ofEdgeRates (G : ReactionNetwork n)
    (k : G.reactions → {r : ℝ // 0 < r}) : MassActionSystem n where
  network := G
  rate y y' := by classical exact if h : (y, y') ∈ G.reactions then (k ⟨(y, y'), h⟩).1 else 0
  rate_pos y y' h := by classical simp [h, (k ⟨(y, y'), h⟩).2]
  rate_eq_zero_of_notMem y y' h := by classical simp [h]

@[simp] theorem network_ofEdgeRates (G : ReactionNetwork n) (k : G.reactions → {r : ℝ // 0 < r}) :
    (ofEdgeRates G k).network = G := rfl

/-- Evaluating `(ofEdgeRates G k).rate` on an edge `(y, y') ∈ G.reactions` recovers `k`. -/
theorem ofEdgeRates_rate_of_mem (G : ReactionNetwork n) (k : G.reactions → {r : ℝ // 0 < r})
    {y y' : Fin n → ℝ} (h : (y, y') ∈ G.reactions) :
    (ofEdgeRates G k).rate y y' = (k ⟨(y, y'), h⟩).1 := by classical simp [ofEdgeRates, h]

/-- Evaluating `(ofEdgeRates G k).rate` outside `G.reactions` yields `0`. -/
theorem ofEdgeRates_rate_of_notMem (G : ReactionNetwork n) (k : G.reactions → {r : ℝ // 0 < r})
    {y y' : Fin n → ℝ} (h : (y, y') ∉ G.reactions) :
    (ofEdgeRates G k).rate y y' = 0 := by classical simp [ofEdgeRates, h]

/-- Bundles the strictly positive rate constant of `M` on an edge `e : M.network.reactions`. -/
@[expose] def edgeRate (M : MassActionSystem n) (e : M.network.reactions) : {r : ℝ // 0 < r} :=
  ⟨M.rate e.1.1 e.1.2, M.rate_pos e.2⟩
theorem edgeRate_def (M : MassActionSystem n) (e : M.network.reactions) :
    M.edgeRate e = ⟨M.rate e.1.1 e.1.2, M.rate_pos e.2⟩ := rfl
@[simp, grind =] theorem coe_edgeRate (M : MassActionSystem n) (e : M.network.reactions) :
    (M.edgeRate e : ℝ) = M.rate e.1.1 e.1.2 := rfl

/-- Equivalence between mass-action systems with underlying network `G` and assignments of strictly
positive rate constants to the directed edges `G.reactions`. -/
@[expose] noncomputable def edgeRatesEquiv (G : ReactionNetwork n) :
    {M : MassActionSystem n // M.network = G} ≃ (G.reactions → {r : ℝ // 0 < r}) where
  toFun M e := ⟨M.1.rate e.1.1 e.1.2, M.1.rate_pos (by rw [M.2]; exact e.2)⟩
  invFun k := ⟨ofEdgeRates G k, rfl⟩
  left_inv := fun ⟨M, hM⟩ ↦ by
    subst hM; ext1; refine MassActionSystem.ext rfl ?_; ext y y'; dsimp only
    by_cases h : (y, y') ∈ M.network.reactions
    · exact ofEdgeRates_rate_of_mem M.network _ h
    · rw [ofEdgeRates_rate_of_notMem M.network _ h, M.rate_eq_zero_of_notMem h]
  right_inv k := by ext e : 2; exact ofEdgeRates_rate_of_mem G k e.2

@[simp, grind =] theorem edgeRatesEquiv_apply (G : ReactionNetwork n)
    (M : {M : MassActionSystem n // M.network = G}) (e : G.reactions) :
    (edgeRatesEquiv G M e : ℝ) = M.1.rate e.1.1 e.1.2 := rfl
@[simp, grind =] theorem edgeRatesEquiv_symm_apply (G : ReactionNetwork n)
    (k : G.reactions → {r : ℝ // 0 < r}) :
    ((edgeRatesEquiv G).symm k).1 = ofEdgeRates G k := rfl

/-- Net rate-weighted reaction vector `∑_{y ∈ V_G} k_{y₀ → y} (y - y₀)` originating at `y₀`. -/
@[expose]
noncomputable def netReactionVector (M : MassActionSystem n) (y₀ : Fin n → ℝ) : Fin n → ℝ :=
  ∑ y ∈ M.network.complexes, M.rate y₀ y • (y - y₀)
theorem netReactionVector_def (M : MassActionSystem n) (y₀ : Fin n → ℝ) :
    M.netReactionVector y₀ = ∑ y ∈ M.network.complexes, M.rate y₀ y • (y - y₀) := rfl

/-- If `y₀` is not a source complex of `M.network`, its net reaction vector vanishes. -/
theorem netReactionVector_eq_zero_of_not_mem_sourceComplexes {M : MassActionSystem n}
    {y₀ : Fin n → ℝ} (hy₀ : y₀ ∉ M.network.sourceComplexes) : M.netReactionVector y₀ = 0 := by
  rw [netReactionVector_def]
  exact Finset.sum_eq_zero fun y _ ↦ by
    rw [M.rate_eq_zero_of_notMem
      (M.network.not_mem_reactions_left_of_not_mem_sourceComplexes hy₀ y), zero_smul]

/-- If `y₀` is not a complex of `M.network`, its net reaction vector vanishes. -/
theorem netReactionVector_eq_zero_of_not_mem_complexes {M : MassActionSystem n}
    {y₀ : Fin n → ℝ} (hy₀ : y₀ ∉ M.network.complexes) : M.netReactionVector y₀ = 0 :=
  M.netReactionVector_eq_zero_of_not_mem_sourceComplexes fun hsrc ↦
    hy₀ (M.network.sourceComplexes_subset_complexes hsrc)

private lemma netReactionVector_eq_single_of_unique_out {M : MassActionSystem n}
    {y₀ y₁ : Fin n → ℝ} (hmem : (y₀, y₁) ∈ M.network.reactions)
    (huniq : ∀ y, (y₀, y) ∈ M.network.reactions → y = y₁) :
    M.netReactionVector y₀ = M.rate y₀ y₁ • (y₁ - y₀) := by
  rw [netReactionVector_def]
  refine Finset.sum_eq_single y₁ (fun y _ hy ↦ ?_)
    (fun hnot ↦ (hnot (M.network.snd_mem_complexes hmem)).elim)
  rw [M.rate_eq_zero_of_notMem (fun h ↦ hy (huniq y h)), zero_smul]

/-- The mass-action ODE vector field
`f(x) = ∑_{(y, y') ∈ E_G} k_{y → y'} x^y (y' - y)` associated to `M`. -/
@[expose] noncomputable def vectorField (M : MassActionSystem n) (x : Fin n → ℝ) : Fin n → ℝ :=
  ∑ e ∈ M.network.reactions, (M.rate e.1 e.2 * monomialEval x e.1) • (e.2 - e.1)
theorem vectorField_def (M : MassActionSystem n) (x : Fin n → ℝ) :
    M.vectorField x =
      ∑ e ∈ M.network.reactions, (M.rate e.1 e.2 * monomialEval x e.1) • (e.2 - e.1) := rfl

/-- Groups `M.vectorField x` by source complex over `M.network.complexes` as
`∑_{y₀ ∈ V_G} x^{y₀} • netReactionVector M y₀`. -/
theorem vectorField_eq_sum_complexes (M : MassActionSystem n) (x : Fin n → ℝ) :
    M.vectorField x =
      ∑ y₀ ∈ M.network.complexes, monomialEval x y₀ • M.netReactionVector y₀ := by
  rw [vectorField_def]
  have hsub : M.network.reactions ⊆ M.network.complexes ×ˢ M.network.complexes :=
    fun e he ↦ Finset.mem_product.mpr (M.network.reactions_subset he)
  rw [Finset.sum_subset hsub fun e _ he ↦ by
    rw [M.rate_eq_zero_of_notMem he, zero_mul, zero_smul], Finset.sum_product]
  refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [netReactionVector_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm, mul_smul]

/-- Expresses `M.vectorField x` as `∑_{y₀ ∈ S} x^{y₀} • netReactionVector M y₀` over any finite
set `S` containing `M.network.sourceComplexes`. -/
theorem vectorField_eq_sum_of_sourceComplexes_subset (M : MassActionSystem n) (x : Fin n → ℝ)
    {S : Finset (Fin n → ℝ)} (hS : M.network.sourceComplexes ⊆ S) :
    M.vectorField x = ∑ y₀ ∈ S, monomialEval x y₀ • M.netReactionVector y₀ := by
  rw [vectorField_eq_sum_complexes,
    ← Finset.sum_subset M.network.sourceComplexes_subset_complexes fun y₀ _ hy₀ ↦ by
      rw [M.netReactionVector_eq_zero_of_not_mem_sourceComplexes hy₀, smul_zero],
    Finset.sum_subset hS fun y₀ _ hy₀ ↦ by
      rw [M.netReactionVector_eq_zero_of_not_mem_sourceComplexes hy₀, smul_zero]]

end Basic

/-! ### Lotka–Volterra mass-action system -/

section LotkaVolterra

/-- The planar Lotka–Volterra mass-action system on `lotkaVolterraNetwork` with strictly positive
rate constants `k₁` on `(1, 0) → (2, 0)`, `k₂` on `(1, 1) → (0, 2)`, and `k₃` on `(0, 1) → (0, 0)`.
-/
@[expose] noncomputable def lotkaVolterraMAS (k₁ k₂ k₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) : MassActionSystem 2 where
  network := lotkaVolterraNetwork
  rate y y' := by
    classical exact
      if (y, y') = (![1, 0], ![2, 0]) then k₁ else if (y, y') = (![1, 1], ![0, 2]) then k₂
      else if (y, y') = (![0, 1], ![0, 0]) then k₃ else 0
  rate_pos y y' h := by
    classical
    rcases (mem_reactions_lotkaVolterraNetwork (y, y')).mp h with he | he | he <;>
      simp [he, hk₁, hk₂, hk₃]
  rate_eq_zero_of_notMem y y' h := by
    classical rw [mem_reactions_lotkaVolterraNetwork] at h; push Not at h
    rcases h with ⟨h₁, h₂, h₃⟩; simp [h₁, h₂, h₃]
@[simp] theorem network_lotkaVolterraMAS (k₁ k₂ k₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    (lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃).network = lotkaVolterraNetwork := rfl

/-- Explicit Lotka–Volterra predator–prey ODE vector field on `ℝ²_{>0}`:
`f(x₁, x₂) = (k₁ x₁ - k₂ x₁ x₂, k₂ x₁ x₂ - k₃ x₂)`. -/
theorem lotkaVolterraMAS_vectorField (k₁ k₂ k₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) {x : Fin 2 → ℝ} (hx : IsPositiveVec x) :
    (lotkaVolterraMAS k₁ k₂ k₃ hk₁ hk₂ hk₃).vectorField x =
      ![k₁ * x 0 - k₂ * x 0 * x 1, k₂ * x 0 * x 1 - k₃ * x 1] := by
  classical
  have hreact : lotkaVolterraNetwork.reactions =
      {(![1, 0], ![2, 0]), (![1, 1], ![0, 2]), (![0, 1], ![0, 0])} := by ext e; simp
  have hm₁ : monomialEval x ![1, 0] = x 0 := by rw [monomialEval_fin_two]; simp
  have hm₃ : monomialEval x ![0, 1] = x 1 := by rw [monomialEval_fin_two]; simp
  have hm₂ : monomialEval x ![1, 1] = x 0 * x 1 := by
    have hsum : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> norm_num
    rw [hsum, monomialEval_add_right hx, hm₁, hm₃]
  rw [vectorField_def, network_lotkaVolterraMAS, hreact]
  repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  rw [Finset.sum_singleton, hm₁, hm₂, hm₃]; ext i; fin_cases i <;> simp [lotkaVolterraMAS] <;> ring

end LotkaVolterra

/-! ### Dynamical equivalence and vertex-wise linear characterization -/

section DynamicalEquivalence
variable {n : ℕ}

/-- Two mass-action systems `M` and `M'` in `ℝⁿ` are dynamically equivalent if their associated ODE
vector fields agree at every concentration vector in the strictly positive orthant `ℝⁿ_{>0}`. -/
@[expose] def DynamicallyEquiv (M M' : MassActionSystem n) : Prop :=
  ∀ x : Fin n → ℝ, IsPositiveVec x → M.vectorField x = M'.vectorField x
theorem dynamicallyEquiv_def (M M' : MassActionSystem n) :
    M.DynamicallyEquiv M' ↔
      ∀ x : Fin n → ℝ, IsPositiveVec x → M.vectorField x = M'.vectorField x := Iff.rfl

/-- Dynamical equivalence of mass-action systems is reflexive. -/
@[refl] theorem dynamicallyEquiv_refl (M : MassActionSystem n) : M.DynamicallyEquiv M :=
  fun _ _ ↦ rfl

/-- Dynamical equivalence of mass-action systems is symmetric. -/
@[symm] theorem DynamicallyEquiv.symm {M M' : MassActionSystem n} (h : M.DynamicallyEquiv M') :
    M'.DynamicallyEquiv M := fun x hx ↦ (h x hx).symm

/-- Dynamical equivalence of mass-action systems is transitive. -/
@[trans] theorem DynamicallyEquiv.trans {M M' M'' : MassActionSystem n}
    (h₁ : M.DynamicallyEquiv M') (h₂ : M'.DynamicallyEquiv M'') : M.DynamicallyEquiv M'' :=
  fun x hx ↦ (h₁ x hx).trans (h₂ x hx)

/-- `DynamicallyEquiv` is an equivalence relation on `MassActionSystem n`. -/
theorem equivalence_dynamicallyEquiv (n : ℕ) : Equivalence (DynamicallyEquiv (n := n)) :=
  ⟨dynamicallyEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Necessary and sufficient linear condition for dynamical equivalence: two mass-action systems
`M` and `M'` are dynamically equivalent if and only if their net rate-weighted reaction vectors
agree at every complex `y₀ ∈ V_G ∪ V_{G'}`. -/
theorem dynamicallyEquiv_iff_forall_union_complexes {M M' : MassActionSystem n} :
    M.DynamicallyEquiv M' ↔
      ∀ y₀ : Fin n → ℝ, y₀ ∈ M.network.complexes ∨ y₀ ∈ M'.network.complexes →
        M.netReactionVector y₀ = M'.netReactionVector y₀ := by
  classical
  let S : Finset (Fin n → ℝ) := M.network.complexes ∪ M'.network.complexes
  have hSM : M.network.sourceComplexes ⊆ S :=
    M.network.sourceComplexes_subset_complexes.trans Finset.subset_union_left
  have hSM' : M'.network.sourceComplexes ⊆ S :=
    M'.network.sourceComplexes_subset_complexes.trans Finset.subset_union_right
  rw [dynamicallyEquiv_def]
  simp_rw [M.vectorField_eq_sum_of_sourceComplexes_subset _ hSM,
    M'.vectorField_eq_sum_of_sourceComplexes_subset _ hSM',
    sum_monomialEval_smul_eq_iff, S, Finset.mem_union]

/-- Two mass-action systems `M` and `M'` are dynamically equivalent if and only if
`M.netReactionVector y₀ = M'.netReactionVector y₀` for every vector `y₀ ∈ ℝⁿ`. -/
theorem dynamicallyEquiv_iff_forall_netReactionVector {M M' : MassActionSystem n} :
    M.DynamicallyEquiv M' ↔ ∀ y₀ : Fin n → ℝ, M.netReactionVector y₀ = M'.netReactionVector y₀ := by
  rw [dynamicallyEquiv_iff_forall_union_complexes]
  refine ⟨fun h y₀ ↦ ?_, fun h y₀ _ ↦ h y₀⟩
  by_cases hy₀ : y₀ ∈ M.network.complexes ∨ y₀ ∈ M'.network.complexes
  · exact h y₀ hy₀
  · push Not at hy₀
    rw [M.netReactionVector_eq_zero_of_not_mem_complexes hy₀.1,
      M'.netReactionVector_eq_zero_of_not_mem_complexes hy₀.2]

end DynamicalEquivalence

/-! ### Stoichiometric versus kinetic subspaces and planar separation benchmark -/

section SubspacesAndFig3
variable {n : ℕ}

/-- At every state `x ∈ ℝⁿ`, `M.vectorField x` belongs to `M.network.stoichiometricSubspace`. -/
theorem vectorField_mem_stoichiometricSubspace (M : MassActionSystem n) (x : Fin n → ℝ) :
    M.vectorField x ∈ M.network.stoichiometricSubspace := by
  rw [vectorField_def]
  exact Submodule.sum_mem _ fun e he ↦
    Submodule.smul_mem _ _ (M.network.sub_mem_stoichiometricSubspace_of_mem_reactions he)

/-- The kinetic subspace of a mass-action system `M`, defined as the `ℝ`-linear span of
`{M.vectorField x | x ∈ ℝⁿ_{>0}}`. -/
@[expose] def kineticSubspace (M : MassActionSystem n) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ x : Fin n → ℝ, IsPositiveVec x ∧ M.vectorField x = v}
theorem kineticSubspace_def (M : MassActionSystem n) :
    M.kineticSubspace =
      Submodule.span ℝ {v | ∃ x : Fin n → ℝ, IsPositiveVec x ∧ M.vectorField x = v} := rfl

/-- For any strictly positive vector `x`, `M.vectorField x` belongs to `M.kineticSubspace`. -/
theorem vectorField_mem_kineticSubspace {M : MassActionSystem n} {x : Fin n → ℝ}
    (hx : IsPositiveVec x) : M.vectorField x ∈ M.kineticSubspace :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The kinetic subspace of `M` is contained in `M.network.stoichiometricSubspace`. -/
theorem kineticSubspace_le_stoichiometricSubspace (M : MassActionSystem n) :
    M.kineticSubspace ≤ M.network.stoichiometricSubspace := by
  rw [kineticSubspace_def, Submodule.span_le]; rintro _ ⟨x, _, rfl⟩
  exact M.vectorField_mem_stoichiometricSubspace x

/-- Dynamically equivalent mass-action systems have identical kinetic subspaces. -/
theorem DynamicallyEquiv.kineticSubspace_eq {M M' : MassActionSystem n}
    (h : M.DynamicallyEquiv M') : M.kineticSubspace = M'.kineticSubspace := by
  rw [kineticSubspace_def, kineticSubspace_def]; congr 1; ext v
  exact ⟨fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, (h x hx).symm.trans hv⟩,
    fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, (h x hx).trans hv⟩⟩

/-- Single-reaction planar network `2X → X + Y` with complexes `(2, 0)` and `(1, 1)`. -/
@[expose] noncomputable def fig3NetworkA : ReactionNetwork 2 := by
  classical exact
    { complexes := {![2, 0], ![1, 1]}
      reactions := {(![2, 0], ![1, 1])}
      reactions_subset := fun _ he ↦ by rw [Finset.mem_singleton] at he; subst he; simp
      loopless := fun _ hy ↦ by
        rw [Finset.mem_singleton, Prod.mk.injEq] at hy; rcases hy with ⟨rfl, h⟩; norm_num at h }
@[simp] theorem mem_complexes_fig3NetworkA (y : Fin 2 → ℝ) :
    y ∈ fig3NetworkA.complexes ↔ y = ![2, 0] ∨ y = ![1, 1] := by classical simp [fig3NetworkA]
@[simp] theorem mem_reactions_fig3NetworkA (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ fig3NetworkA.reactions ↔ e = (![2, 0], ![1, 1]) := by classical simp [fig3NetworkA]

/-- Three-reaction planar network adding the balanced pair `0 ← Y → 2Y` (`(0, 1) → (0, 0)` and
`(0, 1) → (0, 2)`) to `2X → X + Y`. -/
@[expose] noncomputable def fig3NetworkB : ReactionNetwork 2 := by
  classical exact
    { complexes := {![2, 0], ![1, 1], ![0, 1], ![0, 0], ![0, 2]}
      reactions := {(![2, 0], ![1, 1]), (![0, 1], ![0, 0]), (![0, 1], ![0, 2])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> norm_num at h }
@[simp] theorem mem_complexes_fig3NetworkB (y : Fin 2 → ℝ) :
    y ∈ fig3NetworkB.complexes ↔
      y = ![2, 0] ∨ y = ![1, 1] ∨ y = ![0, 1] ∨ y = ![0, 0] ∨ y = ![0, 2] := by
  classical simp [fig3NetworkB]
@[simp] theorem mem_reactions_fig3NetworkB (e : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    e ∈ fig3NetworkB.reactions ↔
      e = (![2, 0], ![1, 1]) ∨ e = (![0, 1], ![0, 0]) ∨ e = (![0, 1], ![0, 2]) := by
  classical simp [fig3NetworkB]

/-- Mass-action system on `fig3NetworkA` assigning rate constant `k > 0` to `(2, 0) → (1, 1)`. -/
@[expose] noncomputable def fig3MASA (k : ℝ) (hk : 0 < k) : MassActionSystem 2 where
  network := fig3NetworkA
  rate y y' := by classical exact if (y, y') = (![2, 0], ![1, 1]) then k else 0
  rate_pos y y' h := by classical rw [mem_reactions_fig3NetworkA] at h; simp [h, hk]
  rate_eq_zero_of_notMem y y' h := by classical rw [mem_reactions_fig3NetworkA] at h; simp [h]
@[simp] theorem network_fig3MASA (k : ℝ) (hk : 0 < k) : (fig3MASA k hk).network = fig3NetworkA :=
  rfl

/-- Mass-action system on `fig3NetworkB` assigning rate `k > 0` to `(2, 0) → (1, 1)` and equal
rates `k' > 0` to `(0, 1) → (0, 0)` and `(0, 1) → (0, 2)`. -/
@[expose]
noncomputable def fig3MASB (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') : MassActionSystem 2 where
  network := fig3NetworkB
  rate y y' := by
    classical exact
      if (y, y') = (![2, 0], ![1, 1]) then k
      else if (y, y') = (![0, 1], ![0, 0]) ∨ (y, y') = (![0, 1], ![0, 2]) then k' else 0
  rate_pos y y' h := by
    classical
    rcases (mem_reactions_fig3NetworkB (y, y')).mp h with he | he | he <;> simp [he, hk, hk']
  rate_eq_zero_of_notMem y y' h := by
    classical rw [mem_reactions_fig3NetworkB] at h; push Not at h
    rcases h with ⟨h₁, h₂, h₃⟩; simp [h₁, h₂, h₃]
@[simp] theorem network_fig3MASB (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    (fig3MASB k k' hk hk').network = fig3NetworkB := rfl

private lemma fig3MASA_vectorField_eq (k : ℝ) (hk : 0 < k) (x : Fin 2 → ℝ) :
    (fig3MASA k hk).vectorField x = (k * monomialEval x ![2, 0]) • ![-1, 1] := by
  classical
  have hreact : fig3NetworkA.reactions = {(![2, 0], ![1, 1])} := by ext e; simp
  have hsub : (![1, 1] : Fin 2 → ℝ) - ![2, 0] = ![-1, 1] := by ext i; fin_cases i <;> norm_num
  rw [vectorField_def, network_fig3MASA, hreact, Finset.sum_singleton, hsub]; simp [fig3MASA]

private lemma fig3MASB_netReactionVector_zero_one (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    (fig3MASB k k' hk hk').netReactionVector ![0, 1] = 0 := by
  classical
  have hcomp : fig3NetworkB.complexes = {![2, 0], ![1, 1], ![0, 1], ![0, 0], ![0, 2]} := by
    ext y; simp
  rw [netReactionVector_def, network_fig3MASB, hcomp]
  repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  rw [Finset.sum_singleton]; ext i; fin_cases i
  · simp [fig3MASB]
  · simp [fig3MASB]; ring

/-- `fig3MASA k hk` and `fig3MASB k k' hk hk'` are dynamically equivalent because the balanced
reactions `(0, 1) → (0, 0)` and `(0, 1) → (0, 2)` cancel at `(0, 1)`. -/
theorem dynamicallyEquiv_fig3MASA_fig3MASB (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    (fig3MASA k hk).DynamicallyEquiv (fig3MASB k k' hk hk') := by
  rw [dynamicallyEquiv_iff_forall_union_complexes]; intro y₀ hy₀
  have hunion : y₀ = ![2, 0] ∨ y₀ = ![1, 1] ∨ y₀ = ![0, 1] ∨ y₀ = ![0, 0] ∨ y₀ = ![0, 2] := by
    rcases hy₀ with hA | hB
    · rcases (mem_complexes_fig3NetworkA y₀).mp hA with rfl | rfl <;> simp
    · exact (mem_complexes_fig3NetworkB y₀).mp hB
  rcases hunion with rfl | rfl | rfl | (rfl | rfl)
  · rw [netReactionVector_eq_single_of_unique_out (y₁ := ![1, 1]) (by simp) (by simp),
      netReactionVector_eq_single_of_unique_out (y₁ := ![1, 1]) (by simp) (fun y hy ↦ by
        rcases (mem_reactions_fig3NetworkB _).mp hy with h | h | h <;> norm_num at h; exact h)]
    simp [fig3MASA, fig3MASB]
  · rw [(fig3MASA k hk).netReactionVector_eq_zero_of_not_mem_sourceComplexes
        (by norm_num [mem_sourceComplexes, mem_reactions_fig3NetworkA]),
      (fig3MASB k k' hk hk').netReactionVector_eq_zero_of_not_mem_sourceComplexes
        (by norm_num [mem_sourceComplexes, mem_reactions_fig3NetworkB])]
  · rw [(fig3MASA k hk).netReactionVector_eq_zero_of_not_mem_complexes
        (by norm_num [mem_complexes_fig3NetworkA]), fig3MASB_netReactionVector_zero_one]
  all_goals
    rw [(fig3MASA k hk).netReactionVector_eq_zero_of_not_mem_complexes
        (by norm_num [mem_complexes_fig3NetworkA]),
      (fig3MASB k k' hk hk').netReactionVector_eq_zero_of_not_mem_sourceComplexes
        (by norm_num [mem_sourceComplexes, mem_reactions_fig3NetworkB])]

/-- The kinetic subspace of `fig3MASA k hk` is the `1`-dimensional line `ℝ · (-1, 1)`. -/
theorem kineticSubspace_fig3MASA (k : ℝ) (hk : 0 < k) :
    (fig3MASA k hk).kineticSubspace = Submodule.span ℝ {![-1, 1]} := by
  refine le_antisymm ?_ ?_
  · rw [kineticSubspace_def, Submodule.span_le]; rintro _ ⟨x, _, rfl⟩; rw [fig3MASA_vectorField_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hmem := (fig3MASA k hk).vectorField_mem_kineticSubspace (x := 1) isPositiveVec_one
    rw [fig3MASA_vectorField_eq, monomialEval_one_left, mul_one] at hmem
    have h1 := (fig3MASA k hk).kineticSubspace.smul_mem k⁻¹ hmem
    rwa [inv_smul_smul₀ hk.ne'] at h1

/-- The kinetic subspace of `fig3MASB k k' hk hk'` also equals `ℝ · (-1, 1)`. -/
theorem kineticSubspace_fig3MASB (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    (fig3MASB k k' hk hk').kineticSubspace = Submodule.span ℝ {![-1, 1]} := by
  rw [← (dynamicallyEquiv_fig3MASA_fig3MASB k k' hk hk').kineticSubspace_eq,
    kineticSubspace_fig3MASA]

/-- The stoichiometric subspace of `fig3NetworkA` equals `ℝ · (-1, 1)`. -/
theorem stoichiometricSubspace_fig3NetworkA :
    fig3NetworkA.stoichiometricSubspace = Submodule.span ℝ {![-1, 1]} := by
  rw [stoichiometricSubspace_def]; congr 1; ext v
  simp only [mem_reactions_fig3NetworkA, exists_eq_left, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hsub : (![1, 1] : Fin 2 → ℝ) - ![2, 0] = ![-1, 1] := by ext i; fin_cases i <;> norm_num
  rw [hsub]; exact eq_comm

/-- The stoichiometric rank of `fig3NetworkA` is `1`. -/
theorem stoichiometricRank_fig3NetworkA : fig3NetworkA.stoichiometricRank = 1 := by
  rw [stoichiometricRank_def, stoichiometricSubspace_fig3NetworkA]
  exact finrank_span_singleton fun h ↦ by have h0 := congr_fun h 0; norm_num at h0

/-- The stoichiometric subspace of `fig3NetworkB` is all of `ℝ²`. -/
theorem stoichiometricSubspace_fig3NetworkB : fig3NetworkB.stoichiometricSubspace = ⊤ := by
  rw [eq_top_iff]; intro v _
  have h₁ : (![-1, 1] : Fin 2 → ℝ) ∈ fig3NetworkB.stoichiometricSubspace := by
    have hm := fig3NetworkB.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := ![2, 0]) (y' := ![1, 1]) (by simp)
    have heq : (![1, 1] : Fin 2 → ℝ) - ![2, 0] = ![-1, 1] := by ext i; fin_cases i <;> norm_num
    exact heq ▸ hm
  have h₂ : (![0, 1] : Fin 2 → ℝ) ∈ fig3NetworkB.stoichiometricSubspace := by
    have hm := fig3NetworkB.sub_mem_stoichiometricSubspace_of_mem_reactions
      (y := ![0, 1]) (y' := ![0, 2]) (by simp)
    have heq : (![0, 2] : Fin 2 → ℝ) - ![0, 1] = ![0, 1] := by ext i; fin_cases i <;> norm_num
    exact heq ▸ hm
  have hv : v = (-v 0) • (![-1, 1] : Fin 2 → ℝ) + (v 0 + v 1) • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv]; exact fig3NetworkB.stoichiometricSubspace.add_mem
    (fig3NetworkB.stoichiometricSubspace.smul_mem _ h₁)
    (fig3NetworkB.stoichiometricSubspace.smul_mem _ h₂)

/-- The stoichiometric rank of `fig3NetworkB` is `2`. -/
theorem stoichiometricRank_fig3NetworkB : fig3NetworkB.stoichiometricRank = 2 :=
  stoichiometricRank_eq_of_stoichiometricSubspace_eq_top stoichiometricSubspace_fig3NetworkB

/-- Although `fig3MASA` and `fig3MASB` are dynamically equivalent, their underlying networks have
distinct stoichiometric subspaces (`1`-dimensional versus `2`-dimensional). -/
theorem stoichiometricSubspace_fig3NetworkA_ne_fig3NetworkB :
    fig3NetworkA.stoichiometricSubspace ≠ fig3NetworkB.stoichiometricSubspace := fun h ↦ by
  have hr : fig3NetworkA.stoichiometricRank = fig3NetworkB.stoichiometricRank := by
    rw [stoichiometricRank_def, stoichiometricRank_def, h]
  rw [stoichiometricRank_fig3NetworkA, stoichiometricRank_fig3NetworkB] at hr; norm_num at hr

end SubspacesAndFig3

/-! ### Square-network realizations on `G`, `G'`, and `G*` -/

section ThreeSquareSystems

private lemma sum_complexes_four {A : Type*} [AddCommMonoid A] (f : (Fin 2 → ℝ) → A) :
    ∑ y ∈ reversibleCompleteFourNetwork.complexes, f y =
      f sqY1 + f sqY2 + f sqY3 + f sqY4 := by
  classical
  have hset : reversibleCompleteFourNetwork.complexes = {sqY1, sqY2, sqY3, sqY4} := by ext y; simp
  rw [hset]
  repeat rw [Finset.sum_insert (by
    norm_num [Finset.mem_insert, Finset.mem_singleton, sqY1_def, sqY2_def, sqY3_def, sqY4_def])]
  rw [Finset.sum_singleton]; abel

private lemma sum_complexes_six {A : Type*} [AddCommMonoid A] {G : ReactionNetwork 2}
    (hG : ∀ y, y ∈ G.complexes ↔
      y = sqY1 ∨ y = sqY2 ∨ y = sqY3 ∨ y = sqY4 ∨ y = sqY5 ∨ y = sqY6)
    (f : (Fin 2 → ℝ) → A) :
    ∑ y ∈ G.complexes, f y =
      f sqY1 + f sqY2 + f sqY3 + f sqY4 + f sqY5 + f sqY6 := by
  classical
  have hset : G.complexes = {sqY1, sqY2, sqY3, sqY4, sqY5, sqY6} := by ext y; simp [hG]
  rw [hset]
  repeat rw [Finset.sum_insert (by
    norm_num [Finset.mem_insert, Finset.mem_singleton,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])]
  rw [Finset.sum_singleton]; abel

private lemma unique_out_twoTargetSquare {y₀ y₁ y : Fin 2 → ℝ}
    (h₀ : (y₀ = sqY1 ∨ y₀ = sqY2) ∧ y₁ = sqY5 ∨ (y₀ = sqY3 ∨ y₀ = sqY4) ∧ y₁ = sqY6)
    (hy : (y₀, y) ∈ twoTargetSquareNetwork.reactions) : y = y₁ := by
  rcases h₀ with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    (rcases (mem_reactions_twoTargetSquareNetwork _).mp hy with h | h | h | h <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def] at h; exact h)

/-- Any mass-action systems `M` on `twoTargetSquareNetwork` (`G`) and `M'` on
`reversibleCompleteFourNetwork` (`G'`) whose rate constants satisfy the four corner vector
decomposition equations are dynamically equivalent. -/
theorem dynamicallyEquiv_twoTargetSquare_reversibleCompleteFour {M M' : MassActionSystem 2}
    (hM : M.network = twoTargetSquareNetwork) (hM' : M'.network = reversibleCompleteFourNetwork)
    (h₁ : M.rate sqY1 sqY5 • (![1, 1] : Fin 2 → ℝ) =
      M'.rate sqY1 sqY2 • ![0, 2] + M'.rate sqY1 sqY3 • ![3, 2] + M'.rate sqY1 sqY4 • ![3, 0])
    (h₂ : M.rate sqY2 sqY5 • (![1, -1] : Fin 2 → ℝ) =
      M'.rate sqY2 sqY1 • ![0, -2] + M'.rate sqY2 sqY3 • ![3, 0] + M'.rate sqY2 sqY4 • ![3, -2])
    (h₃ : M.rate sqY3 sqY6 • (![-1, -1] : Fin 2 → ℝ) =
      M'.rate sqY3 sqY1 • ![-3, -2] + M'.rate sqY3 sqY2 • ![-3, 0] + M'.rate sqY3 sqY4 • ![0, -2])
    (h₄ : M.rate sqY4 sqY6 • (![-1, 1] : Fin 2 → ℝ) =
      M'.rate sqY4 sqY1 • ![-3, 0] + M'.rate sqY4 sqY2 • ![-3, 2] + M'.rate sqY4 sqY3 • ![0, 2]) :
    M.DynamicallyEquiv M' := by
  rw [dynamicallyEquiv_iff_forall_union_complexes]; intro y₀ hy₀
  have hmem : y₀ = sqY1 ∨ y₀ = sqY2 ∨ y₀ = sqY3 ∨ y₀ = sqY4 ∨ y₀ = sqY5 ∨ y₀ = sqY6 := by
    rcases hy₀ with hG | hG'
    · rw [hM] at hG; exact (mem_complexes_twoTargetSquareNetwork y₀).mp hG
    · rw [hM'] at hG'
      rcases (mem_complexes_reversibleCompleteFourNetwork y₀).mp hG' with
        rfl | rfl | rfl | rfl <;> simp
  rcases hmem with rfl | rfl | rfl | rfl | (rfl | rfl)
  · rw [netReactionVector_eq_single_of_unique_out (y₁ := sqY5) (by rw [hM]; simp)
        (fun _ hy ↦ unique_out_twoTargetSquare (by simp) (hM ▸ hy)),
      netReactionVector_def, hM', sum_complexes_four, M'.rate_self_eq_zero, zero_smul, zero_add]
    ext i; have hi := congr_fun h₁ i; fin_cases i <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def] at hi ⊢ <;> linarith
  · rw [netReactionVector_eq_single_of_unique_out (y₁ := sqY5) (by rw [hM]; simp)
        (fun _ hy ↦ unique_out_twoTargetSquare (by simp) (hM ▸ hy)),
      netReactionVector_def, hM', sum_complexes_four, M'.rate_self_eq_zero, zero_smul, add_zero]
    ext i; have hi := congr_fun h₂ i; fin_cases i <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def] at hi ⊢ <;> linarith
  · rw [netReactionVector_eq_single_of_unique_out (y₁ := sqY6) (by rw [hM]; simp)
        (fun _ hy ↦ unique_out_twoTargetSquare (by simp) (hM ▸ hy)),
      netReactionVector_def, hM', sum_complexes_four, M'.rate_self_eq_zero, zero_smul, add_zero]
    ext i; have hi := congr_fun h₃ i; fin_cases i <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY6_def] at hi ⊢ <;> linarith
  · rw [netReactionVector_eq_single_of_unique_out (y₁ := sqY6) (by rw [hM]; simp)
        (fun _ hy ↦ unique_out_twoTargetSquare (by simp) (hM ▸ hy)),
      netReactionVector_def, hM', sum_complexes_four, M'.rate_self_eq_zero, zero_smul, add_zero]
    ext i; have hi := congr_fun h₄ i; fin_cases i <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY6_def] at hi ⊢ <;> linarith
  all_goals
    rw [M.netReactionVector_eq_zero_of_not_mem_sourceComplexes (by
        rw [hM]; norm_num [mem_sourceComplexes, mem_reactions_twoTargetSquareNetwork,
          sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def]),
      M'.netReactionVector_eq_zero_of_not_mem_complexes (by
        rw [hM']; norm_num [mem_complexes_reversibleCompleteFourNetwork,
          sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])]

/-- Explicit mass-action system on `twoTargetSquareNetwork` (`G`) assigning uniform rate constant
`6` to each of the four reactions `y₁ → y₅`, `y₂ → y₅`, `y₃ → y₆`, and `y₄ → y₆`. -/
@[expose] noncomputable def twoTargetSquareMAS : MassActionSystem 2 where
  network := twoTargetSquareNetwork
  rate y y' := by classical exact if (y, y') ∈ twoTargetSquareNetwork.reactions then 6 else 0
  rate_pos y y' h := by classical simp only [h, ↓reduceIte]; norm_num
  rate_eq_zero_of_notMem y y' h := by classical simp [h]
@[simp] theorem network_twoTargetSquareMAS : twoTargetSquareMAS.network = twoTargetSquareNetwork :=
  rfl

/-- Explicit symmetric mass-action system on `reversibleCompleteFourNetwork` (`G'`) assigning rate
constant `2` to the four vertical edges `y₁ ↔ y₂`, `y₃ ↔ y₄` and rate constant `1` to the eight
horizontal and diagonal edges. -/
@[expose] noncomputable def reversibleCompleteFourMAS : MassActionSystem 2 where
  network := reversibleCompleteFourNetwork
  rate y y' := by
    classical exact
      if (y, y') ∈ reversibleCompleteFourNetwork.reactions then
        if (y, y') = (sqY1, sqY2) ∨ (y, y') = (sqY2, sqY1) ∨
            (y, y') = (sqY3, sqY4) ∨ (y, y') = (sqY4, sqY3) then 2 else 1
      else 0
  rate_pos y y' h := by classical simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  rate_eq_zero_of_notMem y y' h := by classical simp [h]
@[simp] theorem network_reversibleCompleteFourMAS :
    reversibleCompleteFourMAS.network = reversibleCompleteFourNetwork := rfl

/-- Explicit mass-action system on `twoTargetWeaklyReversibleNetwork` (`G*`) with positive integer
rates (`6` on `y₁ ↔ y₅`, `y₂ ↔ y₅`, `y₃ → y₆`, `y₄ → y₆`; `4` on `y₅ → y₆`, `y₆ → y₃`, `y₆ → y₄`;
`2` on `y₅ → y₃`, `y₅ → y₄`; `8` on `y₆ → y₅`) making `y₅` and `y₆` virtual sources. -/
@[expose] noncomputable def twoTargetWeaklyReversibleMAS : MassActionSystem 2 where
  network := twoTargetWeaklyReversibleNetwork
  rate y y' := by
    classical exact
      if (y, y') ∈ twoTargetWeaklyReversibleNetwork.reactions then
        if (y, y') = (sqY1, sqY5) ∨ (y, y') = (sqY2, sqY5) ∨ (y, y') = (sqY3, sqY6) ∨
            (y, y') = (sqY4, sqY6) ∨ (y, y') = (sqY5, sqY1) ∨ (y, y') = (sqY5, sqY2) then 6
        else if (y, y') = (sqY5, sqY6) ∨ (y, y') = (sqY6, sqY3) ∨
            (y, y') = (sqY6, sqY4) then 4
        else if (y, y') = (sqY5, sqY3) ∨ (y, y') = (sqY5, sqY4) then 2 else 8
      else 0
  rate_pos y y' h := by classical simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  rate_eq_zero_of_notMem y y' h := by classical simp [h]
@[simp] theorem network_twoTargetWeaklyReversibleMAS :
    twoTargetWeaklyReversibleMAS.network = twoTargetWeaklyReversibleNetwork := rfl

/-- The explicit systems `twoTargetSquareMAS` on `G` and `reversibleCompleteFourMAS` on `G'` are
dynamically equivalent. -/
theorem dynamicallyEquiv_twoTargetSquareMAS_reversibleCompleteFourMAS :
    twoTargetSquareMAS.DynamicallyEquiv reversibleCompleteFourMAS := by
  refine dynamicallyEquiv_twoTargetSquare_reversibleCompleteFour rfl rfl ?_ ?_ ?_ ?_ <;>
    (ext i; fin_cases i <;>
      norm_num [twoTargetSquareMAS, reversibleCompleteFourMAS,
        sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])

/-- The explicit systems `twoTargetSquareMAS` on `G` and `twoTargetWeaklyReversibleMAS` on `G*`
are dynamically equivalent. -/
theorem dynamicallyEquiv_twoTargetSquareMAS_twoTargetWeaklyReversibleMAS :
    twoTargetSquareMAS.DynamicallyEquiv twoTargetWeaklyReversibleMAS := by
  rw [dynamicallyEquiv_iff_forall_union_complexes]; intro y₀ hy₀
  have hmem : y₀ = sqY1 ∨ y₀ = sqY2 ∨ y₀ = sqY3 ∨ y₀ = sqY4 ∨ y₀ = sqY5 ∨ y₀ = sqY6 := by
    rcases hy₀ with hG | hGs
    · exact (mem_complexes_twoTargetSquareNetwork y₀).mp hG
    · exact (mem_complexes_twoTargetWeaklyReversibleNetwork y₀).mp hGs
  rw [netReactionVector_def, netReactionVector_def, network_twoTargetSquareMAS,
    network_twoTargetWeaklyReversibleMAS, sum_complexes_six mem_complexes_twoTargetSquareNetwork,
    sum_complexes_six mem_complexes_twoTargetWeaklyReversibleNetwork]
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext i; fin_cases i <;>
      norm_num [twoTargetSquareMAS, twoTargetWeaklyReversibleMAS,
        sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])

/-- The explicit systems `reversibleCompleteFourMAS` on `G'` and `twoTargetWeaklyReversibleMAS` on
`G*` are dynamically equivalent. -/
theorem dynamicallyEquiv_reversibleCompleteFourMAS_twoTargetWeaklyReversibleMAS :
    reversibleCompleteFourMAS.DynamicallyEquiv twoTargetWeaklyReversibleMAS :=
  dynamicallyEquiv_twoTargetSquareMAS_reversibleCompleteFourMAS.symm.trans
    dynamicallyEquiv_twoTargetSquareMAS_twoTargetWeaklyReversibleMAS

end ThreeSquareSystems

/-! ### Positive, detailed-balanced, and complex-balanced steady states -/

section SteadyStates
variable {n : ℕ}

/-- A concentration vector `x₀ ∈ ℝⁿ` is a positive steady state of `M` if `x₀ ∈ ℝⁿ_{>0}` and
`M.vectorField x₀ = 0`. -/
@[expose] def IsPositiveSteadyState (M : MassActionSystem n) (x₀ : Fin n → ℝ) : Prop :=
  IsPositiveVec x₀ ∧ M.vectorField x₀ = 0
theorem isPositiveSteadyState_def (M : MassActionSystem n) (x₀ : Fin n → ℝ) :
    M.IsPositiveSteadyState x₀ ↔ IsPositiveVec x₀ ∧ M.vectorField x₀ = 0 := Iff.rfl
@[simp, grind =] theorem isPositiveSteadyState_iff {M : MassActionSystem n} {x₀ : Fin n → ℝ} :
    M.IsPositiveSteadyState x₀ ↔ IsPositiveVec x₀ ∧ M.vectorField x₀ = 0 := Iff.rfl

/-- Dynamically equivalent mass-action systems have identical positive steady states. -/
theorem DynamicallyEquiv.isPositiveSteadyState_iff {M M' : MassActionSystem n}
    (h : M.DynamicallyEquiv M') {x₀ : Fin n → ℝ} :
    M.IsPositiveSteadyState x₀ ↔ M'.IsPositiveSteadyState x₀ := by
  rw [isPositiveSteadyState_def, isPositiveSteadyState_def]
  exact and_congr_right fun hx₀ ↦ by rw [h x₀ hx₀]

/-- A concentration vector `x₀` is a detailed-balanced steady state of `M` if it is a positive
steady state and `k_{y → y'} x₀^y = k_{y' → y} x₀^{y'}` holds across every directed reaction
`(y, y') ∈ M.network.reactions`. -/
@[expose] def IsDetailedBalancedSteadyState (M : MassActionSystem n) (x₀ : Fin n → ℝ) : Prop :=
  M.IsPositiveSteadyState x₀ ∧
    ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ M.network.reactions →
      M.rate y y' * monomialEval x₀ y = M.rate y' y * monomialEval x₀ y'
theorem isDetailedBalancedSteadyState_def (M : MassActionSystem n) (x₀ : Fin n → ℝ) :
    M.IsDetailedBalancedSteadyState x₀ ↔
      M.IsPositiveSteadyState x₀ ∧
        ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ M.network.reactions →
          M.rate y y' * monomialEval x₀ y = M.rate y' y * monomialEval x₀ y' := Iff.rfl

/-- Because rate constants vanish outside `M.network.reactions`, detailed balance on
`M.network.reactions` is equivalent to detailed balance for all pairs `y, y' ∈ ℝⁿ`. -/
theorem isDetailedBalancedSteadyState_iff_forall {M : MassActionSystem n} {x₀ : Fin n → ℝ} :
    M.IsDetailedBalancedSteadyState x₀ ↔
      M.IsPositiveSteadyState x₀ ∧
        ∀ y y' : Fin n → ℝ,
          M.rate y y' * monomialEval x₀ y = M.rate y' y * monomialEval x₀ y' := by
  rw [isDetailedBalancedSteadyState_def]
  refine and_congr_right fun _ ↦ ⟨fun h y y' ↦ ?_, fun h y y' _ ↦ h y y'⟩
  by_cases hy : (y, y') ∈ M.network.reactions
  · exact h hy
  · by_cases hy' : (y', y) ∈ M.network.reactions
    · exact (h hy').symm
    · rw [M.rate_eq_zero_of_notMem hy, M.rate_eq_zero_of_notMem hy', zero_mul, zero_mul]

/-- If `M` admits a detailed-balanced steady state, `M.network` is reversible. -/
theorem IsDetailedBalancedSteadyState.isReversible {M : MassActionSystem n} {x₀ : Fin n → ℝ}
    (h : M.IsDetailedBalancedSteadyState x₀) : M.network.IsReversible := fun y y' hy ↦ by
  have hlhs := mul_pos (M.rate_pos hy) (monomialEval_pos h.1.1 y)
  rw [h.2 hy] at hlhs
  exact rate_pos_iff_mem_reactions.mp (pos_of_mul_pos_left hlhs (monomialEval_pos h.1.1 y').le)

/-- A concentration vector `x₀` is a complex-balanced steady state of `M` if it is a positive
steady state and total outgoing flux equals total incoming flux at every `y₀ ∈ M.network.complexes`.
-/
@[expose] def IsComplexBalancedSteadyState (M : MassActionSystem n) (x₀ : Fin n → ℝ) : Prop :=
  M.IsPositiveSteadyState x₀ ∧ ∀ y₀ ∈ M.network.complexes,
    ∑ y' ∈ M.network.complexes, M.rate y₀ y' * monomialEval x₀ y₀ =
      ∑ y ∈ M.network.complexes, M.rate y y₀ * monomialEval x₀ y
theorem isComplexBalancedSteadyState_def (M : MassActionSystem n) (x₀ : Fin n → ℝ) :
    M.IsComplexBalancedSteadyState x₀ ↔ M.IsPositiveSteadyState x₀ ∧ ∀ y₀ ∈ M.network.complexes,
      ∑ y' ∈ M.network.complexes, M.rate y₀ y' * monomialEval x₀ y₀ =
        ∑ y ∈ M.network.complexes, M.rate y y₀ * monomialEval x₀ y := Iff.rfl

/-- Any strictly positive vector `x₀` satisfying vertex-wise complex balance at all complexes of
`M` automatically satisfies `M.vectorField x₀ = 0` and is a complex-balanced steady state. -/
theorem isComplexBalancedSteadyState_of_balance {M : MassActionSystem n} {x₀ : Fin n → ℝ}
    (hx₀ : IsPositiveVec x₀) (hbal : ∀ y₀ ∈ M.network.complexes,
      ∑ y' ∈ M.network.complexes, M.rate y₀ y' * monomialEval x₀ y₀ =
        ∑ y ∈ M.network.complexes, M.rate y y₀ * monomialEval x₀ y) :
    M.IsComplexBalancedSteadyState x₀ := by
  refine ⟨⟨hx₀, ?_⟩, hbal⟩; rw [vectorField_eq_sum_complexes]
  have hexpand : ∑ y₀ ∈ M.network.complexes, monomialEval x₀ y₀ • M.netReactionVector y₀ =
      (∑ y ∈ M.network.complexes, ∑ y' ∈ M.network.complexes,
        (M.rate y y' * monomialEval x₀ y) • y') -
      (∑ y₀ ∈ M.network.complexes, ∑ y' ∈ M.network.complexes,
        (M.rate y₀ y' * monomialEval x₀ y₀) • y₀) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [netReactionVector_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y' _ ↦ by rw [smul_smul, mul_comm, smul_sub]
  rw [hexpand, Finset.sum_comm (s := M.network.complexes) (t := M.network.complexes), sub_eq_zero]
  exact Finset.sum_congr rfl fun y₀ hy₀ ↦ by rw [← Finset.sum_smul, ← Finset.sum_smul, hbal y₀ hy₀]

/-- Every detailed-balanced steady state of `M` is also a complex-balanced steady state of `M`. -/
theorem IsDetailedBalancedSteadyState.isComplexBalancedSteadyState {M : MassActionSystem n}
    {x₀ : Fin n → ℝ} (h : M.IsDetailedBalancedSteadyState x₀) :
    M.IsComplexBalancedSteadyState x₀ :=
  let ⟨hpos, hall⟩ := isDetailedBalancedSteadyState_iff_forall.mp h
  ⟨hpos, fun y₀ _ ↦ Finset.sum_congr rfl fun y' _ ↦ hall y₀ y'⟩

/-- A mass-action system `M` is detailed-balanced if it admits at least one detailed-balanced
steady state in `ℝⁿ_{>0}`. -/
@[expose]
def IsDetailedBalanced (M : MassActionSystem n) : Prop := ∃ x₀, M.IsDetailedBalancedSteadyState x₀
theorem isDetailedBalanced_def (M : MassActionSystem n) :
    M.IsDetailedBalanced ↔ ∃ x₀, M.IsDetailedBalancedSteadyState x₀ := Iff.rfl
/-- Every detailed-balanced mass-action system has a reversible underlying reaction network. -/
theorem IsDetailedBalanced.isReversible {M : MassActionSystem n} (h : M.IsDetailedBalanced) :
    M.network.IsReversible := let ⟨_, hx₀⟩ := h; hx₀.isReversible

/-- A mass-action system `M` is complex-balanced if it admits at least one complex-balanced steady
state in `ℝⁿ_{>0}`. -/
@[expose]
def IsComplexBalanced (M : MassActionSystem n) : Prop := ∃ x₀, M.IsComplexBalancedSteadyState x₀
theorem isComplexBalanced_def (M : MassActionSystem n) :
    M.IsComplexBalanced ↔ ∃ x₀, M.IsComplexBalancedSteadyState x₀ := Iff.rfl
/-- Every detailed-balanced mass-action system is complex-balanced. -/
theorem IsDetailedBalanced.isComplexBalanced {M : MassActionSystem n} (h : M.IsDetailedBalanced) :
    M.IsComplexBalanced := let ⟨x₀, hx₀⟩ := h; ⟨x₀, hx₀.isComplexBalancedSteadyState⟩

end SteadyStates

section SteadyStateBenchmarks

/-- The all-ones state `1` is a detailed-balanced steady state of `reversibleCompleteFourMAS`. -/
theorem isDetailedBalancedSteadyState_reversibleCompleteFourMAS_one :
    reversibleCompleteFourMAS.IsDetailedBalancedSteadyState 1 := by
  classical
  have hsymm : ∀ y y' : Fin 2 → ℝ,
      reversibleCompleteFourMAS.rate y y' = reversibleCompleteFourMAS.rate y' y := fun y y' ↦ by
    by_cases h : (y, y') ∈ reversibleCompleteFourNetwork.reactions
    · have h' := isReversible_reversibleCompleteFourNetwork h
      have hor :
          ((y, y') = (sqY1, sqY2) ∨ (y, y') = (sqY2, sqY1) ∨
            (y, y') = (sqY3, sqY4) ∨ (y, y') = (sqY4, sqY3)) ↔
          ((y', y) = (sqY1, sqY2) ∨ (y', y) = (sqY2, sqY1) ∨
            (y', y) = (sqY3, sqY4) ∨ (y', y) = (sqY4, sqY3)) := by simp only [Prod.mk.injEq]; tauto
      simp only [reversibleCompleteFourMAS, h, h', ↓reduceIte, hor]
    · rw [reversibleCompleteFourMAS.rate_eq_zero_of_notMem h,
        reversibleCompleteFourMAS.rate_eq_zero_of_notMem
          (fun hy' ↦ h (isReversible_reversibleCompleteFourNetwork hy'))]
  have hcb : reversibleCompleteFourMAS.IsComplexBalancedSteadyState 1 :=
    isComplexBalancedSteadyState_of_balance isPositiveVec_one fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [monomialEval_one_left, monomialEval_one_left, mul_one, mul_one, hsymm]
  exact ⟨hcb.1, fun _ _ _ ↦ by
    rw [monomialEval_one_left, monomialEval_one_left, mul_one, mul_one, hsymm]⟩

/-- `reversibleCompleteFourMAS` is a detailed-balanced mass-action system. -/
theorem isDetailedBalanced_reversibleCompleteFourMAS :
    reversibleCompleteFourMAS.IsDetailedBalanced :=
  ⟨1, isDetailedBalancedSteadyState_reversibleCompleteFourMAS_one⟩

/-- The all-ones state `1` is a complex-balanced steady state of `twoTargetWeaklyReversibleMAS`. -/
theorem isComplexBalancedSteadyState_twoTargetWeaklyReversibleMAS_one :
    twoTargetWeaklyReversibleMAS.IsComplexBalancedSteadyState 1 := by
  refine isComplexBalancedSteadyState_of_balance isPositiveVec_one fun y₀ hy₀ ↦ ?_
  rw [network_twoTargetWeaklyReversibleMAS] at hy₀ ⊢
  rw [sum_complexes_six mem_complexes_twoTargetWeaklyReversibleNetwork,
    sum_complexes_six mem_complexes_twoTargetWeaklyReversibleNetwork]
  simp only [monomialEval_one_left, mul_one]
  rcases (mem_complexes_twoTargetWeaklyReversibleNetwork y₀).mp hy₀ with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [twoTargetWeaklyReversibleMAS,
      sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def]

/-- `twoTargetWeaklyReversibleMAS` is complex-balanced but not detailed-balanced. -/
theorem isComplexBalanced_and_not_isDetailedBalanced_twoTargetWeaklyReversibleMAS :
    twoTargetWeaklyReversibleMAS.IsComplexBalanced ∧
      ¬ twoTargetWeaklyReversibleMAS.IsDetailedBalanced :=
  ⟨⟨1, isComplexBalancedSteadyState_twoTargetWeaklyReversibleMAS_one⟩,
    fun h ↦ not_isReversible_twoTargetWeaklyReversibleNetwork h.isReversible⟩

/-- Although dynamically equivalent to `reversibleCompleteFourMAS`, `twoTargetSquareMAS` is not
complex-balanced. -/
theorem not_isComplexBalanced_twoTargetSquareMAS : ¬ twoTargetSquareMAS.IsComplexBalanced := by
  rintro ⟨x₀, hx₀pos, hbal⟩; have h5 := hbal sqY5 (by simp)
  rw [network_twoTargetSquareMAS, sum_complexes_six mem_complexes_twoTargetSquareNetwork,
    sum_complexes_six mem_complexes_twoTargetSquareNetwork] at h5
  have hout : ∀ y : Fin 2 → ℝ, twoTargetSquareMAS.rate sqY5 y = 0 := fun y ↦
    twoTargetSquareMAS.rate_eq_zero_of_notMem (by
      norm_num [mem_reactions_twoTargetSquareNetwork,
        sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def])
  simp only [hout, zero_mul, add_zero] at h5
  have hr15 : twoTargetSquareMAS.rate sqY1 sqY5 = 6 := by simp [twoTargetSquareMAS]
  have hpos15 : 0 < twoTargetSquareMAS.rate sqY1 sqY5 * monomialEval x₀ sqY1 := by
    rw [hr15]; exact mul_pos (by norm_num) (monomialEval_pos hx₀pos.1 sqY1)
  have hnn : ∀ y : Fin 2 → ℝ, 0 ≤ twoTargetSquareMAS.rate y sqY5 * monomialEval x₀ y :=
    fun y ↦ mul_nonneg (twoTargetSquareMAS.rate_nonneg y sqY5) (monomialEval_pos hx₀pos.1 y).le
  linarith [hnn sqY2, hnn sqY3, hnn sqY4, hnn sqY5, hnn sqY6]

end SteadyStateBenchmarks

section VirtualSources
variable {n : ℕ}

/-- A complex `y₀` of a mass-action system `M` is a virtual source if `y₀ ∈ V_s` and its net
rate-weighted reaction vector vanishes (`∑_{y₀ → y' ∈ G} k_{y₀ → y'} (y' - y₀) = 0`). -/
@[expose] def IsVirtualSource (M : MassActionSystem n) (y₀ : Fin n → ℝ) : Prop :=
  y₀ ∈ M.network.sourceComplexes ∧ M.netReactionVector y₀ = 0
theorem isVirtualSource_def (M : MassActionSystem n) (y₀ : Fin n → ℝ) :
    M.IsVirtualSource y₀ ↔ y₀ ∈ M.network.sourceComplexes ∧ M.netReactionVector y₀ = 0 := Iff.rfl
@[simp, grind =] theorem isVirtualSource_iff {M : MassActionSystem n} {y₀ : Fin n → ℝ} :
    M.IsVirtualSource y₀ ↔ y₀ ∈ M.network.sourceComplexes ∧ M.netReactionVector y₀ = 0 := Iff.rfl

/-- Every virtual source of `M` is a source complex of `M.network`. -/
theorem IsVirtualSource.mem_sourceComplexes {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (h : M.IsVirtualSource y₀) : y₀ ∈ M.network.sourceComplexes := h.1
/-- Every virtual source of `M` belongs to `M.network.complexes`. -/
theorem IsVirtualSource.mem_complexes {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (h : M.IsVirtualSource y₀) : y₀ ∈ M.network.complexes :=
  M.network.sourceComplexes_subset_complexes h.1
/-- The net reaction vector of a virtual source vanishes. -/
theorem IsVirtualSource.netReactionVector_eq_zero {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (h : M.IsVirtualSource y₀) : M.netReactionVector y₀ = 0 := h.2

/-- Virtual source monomials cancel out of `M.vectorField`: if `S` contains every non-virtual
source complex of `M`, then `M.vectorField x = ∑_{y₀ ∈ S} x^{y₀} • M.netReactionVector y₀`. -/
theorem vectorField_eq_sum_of_nonVirtual_sourceComplexes (M : MassActionSystem n) (x : Fin n → ℝ)
    {S : Finset (Fin n → ℝ)}
    (hS : ∀ y₀ ∈ M.network.sourceComplexes, ¬ M.IsVirtualSource y₀ → y₀ ∈ S) :
    M.vectorField x = ∑ y₀ ∈ S, monomialEval x y₀ • M.netReactionVector y₀ := by
  classical
  let T : Finset (Fin n → ℝ) := S ∪ M.network.sourceComplexes
  rw [M.vectorField_eq_sum_of_sourceComplexes_subset x (S := T) Finset.subset_union_right,
    ← Finset.sum_subset (Finset.subset_union_left (s₁ := S) (s₂ := M.network.sourceComplexes))]
  intro y₀ hy₀T hy₀S; rcases Finset.mem_union.mp hy₀T with hy₀ | hy₀src
  · exact (hy₀S hy₀).elim
  · rw [(by_contra fun hnvs ↦ hy₀S (hS y₀ hy₀src hnvs) : M.IsVirtualSource y₀).2, smul_zero]

/-- In `fig3MASB`, the complex `Y = (0, 1)` is a virtual source because its two outgoing reactions
`(0, 1) → (0, 0)` and `(0, 1) → (0, 2)` carry equal rate `k'` and opposite reaction vectors. -/
theorem isVirtualSource_fig3MASB (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    (fig3MASB k k' hk hk').IsVirtualSource ![0, 1] :=
  ⟨by rw [network_fig3MASB, mem_sourceComplexes]; exact ⟨![0, 0], by simp⟩,
    fig3MASB_netReactionVector_zero_one k k' hk hk'⟩

end VirtualSources
end MassActionSystem

end Papers.arxiv_1812_06214
