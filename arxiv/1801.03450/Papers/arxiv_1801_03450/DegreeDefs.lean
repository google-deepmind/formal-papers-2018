module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Galerkin Filtrations, Finite-Rank Approximations, and $(S)_+$ Operators

This module formalizes the foundational definitions and sequential compactness preliminaries for
Mohammad Niksirat's topological degree theory for mappings $A : Y \to X^*$ of type $(S)_+$, where
$X$ is a real Banach space and $Y$ is a separable reflexive real Banach space continuously
embedded in $X$ via $i : Y \to X$.

## Main Definitions and Results

* `exists_subseq_weakTendsto_of_isBounded`: Eberlein–Šmulian weak sequential compactness for bounded
  sequences in a separable reflexive real Banach space.
* `GalerkinFiltration`: a countable linearly independent sequence in $Y$ whose increasing finite
  spans $Y_n$ have dense union in $Y$, together with coordinate isomorphisms
  `coordEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] F.subspace n`.
* `finiteRankApprox`: the Galerkin finite-rank approximation $A_n : Y \to \mathbb{R}^n$ defined
  by $(A_n(u))_k = \langle A(u), i(y_k) \rangle$.
* `VanishesOnSubspace`, `IsBoundedOn`, `IsDemiContinuousOn`, `IsSPlusOn`,
  `SatisfiesConditionHOn`, and `IsAdmissibleMap`: operator classes on subsets of $Y$.
* `exists_zero_of_finiteRank_zeros` and `exists_zero_frontier_of_finiteRank_zeros`: passage from
  finite-rank zeros in $D \cap Y_n$ to an exact solution $A(z) = 0$ in $D$.
-/

public section

namespace Papers.arxiv_1801_03450

open Filter Topology
open scoped InnerProductSpace

/-! ### Weak Sequential Compactness in Separable Reflexive Banach Spaces -/

private lemma separableSpace_of_separableSpace_strongDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  let Φ : ℕ → StrongDual ℝ E := TopologicalSpace.denseSeq (StrongDual ℝ E)
  have hΦ : DenseRange Φ := TopologicalSpace.denseRange_denseSeq (StrongDual ℝ E)
  have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ (1 / 2 : ℝ) * ‖Φ n‖ ≤ ‖Φ n x‖ := by
    intro n
    by_cases h0 : Φ n = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have hpos : 0 < ‖Φ n‖ := norm_pos_iff.mpr h0
      have hlt : (1 / 2 : ℝ) * ‖Φ n‖ < ‖Φ n‖ := by linarith
      have hnot : ¬ ∀ y : E, ‖Φ n y‖ ≤ ((1 / 2 : ℝ) * ‖Φ n‖) * ‖y‖ := by
        intro hall
        exact not_le_of_gt hlt ((Φ n).opNorm_le_bound (by positivity) hall)
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      have hy_ne : y ≠ 0 := by
        intro hy0
        simp [hy0] at hy
      have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hynorm.le),
          inv_mul_cancel₀ hynorm.ne']
      · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hynorm.le),
          le_inv_mul_iff₀ hynorm]
        calc
          ‖y‖ * ((1 / 2 : ℝ) * ‖Φ n‖) = (1 / 2 : ℝ) * ‖Φ n‖ * ‖y‖ := by ring
          _ ≤ ‖Φ n y‖ := hy.le
  choose x hx_norm hx_eval using hex
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  let M : Submodule ℝ E := S.topologicalClosure
  have hM_sep : TopologicalSpace.IsSeparable (M : Set E) :=
    ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
  by_cases hM : M = ⊤
  · rw [← TopologicalSpace.isSeparable_univ_iff]
    have huniv : (M : Set E) = Set.univ := by simp [hM]
    rwa [huniv] at hM_sep
  · exfalso
    have hex_not : ∃ g₀ : E, g₀ ∉ M := by
      by_contra hall
      push Not at hall
      apply hM
      ext x
      simp [hall x]
    obtain ⟨g₀, hg₀⟩ := hex_not
    have hM_closed : IsClosed (M : Set E) := S.isClosed_topologicalClosure
    let q₀ : E ⧸ M := M.mkQL g₀
    have hq₀ : q₀ ≠ 0 := by
      change M.mkQ g₀ ≠ 0
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero M).not.mpr hg₀
    obtain ⟨η, _, hη_eval⟩ := exists_dual_vector ℝ q₀ (norm_ne_zero_iff.mpr hq₀)
    let Ψ : StrongDual ℝ E := η.comp M.mkQL
    have hΨ_g₀ : Ψ g₀ = (‖q₀‖ : ℝ) := hη_eval
    have hΨ_ne : Ψ ≠ 0 := by
      intro h0
      have hq0 : (‖q₀‖ : ℝ) = 0 := by
        simpa [h0] using hΨ_g₀.symm
      exact hq₀ (norm_eq_zero.mp hq0)
    have hΨ_pos : 0 < ‖Ψ‖ := norm_pos_iff.mpr hΨ_ne
    have hΨ_vanish : ∀ y ∈ M, Ψ y = 0 := by
      intro y hy
      change η (M.mkQ y) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hy, map_zero]
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hΦ Ψ (‖Ψ‖ / 3) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hn
    have hΦn_gt : (2 / 3 : ℝ) * ‖Ψ‖ < ‖Φ n‖ := by
      have htri : ‖Ψ‖ ≤ ‖Φ n‖ + ‖Ψ - Φ n‖ := by
        simpa [sub_add_cancel] using norm_add_le (Φ n) (Ψ - Φ n)
      rw [norm_sub_rev] at htri
      linarith
    have hxM : x n ∈ M := S.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)
    have hΨx : Ψ (x n) = 0 := hΨ_vanish (x n) hxM
    have heval_le : ‖Φ n (x n)‖ ≤ ‖Φ n - Ψ‖ := by
      calc
        ‖Φ n (x n)‖ = ‖(Φ n - Ψ) (x n)‖ := by simp [hΨx]
        _ ≤ ‖Φ n - Ψ‖ * ‖x n‖ := (Φ n - Ψ).le_opNorm (x n)
        _ ≤ ‖Φ n - Ψ‖ * 1 := by gcongr; exact hx_norm n
        _ = ‖Φ n - Ψ‖ := mul_one _
    linarith [hx_eval n]

/-- Every bounded sequence in a separable reflexive real Banach space admits a weakly convergent
subsequence. -/
theorem exists_subseq_weakTendsto_of_isBounded {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {u : ℕ → Y} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (z : Y) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ Y, Tendsto (fun k ↦ f (u (φ k))) atTop (nhds (f z)) := by
  have hY2_sep : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) :=
    hrefl.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ Y).continuous
  have hY1_sep : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) :=
    separableSpace_of_separableSpace_strongDual
  obtain ⟨R, hR⟩ := hu.subset_closedBall (0 : Y)
  let w : ℕ → WeakDual ℝ (StrongDual ℝ Y) := fun n ↦
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ Y (u n))
  have hw_mem : ∀ n : ℕ,
      w n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ Y)) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hto : WeakDual.toStrongDual (w n) = NormedSpace.inclusionInDoubleDual ℝ Y (u n) :=
      StrongDual.toStrongDual_toWeakDual _
    rw [hto]
    calc
      ‖NormedSpace.inclusionInDoubleDual ℝ Y (u n)‖ ≤ ‖u n‖ :=
        NormedSpace.double_dual_bound ℝ Y (u n)
      _ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨n, rfl⟩
  have hseq : IsSeqCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ Y)) R) :=
    WeakDual.isSeqCompact_closedBall ℝ (StrongDual ℝ Y)
      (0 : StrongDual ℝ (StrongDual ℝ Y)) R
  obtain ⟨ψ, _, φ, hφ, hlim⟩ := hseq hw_mem
  obtain ⟨z, hz⟩ := hrefl (WeakDual.toStrongDual ψ)
  refine ⟨z, φ, hφ, fun f ↦ ?_⟩
  have heval : Tendsto (fun k ↦ w (φ k) f) atTop (nhds (ψ f)) :=
    ((WeakDual.eval_continuous f).tendsto ψ).comp hlim
  have hlhs : (fun k ↦ w (φ k) f) = fun k ↦ f (u (φ k)) := by
    ext k
    rfl
  have hrhs : ψ f = f z := by
    have h1 : WeakDual.toStrongDual ψ f = f z := by
      rw [← hz]
      rfl
    exact h1
  rwa [hlhs, hrhs] at heval

/-! ### Galerkin Filtration -/

/-- A Galerkin filtration on a real normed space `Y` consists of a linearly independent sequence
`basisVec : ℕ → Y` whose increasing finite-dimensional spans have dense union in `Y`. -/
structure GalerkinFiltration (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The sequence of basis vectors generating the filtration. -/
  basisVec : ℕ → Y
  /-- Linear independence of the generating sequence. -/
  linearIndependent : LinearIndependent ℝ basisVec
  /-- Density of the union of the finite-dimensional Galerkin subspaces. -/
  dense_iSup_span : Dense (⋃ n : ℕ, (Submodule.span ℝ (basisVec '' Set.Iio n) : Set Y))

namespace GalerkinFiltration

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `n`-th finite-dimensional Galerkin subspace spanned by the first `n` basis vectors. -/
@[expose]
def subspace (F : GalerkinFiltration Y) (n : ℕ) : Submodule ℝ Y :=
  Submodule.span ℝ (F.basisVec '' Set.Iio n)

theorem subspace_def (F : GalerkinFiltration Y) (n : ℕ) :
    F.subspace n = Submodule.span ℝ (F.basisVec '' Set.Iio n) := rfl

theorem basisVec_mem_subspace (F : GalerkinFiltration Y) {k n : ℕ} (hk : k < n) :
    F.basisVec k ∈ F.subspace n :=
  Submodule.subset_span ⟨k, hk, rfl⟩

theorem zero_mem_subspace (F : GalerkinFiltration Y) (n : ℕ) :
    (0 : Y) ∈ F.subspace n :=
  (F.subspace n).zero_mem

theorem subspace_mono (F : GalerkinFiltration Y) {m n : ℕ} (hmn : m ≤ n) :
    F.subspace m ≤ F.subspace n := by
  rw [F.subspace_def, F.subspace_def]
  exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))

instance finiteDimensional_subspace (F : GalerkinFiltration Y) (n : ℕ) :
    FiniteDimensional ℝ (F.subspace n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image F.basisVec)

/-- Every element `u : Y` is the strong limit of a sequence `ζ k ∈ F.subspace (φ k - n₀)` along
any strictly monotone index sequence `φ : ℕ → ℕ`. -/
theorem exists_tendsto_mem_subspace (F : GalerkinFiltration Y) (u : Y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (n₀ : ℕ) :
    ∃ ζ : ℕ → Y, (∀ k : ℕ, ζ k ∈ F.subspace (φ k - n₀)) ∧ Tendsto ζ atTop (nhds u) := by
  have hex_approx : ∀ m : ℕ, ∃ (N : ℕ) (w : Y),
      w ∈ F.subspace N ∧ dist w u < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨w, hw_ball, hw_mem⟩ :=
      Metric.dense_iff.mp F.dense_iSup_span u (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw_mem
    exact ⟨N, w, hN, hw_ball⟩
  choose N w hw_mem hw_dist using hex_approx
  have hw_tendsto : Tendsto w atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have h1 : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos]
      have hM' : 1 < ε * (m : ℝ) := by
        have := (div_lt_iff₀ hε).mp hM
        nlinarith [show (M : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
      nlinarith
    exact (hw_dist m).trans h1
  let K : ℕ → ℕ := Nat.rec (n₀ + N 0) fun m acc ↦ max (acc + 1) (n₀ + N (m + 1))
  have hK_strict : StrictMono K := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change K m < max (K m + 1) (n₀ + N (m + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hK_prop : ∀ (m k : ℕ), K m ≤ k → N m ≤ φ k - n₀ := by
    intro m k hk
    have hKm_ge : n₀ + N m ≤ K m := by
      cases m with
      | zero => exact Nat.le_refl _
      | succ m => exact Nat.le_max_right _ _
    have hφk : k ≤ φ k := hφ.id_le k
    omega
  let idx : ℕ → ℕ := Nat.rec 0 fun j acc ↦ if K (acc + 1) ≤ j + 1 then acc + 1 else acc
  have hidx_mono : Monotone idx := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    change idx j ≤ if K (idx j + 1) ≤ j + 1 then idx j + 1 else idx j
    split_ifs <;> omega
  have hK_idx_le : ∀ k : ℕ, K 0 ≤ k → K (idx k) ≤ k := by
    intro k hk
    induction k with
    | zero =>
      have h0 : idx 0 = 0 := rfl
      rw [h0]
      exact hk
    | succ k ih =>
      rcases Nat.lt_or_ge k (K 0) with hlt0 | hk0
      · have hidxk_all : ∀ j : ℕ, j < K 0 → idx j = 0 := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj
            have h1 : idx j = 0 := ihj (Nat.lt_of_succ_lt hj)
            change (if K (idx j + 1) ≤ j + 1 then idx j + 1 else idx j) = 0
            rw [h1]
            have hK1 : K 0 < K (0 + 1) := hK_strict Nat.zero_lt_one
            rw [ite_eq_right_iff]
            intro hle
            omega
        have hidxk : idx k = 0 := hidxk_all k hlt0
        change K (if K (idx k + 1) ≤ k + 1 then idx k + 1 else idx k) ≤ k + 1
        rw [hidxk]
        split_ifs with hcond
        · exact hcond
        · omega
      · change K (if K (idx k + 1) ≤ k + 1 then idx k + 1 else idx k) ≤ k + 1
        split_ifs with hcond
        · exact hcond
        · exact (ih hk0).trans (Nat.le_succ k)
  have hm_le_idx : ∀ m : ℕ, m ≤ idx (K m) := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : K m < K (m + 1) := hK_strict (Nat.lt_succ_self m)
      have hpred : K (m + 1) - 1 + 1 = K (m + 1) := by omega
      have hle1 : m ≤ idx (K (m + 1) - 1) := ih.trans (hidx_mono (by omega))
      rw [← hpred]
      change m + 1 ≤ if K (idx (K (m + 1) - 1) + 1) ≤ K (m + 1) - 1 + 1
        then idx (K (m + 1) - 1) + 1 else idx (K (m + 1) - 1)
      rcases Nat.lt_or_ge (idx (K (m + 1) - 1)) (m + 1) with hlt' | hge'
      · have heq : idx (K (m + 1) - 1) = m := by omega
        rw [heq, ite_eq_left_iff.mpr (by omega)]
      · split_ifs <;> omega
  let ζ : ℕ → Y := fun k ↦ match Nat.ble (K 0) k with
    | true => w (idx k)
    | false => 0
  refine ⟨ζ, fun k ↦ ?_, ?_⟩
  · dsimp only [ζ]
    cases hble : Nat.ble (K 0) k
    · exact F.zero_mem_subspace _
    · exact F.subspace_mono (hK_prop (idx k) k (hK_idx_le k (Nat.le_of_ble_eq_true hble)))
        (hw_mem (idx k))
  · have hidx_tendsto : Tendsto idx atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun m ↦ ⟨K m, fun k hk ↦ ?_⟩
      exact (hm_le_idx m).trans (hidx_mono hk)
    have hcomp : Tendsto (fun k ↦ w (idx k)) atTop (nhds u) :=
      hw_tendsto.comp hidx_tendsto
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (K 0)] with k hk
    dsimp only [ζ]
    rw [Nat.ble_eq_true_of_le hk]

/-- The coordinate linear map `ℝⁿ →L[ℝ] Y` sending `c` to `∑ k : Fin n, c k • F.basisVec k.1`. -/
@[expose]
noncomputable def coordCLM (F : GalerkinFiltration Y) (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ∑ k : Fin n, c k • F.basisVec k.1
      map_add' := fun c d ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }

@[simp, grind =]
theorem coordCLM_apply (F : GalerkinFiltration Y) (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) :
    F.coordCLM n c = ∑ k : Fin n, c k • F.basisVec k.1 := rfl

theorem coordCLM_mem_subspace (F : GalerkinFiltration Y) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) :
    F.coordCLM n c ∈ F.subspace n := by
  rw [coordCLM_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (F.basisVec_mem_subspace k.2)

theorem coordCLM_injective (F : GalerkinFiltration Y) (n : ℕ) :
    Function.Injective (F.coordCLM n) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [coordCLM_apply] at hc
  have hli : LinearIndependent ℝ (fun k : Fin n ↦ F.basisVec k.1) :=
    F.linearIndependent.comp Fin.val Fin.val_injective
  have hzero := Fintype.linearIndependent_iff.mp hli c hc
  ext k
  exact hzero k

theorem range_coordCLM_eq_subspace (F : GalerkinFiltration Y) (n : ℕ) :
    LinearMap.range (F.coordCLM n : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y) = F.subspace n := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact F.coordCLM_mem_subspace n c
  · rw [subspace_def, Submodule.span_le]
    rintro _ ⟨m, hm : m < n, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single ⟨m, hm⟩ (1 : ℝ)), ?_⟩
    change F.coordCLM n (WithLp.toLp 2 (Pi.single ⟨m, hm⟩ (1 : ℝ))) = F.basisVec m
    rw [coordCLM_apply, Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

theorem set_range_coordCLM_eq_subspace (F : GalerkinFiltration Y) (n : ℕ) :
    Set.range (F.coordCLM n) = (F.subspace n : Set Y) := by
  ext y
  simpa using SetLike.ext_iff.mp (F.range_coordCLM_eq_subspace n) y

/-- The canonical continuous linear isomorphism between `EuclideanSpace ℝ (Fin n)` and the
`n`-th Galerkin subspace `F.subspace n`, corresponding to `(y_i, y_j) = δ_{ij}`. -/
@[expose]
noncomputable def coordEquiv (F : GalerkinFiltration Y) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] F.subspace n :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective
      ((F.coordCLM n : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Y).codRestrict
        (F.subspace n) (F.coordCLM_mem_subspace n))
      ⟨fun c₁ c₂ h ↦ F.coordCLM_injective n (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨c, hc⟩ := (SetLike.ext_iff.mp (F.range_coordCLM_eq_subspace n) y).mpr hy
         exact ⟨c, Subtype.ext hc⟩⟩)

@[simp, grind =]
theorem coe_coordEquiv_apply (F : GalerkinFiltration Y) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ((F.coordEquiv n c : F.subspace n) : Y) = F.coordCLM n c := rfl

theorem coordEquiv_symm_coordCLM (F : GalerkinFiltration Y) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) :
    (F.coordEquiv n).symm ⟨F.coordCLM n c, F.coordCLM_mem_subspace n c⟩ = c := by
  apply (F.coordEquiv n).injective
  ext
  simp

end GalerkinFiltration

/-! ### Finite-Rank Approximations and Operator Classes -/

section Boundedness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Boundedness of `A : Y → StrongDual ℝ X` on a subset `S ⊆ Y`. -/
@[expose]
def IsBoundedOn (A : Y → StrongDual ℝ X) (S : Set Y) : Prop :=
  Bornology.IsBounded (A '' S)

theorem isBoundedOn_def (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsBoundedOn A S ↔ Bornology.IsBounded (A '' S) :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedOn_iff (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsBoundedOn A S ↔ Bornology.IsBounded (A '' S) :=
  Iff.rfl

theorem IsBoundedOn.exists_norm_le {A : Y → StrongDual ℝ X} {S : Set Y}
    (hA : IsBoundedOn A S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ‖A u‖ ≤ C := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : StrongDual ℝ X)
  refine ⟨max R 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have hmem : ‖A u‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨u, hu, rfl⟩
  exact hmem.trans (le_max_left _ _)

theorem IsBoundedOn.mono {A : Y → StrongDual ℝ X} {S T : Set Y}
    (hA : IsBoundedOn A T) (hST : S ⊆ T) :
    IsBoundedOn A S :=
  hA.subset (Set.image_mono hST)

end Boundedness

section Operators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Definition 2.1** (Eq. (2.1), `main.tex:122–130`):
The `n`-th Galerkin finite-rank approximation $A_n : Y \to \mathbb{R}^n$ defined in coordinates by
$(A_n(u))_k = \langle A(u), i(y_k) \rangle$. -/
@[expose]
def finiteRankApprox (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (u : Y) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ A u (i (F.basisVec k.1))

theorem finiteRankApprox_def (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (u : Y) :
    finiteRankApprox i F A n u = WithLp.toLp 2 fun k : Fin n ↦ A u (i (F.basisVec k.1)) := rfl

@[simp, grind =]
theorem finiteRankApprox_apply (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (u : Y) (k : Fin n) :
    finiteRankApprox i F A n u k = A u (i (F.basisVec k.1)) := rfl

/-- The Euclidean inner product with `finiteRankApprox i F A n u` equals the duality pairing
`A u (i (F.coordCLM n c))`. -/
theorem finiteRankApprox_inner_eq (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (u : Y) (c : EuclideanSpace ℝ (Fin n)) :
    ⟪finiteRankApprox i F A n u, c⟫_ℝ = A u (i (F.coordCLM n c)) := by
  rw [PiLp.inner_apply, F.coordCLM_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, finiteRankApprox_apply, map_smul, map_smul,
    smul_eq_mul, mul_comm]

/-- A mapping `A : Y → StrongDual ℝ X` vanishes on a subspace `W ≤ Y` at `u` if
`⟨A(u), i(v)⟩ = 0` for all `v ∈ W`. -/
@[expose]
def VanishesOnSubspace (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X)
    (W : Submodule ℝ Y) (u : Y) : Prop :=
  ∀ v ∈ W, A u (i v) = 0

theorem vanishesOnSubspace_def (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X)
    (W : Submodule ℝ Y) (u : Y) :
    VanishesOnSubspace i A W u ↔ ∀ v ∈ W, A u (i v) = 0 :=
  Iff.rfl

@[grind =]
theorem vanishesOnSubspace_iff (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X)
    (W : Submodule ℝ Y) (u : Y) :
    VanishesOnSubspace i A W u ↔ ∀ v ∈ W, A u (i v) = 0 :=
  Iff.rfl

/-- Vanishing on the `n`-th Galerkin subspace `F.subspace n` is equivalent to the vanishing of the
`n`-th finite-rank approximation `finiteRankApprox i F A n u`. -/
theorem vanishesOnSubspace_subspace_iff (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (u : Y) :
    VanishesOnSubspace i A (F.subspace n) u ↔ finiteRankApprox i F A n u = 0 := by
  constructor
  · intro h
    ext k
    rw [finiteRankApprox_apply, PiLp.zero_apply]
    exact h _ (F.basisVec_mem_subspace k.2)
  · intro h v hv
    obtain ⟨c, hc⟩ := (SetLike.ext_iff.mp (F.range_coordCLM_eq_subspace n) v).mpr hv
    have hc' : F.coordCLM n c = v := hc
    rw [← hc', ← finiteRankApprox_inner_eq, h, inner_zero_left]

/-- Demi-continuity of `A : Y → StrongDual ℝ X` on `S ⊆ Y` relative to the embedding
`i : Y →L[ℝ] X`: the pairing `u ↦ ⟨A(u), i(y)⟩` is continuous on `S` for every `y ∈ Y`. -/
@[expose]
def IsDemiContinuousOn (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) : Prop :=
  ∀ y : Y, Continuous fun u : S ↦ A u.1 (i y)

theorem isDemiContinuousOn_def (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsDemiContinuousOn i A S ↔ ∀ y : Y, Continuous fun u : S ↦ A u.1 (i y) :=
  Iff.rfl

@[grind =]
theorem isDemiContinuousOn_iff (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsDemiContinuousOn i A S ↔ ∀ y : Y, Continuous fun u : S ↦ A u.1 (i y) :=
  Iff.rfl

theorem IsDemiContinuousOn.mono {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {S T : Set Y}
    (hA : IsDemiContinuousOn i A T) (hST : S ⊆ T) :
    IsDemiContinuousOn i A S := fun y ↦
  (hA y).comp (continuous_inclusion hST)

theorem IsDemiContinuousOn.tendsto_apply {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {S : Set Y}
    (hA : IsDemiContinuousOn i A S) {u : ℕ → Y} {z : Y}
    (huS : ∀ n : ℕ, u n ∈ S) (hzS : z ∈ S) (hu : Tendsto u atTop (nhds z)) (y : Y) :
    Tendsto (fun n ↦ A (u n) (i y)) atTop (nhds (A z (i y))) := by
  let uSub : ℕ → S := fun n ↦ ⟨u n, huS n⟩
  have huSub : Tendsto uSub atTop (nhds ⟨z, hzS⟩) :=
    tendsto_subtype_rng.mpr hu
  exact ((hA y).tendsto ⟨z, hzS⟩).comp huSub

/-- Demi-continuity of `A` on `S` implies continuity of every finite-rank approximation
`finiteRankApprox i F A n` on `S`. -/
theorem continuousOn_finiteRankApprox {i : Y →L[ℝ] X} (F : GalerkinFiltration Y)
    {A : Y → StrongDual ℝ X} {S : Set Y}
    (hA : IsDemiContinuousOn i A S) (n : ℕ) :
    ContinuousOn (finiteRankApprox i F A n) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
    (continuous_pi fun k ↦ hA (F.basisVec k.1))

/-- The $(S)_+$ property of `A : Y → StrongDual ℝ X` on `S ⊆ Y` relative to `i : Y →L[ℝ] X`:
every sequence `(u_n)` in `S` converging weakly in `Y` to `z` with
`limsup_{n → ∞} ⟨A(u_n), i(u_n - z)⟩ ≤ 0` converges strongly to `z` in `Y`. -/
@[expose]
def IsSPlusOn (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) : Prop :=
  ∀ (u : ℕ → Y) (z : Y), (∀ n : ℕ, u n ∈ S) →
    (∀ f : StrongDual ℝ Y, Tendsto (fun n ↦ f (u n)) atTop (nhds (f z))) →
    limsup (fun n ↦ A (u n) (i (u n - z))) atTop ≤ 0 →
    Tendsto u atTop (nhds z)

theorem isSPlusOn_def (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsSPlusOn i A S ↔
      ∀ (u : ℕ → Y) (z : Y), (∀ n : ℕ, u n ∈ S) →
        (∀ f : StrongDual ℝ Y, Tendsto (fun n ↦ f (u n)) atTop (nhds (f z))) →
        limsup (fun n ↦ A (u n) (i (u n - z))) atTop ≤ 0 →
        Tendsto u atTop (nhds z) :=
  Iff.rfl

@[grind =]
theorem isSPlusOn_iff (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    IsSPlusOn i A S ↔
      ∀ (u : ℕ → Y) (z : Y), (∀ n : ℕ, u n ∈ S) →
        (∀ f : StrongDual ℝ Y, Tendsto (fun n ↦ f (u n)) atTop (nhds (f z))) →
        limsup (fun n ↦ A (u n) (i (u n - z))) atTop ≤ 0 →
        Tendsto u atTop (nhds z) :=
  Iff.rfl

theorem IsSPlusOn.mono {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {S T : Set Y}
    (hA : IsSPlusOn i A T) (hST : S ⊆ T) :
    IsSPlusOn i A S := fun u z huS hweak hlim ↦
  hA u z (fun n ↦ hST (huS n)) hweak hlim

/-- Condition `(H)` of `A : Y → StrongDual ℝ X` on `S ⊆ Y` relative to `i : Y →L[ℝ] X`:
if `u ∈ S` satisfies `⟨A(u), i(y)⟩ = 0` for all `y ∈ Y`, then `A(u) = 0` in `X^*`. -/
@[expose]
def SatisfiesConditionHOn (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) : Prop :=
  ∀ u ∈ S, (∀ y : Y, A u (i y) = 0) → A u = 0

theorem satisfiesConditionHOn_def (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    SatisfiesConditionHOn i A S ↔ ∀ u ∈ S, (∀ y : Y, A u (i y) = 0) → A u = 0 :=
  Iff.rfl

@[grind =]
theorem satisfiesConditionHOn_iff (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (S : Set Y) :
    SatisfiesConditionHOn i A S ↔ ∀ u ∈ S, (∀ y : Y, A u (i y) = 0) → A u = 0 :=
  Iff.rfl

theorem SatisfiesConditionHOn.mono {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {S T : Set Y}
    (hA : SatisfiesConditionHOn i A T) (hST : S ⊆ T) :
    SatisfiesConditionHOn i A S := fun u huS hvan ↦
  hA u (hST huS) hvan

/-- Admissibility of a map `A : Y → StrongDual ℝ X` on a domain `Ω ⊆ Y` for the generalized
Browder degree at `0 ∈ X^*`. -/
structure IsAdmissibleMap (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (Ω : Set Y) : Prop where
  /-- The domain `Ω` is open in `Y`. -/
  isOpen_domain : IsOpen Ω
  /-- The domain `Ω` is bounded in `Y`. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- `A` maps `closure Ω` to a bounded subset of `X^*`. -/
  isBoundedOn : IsBoundedOn A (closure Ω)
  /-- `A` is demi-continuous on `closure Ω` relative to `i`. -/
  isDemiContinuousOn : IsDemiContinuousOn i A (closure Ω)
  /-- `A` satisfies the $(S)_+$ condition on `closure Ω` relative to `i`. -/
  isSPlusOn : IsSPlusOn i A (closure Ω)
  /-- `A` satisfies condition `(H)` on `closure Ω` relative to `i`. -/
  satisfiesConditionHOn : SatisfiesConditionHOn i A (closure Ω)
  /-- `0` does not lie in the image of `frontier Ω` under `A`. -/
  zero_notMem_frontier : (0 : StrongDual ℝ X) ∉ A '' frontier Ω

@[grind =]
theorem isAdmissibleMap_iff (i : Y →L[ℝ] X) (A : Y → StrongDual ℝ X) (Ω : Set Y) :
    IsAdmissibleMap i A Ω ↔
      IsOpen Ω ∧
      Bornology.IsBounded Ω ∧
      IsBoundedOn A (closure Ω) ∧
      IsDemiContinuousOn i A (closure Ω) ∧
      IsSPlusOn i A (closure Ω) ∧
      SatisfiesConditionHOn i A (closure Ω) ∧
      (0 : StrongDual ℝ X) ∉ A '' frontier Ω :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

end Operators

/-! ### Passage from Finite-Rank Zeros to Exact Solutions -/

/-- **Lemma 2.2** (`main.tex:159–165`): If `D ⊆ closure Ω` is closed and there
exists a sequence `u_k ∈ D ∩ Y_{φ(k)}` along a strictly monotone sequence `φ : ℕ → ℕ` such that the
finite-rank approximations satisfy `A_{φ(k)}(u_k) = 0`, then `A(z) = 0` has a solution `z ∈ D`. -/
theorem exists_zero_of_finiteRank_zeros {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} {F : GalerkinFiltration Y} {A : Y → StrongDual ℝ X}
    {Ω D : Set Y}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hAbdd : IsBoundedOn A (closure Ω))
    (hAdemi : IsDemiContinuousOn i A (closure Ω))
    (hASPlus : IsSPlusOn i A (closure Ω))
    (hAH : SatisfiesConditionHOn i A (closure Ω))
    (hD_closed : IsClosed D)
    (hD_sub : D ⊆ closure Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℕ → Y}
    (hu_mem : ∀ k : ℕ, u k ∈ D ∩ (F.subspace (φ k) : Set Y))
    (hu_zero : ∀ k : ℕ, finiteRankApprox i F A (φ k) (u k) = 0) :
    ∃ z ∈ D, A z = 0 := by
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    refine hΩ_bdd.closure.subset ?_
    rintro _ ⟨k, rfl⟩
    exact hD_sub (hu_mem k).1
  obtain ⟨z, ψ, hψ, hu_weak⟩ := exists_subseq_weakTendsto_of_isBounded hrefl hu_bdd
  let φ' : ℕ → ℕ := φ ∘ ψ
  let u' : ℕ → Y := u ∘ ψ
  have hφ' : StrictMono φ' := hφ.comp hψ
  have hu'_D : ∀ k : ℕ, u' k ∈ D := fun k ↦ (hu_mem (ψ k)).1
  have hu'_cl : ∀ k : ℕ, u' k ∈ closure Ω := fun k ↦ hD_sub (hu'_D k)
  have hu'_sub : ∀ k : ℕ, u' k ∈ F.subspace (φ' k) := fun k ↦ (hu_mem (ψ k)).2
  have hu'_van : ∀ k : ℕ, VanishesOnSubspace i A (F.subspace (φ' k)) (u' k) := fun k ↦
    (vanishesOnSubspace_subspace_iff i F A (φ' k) (u' k)).mpr (hu_zero (ψ k))
  obtain ⟨C, hC_nonneg, hC_bound⟩ := hAbdd.exists_norm_le
  obtain ⟨ζ, hζ_mem, hζ_tendsto⟩ := F.exists_tendsto_mem_subspace z hφ' 0
  have hζ_mem' : ∀ k : ℕ, ζ k ∈ F.subspace (φ' k) := by
    intro k
    simpa only [Nat.sub_zero] using hζ_mem k
  have hpair_eq : ∀ k : ℕ, A (u' k) (i (u' k - z)) = A (u' k) (i (ζ k - z)) := by
    intro k
    have hdiff_mem : u' k - ζ k ∈ F.subspace (φ' k) :=
      (F.subspace (φ' k)).sub_mem (hu'_sub k) (hζ_mem' k)
    have hvan : A (u' k) (i (u' k - ζ k)) = 0 := hu'_van k _ hdiff_mem
    have hdecomp : u' k - z = (u' k - ζ k) + (ζ k - z) := by abel
    rw [hdecomp, map_add, map_add, hvan, zero_add]
  have hpair_tendsto : Tendsto (fun k ↦ A (u' k) (i (u' k - z))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ C * (‖i‖ * ‖ζ k - z‖))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [hpair_eq k]
      calc
        ‖A (u' k) (i (ζ k - z))‖ ≤ ‖A (u' k)‖ * ‖i (ζ k - z)‖ :=
          (A (u' k)).le_opNorm _
        _ ≤ C * (‖i‖ * ‖ζ k - z‖) := by
          gcongr
          · exact hC_bound _ (hu'_cl k)
          · exact i.le_opNorm _
    · have hnorm_zero : Tendsto (fun k ↦ ‖ζ k - z‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hζ_tendsto)
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
  have hu'_tendsto : Tendsto u' atTop (nhds z) :=
    hASPlus u' z hu'_cl hu_weak hpair_tendsto.limsup_eq.le
  have hzD : z ∈ D :=
    hD_closed.mem_of_tendsto hu'_tendsto (Eventually.of_forall hu'_D)
  have hz_cl : z ∈ closure Ω := hD_sub hzD
  refine ⟨z, hzD, hAH z hz_cl fun y ↦ ?_⟩
  obtain ⟨ξ, hξ_mem, hξ_tendsto⟩ := F.exists_tendsto_mem_subspace y hφ' 0
  have hξ_mem' : ∀ k : ℕ, ξ k ∈ F.subspace (φ' k) := by
    intro k
    simpa only [Nat.sub_zero] using hξ_mem k
  have hlim1 : Tendsto (fun k ↦ A (u' k) (i y)) atTop (nhds (A z (i y))) :=
    hAdemi.tendsto_apply hu'_cl hz_cl hu'_tendsto y
  have hlim2 : Tendsto (fun k ↦ A (u' k) (i y)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ C * (‖i‖ * ‖y - ξ k‖))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hvan : A (u' k) (i (ξ k)) = 0 := hu'_van k _ (hξ_mem' k)
      have heq : A (u' k) (i y) = A (u' k) (i (y - ξ k)) := by
        rw [map_sub, map_sub, hvan, sub_zero]
      rw [heq]
      calc
        ‖A (u' k) (i (y - ξ k))‖ ≤ ‖A (u' k)‖ * ‖i (y - ξ k)‖ :=
          (A (u' k)).le_opNorm _
        _ ≤ C * (‖i‖ * ‖y - ξ k‖) := by
          gcongr
          · exact hC_bound _ (hu'_cl k)
          · exact i.le_opNorm _
    · have hnorm_zero : Tendsto (fun k ↦ ‖y - ξ k‖) atTop (nhds 0) := by
        have hsub : Tendsto (fun k ↦ y - ξ k) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := y)).sub hξ_tendsto
        exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Lemma 2.2** (`main.tex:159–165`, boundary case):
Particular case of `exists_zero_of_finiteRank_zeros` on the boundary `D = frontier Ω`. -/
theorem exists_zero_frontier_of_finiteRank_zeros {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} {F : GalerkinFiltration Y} {A : Y → StrongDual ℝ X}
    {Ω : Set Y}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hAbdd : IsBoundedOn A (closure Ω))
    (hAdemi : IsDemiContinuousOn i A (closure Ω))
    (hASPlus : IsSPlusOn i A (closure Ω))
    (hAH : SatisfiesConditionHOn i A (closure Ω))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℕ → Y}
    (hu_mem : ∀ k : ℕ, u k ∈ frontier Ω ∩ (F.subspace (φ k) : Set Y))
    (hu_zero : ∀ k : ℕ, finiteRankApprox i F A (φ k) (u k) = 0) :
    ∃ z ∈ frontier Ω, A z = 0 :=
  exists_zero_of_finiteRank_zeros hrefl hΩ_bdd hAbdd hAdemi hASPlus hAH
    isClosed_frontier frontier_subset_closure hφ hu_mem hu_zero

end Papers.arxiv_1801_03450
