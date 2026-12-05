module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilaria Castellano, "Topological entropy for
   locally linearly compact vector spaces and field extensions", arXiv:1809.02144 (v1),
   https://arxiv.org/abs/1809.02144v1, DOI: https://doi.org/10.1515/taa-2020-0005. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_02144.EntropyReduction
public import Papers.arxiv_1809_02144.ExtensionScalarsLLC
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Tower
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Topological Entropy After Induction and Restriction of Scalars

Formalization of Section 4 of `arXiv:1809.02144v1` under standard Lean axioms, proving the
scalar-change formulas $\mathrm{ent}_F^*(\mathrm{Res}_F^K(V, \phi)) = [K : F] \cdot
\mathrm{ent}_K^*(V, \phi)$ and $\mathrm{ent}_L^*(\mathrm{Ind}_K^L(V, \phi)) =
\mathrm{ent}_K^*(V, \phi)$ for linearly compact (`prop:main`) and locally linearly compact
(`thm:main`) flows along finite field extensions `F ≤ K ≤ L`.

## Main declarations

* §4.1 Bernoulli shifts: `topEntropy_leftBernoulliShift_self`,
  `topEntropy_res_leftBernoulliShift`, `topEntropy_indLC_leftBernoulliShift`.
* §4.1 Prop. 4.1: `hasBasis_res_goodSubspace`, `cotrajectory_res`, `cotrajectoryCodim_res`,
  `localEntropy_res`, `topEntropy_res_of_isLinearlyCompact`, `cotrajectory_ind`,
  `cotrajectoryCodim_ind`, `localEntropy_ind`, `topEntropy_ind_of_isLinearlyCompact`,
  `topEntropy_indLC`, `prop4_1`.
* §4.1 Remark 4.2 (with erratum counterexample and repair): `remark4_2_left`,
  `remark4_2_right_repair`, `remark4_2_generate_bernoulli`, `remark4_2_counterexample`
  (`main.tex:363` erroneously asserts `[K : F]` instead of `[L : K]` on the right; witnessed on
  `ZMod 2`, `GaloisField 2 2`, `1 ≠ 2`).
* §4.2 Lemma 4.3 & Thm. 4.4: `blockCC`, `topEntropy_eq_blockCC`, `res_block_decomposition`,
  `ind_block_decomposition` (`main.tex:387` harmlessly writes $\mathrm{Ind}_F^L(\phi_{cc})$ for
  $\mathrm{Ind}_K^L(\phi_{cc})$), `topEntropy_res`, `topEntropy_ind`, `thm4_4`,
  `thm4_4_nonvacuity_witness`.
-/

public section

open Filter Set Topology Pointwise ENNReal NNReal TensorProduct

namespace Papers.arxiv_1809_02144

universe u v w

private theorem indLC_clm_ext {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] [AddCommGroup W] [Module L W]
    [TopologicalSpace W] {f g : IndLC K L V →L[L] W}
    (h : ∀ v : V, f (IndLC.tmk (1 : L) v) = g (IndLC.tmk (1 : L) v)) : f = g := by
  ext x
  obtain ⟨z, rfl⟩ := IndLC.fromTensorEquiv.surjective x
  induction z using TensorProduct.inductionOn with
  | tmul l v =>
      rw [IndLC.fromTensorEquiv_tmul, ← mul_one l, ← IndLC.smul_tmk, f.map_smul, g.map_smul, h v]
  | add _ _ ha hb => rw [map_add, f.map_add, g.map_add, ha, hb]

/-! ### Section 4.1: Left Bernoulli Shift Examples -/

/-- The 1-dimensional left Bernoulli shift on `ℕ → K` over discrete `K` has entropy `1`. -/
theorem topEntropy_leftBernoulliShift_self (K : Type v) [Field K] [TopologicalSpace K]
    [DiscreteTopology K] : topEntropy (leftBernoulliShift (K := K) K) = 1 := by
  have _ : IsLinearlyCompact K (ℕ → K) := IsLinearlyCompact.pi_field
  have _ : IsLocallyLinearlyCompact K (ℕ → K) := IsLinearlyCompact.isLocallyLinearlyCompact
  have _ : IsLinearlyCompact K (Fin 1 → K) :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  have _ : IsLinearlyCompact K (ℕ → (Fin 1 → K)) := IsLinearlyCompact.pi
  have _ : IsLocallyLinearlyCompact K (ℕ → (Fin 1 → K)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  let e : (ℕ → K) ≃L[K] (ℕ → (Fin 1 → K)) :=
    { toFun := fun v n _ ↦ v n, invFun := fun w n ↦ w n 0, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl,
      right_inv := fun w ↦ by ext n i; fin_cases i; rfl
      continuous_toFun := continuous_pi fun n ↦ continuous_pi fun _ ↦ continuous_apply n
      continuous_invFun := continuous_pi fun n ↦ (continuous_apply 0).comp (continuous_apply n) }
  rw [← topEntropy_congr e _, show (e.toContinuousLinearMap.comp
      (leftBernoulliShift (K := K) K)).comp e.symm.toContinuousLinearMap =
      leftBernoulliShift (K := K) (Fin 1 → K) from by ext w n i; fin_cases i; rfl]
  simpa using topEntropy_leftBernoulliShift (K := K) 1

/-- Restricting scalars of `leftBernoulliShift K` along finite discrete `F ≤ K` yields entropy
`[K : F] = [K : F] * ent_K*(β_K)`. -/
theorem topEntropy_res_leftBernoulliShift (F : Type v) (K : Type w) [Field F] [Field K]
    [Algebra F K] [TopologicalSpace F] [DiscreteTopology F] [TopologicalSpace K]
    [DiscreteTopology K] [FiniteDimensional F K] :
    topEntropy (Res.map F (leftBernoulliShift (K := K) K)) = (Module.finrank F K : ℝ≥0∞) ∧
      topEntropy (Res.map F (leftBernoulliShift (K := K) K)) =
        (Module.finrank F K : ℝ≥0∞) * topEntropy (leftBernoulliShift (K := K) K) := by
  have _ : IsLinearlyCompact K (ℕ → K) := IsLinearlyCompact.pi_field
  have _ : IsLocallyLinearlyCompact K (ℕ → K) := IsLinearlyCompact.isLocallyLinearlyCompact
  let d := Module.finrank F K
  have _ : IsLinearlyCompact F (Fin d → F) :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  have _ : IsLinearlyCompact F (ℕ → (Fin d → F)) := IsLinearlyCompact.pi
  have _ : IsLocallyLinearlyCompact F (ℕ → (Fin d → F)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  let e : Res F K (ℕ → K) ≃L[F] (ℕ → (Fin d → F)) :=
    (Res.piEquiv F K (fun _ : ℕ ↦ K)).trans (.piCongrRight fun _ ↦
      Res.fieldEquivPi (Module.finBasis F K))
  have hpre : e.toContinuousLinearMap.comp (Res.map F (leftBernoulliShift (K := K) K)) =
      (leftBernoulliShift (K := F) (Fin d → F)).comp e.toContinuousLinearMap := by
    ext x n i; simp [e]
  have hent : topEntropy (Res.map F (leftBernoulliShift (K := K) K)) = d := by
    rw [← topEntropy_congr e _, show (e.toContinuousLinearMap.comp
        (Res.map F (leftBernoulliShift (K := K) K))).comp e.symm.toContinuousLinearMap =
        leftBernoulliShift (K := F) (Fin d → F) from ContinuousLinearMap.ext fun w ↦ by
          simpa using DFunLike.congr_fun hpre (e.symm w), topEntropy_leftBernoulliShift d]
  exact ⟨hent, by rw [hent, topEntropy_leftBernoulliShift_self K, mul_one]⟩

/-- Extending scalars of `leftBernoulliShift K` along finite discrete `K ≤ L` yields entropy
`1 = ent_K*(β_K)`. -/
theorem topEntropy_indLC_leftBernoulliShift (K : Type v) (L : Type w) [Field K] [Field L]
    [Algebra K L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
    [DiscreteTopology L] [FiniteDimensional K L] :
    let _ : IsLinearlyCompact K (ℕ → K) := IsLinearlyCompact.pi_field
    topEntropy (IndLC.map L (leftBernoulliShift (K := K) K)) = 1 ∧
      topEntropy (IndLC.map L (leftBernoulliShift (K := K) K)) =
        topEntropy (leftBernoulliShift (K := K) K) := by
  intro _
  have _ : IsLocallyLinearlyCompact L (IndLC K L (ℕ → K)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  have _ : IsLinearlyCompact L (ℕ → L) := IsLinearlyCompact.pi_field
  have _ : IsLocallyLinearlyCompact L (ℕ → L) := IsLinearlyCompact.isLocallyLinearlyCompact
  let e : IndLC K L (ℕ → K) ≃L[L] (ℕ → L) :=
    IndLC.piEquivOfPi (ContinuousLinearEquiv.refl K (ℕ → K))
  have hpre : e.toContinuousLinearMap.comp (IndLC.map L (leftBernoulliShift (K := K) K)) =
      (leftBernoulliShift (K := L) L).comp e.toContinuousLinearMap := by
    refine indLC_clm_ext fun v ↦ ?_; ext n; simp [e]
  have hent : topEntropy (IndLC.map L (leftBernoulliShift (K := K) K)) = 1 := by
    rw [← topEntropy_congr e _, show (e.toContinuousLinearMap.comp
        (IndLC.map L (leftBernoulliShift (K := K) K))).comp e.symm.toContinuousLinearMap =
        leftBernoulliShift (K := L) L from ContinuousLinearMap.ext fun x ↦ by
          simpa using DFunLike.congr_fun hpre (e.symm x), topEntropy_leftBernoulliShift_self L]
  exact ⟨hent, by rw [hent, topEntropy_leftBernoulliShift_self K]⟩

/-! ### Section 4.1: Proposition 4.1 (Linearly Compact Case) -/

/-- On `ι → K`, restricting the good `(G1)`–`(G2)` `K`-subspaces to `F` gives a neighborhood
basis at `0` in `Res F K (ι → K)`. -/
theorem hasBasis_res_goodSubspace (F : Type v) (K : Type w) (ι : Type*) [Field F] [Field K]
    [Algebra F K] [TopologicalSpace K] [DiscreteTopology K] :
    (𝓝 (0 : Res F K (ι → K))).HasBasis
      (fun U : OpenLCSubspace K (ι → K) ↦ IsGoodSubspace U)
      (fun U ↦ (Res.comapSubmodule F U.1 : Set (Res F K (ι → K)))) := by
  rw [Res.isInducing_val.nhds_eq_comap 0]
  simpa only [Res.val_zero, Res.coe_comapSubmodule] using
    (hasBasis_goodSubspace (K := K) ι).comap Res.val

/-- Cotrajectories commute with `Res.comapSubmodule`. -/
theorem cotrajectory_res {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] (φ : V →L[K] V) (U : Submodule K V)
    (n : ℕ) :
    cotrajectory (Res.map F φ) (Res.comapSubmodule F U) n =
      Res.comapSubmodule F (cotrajectory φ U n) := by
  ext x; simp only [mem_cotrajectory, Res.mem_comapSubmodule, ← Res.map_pow, Res.map_val]

/-- Cotrajectory codimension scales by `[K : F]` under restriction of scalars. -/
theorem cotrajectoryCodim_res {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V) (U : OpenLCSubspace K V) (n : ℕ) :
    cotrajectoryCodim (Res.map F φ) (Res.openLCSubspace F U).1 n =
      Module.finrank F K * cotrajectoryCodim φ U.1 n := by
  have hmem_res (v : Res F K V) : v ∈ (Res.openLCSubspace F U).1 ↔ v.val ∈ U.1 := by
    rw [Res.coe_openLCSubspace, Res.mem_comapSubmodule]
  have hmem_cot (v : Res F K V) :
      v ∈ cotrajectory (Res.map F φ) (Res.openLCSubspace F U).1 n ↔
        v.val ∈ cotrajectory φ U.1 n := by
    simp only [mem_cotrajectory, ← Res.map_pow, Res.map_val, hmem_res]
  let eU : Res F K U.1 ≃ₗ[F] (Res.openLCSubspace F U).1 :=
    { toFun := fun x ↦ ⟨Res.of x.val.1, (hmem_res _).mpr x.val.2⟩
      invFun := fun y ↦ Res.of ⟨y.1.val, (hmem_res y.1).mp y.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let P : Submodule F (Res F K U.1) :=
    Res.comapSubmodule F ((cotrajectory φ U.1 n).comap U.1.subtype)
  let Q : Submodule F (Res.openLCSubspace F U).1 :=
    (cotrajectory (Res.map F φ) (Res.openLCSubspace F U).1 n).comap
      ((Res.openLCSubspace F U).1).subtype
  have hPmem (y : Res F K U.1) : y ∈ P ↔ y.val.1 ∈ cotrajectory φ U.1 n := by
    simp only [P, Res.mem_comapSubmodule, Submodule.mem_comap, Submodule.coe_subtype]
  have hmap : P.map (eU : Res F K U.1 →ₗ[F] (Res.openLCSubspace F U).1) = Q := by
    ext ⟨x, hx⟩; rw [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, hmem_cot]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ (congrArg (fun p : (Res.openLCSubspace F U).1 ↦ p.1.val) hyx) ▸
      (hPmem y).mp hy, fun h ↦ ⟨Res.of ⟨x.val, (hmem_res x).mp hx⟩, (hPmem _).mpr h,
      Subtype.ext (Res.of_val x)⟩⟩
  have hquot := LinearEquiv.finrank_eq (Submodule.Quotient.equiv P Q eU hmap)
  rw [cotrajectoryCodim_apply, ← hquot, Res.finrank_quotient F]; rfl

/-- Local entropy scales by `[K : F]` under restriction of scalars. -/
theorem localEntropy_res {F : Type v} {K : Type w} {V : Type u} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    localEntropy (Res.map F φ) (Res.openLCSubspace F U) =
      (Module.finrank F K : ℝ≥0) * localEntropy φ U := by
  ext; refine localEntropy_eq_of_tendsto (Res.map F φ) (Res.openLCSubspace F U) ?_
  exact ((tendsto_const_nhds (x := (Module.finrank F K : ℝ))).mul
    (tendsto_localEntropy φ U)).congr fun n ↦ by
      rw [cotrajectoryCodim_res, Nat.cast_mul, mul_div_assoc]

/-- Proposition 4.1(1): for every linearly compact `K`-flow `(V, φ)` and finite field extension
`F ≤ K`, `topEntropy (Res.map F φ) = [K : F] * topEntropy φ`. -/
theorem topEntropy_res_of_isLinearlyCompact {F : Type v} {K : Type w} {V : Type u}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (Res.map F φ) = (Module.finrank F K : ℝ≥0∞) * topEntropy φ := by
  have _ : IsLocallyLinearlyCompact K V := IsLinearlyCompact.isLocallyLinearlyCompact
  have hB : (𝓝 (0 : Res F K V)).HasBasis (· ∈ Set.range (Res.openLCSubspace F))
      (fun W ↦ (W.1 : Set (Res F K V))) :=
    (Res.hasBasis_openLCSubspace F).to_hasBasis
      (fun U _ ↦ ⟨Res.openLCSubspace F U, ⟨U, rfl⟩, by simp [Res.coe_openLCSubspace]⟩)
      (by rintro _ ⟨U, rfl⟩; exact ⟨U, trivial, by simp [Res.coe_openLCSubspace]⟩)
  rw [topEntropy_eq_iSup_basis (Res.map F φ) hB, iSup_range]
  simp_rw [localEntropy_res, ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [← ENNReal.mul_iSup]; rfl

private theorem mem_ind_submodule_basis_iff {K : Type v} {L : Type w} {V : Type u} {ι : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [IsLinearTopology K V] (b : Module.Basis ι K L) [Fintype ι]
    (W : Submodule K V) (x : Ind K L V) :
    x ∈ Ind.submodule (K := K) (L := L) W ↔ ∀ i, Ind.basisPiEquiv b x i ∈ W := by
  refine ⟨fun hx i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz⟩ := Ind.mem_submodule_iff.mp hx
    let m := TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L) W.subtype
    have haux (z : L ⊗[K] W) : Ind.basisPiEquiv b (Ind.of (m z)) i ∈ W := by
      induction z using TensorProduct.inductionOn with
      | tmul l w =>
          rw [show Ind.of (m (l ⊗ₜ[K] w)) = Ind.tmk l w.1 from Ind.ext (by simp [m]),
            Ind.basisPiEquiv_tmk]; exact W.smul_mem _ w.2
      | add z₁ z₂ h₁ h₂ =>
          rw [show Ind.of (m (z₁ + z₂)) = Ind.of (m z₁) + Ind.of (m z₂) from
            Ind.ext (by simp [m, map_add]), map_add, Pi.add_apply]; exact W.add_mem h₁ h₂
    exact (congrFun (congrArg (Ind.basisPiEquiv b) (Ind.ext hz)) i).symm ▸ haux z
  · rw [show x = ∑ i : ι, Ind.tmk (b i) (Ind.basisPiEquiv b x i) from by
      rw [← Ind.basisPiEquiv_symm_apply, (Ind.basisPiEquiv b).symm_apply_apply]]
    exact (Ind.submodule W).sum_mem fun i _ ↦ Ind.tmk_mem_submodule (b i) (h i)

private theorem basisPiEquiv_ind_map {K : Type v} {L : Type w} {V : Type u} {ι : Type*}
    [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [IsLinearTopology K V] (b : Module.Basis ι K L) [Fintype ι]
    (φ : V →L[K] V) (x : Ind K L V) (i : ι) :
    Ind.basisPiEquiv b (Ind.map L φ x) i = φ (Ind.basisPiEquiv b x i) := by
  have hs : x = ∑ j : ι, Ind.tmk (b j) (Ind.basisPiEquiv b x j) := by
    rw [← Ind.basisPiEquiv_symm_apply, (Ind.basisPiEquiv b).symm_apply_apply]
  nth_rw 1 [hs]
  simp only [map_sum, Ind.map_tmk, Ind.basisPiEquiv_tmk, b.coord_apply, b.repr_self,
    Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun c _ hci ↦ by simp [hci]) (by simp)]; simp

/-- Cotrajectories commute with `Ind.submodule` for finite extensions `K ≤ L`. -/
theorem cotrajectory_ind {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [IsLinearTopology K V] (φ : V →L[K] V) (U : Submodule K V)
    (n : ℕ) :
    cotrajectory (Ind.map L φ) (Ind.submodule (K := K) (L := L) U) n =
      Ind.submodule (K := K) (L := L) (cotrajectory φ U n) := by
  let b := Module.finBasis K L; ext x
  simp only [mem_cotrajectory, mem_ind_submodule_basis_iff b]
  exact ⟨fun h i j hj ↦ by have hij := h j hj i; rwa [← Ind.map_pow, basisPiEquiv_ind_map] at hij,
    fun h j hj i ↦ by rw [← Ind.map_pow, basisPiEquiv_ind_map]; exact h i j hj⟩

/-- Cotrajectory codimension is preserved under `Ind.map` for finite extensions `K ≤ L`. -/
theorem cotrajectoryCodim_ind {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [hV : IsLocallyLinearlyCompact K V] (φ : V →L[K] V) (U : OpenLCSubspace K V) (n : ℕ) :
    cotrajectoryCodim (Ind.map L φ) (Ind.openLCSubspace U).1 n = cotrajectoryCodim φ U.1 n := by
  have _ : IsLinearTopology K V := hV.isLinearTopology
  let b := Module.finBasis K L; let d := Module.finrank K L
  let S : Submodule L (Ind K L V) := Ind.submodule U.1
  let P : Submodule L S := (cotrajectory (Ind.map L φ) S n).comap S.subtype
  let C : Submodule K U.1 := (cotrajectory φ U.1 n).comap U.1.subtype
  have _ := finiteDimensional_quotient_cotrajectory φ U.2.1 U.2.2 n
  let q : S →ₗ[K] (Fin d → (U.1 ⧸ C)) :=
    { toFun := fun p i ↦ C.mkQ ⟨Ind.basisPiEquiv b p.1 i,
        (mem_ind_submodule_basis_iff b U.1 p.1).mp p.2 i⟩
      map_add' := fun p₁ p₂ ↦ funext fun i ↦ by
        rw [Pi.add_apply, ← map_add C.mkQ]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c p ↦ funext fun i ↦ by
        rw [Pi.smul_apply, RingHom.id_apply, ← map_smul C.mkQ]
        congr 1; exact Subtype.ext (by simp) }
  have hker (p : S) : q p = 0 ↔ p ∈ P := by
    rw [funext_iff]
    simp only [q, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, d, C, P, S, Submodule.mem_comap, Submodule.coe_subtype,
      cotrajectory_ind, mem_ind_submodule_basis_iff b]
  let fbar : (S ⧸ P) →ₗ[K] (Fin d → (U.1 ⧸ C)) :=
    let fAdd := QuotientAddGroup.lift P.toAddSubgroup q.toAddMonoidHom fun p hp ↦ (hker p).mpr hp
    { toFun := fAdd, map_add' := fAdd.map_add,
      map_smul' := fun c x ↦ Quotient.inductionOn x fun p ↦ q.map_smul c p }
  have hinj : Function.Injective fbar := fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub] at hxy
    rcases Quotient.exists_rep (x - y) with ⟨p, hp⟩
    refine sub_eq_zero.mp (hp ▸ (Submodule.Quotient.mk_eq_zero P).mpr ((hker p).mp ?_))
    rwa [← hp] at hxy
  have hsurj : Function.Surjective fbar := fun g ↦ by
    choose v hv using fun i ↦ C.mkQ_surjective (g i)
    have hcoord (i) :
        Ind.basisPiEquiv b ((Ind.basisPiEquiv b).symm fun j ↦ (v j).1) i = (v i).1 :=
      congrFun ((Ind.basisPiEquiv b).apply_symm_apply _) i
    refine ⟨P.mkQ ⟨(Ind.basisPiEquiv b).symm fun i ↦ (v i).1,
      (mem_ind_submodule_basis_iff b U.1 _).mpr fun i ↦ hcoord i ▸ (v i).2⟩, funext fun i ↦ ?_⟩
    exact (congrArg C.mkQ (Subtype.ext (hcoord i))).trans (hv i)
  have hfin_K : Module.finrank K (S ⧸ P) = d * cotrajectoryCodim φ U.1 n := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective fbar ⟨hinj, hsurj⟩),
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]; rfl
  have htower := Module.finrank_mul_finrank K L (S ⧸ P)
  rw [hfin_K] at htower; dsimp only [d, S, P] at htower
  rw [cotrajectoryCodim_apply, Ind.coe_openLCSubspace]
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := L)) htower

/-- Local entropy is preserved under `Ind.map` for finite extensions `K ≤ L`. -/
theorem localEntropy_ind {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLocallyLinearlyCompact K V] (φ : V →L[K] V) (U : OpenLCSubspace K V) :
    localEntropy (Ind.map L φ) (Ind.openLCSubspace U) = localEntropy φ U := by
  ext; refine localEntropy_eq_of_tendsto (Ind.map L φ) (Ind.openLCSubspace U) ?_
  exact (tendsto_localEntropy φ U).congr fun n ↦ by simp only [cotrajectoryCodim_ind]

/-- Proposition 4.1(2) for `Ind` on linearly compact `K`-spaces. -/
theorem topEntropy_ind_of_isLinearlyCompact {K : Type v} {L : Type w} {V : Type u} [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (Ind.map L φ) = topEntropy φ := by
  have _ : IsLocallyLinearlyCompact K V := IsLinearlyCompact.isLocallyLinearlyCompact
  have hB : (𝓝 (0 : Ind K L V)).HasBasis (· ∈ Set.range (Ind.openLCSubspace (K := K) (L := L)))
      (fun W ↦ (W.1 : Set (Ind K L V))) :=
    (Ind.hasBasis_openLCSubspace (K := K) (L := L)).to_hasBasis
      (fun U _ ↦ ⟨Ind.openLCSubspace U, ⟨U, rfl⟩, by simp [Ind.coe_openLCSubspace]⟩)
      (by rintro _ ⟨U, rfl⟩; exact ⟨U, trivial, by simp [Ind.coe_openLCSubspace]⟩)
  rw [topEntropy_eq_iSup_basis (Ind.map L φ) hB, iSup_range]; simp_rw [localEntropy_ind]; rfl

/-- Proposition 4.1(2): for every linearly compact `K`-flow `(V, φ)` and finite discrete field
extension `K ≤ L`, `topEntropy (IndLC.map L φ) = topEntropy φ`. -/
theorem topEntropy_indLC {K : Type v} {L : Type w} {V : Type u} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (IndLC.map L φ) = topEntropy φ := by
  have _ : IsLocallyLinearlyCompact K V := IsLinearlyCompact.isLocallyLinearlyCompact
  have _ : IsLocallyLinearlyCompact L (Ind K L V) := Ind.isLocallyLinearlyCompact
  have _ : IsLocallyLinearlyCompact L (IndLC K L V) := IsLinearlyCompact.isLocallyLinearlyCompact
  have hconj : ((Ind.lcEquiv (K := K) (L := L) (V := V)).toContinuousLinearMap.comp
      (Ind.map L φ)).comp (Ind.lcEquiv (K := K) (L := L) (V := V)).symm.toContinuousLinearMap =
      IndLC.map L φ := indLC_clm_ext fun v ↦ by
    change Ind.lcEquiv (Ind.map L φ (Ind.lcEquiv.symm (IndLC.tmk (1 : L) v))) =
      IndLC.map L φ (IndLC.tmk (1 : L) v)
    rw [Ind.lcEquiv_symm_tmk, Ind.map_tmk, Ind.lcEquiv_tmk, IndLC.map_tmk]
  rw [← hconj, topEntropy_congr Ind.lcEquiv (Ind.map L φ), topEntropy_ind_of_isLinearlyCompact]

/-- Proposition 4.1 (`prop:main`): for finite field extensions `F ≤ K ≤ L` (`[L : F] < ∞`, `L`
discrete) and any linearly compact `K`-flow `(V, φ)`, restriction multiplies entropy by `[K : F]`
and linearly compact induction preserves entropy. -/
theorem prop4_1 {F : Type*} {K : Type*} {L : Type*} {V : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [FiniteDimensional F L]
    [TopologicalSpace L] [DiscreteTopology L] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [IsLinearlyCompact K V] (φ : V →L[K] V) :
    let _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite F K L
    topEntropy (Res.map F φ) = (Module.finrank F K : ℝ≥0∞) * topEntropy φ ∧
      topEntropy (IndLC.map L φ) = topEntropy φ := by
  intro _; have _ : FiniteDimensional F K := Module.Finite.left F K L
  exact ⟨topEntropy_res_of_isLinearlyCompact φ, topEntropy_indLC φ⟩

/-! ### Section 4.1: Remark 4.2, Sharp Repair, and Counterexample -/

/-- Remark 4.2 (`main.tex:363` LHS): `IndLC.map K (Res.map F φ)` has `[K : F] * topEntropy φ`. -/
theorem remark4_2_left {F : Type*} {K : Type*} {V : Type*} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace K] [DiscreteTopology K] [FiniteDimensional F K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (IndLC.map K (Res.map F φ)) = (Module.finrank F K : ℝ≥0∞) * topEntropy φ :=
  (topEntropy_indLC (Res.map F φ)).trans (topEntropy_res_of_isLinearlyCompact φ)

/-- Sharp repair of Remark 4.2 (`main.tex:363` RHS): `[L : K] * topEntropy φ`. -/
theorem remark4_2_right_repair {K : Type*} {L : Type*} {V : Type*} [Field K] [Field L]
    [Algebra K L] [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLinearlyCompact K V]
    (φ : V →L[K] V) :
    topEntropy (Res.map K (IndLC.map L φ)) = (Module.finrank K L : ℝ≥0∞) * topEntropy φ :=
  (topEntropy_res_of_isLinearlyCompact (IndLC.map L φ)).trans
    (congrArg ((Module.finrank K L : ℝ≥0∞) * ·) (topEntropy_indLC φ))

/-- Remark 4.2 (`main.tex:364-365`): combining induction and restriction along a degree-`n` field
extension `K ≤ L` realizes a conjugacy to the `n`-dimensional left Bernoulli shift over `K`. -/
theorem remark4_2_generate_bernoulli (K : Type v) (L : Type w) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L] [DiscreteTopology L]
    [FiniteDimensional K L] (n : ℕ) (hn : Module.finrank K L = n) :
    let _ : IsLinearlyCompact K (ℕ → K) := IsLinearlyCompact.pi_field
    ∃ e : Res K L (IndLC K L (ℕ → K)) ≃L[K] (ℕ → (Fin n → K)),
      ((e.toContinuousLinearMap.comp
          (Res.map K (IndLC.map L (leftBernoulliShift (K := K) K)))).comp
            e.symm.toContinuousLinearMap = leftBernoulliShift (K := K) (Fin n → K)) ∧
      topEntropy (Res.map K (IndLC.map L (leftBernoulliShift (K := K) K))) = n := by
  intro _
  have _ : IsLocallyLinearlyCompact L (IndLC K L (ℕ → K)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  have _ : IsLocallyLinearlyCompact K (Res K L (IndLC K L (ℕ → K))) :=
    Res.isLocallyLinearlyCompact
  have _ : IsLinearlyCompact K (Fin n → K) :=
    isLinearlyCompact_iff_finiteDimensional_of_discrete.mpr inferInstance
  have _ : IsLinearlyCompact K (ℕ → (Fin n → K)) := IsLinearlyCompact.pi
  have _ : IsLocallyLinearlyCompact K (ℕ → (Fin n → K)) :=
    IsLinearlyCompact.isLocallyLinearlyCompact
  let b : Module.Basis (Fin n) K L := (Module.finBasis K L).reindex (finCongr hn)
  let eInd : IndLC K L (ℕ → K) ≃L[L] (ℕ → L) :=
    IndLC.piEquivOfPi (ContinuousLinearEquiv.refl K (ℕ → K))
  let e : Res K L (IndLC K L (ℕ → K)) ≃L[K] (ℕ → (Fin n → K)) :=
    ((Res.equivOfEquiv K eInd).trans (Res.piEquiv K L (fun _ : ℕ ↦ L))).trans
      (.piCongrRight fun _ ↦ Res.fieldEquivPi b)
  have hconjInd : eInd.toContinuousLinearMap.comp (IndLC.map L (leftBernoulliShift (K := K) K)) =
      (leftBernoulliShift (K := L) L).comp eInd.toContinuousLinearMap := by
    refine indLC_clm_ext fun v ↦ ?_; ext m; simp [eInd]
  have hpre : e.toContinuousLinearMap.comp
      (Res.map K (IndLC.map L (leftBernoulliShift (K := K) K))) =
      (leftBernoulliShift (K := K) (Fin n → K)).comp e.toContinuousLinearMap := by
    ext x m i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.piCongrRight_apply,
      Res.fieldEquivPi_apply, Res.piEquiv_apply, Res.equivOfEquiv_val, Res.map_val,
      leftBernoulliShift_apply, e]
    rw [show eInd (IndLC.map L (leftBernoulliShift (K := K) K) x.val) =
      leftBernoulliShift (K := L) L (eInd x.val) from DFunLike.congr_fun hconjInd x.val]; rfl
  have hconj : (e.toContinuousLinearMap.comp
      (Res.map K (IndLC.map L (leftBernoulliShift (K := K) K)))).comp
      e.symm.toContinuousLinearMap = leftBernoulliShift (K := K) (Fin n → K) :=
    ContinuousLinearMap.ext fun w ↦ by simpa using DFunLike.congr_fun hpre (e.symm w)
  exact ⟨e, hconj, by rw [← topEntropy_congr e _, hconj, topEntropy_leftBernoulliShift n]⟩

/-- Counterexample to the right-hand equality of Remark 4.2 (`main.tex:363`): for `F = K = ZMod 2`,
`L = GaloisField 2 2`, `V = ℕ → ZMod 2`, `φ = leftBernoulliShift (ZMod 2)`, standing hypotheses
hold while LHS = `1` and RHS = `2`, so the two sides are unequal. -/
theorem remark4_2_counterexample :
    let _ : TopologicalSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    let _ : TopologicalSpace (GaloisField 2 2) := ⊥
    let _ : DiscreteTopology (GaloisField 2 2) := ⟨rfl⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : IsLinearlyCompact (ZMod 2) (ℕ → ZMod 2) := IsLinearlyCompact.pi_field
    let φ := leftBernoulliShift (K := ZMod 2) (ZMod 2)
    FiniteDimensional (ZMod 2) (GaloisField 2 2) ∧
    IsLinearlyCompact (ZMod 2) (ℕ → ZMod 2) ∧
    topEntropy (IndLC.map (ZMod 2) (Res.map (ZMod 2) φ)) = 1 ∧
    topEntropy (Res.map (ZMod 2) (IndLC.map (GaloisField 2 2) φ)) = 2 ∧
    topEntropy (IndLC.map (ZMod 2) (Res.map (ZMod 2) φ)) ≠
      topEntropy (Res.map (ZMod 2) (IndLC.map (GaloisField 2 2) φ)) := by
  intro _ _ _ _ _ _ φ
  have hLHS : topEntropy (IndLC.map (ZMod 2) (Res.map (ZMod 2) φ)) = 1 := by
    rw [remark4_2_left, Module.finrank_self, Nat.cast_one, one_mul,
      topEntropy_leftBernoulliShift_self]
  have hRHS : topEntropy (Res.map (ZMod 2) (IndLC.map (GaloisField 2 2) φ)) = 2 := by
    rw [remark4_2_right_repair, GaloisField.finrank 2 two_ne_zero,
      topEntropy_leftBernoulliShift_self, mul_one]; norm_num
  exact ⟨inferInstance, inferInstance, hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

/-! ### Section 4.2: Block Decomposition, Lemma 4.3, and Theorem 4.4 -/

section BlockCC

variable {K : Type*} {V_c V_d : Type*} [Field K] [AddCommGroup V_c] [Module K V_c]
  [TopologicalSpace V_c] [AddCommGroup V_d] [Module K V_d] [TopologicalSpace V_d]

/-- The `(c, c)` block `p_c ∘ φ ∘ ι_c : V_c →L[K] V_c` induced by `e : (V_c × V_d) ≃L[K] V`. -/
def blockCC {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (e : (V_c × V_d) ≃L[K] V) (φ : V →L[K] V) : V_c →L[K] V_c :=
  ((ContinuousLinearMap.fst K V_c V_d).comp
    ((e.symm.toContinuousLinearMap.comp φ).comp e.toContinuousLinearMap)).comp
    (ContinuousLinearMap.inl K V_c V_d)

theorem blockCC_def {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (e : (V_c × V_d) ≃L[K] V) (φ : V →L[K] V) :
    blockCC e φ = ((ContinuousLinearMap.fst K V_c V_d).comp ((e.symm.toContinuousLinearMap.comp
      φ).comp e.toContinuousLinearMap)).comp (ContinuousLinearMap.inl K V_c V_d) := by rfl

@[simp] theorem blockCC_apply {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (e : (V_c × V_d) ≃L[K] V) (φ : V →L[K] V) (v : V_c) :
    blockCC e φ v = (e.symm (φ (e (v, 0)))).1 := by rfl

@[simp] theorem blockCC_refl (φ : (V_c × V_d) →L[K] (V_c × V_d)) :
    blockCC (ContinuousLinearEquiv.refl K (V_c × V_d)) φ =
      (ContinuousLinearMap.fst K V_c V_d).comp (φ.comp (ContinuousLinearMap.inl K V_c V_d)) := by
  ext v; rfl

/-- Topological entropy of `φ : V →L[K] V` equals that of its `(c, c)` block along any splitting
`e : (V_c × V_d) ≃L[K] V` with `V_c` linearly compact and `V_d` discrete. -/
theorem topEntropy_eq_blockCC {V : Type*} [IsLinearlyCompact K V_c] [DiscreteTopology V_d]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLocallyLinearlyCompact K V]
    (e : (V_c × V_d) ≃L[K] V) (φ : V →L[K] V) : topEntropy φ = topEntropy (blockCC e φ) := by
  have _ : IsLocallyLinearlyCompact K (V_c × V_d) := isLocallyLinearlyCompact_prod_discrete
  rw [← topEntropy_congr e.symm φ]; exact topEntropy_prod_discrete_eq_blockCC _

end BlockCC

/-- Lemma 4.3(1): `Res.map F φ` conjugates along `(Res.prodEquiv F K V_c V_d).symm.trans
(Res.equivOfEquiv F e)` to a splitting whose `(c, c)` block is `Res.map F (blockCC e φ)`. -/
theorem res_block_decomposition {F : Type*} {K : Type*} {V_c V_d V : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [AddCommGroup V_c] [Module K V_c]
    [TopologicalSpace V_c] [IsLinearlyCompact K V_c] [AddCommGroup V_d] [Module K V_d]
    [TopologicalSpace V_d] [DiscreteTopology V_d] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] (e : (V_c × V_d) ≃L[K] V) (φ : V →L[K] V) :
    let eRes : (Res F K V_c × Res F K V_d) ≃L[F] Res F K V :=
      (Res.prodEquiv F K V_c V_d).symm.trans (Res.equivOfEquiv F e)
    IsLinearlyCompact F (Res F K V_c) ∧
    DiscreteTopology (Res F K V_d) ∧
    blockCC eRes (Res.map F φ) = Res.map F (blockCC e φ) :=
  ⟨inferInstance, inferInstance, by ext x; simp [blockCC_apply]⟩

/-- Lemma 4.3(2): `Ind.map L φ` conjugates to a splitting on `IndLC K L V_c × Ind K L V_d` whose
`(c, c)` block equals `IndLC.map L (blockCC e φ)`. -/
theorem ind_block_decomposition {K : Type*} {L : Type*} {V_c V_d V : Type*} [Field K] [Field L]
    [Algebra K L] [TopologicalSpace L] [DiscreteTopology L] [FiniteDimensional K L]
    [AddCommGroup V_c] [Module K V_c] [TopologicalSpace V_c] [IsLinearlyCompact K V_c]
    [AddCommGroup V_d] [Module K V_d] [TopologicalSpace V_d] [DiscreteTopology V_d]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] (e : (V_c × V_d) ≃L[K] V)
    (φ : V →L[K] V) :
    let eInd : (IndLC K L V_c × Ind K L V_d) ≃L[L] Ind K L V :=
      ((Ind.lcEquiv.symm.prodCongr (.refl L (Ind K L V_d))).trans
        (Ind.prodEquiv K L V_c V_d).symm).trans (Ind.equivOfEquiv L e)
    IsLinearlyCompact L (IndLC K L V_c) ∧
    DiscreteTopology (Ind K L V_d) ∧
    blockCC eInd (Ind.map L φ) = IndLC.map L (blockCC e φ) := by
  refine ⟨inferInstance, inferInstance, indLC_clm_ext fun v ↦ ?_⟩
  rw [blockCC_apply, IndLC.map_tmk,
    show ((Ind.lcEquiv.symm.prodCongr (.refl L (Ind K L V_d))).trans
      (Ind.prodEquiv K L V_c V_d).symm).trans (Ind.equivOfEquiv L e)
      (IndLC.tmk (1 : L) v, 0) = Ind.tmk (1 : L) (e (v, 0)) from by
    change Ind.equivOfEquiv L e ((Ind.prodEquiv K L V_c V_d).symm
      (Ind.lcEquiv.symm (IndLC.tmk (1 : L) v), (0 : Ind K L V_d))) = _
    rw [Ind.lcEquiv_symm_tmk, (Ind.tmk_zero_right (1 : L)).symm, Ind.prodEquiv_symm_tmk,
      ← Prod.zero_eq_mk, Ind.tmk_zero_right, add_zero, Ind.equivOfEquiv_tmk], Ind.map_tmk]
  change Ind.lcEquiv (Ind.prodEquiv K L V_c V_d ((Ind.equivOfEquiv L e).symm
    (Ind.tmk (1 : L) (φ (e (v, 0)))))).1 = IndLC.tmk (1 : L) (blockCC e φ v)
  rw [Ind.equivOfEquiv_symm, Ind.equivOfEquiv_tmk, Ind.prodEquiv_tmk, Ind.lcEquiv_tmk]; rfl

/-- Theorem 4.4(1): for every locally linearly compact `K`-flow `(V, φ)` and finite field
extension `F ≤ K`, `topEntropy (Res.map F φ) = [K : F] * topEntropy φ`. -/
theorem topEntropy_res {F : Type*} {K : Type*} {V : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLocallyLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (Res.map F φ) = (Module.finrank F K : ℝ≥0∞) * topEntropy φ := by
  obtain ⟨U⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  obtain ⟨_, _, e, -⟩ := IsLocallyLinearlyCompact.exists_prod_equiv U
  let eRes : (Res F K U.1 × Res F K (V ⧸ U.1)) ≃L[F] Res F K V :=
    (Res.prodEquiv F K U.1 (V ⧸ U.1)).symm.trans (Res.equivOfEquiv F e)
  obtain ⟨_, _, hblock⟩ := res_block_decomposition (F := F) e φ
  have _ : IsLocallyLinearlyCompact F (Res F K V) := Res.isLocallyLinearlyCompact
  rw [topEntropy_eq_blockCC eRes _, hblock, topEntropy_res_of_isLinearlyCompact,
    ← topEntropy_eq_blockCC e φ]

/-- Theorem 4.4(2): for every locally linearly compact `K`-flow `(V, φ)` and finite field
extension `K ≤ L`, `topEntropy (Ind.map L φ) = topEntropy φ`. -/
theorem topEntropy_ind {K : Type*} {L : Type*} {V : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsLocallyLinearlyCompact K V] (φ : V →L[K] V) :
    topEntropy (Ind.map L φ) = topEntropy φ := by
  let _ : TopologicalSpace L := ⊥; let _ : DiscreteTopology L := ⟨rfl⟩
  obtain ⟨U⟩ := (inferInstance : Nonempty (OpenLCSubspace K V))
  obtain ⟨_, _, e, -⟩ := IsLocallyLinearlyCompact.exists_prod_equiv U
  let eInd : (IndLC K L U.1 × Ind K L (V ⧸ U.1)) ≃L[L] Ind K L V :=
    ((Ind.lcEquiv.symm.prodCongr (.refl L (Ind K L (V ⧸ U.1)))).trans
      (Ind.prodEquiv K L U.1 (V ⧸ U.1)).symm).trans (Ind.equivOfEquiv L e)
  obtain ⟨_, _, hblock⟩ := ind_block_decomposition (L := L) e φ
  have _ : IsLocallyLinearlyCompact L (Ind K L V) := Ind.isLocallyLinearlyCompact
  rw [topEntropy_eq_blockCC eInd _, hblock, topEntropy_indLC, ← topEntropy_eq_blockCC e φ]

/-- Theorem 4.4 (`thm:main`): for finite field extensions `F ≤ K ≤ L` (`[L : F] < ∞`) and every
locally linearly compact `K`-flow `(V, φ)`, restriction multiplies entropy by `[K : F]` and
induction preserves entropy. -/
theorem thm4_4 {F : Type*} {K : Type*} {L : Type*} {V : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [FiniteDimensional F L]
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsLocallyLinearlyCompact K V]
    (φ : V →L[K] V) :
    topEntropy (Res.map F φ) = (Module.finrank F K : ℝ≥0∞) * topEntropy φ ∧
      topEntropy (Ind.map L φ) = topEntropy φ := by
  have _ : FiniteDimensional F K := Module.Finite.left F K L
  have _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite F K L
  exact ⟨topEntropy_res φ, topEntropy_ind φ⟩

/-- Non-vacuity witness for Theorem 4.4 on the genuine non-linearly-compact, non-discrete locally
linearly compact space `V = (ℕ → ZMod 2) × (ℕ →₀ ZMod 2)`. -/
theorem thm4_4_nonvacuity_witness :
    let _ : TopologicalSpace (ZMod 2) := ⊥; let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    let _ : TopologicalSpace (GaloisField 2 2) := ⊥
    let _ : DiscreteTopology (GaloisField 2 2) := ⟨rfl⟩
    let _ : TopologicalSpace (ℕ →₀ ZMod 2) := ⊥; let _ : DiscreteTopology (ℕ →₀ ZMod 2) := ⟨rfl⟩
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let V := (ℕ → ZMod 2) × (ℕ →₀ ZMod 2)
    let φ : V →L[ZMod 2] V :=
      (leftBernoulliShift (K := ZMod 2) (ZMod 2)).prodMap
        (ContinuousLinearMap.id (ZMod 2) (ℕ →₀ ZMod 2))
    IsLocallyLinearlyCompact (ZMod 2) V ∧
    ¬ IsLinearlyCompact (ZMod 2) V ∧
    ¬ DiscreteTopology V ∧
    topEntropy φ = 1 ∧
    topEntropy (Res.map (ZMod 2) φ) = 1 ∧
    topEntropy (Ind.map (GaloisField 2 2) φ) = 1 ∧
    topEntropy (Res.map (ZMod 2) (Ind.map (GaloisField 2 2) φ)) = 2 := by
  intro _ _ _ _ _ _ _ V φ
  have _ : IsLinearlyCompact (ZMod 2) (ℕ → ZMod 2) := IsLinearlyCompact.pi_field
  have hnotLC : ¬ IsLinearlyCompact (ZMod 2) V := fun _ ↦ by
    have _ : FiniteDimensional (ZMod 2) (ℕ →₀ ZMod 2) :=
      isLinearlyCompact_iff_finiteDimensional_of_discrete.mp (IsLinearlyCompact.of_surjective
        (ContinuousLinearMap.snd (ZMod 2) (ℕ → ZMod 2) _) Prod.snd_surjective)
    have _ : Finite (ℕ →₀ ZMod 2) := Module.finite_of_finite (ZMod 2)
    have _ : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2))
      (Finsupp.single_left_injective one_ne_zero)
    exact not_finite ℕ
  have hnotDisc : ¬ DiscreteTopology V := fun _ ↦ by
    have hopen : IsOpen ({(0 : ℕ → ZMod 2)} : Set (ℕ → ZMod 2)) := by
      rw [show ({(0 : ℕ → ZMod 2)} : Set _) = (fun x ↦ (x, (0 : ℕ →₀ ZMod 2))) ⁻¹' {0} from
        Set.ext fun x ↦ by simp [Prod.ext_iff]]
      exact (isOpen_discrete _).preimage (continuous_id.prodMk continuous_const)
    obtain ⟨U, ⟨F, hUF⟩, hUsub⟩ :=
      (hasBasis_goodSubspace (K := ZMod 2) ℕ).mem_iff.mp (hopen.mem_nhds rfl)
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
    have hmem : Pi.single n (1 : ZMod 2) ∈ (U.1 : Set (ℕ → ZMod 2)) := by
      rw [hUF]; exact fun i hi ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hn) _
    have h0 := congrFun (Set.mem_singleton_iff.mp (hUsub hmem)) n
    simp [Pi.single_eq_same] at h0
  have hφ : topEntropy φ = 1 := by
    rw [topEntropy_prod_discrete_eq_blockCC φ, show (ContinuousLinearMap.fst (ZMod 2) (ℕ → ZMod 2)
        (ℕ →₀ ZMod 2)).comp (φ.comp (ContinuousLinearMap.inl (ZMod 2) (ℕ → ZMod 2)
        (ℕ →₀ ZMod 2))) = leftBernoulliShift (K := ZMod 2) (ZMod 2) from by ext x n; rfl,
      topEntropy_leftBernoulliShift_self]
  have _ : IsLocallyLinearlyCompact (ZMod 2) V := isLocallyLinearlyCompact_prod_discrete
  have _ : IsLocallyLinearlyCompact (GaloisField 2 2)
      (Ind (ZMod 2) (GaloisField 2 2) V) := Ind.isLocallyLinearlyCompact
  exact ⟨isLocallyLinearlyCompact_prod_discrete, hnotLC, hnotDisc, hφ,
    by rw [topEntropy_res, Module.finrank_self, Nat.cast_one, one_mul, hφ],
    by rw [topEntropy_ind, hφ],
    by rw [topEntropy_res, topEntropy_ind, hφ, mul_one,
      GaloisField.finrank 2 two_ne_zero]; norm_num⟩

end Papers.arxiv_1809_02144
