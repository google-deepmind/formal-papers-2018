module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1807_02533.PartialIsometries
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Finite-Dimensional Matrix Dilations and Commutants

Formalizes the finite-dimensional dilation representation and commutant characterization lemmas
in Section 7 (Lemma 7.18, Definition 7.24, Remark 7.26, Example 7.27) of Arthur J. Parzygnat,
*"Stinespring's construction as an adjunction"* (`arXiv:1807.02533v2`, *Compositionality* 1,
Issue 2 (2019)):

- `matrixTensorEquivOfRep`, `finDimStinespringDilation_iso`,
  `finDimStinespringDilation_dim_eq_of_unitaryEquiv`: decomposition of any unital
  $^*$-representation $\pi : M_n(\mathbb{C}) \to \mathcal{B}(\mathcal{H})$ as
  $A \mapsto A \otimes \mathds{1}_{H_0}$ (and $A \otimes \mathds{1}_p$ when $\mathcal{H}$ is
  finite dimensional), together with uniqueness of the multiplicity $p$ up to unitary equivalence
  (Lemma 7.18).
- `commutantSubalgebra`, `commutantStarSubalgebra`, `isClosed_commutant`: definition of the
  commutant $S' \subseteq \mathcal{A}$ and topological closedness / $C^*$-subalgebra structure
  (Definition 7.24, Remark 7.26).
- `commutant_top_eq_scalars`, `intertwiner_tensor_id_right`,
  `commutant_includeLeft_eq_includeRight`, `commutant_matrixRep_eq`: exact characterizations of
  $\mathcal{B}(\mathcal{H})' = \mathbb{C}\mathrm{id}_{\mathcal{H}}$,
  $(\mathcal{B}(\mathcal{H}) \otimes \mathrm{id}_{\mathcal{K}})' = \mathrm{id}_{\mathcal{H}}
  \otimes \mathcal{B}(\mathcal{K})$, and $\pi(M_n(\mathbb{C}))' =
  R^*(\mathds{1}_n \otimes M_p(\mathbb{C}))R$ (Example 7.27).
- `BlockSpace`, `blockDiagOp`, `blockSumRep`, `blockIntertwiner_eq`,
  `commutant_blockSumRep_eq`: block-diagonal direct sum spaces, operators, representations, and
  commutant $\bigboxplus_j (M_{n_j} \otimes \mathds{1}_{c_j})' =
  \bigboxplus_j (\mathds{1}_{n_j} \otimes M_{c_j})$ (Example 7.27).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct

section MatrixDilationDecomposition

/-- Standard matrix unit $E_{ij} \in M_n(\mathbb{C})$
(Lemma 7.18). -/
noncomputable def matrixUnit {n : ℕ} (i j : Fin n) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))

theorem matrixUnit_star {n : ℕ} (i j : Fin n) :
    star (matrixUnit i j) = matrixUnit j i := by
  ext a b
  rw [matrixUnit, matrixUnit, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
    CStarMatrix.ofMatrix_apply]
  by_cases h1 : j = a <;> by_cases h2 : i = b <;>
    simp [Matrix.single, h1, h2]

theorem matrixUnit_mul {n : ℕ} (i j k l : Fin n) :
    matrixUnit i j * matrixUnit k l = if j = k then matrixUnit i l else 0 := by
  ext a b
  rw [CStarMatrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, matrixUnit, CStarMatrix.ofMatrix_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hai : i = a <;> by_cases hbl : l = b <;> simp [Matrix.single, hai, hbl]
    · intro r _ hrj
      simp [Matrix.single, hrj.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · simp only [hjk, ↓reduceIte]
    simp only [CStarMatrix.zero_apply, matrixUnit, CStarMatrix.ofMatrix_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : j = r
    · subst hrj; simp [Matrix.single, Ne.symm hjk]
    · simp [Matrix.single, hrj]

theorem sum_matrixUnit_diag {n : ℕ} :
    ∑ i : Fin n, matrixUnit i i = (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply, matrixUnit, CStarMatrix.ofMatrix_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [Matrix.single, hab]
  · intro i _ hia; simp [Matrix.single, hia]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem eq_sum_matrixUnit {n : ℕ} (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    A = ∑ i : Fin n, ∑ j : Fin n, A i j • matrixUnit i j := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, matrixUnit,
    CStarMatrix.ofMatrix_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; simp [Matrix.single, hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hia]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private theorem toEuclideanCLM_matrixUnit_single {n : ℕ} (i j k : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (matrixUnit i j))
        (EuclideanSpace.single k (1 : ℂ)) =
      if j = k then EuclideanSpace.single i (1 : ℂ) else 0 := by
  ext a
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [matrixUnit, Equiv.symm_apply_apply, PiLp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hai : i = a <;> simp [Matrix.single, hai, eq_comm]
    · intro r _ hrj; simp [hrj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · simp only [hjk, ↓reduceIte, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrk : r = k
    · subst hrk; simp [Matrix.single, hjk]
    · simp [hrk]

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    v = ∑ i : Fin n, (v i) • EuclideanSpace.single i (1 : ℂ) := by
  ext a
  change v a = (∑ i : Fin n, (v i) • EuclideanSpace.single i (1 : ℂ)).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Multiplicity subspace $\mathcal{H}_0 = \mathrm{ran}(\pi(E_{00})) = \ker(1 - \pi(E_{00}))$
associated to a unital $^*$-representation $\pi : M_n(\mathbb{C}) \to \mathcal{B}(\mathcal{H})$
with `0 < n`. -/
noncomputable def matrixRepMultiplicitySubspace {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) : Submodule ℂ H :=
  (ContinuousLinearMap.id ℂ H - π (matrixUnit ⟨0, hn⟩ ⟨0, hn⟩)).ker

theorem isClosed_matrixRepMultiplicitySubspace {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (matrixRepMultiplicitySubspace hn π : Set H) :=
  ContinuousLinearMap.isClosed_ker _

theorem mem_matrixRepMultiplicitySubspace_iff {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : H) :
    x ∈ matrixRepMultiplicitySubspace hn π ↔ π (matrixUnit ⟨0, hn⟩ ⟨0, hn⟩) x = x := by
  change x ∈ LinearMap.ker ((ContinuousLinearMap.id ℂ H -
      π (matrixUnit ⟨0, hn⟩ ⟨0, hn⟩) : H →L[ℂ] H) : H →ₗ[ℂ] H) ↔ _
  rw [LinearMap.mem_ker]
  change (ContinuousLinearMap.id ℂ H - π (matrixUnit ⟨0, hn⟩ ⟨0, hn⟩)) x = 0 ↔ _
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

theorem exists_fin_tensor_elem {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (z : E ⊗[ℂ] F) :
    ∃ (m : ℕ) (v : Fin m → E) (x : Fin m → F), z = ∑ r : Fin m, v r ⊗ₜ[ℂ] x r := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S.card, fun r ↦ (S.equivFin.symm r).1.1, fun r ↦ (S.equivFin.symm r).1.2,
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm _).symm⟩

/-- Algebraic tensor-product map $\mathbb{C}^n \otimes V \to \mathcal{H}$ sending
$e_i \otimes x \mapsto \pi(E_{i0}) x$ (Lemma 7.18). -/
noncomputable def matrixTensorLift {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    EuclideanSpace ℂ (Fin n) ⊗[ℂ] matrixRepMultiplicitySubspace hn π →ₗ[ℂ] H :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun x ↦ ∑ i : Fin n, (v i) • π (matrixUnit i ⟨0, hn⟩) x.1
          map_add' := fun x y ↦ by
            simp only [Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [SetLike.val_smul, map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply] }
      map_add' := fun v w ↦ by
        ext x
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c v ↦ by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }

theorem matrixTensorLift_tmul {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : EuclideanSpace ℂ (Fin n)) (x : matrixRepMultiplicitySubspace hn π) :
    matrixTensorLift hn π (v ⊗ₜ[ℂ] x) = ∑ i : Fin n, (v i) • π (matrixUnit i ⟨0, hn⟩) x.1 :=
  rfl

private theorem matrixRep_matrixUnit_mul {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (i j k l : Fin n) :
    π (matrixUnit i j) * π (matrixUnit k l) =
      if j = k then π (matrixUnit i l) else 0 := by
  rw [← map_mul, matrixUnit_mul]
  by_cases hjk : j = k <;> simp [hjk]

theorem matrixTensorLift_inner {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ∀ z₁ z₂ : EuclideanSpace ℂ (Fin n) ⊗[ℂ] matrixRepMultiplicitySubspace hn π,
      ⟪matrixTensorLift hn π z₁, matrixTensorLift hn π z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
  let H₀ := matrixRepMultiplicitySubspace hn π
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → Fin n → (H →L[ℂ] H) := fun i j ↦ π (matrixUnit i j)
  have he_star : ∀ i j : Fin n, (e i j).adjoint = e j i := fun i j ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (π (matrixUnit i j)) = π (matrixUnit j i)
    rw [← map_star, matrixUnit_star]
  have htmul : ∀ (v w : EuclideanSpace ℂ (Fin n)) (x y : H₀),
      ⟪matrixTensorLift hn π (v ⊗ₜ[ℂ] x), matrixTensorLift hn π (w ⊗ₜ[ℂ] y)⟫_ℂ =
        ⟪v ⊗ₜ[ℂ] x, w ⊗ₜ[ℂ] y⟫_ℂ := fun v w x y ↦ by
    rw [matrixTensorLift_tmul, matrixTensorLift_tmul, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have hterm : ∀ i j : Fin n,
        ⟪e i i₀ x.1, e j i₀ y.1⟫_ℂ = if i = j then ⟪x, y⟫_ℂ else 0 := fun i j ↦ by
      have hx0 : e i₀ i₀ x.1 = x.1 := (mem_matrixRepMultiplicitySubspace_iff hn π x.1).mp x.2
      have hy0 : e i₀ i₀ y.1 = y.1 := (mem_matrixRepMultiplicitySubspace_iff hn π y.1).mp y.2
      rw [← ContinuousLinearMap.adjoint_inner_right, he_star i i₀]
      change ⟪x.1, (π (matrixUnit i₀ i) * π (matrixUnit j i₀)) y.1⟫_ℂ = _
      rw [matrixRep_matrixUnit_mul π i₀ i j i₀]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact congrArg (⟪x.1, ·⟫_ℂ) hy0
      · simp [hij]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (v i) * (w j * ⟪e i i₀ x.1, e j i₀ y.1⟫_ℂ)) =
        (∑ i : Fin n, starRingEnd ℂ (v i) * w i) * ⟪x, y⟫_ℂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [hterm i i, mul_assoc]
      · intro j _ hji; simp [hterm i j, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, TensorProduct.inner_tmul]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  intro z₁ z₂
  refine TensorProduct.inductionOn z₁ (fun v x ↦ ?_) (fun a b ha hb ↦ ?_)
  · refine TensorProduct.inductionOn z₂ (fun w y ↦ htmul v w x y) (fun c d hc hd ↦ ?_)
    rw [map_add, inner_add_right, inner_add_right, hc, hd]
  · rw [map_add, inner_add_left, inner_add_left, ha, hb]

/-- Canonical isometric embedding `ℂ^n ⊗̂ H₀ →ₗᵢ[ℂ] H` decomposing a representation of `M_n(ℂ)`
onto its multiplicity subspace `H₀ = ran(π(E_{00}))`. -/
noncomputable def matrixTensorForward {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (matrixRepMultiplicitySubspace hn π) →ₗᵢ[ℂ] H :=
  ((matrixTensorLift hn π).isometryOfInner (matrixTensorLift_inner hn π)).fromCompletion

theorem matrixTensorForward_tmul {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : EuclideanSpace ℂ (Fin n)) (x : matrixRepMultiplicitySubspace hn π) :
    matrixTensorForward hn π (HilbertTensor.tmul ℂ v x) =
      ∑ i : Fin n, (v i) • π (matrixUnit i ⟨0, hn⟩) x.1 := by
  rw [matrixTensorForward, HilbertTensor.tmul_def, LinearIsometry.fromCompletion_apply_coe,
    LinearMap.coe_isometryOfInner]
  rfl

theorem matrixTensorForward_surjective {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    Function.Surjective (matrixTensorForward hn π) := by
  let H₀ := matrixRepMultiplicitySubspace hn π
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → Fin n → (H →L[ℂ] H) := fun i j ↦ π (matrixUnit i j)
  have he_sum : ∑ i : Fin n, e i i = 1 := by
    change ∑ i : Fin n, π (matrixUnit i i) = 1
    rw [← map_sum, sum_matrixUnit_diag, map_one]
  intro y
  let w : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) H₀ :=
    ∑ i : Fin n, HilbertTensor.tmul ℂ (EuclideanSpace.single i (1 : ℂ))
      ⟨e i₀ i y, (mem_matrixRepMultiplicitySubspace_iff hn π _).mpr (by
        change (π (matrixUnit i₀ i₀) * π (matrixUnit i₀ i)) y = π (matrixUnit i₀ i) y
        rw [matrixRep_matrixUnit_mul]; simp)⟩
  refine ⟨w, ?_⟩
  dsimp only [w]
  rw [map_sum]
  have hterm : ∀ i : Fin n, matrixTensorForward hn π
      (HilbertTensor.tmul ℂ (EuclideanSpace.single i (1 : ℂ))
        ⟨e i₀ i y, (mem_matrixRepMultiplicitySubspace_iff hn π _).mpr (by
          change (π (matrixUnit i₀ i₀) * π (matrixUnit i₀ i)) y = π (matrixUnit i₀ i) y
          rw [matrixRep_matrixUnit_mul]; simp)⟩) = e i i y := fun i ↦ by
    rw [matrixTensorForward_tmul, Finset.sum_eq_single i]
    · simp only [PiLp.single_apply, ↓reduceIte, one_smul]
      change (π (matrixUnit i i₀) * π (matrixUnit i₀ i)) y = π (matrixUnit i i) y
      rw [matrixRep_matrixUnit_mul]; simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hterm]
  rw [← sum_apply, he_sum]
  rfl

/-- For any unital $^*$-representation $\pi : M_n(\mathbb{C}) \to \mathcal{B}(\mathcal{H})$ with
`0 < n` on any complex Hilbert space `H`, there is a canonical unitary equivalence
`H ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (matrixRepMultiplicitySubspace hn π)`
sending `π(A)` to `A ⊗ 1`. -/
noncomputable def matrixTensorEquivOfRep {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    H ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (matrixRepMultiplicitySubspace hn π) :=
  (LinearIsometryEquiv.ofSurjective (matrixTensorForward hn π)
    (matrixTensorForward_surjective hn π)).symm

theorem matrixTensorEquivOfRep_intertwines {n : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    let R := matrixTensorEquivOfRep hn π
    ((R : H →L[ℂ] _) : H →L[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (matrixRepMultiplicitySubspace hn π)).comp
      ((π A).comp (R.symm : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n))
        (matrixRepMultiplicitySubspace hn π) →L[ℂ] H)) =
      HilbertTensor.mapL
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
        (.id ℂ (matrixRepMultiplicitySubspace hn π)) := by
  let H₀ := matrixRepMultiplicitySubspace hn π
  let _ : CompleteSpace H₀ := (isClosed_matrixRepMultiplicitySubspace hn π).completeSpace_coe
  let R := matrixTensorEquivOfRep hn π
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → Fin n → (H →L[ℂ] H) := fun i j ↦ π (matrixUnit i j)
  have hsingle : ∀ (k : Fin n) (x : H₀),
      (R.symm : _ →L[ℂ] H) (HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) x) =
        e k i₀ x.1 := fun k x ↦ by
    change R.symm (HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) x) = e k i₀ x.1
    dsimp only [R, matrixTensorEquivOfRep]
    rw [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_ofSurjective,
      matrixTensorForward_tmul]
    change ∑ i : Fin n, (EuclideanSpace.single k (1 : ℂ) i) • e i i₀ x.1 = e k i₀ x.1
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hunit : ∀ (i j k : Fin n) (x : H₀),
      (R : H →L[ℂ] _) (e i j (R.symm (HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) x))) =
        HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (matrixUnit i j)))
          (.id ℂ H₀) (HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) x) :=
    fun i j k x ↦ by
      change R (e i j ((R.symm : _ →L[ℂ] H)
        (HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) x))) = _
      rw [hsingle k x]
      change R ((π (matrixUnit i j) * π (matrixUnit k i₀)) x.1) = _
      rw [matrixRep_matrixUnit_mul, HilbertTensor.mapL_tmul, toEuclideanCLM_matrixUnit_single,
        ContinuousLinearMap.id_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        rw [← hsingle i x]
        exact R.apply_symm_apply _
      · simp [hjk]
  have hsum_tmul : ∀ (w : EuclideanSpace ℂ (Fin n)) (y : H₀),
      HilbertTensor.tmul ℂ w y =
        ∑ k : Fin n, (w k) • HilbertTensor.tmul ℂ (EuclideanSpace.single k (1 : ℂ)) y := by
    intro w y
    conv_lhs => rw [euclideanSpace_eq_sum_single w, ← HilbertTensor.tmulLeft_apply y]
    simp only [map_sum, map_smul, HilbertTensor.tmulLeft_apply]
  refine HilbertTensor.hom_ext fun v x ↦ ?_
  rw [hsum_tmul v x]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (v k • ·) ?_
  rw [eq_sum_matrixUnit A]
  have hsymm_sum : CStarMatrix.ofMatrix.symm (∑ i : Fin n, ∑ j : Fin n, A i j • matrixUnit i j) =
      ∑ i : Fin n, ∑ j : Fin n, A i j • CStarMatrix.ofMatrix.symm (matrixUnit i j) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply]
  rw [hsymm_sum]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
  simp only [sum_apply, smul_apply]
  conv_rhs =>
    rw [← HilbertTensor.tmulLeft_apply x]
    simp only [map_sum, map_smul, HilbertTensor.tmulLeft_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (A i j • ·) ?_
  have hu := hunit i j k x
  rw [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply] at hu
  exact hu

/-- Canonical inclusion `A ↦ A ⊗ 1_p` of `CStarMatrix (Fin n) (Fin n) ℂ` into
`B(ℂ^n ⊗̂ ℂ^p)` (Equation (7.20)). -/
noncomputable def matrixTensorLeftRep (n p : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
      (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) →L[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))) :=
  (HilbertTensor.includeLeftStarAlgHom ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))).comp
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toStarAlgHom.comp
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.toStarAlgHom)

@[simp] theorem matrixTensorLeftRep_apply (n p : ℕ) (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    matrixTensorLeftRep n p A =
      HilbertTensor.mapL (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
        (.id ℂ (EuclideanSpace ℂ (Fin p))) := by
  simp [matrixTensorLeftRep]
  rfl

private theorem finDimMatrixTensor_intertwines {n p : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (e : matrixRepMultiplicitySubspace hn π ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p))
    (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    let R : H ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) :=
      (matrixTensorEquivOfRep hn π).trans
        (HilbertTensor.congrIsometry (.refl ℂ (EuclideanSpace ℂ (Fin n))) e)
    (R : H →L[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))) ∘L
        π A ∘L
        (R.symm : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) →L[ℂ] H) =
      matrixTensorLeftRep n p A := by
  intro R
  let H₀ := matrixRepMultiplicitySubspace hn π
  let En := EuclideanSpace ℂ (Fin n)
  let Ep := EuclideanSpace ℂ (Fin p)
  let R₀ := matrixTensorEquivOfRep hn π
  let C := HilbertTensor.congrIsometry (.refl ℂ En) e
  let R₀clm : H →L[ℂ] HilbertTensor ℂ En H₀ := R₀.toLinearIsometry.toContinuousLinearMap
  let R₀symm : HilbertTensor ℂ En H₀ →L[ℂ] H := R₀.symm.toLinearIsometry.toContinuousLinearMap
  let Cclm : HilbertTensor ℂ En H₀ →L[ℂ] HilbertTensor ℂ En Ep :=
    C.toLinearIsometry.toContinuousLinearMap
  let Csymm : HilbertTensor ℂ En Ep →L[ℂ] HilbertTensor ℂ En H₀ :=
    C.symm.toLinearIsometry.toContinuousLinearMap
  let eclm : H₀ →L[ℂ] Ep := e.toLinearIsometry.toContinuousLinearMap
  let esymm : Ep →L[ℂ] H₀ := e.symm.toLinearIsometry.toContinuousLinearMap
  have hR : (R : H →L[ℂ] HilbertTensor ℂ En Ep) = Cclm ∘L R₀clm := by
    ext x; rfl
  have hRsymm : (R.symm : HilbertTensor ℂ En Ep →L[ℂ] H) = R₀symm ∘L Csymm := by
    ext y; rfl
  have hC : Cclm = HilbertTensor.mapL (.id ℂ En) eclm := by
    have h1 := HilbertTensor.toContinuousLinearMap_congrIsometry (.refl ℂ En) e
    have h2 : (C : HilbertTensor ℂ En H₀ →L[ℂ] HilbertTensor ℂ En Ep) = Cclm := by ext x; rfl
    have h3 : (e : H₀ →L[ℂ] Ep) = eclm := by ext x; rfl
    rw [← h2, ← h3]; simpa [C] using h1
  have hCsymm : Csymm = HilbertTensor.mapL (.id ℂ En) esymm := by
    have h1 := HilbertTensor.toContinuousLinearMap_congrIsometry (.refl ℂ En) e.symm
    have h2 : (HilbertTensor.congrIsometry (.refl ℂ En) e.symm :
        HilbertTensor ℂ En Ep →L[ℂ] HilbertTensor ℂ En H₀) = Csymm :=
      HilbertTensor.hom_ext fun u v ↦ by simp [Csymm, C]; rfl
    have h3 : (e.symm : Ep →L[ℂ] H₀) = esymm := by ext x; rfl
    rw [← h2, ← h3]; simpa using h1
  have hR₀ : R₀clm ∘L π A ∘L R₀symm =
      HilbertTensor.mapL (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
        (.id ℂ H₀) := by
    rw [← matrixTensorEquivOfRep_intertwines hn π A]
    ext x; rfl
  have hee : eclm ∘L esymm = ContinuousLinearMap.id ℂ Ep := by
    ext y; simp [eclm, esymm]
  calc (R : H →L[ℂ] HilbertTensor ℂ En Ep) ∘L π A ∘L (R.symm : HilbertTensor ℂ En Ep →L[ℂ] H)
      = Cclm ∘L (R₀clm ∘L π A ∘L R₀symm) ∘L Csymm := by
          rw [hR, hRsymm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = (HilbertTensor.mapL (.id ℂ En) eclm) ∘L
          (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
            (.id ℂ H₀)) ∘L
          (HilbertTensor.mapL (.id ℂ En) esymm) := by
          rw [hR₀, hC, hCsymm]
    _ = matrixTensorLeftRep n p A := by
          rw [← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp,
            ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
            ContinuousLinearMap.id_comp, hee, matrixTensorLeftRep_apply]

/-- Lemma 7.18: every finite-dimensional Stinespring
representation `(ℂ^k, H, π, V)` of an OCP map `φ : M_n(ℂ) →CP B(ℂ^k)` with `0 < n` is
unitarily isomorphic (via `(id, R)`) to `(ℂ^k, ℂ^n ⊗̂ ℂ^p, i, R V)` where `i(A) = A ⊗ 1_p`
and `p = dim(ran(π(E_{00})))` (`0 < p` when `Nontrivial H`). -/
theorem finDimStinespringDilation_iso (k n : ℕ) (hn : 0 < n)
    (φ : CStarMatrix (Fin n) (Fin n) ℂ →CP
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)))
    (S : StinespringRep.{0, 0} (A := CAlg.of (CStarMatrix (Fin n) (Fin n) ℂ))
      ⟨EuclideanSpace ℂ (Fin k), φ⟩)
    [FiniteDimensional ℂ S.hilbert] :
    ∃ (p : ℕ) (R : S.hilbert ≃ₗᵢ[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))),
      (Nontrivial S.hilbert → 0 < p) ∧
      (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
        (R : _ →L[ℂ] _) ∘L S.rep A ∘L (R.symm : _ →L[ℂ] _) = matrixTensorLeftRep n p A) ∧
      (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
        φ A = ((R : _ →L[ℂ] _).comp S.anchor).adjoint ∘L matrixTensorLeftRep n p A ∘L
          ((R : _ →L[ℂ] _).comp S.anchor)) := by
  let H₀ := matrixRepMultiplicitySubspace hn S.rep
  let _ : CompleteSpace H₀ := (isClosed_matrixRepMultiplicitySubspace hn S.rep).completeSpace_coe
  let p : ℕ := Module.finrank ℂ H₀
  let b : OrthonormalBasis (Fin p) ℂ H₀ := stdOrthonormalBasis ℂ H₀
  let R₀ := matrixTensorEquivOfRep hn S.rep
  let C := HilbertTensor.congrIsometry (.refl ℂ (EuclideanSpace ℂ (Fin n))) b.repr
  let R : S.hilbert ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) :=
    R₀.trans C
  have hrep : ∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      (R : _ →L[ℂ] _) ∘L S.rep A ∘L (R.symm : _ →L[ℂ] _) = matrixTensorLeftRep n p A :=
    finDimMatrixTensor_intertwines hn S.rep b.repr
  refine ⟨p, R, fun hnt ↦ ?_, hrep, fun A ↦ ?_⟩
  · by_contra hp0
    have hp_eq : p = 0 := Nat.eq_zero_of_not_pos hp0
    have hfin0 : Module.finrank ℂ H₀ = 0 := hp_eq
    have hsubH₀ : Subsingleton H₀ := (Module.finrank_zero_iff (R := ℂ) (M := H₀)).mp hfin0
    have hsubT : Subsingleton (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) H₀) := by
      refine ⟨fun u v ↦ ?_⟩
      have hu : u = 0 := by
        refine HilbertTensor.ext_inner_tmul_left fun a x ↦ ?_
        rw [Subsingleton.elim x 0, HilbertTensor.tmul_zero, inner_zero_left, inner_zero_left]
      have hv : v = 0 := by
        refine HilbertTensor.ext_inner_tmul_left fun a x ↦ ?_
        rw [Subsingleton.elim x 0, HilbertTensor.tmul_zero, inner_zero_left, inner_zero_left]
      exact hu.trans hv.symm
    exact not_nontrivial_iff_subsingleton.mpr R₀.toEquiv.subsingleton hnt
  · let Rclm : S.hilbert →L[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) :=
      (R : S.hilbert →L[ℂ] _)
    let Rsymm :
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) →L[ℂ] S.hilbert :=
      (R.symm : _ →L[ℂ] S.hilbert)
    have hA : S.rep A = Rsymm ∘L matrixTensorLeftRep n p A ∘L Rclm := by
      have hRR : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ S.hilbert := by
        ext x; simp [Rsymm, Rclm]
      calc S.rep A
          = (Rsymm ∘L Rclm) ∘L S.rep A ∘L (Rsymm ∘L Rclm) := by
              rw [hRR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
        _ = Rsymm ∘L (Rclm ∘L S.rep A ∘L Rsymm) ∘L Rclm := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = Rsymm ∘L matrixTensorLeftRep n p A ∘L Rclm := by
              rw [hrep A]
    have hcomp := (S.compress_eq A).symm
    rw [hA] at hcomp
    have hadj : Rclm.adjoint = Rsymm := LinearIsometryEquiv.adjoint_eq_symm R
    rw [ContinuousLinearMap.adjoint_comp, hadj]
    simpa only [ContinuousLinearMap.comp_assoc] using hcomp

/-- Unitary equivalence between tensor spaces $\mathbb{C}^n \otimes \mathbb{C}^p$ and
$\mathbb{C}^n \otimes \mathbb{C}^q$ with `0 < n` forces equal multiplicities `p = q`
(Lemma 7.18 / Theorem 7.30). -/
theorem finDimStinespringDilation_dim_eq_of_unitaryEquiv {n p q : ℕ} (hn : 0 < n)
    (U : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q))) :
    p = q := by
  have hfin : Module.finrank ℂ
      (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))) =
      Module.finrank ℂ
        (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin q))) :=
    U.toLinearEquiv.finrank_eq
  have hrank : ∀ m : ℕ, Module.finrank ℂ
      (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m))) = n * m := fun m ↦ by
    have hdim : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :=
      inferInstance
    have hdense : (LinearMap.range
        (UniformSpace.Completion.toComplL :
          EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ]
            HilbertTensor ℂ (EuclideanSpace ℂ (Fin n))
              (EuclideanSpace ℂ (Fin m))).toLinearMap).topologicalClosure = ⊤ := by
      rw [eq_top_iff]; intro w _
      exact UniformSpace.Completion.denseRange_coe.induction_on w
        (Submodule.isClosed_topologicalClosure _) fun t ↦
          Submodule.le_topologicalClosure _ ⟨t, rfl⟩
    have hsurj : Function.Surjective
        (UniformSpace.Completion.toComplL :
          EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ]
            HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m))) := by
      have hcl : IsClosed ((LinearMap.range
          (UniformSpace.Completion.toComplL :
            EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ]
              HilbertTensor ℂ (EuclideanSpace ℂ (Fin n))
                (EuclideanSpace ℂ (Fin m))).toLinearMap : Submodule ℂ _) :
          Set (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)))) :=
        (LinearMap.range (UniformSpace.Completion.toComplL :
          EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ]
            HilbertTensor ℂ (EuclideanSpace ℂ (Fin n))
              (EuclideanSpace ℂ (Fin m))).toLinearMap).isClosed_of_finiteDimensional
      exact LinearMap.range_eq_top.mp (by rw [← hcl.submodule_topologicalClosure_eq, hdense])
    let e : (EuclideanSpace ℂ (Fin n) ⊗[ℂ] EuclideanSpace ℂ (Fin m)) ≃ₗ[ℂ]
        HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)) :=
      LinearEquiv.ofBijective UniformSpace.Completion.toComplL.toLinearMap
        ⟨fun x y h ↦ UniformSpace.Completion.coe_injective _ h, hsurj⟩
    rw [← e.finrank_eq, Module.finrank_tensorProduct, finrank_euclideanSpace,
      finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin]
  rw [hrank p, hrank q] at hfin
  exact Nat.eq_of_mul_eq_mul_left hn hfin

end MatrixDilationDecomposition

section Commutants

/-- Commutant $S' \subseteq A$ as a unital subalgebra (Definition 7.24). -/
def commutantSubalgebra (A : Type*) [CStarAlgebra A] (S : Set A) : Subalgebra ℂ A :=
  Subalgebra.centralizer ℂ S

@[simp] theorem mem_commutantSubalgebra_iff {A : Type*} [CStarAlgebra A] (S : Set A) (a : A) :
    a ∈ commutantSubalgebra A S ↔ ∀ s ∈ S, a * s = s * a := by
  simp only [commutantSubalgebra, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h s hs ↦ (h s hs).symm, fun h s hs ↦ (h s hs).symm⟩

/-- Remark 7.26: if $S \subseteq A$ is $^*$-closed, then $S'$ is a unital
$^*$-subalgebra of $A$. -/
def commutantStarSubalgebra {A : Type*} [CStarAlgebra A] (S : Set A)
    (hS : ∀ a ∈ S, star a ∈ S) : StarSubalgebra ℂ A where
  toSubalgebra := commutantSubalgebra A S
  star_mem' {a} ha := by
    rw [Subalgebra.mem_carrier, mem_commutantSubalgebra_iff] at ha ⊢
    intro s hs
    have h := congrArg star (ha (star s) (hS s hs))
    simpa [star_mul] using h.symm

/-- Remark 7.26: for every subset $S \subseteq A$ of a $C^*$-algebra, the
commutant $S'$ is norm-closed (and hence a $C^*$-subalgebra when $S$ is $^*$-closed). -/
theorem isClosed_commutant {A : Type*} [CStarAlgebra A] (S : Set A) :
    IsClosed (commutantSubalgebra A S : Set A) := by
  have heq : (commutantSubalgebra A S : Set A) = ⋂ s ∈ S, {a : A | a * s = s * a} := by
    ext a
    simp [Set.mem_iInter, mem_commutantSubalgebra_iff]
  rw [heq]
  exact isClosed_biInter fun s _ ↦
    isClosed_eq (continuous_mul_const s) (continuous_const_mul s)

/-- Example 7.27 (part 1): for any complex Hilbert space `H`, $\mathcal{B}(\mathcal{H})'
\subseteq \mathcal{B}(\mathcal{H})$ equals $\mathbb{C} \cdot \mathrm{id}$. -/
theorem commutant_top_eq_scalars {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    T ∈ commutantSubalgebra (H →L[ℂ] H) Set.univ ↔
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by
  rw [mem_commutantSubalgebra_iff]
  constructor
  · intro hcomm
    by_cases hnt : Nontrivial H
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
      let e : H := (‖x₀‖⁻¹ : ℝ) • x₀
      have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hx₀
      have hee : ⟪e, e⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he_norm]
        simp
      refine ⟨⟪e, T e⟫_ℂ, ContinuousLinearMap.ext fun y ↦ ?_⟩
      let R : H →L[ℂ] H := InnerProductSpace.rankOne ℂ y e
      have hRe : R e = y := by
        dsimp only [R]
        rw [InnerProductSpace.rankOne_apply, hee, one_smul]
      have hcommR := congrArg (fun f : H →L[ℂ] H ↦ f e) (hcomm R (Set.mem_univ R))
      change T (R e) = R (T e) at hcommR
      rw [hRe] at hcommR
      dsimp only [R] at hcommR
      rw [InnerProductSpace.rankOne_apply] at hcommR
      simpa [smul_apply, ContinuousLinearMap.id_apply] using hcommR
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  · rintro ⟨c, rfl⟩ S _
    ext x
    simp

/-- Tensor-product intertwining characterization (arbitrary Hilbert spaces `H, K₁, K₂`):
an operator $O : H \mathbin{\widehat{\otimes}} K_1 \to H \mathbin{\widehat{\otimes}} K_2$
intertwines $A \otimes 1_{K_1}$ and $A \otimes 1_{K_2}$ for all $A \in \mathcal{B}(H)$
if and only if $O = 1_H \otimes Q$ for some unique $Q : K_1 \to K_2$ (when `Nontrivial H`). -/
theorem intertwiner_tensor_id_right {H K₁ K₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    [Nontrivial H]
    (O : HilbertTensor ℂ H K₁ →L[ℂ] HilbertTensor ℂ H K₂) :
    (∀ A : H →L[ℂ] H,
      O.comp (HilbertTensor.mapL A (.id ℂ K₁)) =
        (HilbertTensor.mapL A (.id ℂ K₂)).comp O) ↔
      ∃! Q : K₁ →L[ℂ] K₂, O = HilbertTensor.mapL (.id ℂ H) Q := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let e : H := (‖x₀‖⁻¹ : ℝ) • x₀
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hx₀
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he_norm]
    simp
  constructor
  · intro hinter
    let ins₁ : K₁ →L[ℂ] HilbertTensor ℂ H K₁ := HilbertTensor.tmulRight ℂ e
    let ins₂ : K₂ →L[ℂ] HilbertTensor ℂ H K₂ := HilbertTensor.tmulRight ℂ e
    let Q : K₁ →L[ℂ] K₂ := ins₂.adjoint.comp (O.comp ins₁)
    have hO_eq : O = HilbertTensor.mapL (.id ℂ H) Q := by
      refine HilbertTensor.hom_ext fun x₂ y₂ ↦ ?_
      refine HilbertTensor.ext_inner_tmul_left fun x₁ y₁ ↦ ?_
      let A : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x₂ e
      have hAe : A e = x₂ := by
        dsimp only [A]
        rw [InnerProductSpace.rankOne_apply, hee, one_smul]
      have hAadj : A.adjoint x₁ = ⟪x₂, x₁⟫_ℂ • e := by
        dsimp only [A]
        rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
      have hinterA := congrArg (fun f : _ →L[ℂ] _ ↦ f (HilbertTensor.tmul ℂ e y₂)) (hinter A)
      simp only [ContinuousLinearMap.comp_apply, HilbertTensor.mapL_tmul, hAe,
        ContinuousLinearMap.id_apply] at hinterA
      calc ⟪HilbertTensor.tmul ℂ x₁ y₁, O (HilbertTensor.tmul ℂ x₂ y₂)⟫_ℂ
          = ⟪HilbertTensor.tmul ℂ x₁ y₁,
              HilbertTensor.mapL A (.id ℂ K₂) (O (HilbertTensor.tmul ℂ e y₂))⟫_ℂ := by
              rw [hinterA]
        _ = ⟪(HilbertTensor.mapL A (.id ℂ K₂)).adjoint (HilbertTensor.tmul ℂ x₁ y₁),
              O (HilbertTensor.tmul ℂ e y₂)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪HilbertTensor.tmul ℂ (⟪x₂, x₁⟫_ℂ • e) y₁, O (HilbertTensor.tmul ℂ e y₂)⟫_ℂ := by
              rw [HilbertTensor.adjoint_mapL_id_right, HilbertTensor.mapL_tmul, hAadj,
                ContinuousLinearMap.id_apply]
        _ = ⟪x₁, x₂⟫_ℂ * ⟪ins₂ y₁, O (ins₁ y₂)⟫_ℂ := by
              rw [HilbertTensor.smul_tmul', inner_smul_left, inner_conj_symm]
              simp only [ins₁, ins₂, HilbertTensor.tmulRight_apply]
        _ = ⟪x₁, x₂⟫_ℂ * ⟪y₁, Q y₂⟫_ℂ := by
              dsimp only [Q, ContinuousLinearMap.comp_apply]
              rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪HilbertTensor.tmul ℂ x₁ y₁, HilbertTensor.mapL (.id ℂ H) Q
              (HilbertTensor.tmul ℂ x₂ y₂)⟫_ℂ := by
              rw [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, HilbertTensor.inner_tmul]
    refine ⟨Q, hO_eq, fun Q' hQ' ↦ ?_⟩
    refine ContinuousLinearMap.ext fun y₁ ↦ ext_inner_left ℂ fun y₂ ↦ ?_
    have h1 := congrArg (fun f : HilbertTensor ℂ H K₁ →L[ℂ] HilbertTensor ℂ H K₂ ↦
      ⟪HilbertTensor.tmul ℂ e y₂, f (HilbertTensor.tmul ℂ e y₁)⟫_ℂ) (hO_eq.symm.trans hQ')
    simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, HilbertTensor.inner_tmul,
      hee, one_mul] at h1
    exact h1.symm
  · rintro ⟨Q, rfl, -⟩ A
    refine HilbertTensor.hom_ext fun x y ↦ ?_
    simp

/-- Example 7.27 (part 2): $(\mathcal{B}(\mathcal{H}) \otimes \mathrm{id}_{\mathcal{K}})'
= \mathrm{id}_{\mathcal{H}} \otimes \mathcal{B}(\mathcal{K})$ (for any Hilbert spaces with
`Nontrivial H`). -/
theorem commutant_includeLeft_eq_includeRight {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial H]
    (T : HilbertTensor ℂ H K →L[ℂ] HilbertTensor ℂ H K) :
    T ∈ commutantSubalgebra (HilbertTensor ℂ H K →L[ℂ] HilbertTensor ℂ H K)
        (Set.range (HilbertTensor.includeLeftStarAlgHom ℂ H K)) ↔
      ∃! B : K →L[ℂ] K, T = HilbertTensor.includeRightStarAlgHom ℂ H K B := by
  rw [mem_commutantSubalgebra_iff]
  have heq : (∀ s ∈ Set.range (HilbertTensor.includeLeftStarAlgHom ℂ H K), T * s = s * T) ↔
      (∀ A : H →L[ℂ] H, T.comp (HilbertTensor.mapL A (.id ℂ K)) =
        (HilbertTensor.mapL A (.id ℂ K)).comp T) := by
    constructor
    · rintro h A
      have hA := h (HilbertTensor.includeLeftStarAlgHom ℂ H K A) ⟨A, rfl⟩
      rw [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def] at hA
      exact hA
    · rintro h _ ⟨A, rfl⟩
      rw [HilbertTensor.includeLeftStarAlgHom_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def]
      exact h A
  rw [heq]
  simp_rw [HilbertTensor.includeRightStarAlgHom_apply]
  exact intertwiner_tensor_id_right T

theorem intertwiner_matrixTensorLeft_eq {n : ℕ} (hn : 0 < n) {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (O : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) K₁ →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) K₂) :
    (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      O.comp (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ K₁)) =
        (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ K₂)).comp O) ↔
      ∃! Q : K₁ →L[ℂ] K₂, O = HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) Q := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0
  have hsurj : Function.Surjective
      (fun A : CStarMatrix (Fin n) (Fin n) ℂ ↦
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A)) := fun T ↦
    ⟨CStarMatrix.ofMatrix ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T), by simp⟩
  have heq : (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      O.comp (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ K₁)) =
        (HilbertTensor.mapL
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
          (.id ℂ K₂)).comp O) ↔
      (∀ B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        O.comp (HilbertTensor.mapL B (.id ℂ K₁)) =
          (HilbertTensor.mapL B (.id ℂ K₂)).comp O) := by
    constructor
    · intro h B
      obtain ⟨A, rfl⟩ := hsurj B
      exact h A
    · intro h A
      exact h _
  rw [heq]
  exact intertwiner_tensor_id_right O

/-- Example 7.27 (part 3): for $\pi : M_n(\mathbb{C}) \to \mathcal{B}(\mathcal{H})$
with unitary equivalence $R : \mathcal{H} \to \mathbb{C}^n \otimes \mathbb{C}^p$ as in
Lemma 7.18, $\pi(M_n(\mathbb{C}))' =
R^*(\mathds{1}_n \otimes M_p(\mathbb{C}))R$. -/
theorem commutant_matrixRep_eq {n p : ℕ} (hn : 0 < n) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (R : H ≃ₗᵢ[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)))
    (hR : ∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
      (R : _ →L[ℂ] _) ∘L π A ∘L (R.symm : _ →L[ℂ] _) = matrixTensorLeftRep n p A)
    (T : H →L[ℂ] H) :
    T ∈ commutantSubalgebra (H →L[ℂ] H) (Set.range π) ↔
      ∃! B : CStarMatrix (Fin p) (Fin p) ℂ,
        T = (R.symm : _ →L[ℂ] H) ∘L
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n)))
            (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B)) ∘L
          (R : H →L[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p))) := by
  let Rclm : H →L[ℂ] HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) :=
    (R : H →L[ℂ] _)
  let Rsymm : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) →L[ℂ] H :=
    (R.symm : _ →L[ℂ] H)
  let T' : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin p)) :=
    Rclm ∘L T ∘L Rsymm
  have hRR : Rsymm.comp Rclm = ContinuousLinearMap.id ℂ H := by ext x; simp [Rsymm, Rclm]
  have hRR' : Rclm.comp Rsymm = ContinuousLinearMap.id ℂ _ := by ext x; simp [Rsymm, Rclm]
  have hcomm_iff : T ∈ commutantSubalgebra (H →L[ℂ] H) (Set.range π) ↔
      (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
        T'.comp (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
            (.id ℂ (EuclideanSpace ℂ (Fin p)))) =
          (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
            (.id ℂ (EuclideanSpace ℂ (Fin p)))).comp T') := by
    rw [mem_commutantSubalgebra_iff]
    constructor
    · intro h A
      have hcomm := h (π A) ⟨A, rfl⟩
      dsimp only [T']
      rw [← matrixTensorLeftRep_apply, ← hR A]
      calc (Rclm ∘L T ∘L Rsymm) ∘L (Rclm ∘L π A ∘L Rsymm)
          = Rclm ∘L T ∘L (Rsymm ∘L Rclm) ∘L π A ∘L Rsymm := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = Rclm ∘L (T ∘L π A) ∘L Rsymm := by
              rw [hRR, ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
        _ = Rclm ∘L (π A ∘L T) ∘L Rsymm := by
              change Rclm ∘L (T * π A) ∘L Rsymm = Rclm ∘L (π A * T) ∘L Rsymm
              rw [hcomm]
        _ = (Rclm ∘L π A ∘L Rsymm) ∘L (Rclm ∘L T ∘L Rsymm) := by
              have hc : Rclm ∘L (π A ∘L T) ∘L Rsymm =
                  Rclm ∘L π A ∘L (Rsymm ∘L Rclm) ∘L T ∘L Rsymm := by
                rw [hRR, ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
              rw [hc]; simp only [ContinuousLinearMap.comp_assoc]
    · rintro h _ ⟨A, rfl⟩
      have hcomm := h A
      dsimp only [T'] at hcomm
      rw [← matrixTensorLeftRep_apply, ← hR A] at hcomm
      have h1 := congrArg (fun f : _ →L[ℂ] _ ↦ Rsymm ∘L f ∘L Rclm) hcomm
      have hL : Rsymm ∘L ((Rclm ∘L T ∘L Rsymm) ∘L (Rclm ∘L π A ∘L Rsymm)) ∘L Rclm =
          T ∘L π A := by
        calc _ = (Rsymm ∘L Rclm) ∘L T ∘L (Rsymm ∘L Rclm) ∘L π A ∘L (Rsymm ∘L Rclm) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = T ∘L π A := by
              rw [hRR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
                ContinuousLinearMap.id_comp]
      have hR' : Rsymm ∘L ((Rclm ∘L π A ∘L Rsymm) ∘L (Rclm ∘L T ∘L Rsymm)) ∘L Rclm =
          π A ∘L T := by
        calc _ = (Rsymm ∘L Rclm) ∘L π A ∘L (Rsymm ∘L Rclm) ∘L T ∘L (Rsymm ∘L Rclm) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = π A ∘L T := by
              rw [hRR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
                ContinuousLinearMap.id_comp]
      change T ∘L π A = π A ∘L T
      exact hL.symm.trans (h1.trans hR')
  rw [hcomm_iff, intertwiner_matrixTensorLeft_eq hn T']
  constructor
  · rintro ⟨Q, hQ, huniq⟩
    let B := CStarMatrix.ofMatrix ((Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)).symm Q)
    have hBQ : Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B) = Q := by
      simp [B]
    refine ⟨B, ?_, fun B' hB' ↦ ?_⟩
    · dsimp only
      have h1 := congrArg (fun f : _ →L[ℂ] _ ↦ Rsymm ∘L f ∘L Rclm) hQ
      dsimp only [T'] at h1
      have hT : Rsymm ∘L (Rclm ∘L T ∘L Rsymm) ∘L Rclm = T := by
        calc _ = (Rsymm ∘L Rclm) ∘L T ∘L (Rsymm ∘L Rclm) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = T := by rw [hRR, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      rw [← hT, h1, hBQ]
    · dsimp only at hB'
      have hQ' : T' = HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n)))
          (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B')) := by
        dsimp only [T']
        rw [hB']
        let M' := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B')
        calc Rclm ∘L (Rsymm ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M' ∘L Rclm) ∘L
              Rsymm
            = (Rclm ∘L Rsymm) ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M' ∘L
              (Rclm ∘L Rsymm) := by simp only [ContinuousLinearMap.comp_assoc]
          _ = _ := by rw [hRR', ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      have hMeq := (huniq _ hQ').trans hBQ.symm
      apply CStarMatrix.ofMatrix.symm.injective
      exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)).injective hMeq
  · rintro ⟨B, hB, -⟩
    refine ⟨Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B),
      ?_, fun Q' hQ' ↦ ?_⟩
    · dsimp only [T']
      rw [hB]
      let M := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B)
      calc Rclm ∘L (Rsymm ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M ∘L Rclm) ∘L
            Rsymm
          = (Rclm ∘L Rsymm) ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M ∘L
            (Rclm ∘L Rsymm) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = _ := by rw [hRR', ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    · have heq : (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) Q') =
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n)))
            (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B)) := by
        have h2 : T' = Rclm ∘L T ∘L Rsymm := rfl
        rw [← hQ', h2, hB]
        let M := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm B)
        calc Rclm ∘L (Rsymm ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M ∘L Rclm) ∘L
              Rsymm
            = (Rclm ∘L Rsymm) ∘L HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin n))) M ∘L
              (Rclm ∘L Rsymm) := by simp only [ContinuousLinearMap.comp_assoc]
          _ = _ := by rw [hRR', ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      have hcomm0 : (∀ A : CStarMatrix (Fin n) (Fin n) ℂ,
          T'.comp (HilbertTensor.mapL
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
              (.id ℂ (EuclideanSpace ℂ (Fin p)))) =
            (HilbertTensor.mapL
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A))
              (.id ℂ (EuclideanSpace ℂ (Fin p)))).comp T') := by
        intro A
        rw [hQ']
        refine HilbertTensor.hom_ext fun x y ↦ ?_
        simp
      exact (intertwiner_matrixTensorLeft_eq hn T').mp hcomm0 |>.unique hQ'
        (hQ'.trans heq)

end Commutants

section BlockSumCommutants

/-- Hilbert-space direct sum $\bigoplus_{j=1}^t (\mathbb{C}^{n_j} \otimes \mathbb{C}^{c_j})$
supporting internal block-diagonal operators (Example 7.27, Corollary 7.38). -/
abbrev BlockSpace {t : ℕ} (n c : Fin t → ℕ) : Type :=
  PiLp 2 fun j : Fin t ↦
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j))) (EuclideanSpace ℂ (Fin (c j)))

/-- Block-diagonal continuous linear operator `⊞_j T_j` on `PiLp 2`. -/
noncomputable def blockDiagOp {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) :
    PiLp 2 E →L[ℂ] PiLp 2 F :=
  let Cnn : NNReal := Finset.univ.sup fun j : ι ↦ ‖T j‖₊
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ T j (x j)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
    (Cnn : ℝ)
    fun x ↦ by
      have hC0 : 0 ≤ (Cnn : ℝ) := NNReal.coe_nonneg _
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)), mul_pow,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle : ‖T j‖ ≤ (Cnn : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : ι ↦ ‖T j‖₊) (Finset.mem_univ j))
      calc ‖T j (x j)‖ ^ 2
          ≤ (‖T j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((T j).le_opNorm (x j)) 2
        _ ≤ ((Cnn : ℝ) * ‖x j‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) 2
        _ = (Cnn : ℝ) ^ 2 * ‖x j‖ ^ 2 := by ring

@[simp] theorem blockDiagOp_apply {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) (x : PiLp 2 E) (j : ι) :
    blockDiagOp T x j = T j (x j) := by
  simp [blockDiagOp]

@[simp] theorem blockDiagOp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) (j : ι) (v : E j) :
    blockDiagOp T (PiLp.single 2 j v) = PiLp.single 2 j (T j v) := by
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

theorem blockDiagOp_comp {ι : Type*} [Fintype ι]
    {E F G : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    [∀ j, NormedAddCommGroup (G j)] [∀ j, InnerProductSpace ℂ (G j)]
    (S : ∀ j : ι, F j →L[ℂ] G j) (T : ∀ j : ι, E j →L[ℂ] F j) :
    (blockDiagOp S).comp (blockDiagOp T) = blockDiagOp (fun j ↦ (S j).comp (T j)) := by
  ext x j; simp

theorem blockDiagOp_adjoint {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) :
    (blockDiagOp T).adjoint = blockDiagOp (fun j ↦ (T j).adjoint) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, blockDiagOp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem blockDiagOp_id {ι : Type*} [Fintype ι]
    {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] :
    blockDiagOp (fun j ↦ ContinuousLinearMap.id ℂ (E j)) = ContinuousLinearMap.id ℂ (PiLp 2 E) := by
  ext x j; simp

theorem blockDiagOp_isPartialIsometry_iff {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) :
    (blockDiagOp T).IsPartialIsometry ↔ ∀ j : ι, (T j).IsPartialIsometry := by
  classical
  simp only [ContinuousLinearMap.isPartialIsometry_iff, blockDiagOp_adjoint, blockDiagOp_comp]
  constructor
  · intro h j
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun f : PiLp 2 E →L[ℂ] PiLp 2 F ↦ f (PiLp.single 2 j v) j) h
    simpa [blockDiagOp_apply] using h1
  · intro h
    ext x j
    simpa [blockDiagOp_apply] using congrArg (fun f : E j →L[ℂ] F j ↦ f (x j)) (h j)

theorem blockDiagOp_isometry_iff {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) :
    Isometry (blockDiagOp T) ↔ ∀ j : ι, Isometry (T j) := by
  classical
  simp only [ContinuousLinearMap.isometry_iff_adjoint_comp_self, blockDiagOp_adjoint,
    blockDiagOp_comp]
  constructor
  · intro h j
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun f : PiLp 2 E →L[ℂ] PiLp 2 E ↦ f (PiLp.single 2 j v) j) h
    simpa [blockDiagOp_apply] using h1
  · intro h
    ext x j
    simpa [blockDiagOp_apply] using congrArg (fun f : E j →L[ℂ] E j ↦ f (x j)) (h j)

theorem blockDiagOp_isCoisometry_iff {ι : Type*} [Fintype ι]
    {E F : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)] [∀ j, CompleteSpace (F j)]
    (T : ∀ j : ι, E j →L[ℂ] F j) :
    IsCoisometry (blockDiagOp T) ↔ ∀ j : ι, IsCoisometry (T j) := by
  simp only [isCoisometry_iff, blockDiagOp_adjoint, blockDiagOp_isometry_iff]

/-- Internal block-diagonal representation of $\bigoplus_{j=1}^t M_{n_j}(\mathbb{C})$ sending
$(A_1, \dots, A_t) \mapsto \bigboxplus_{j=1}^t (A_j \otimes \mathds{1}_{c_j})$ (Example 7.27). -/
noncomputable def blockSumRep {t : ℕ} (n c : Fin t → ℕ) :
    (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) →⋆ₐ[ℂ]
      (BlockSpace n c →L[ℂ] BlockSpace n c) where
  toFun A := blockDiagOp (fun j ↦ matrixTensorLeftRep (n j) (c j) (A j))
  map_one' := by
    ext x j
    simp only [blockDiagOp_apply, Pi.one_apply, map_one, one_apply_eq_self]
  map_mul' A B := by
    ext x j
    simp only [blockDiagOp_apply, Pi.mul_apply, map_mul, mul_apply_eq_comp]
  map_zero' := by
    ext x j
    simp only [blockDiagOp_apply, Pi.zero_apply, map_zero, zero_apply, PiLp.zero_apply]
  map_add' A B := by
    ext x j
    simp only [blockDiagOp_apply, Pi.add_apply, map_add, add_apply, PiLp.add_apply]
  commutes' z := by
    ext x j
    simp only [blockDiagOp_apply, Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, map_one, smul_apply, one_apply_eq_self, PiLp.smul_apply]
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint, blockDiagOp_adjoint]
    ext x j
    simp only [blockDiagOp_apply, Pi.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]

@[simp] theorem blockSumRep_apply {t : ℕ} (n c : Fin t → ℕ)
    (A : ∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) :
    blockSumRep n c A = blockDiagOp (fun j ↦ matrixTensorLeftRep (n j) (c j) (A j)) := rfl

private theorem blockSpace_subsingleton_iff {n m : ℕ} (hn : n = 0 ∨ m = 0) :
    Subsingleton (HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m))) := by
  refine ⟨fun u v ↦ ?_⟩
  have hz : ∀ w : HilbertTensor ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)), w = 0 :=
    fun w ↦ HilbertTensor.ext_inner_tmul_left fun a b ↦ by
      rcases hn with rfl | rfl
      · rw [Subsingleton.elim a 0, HilbertTensor.zero_tmul, inner_zero_left, inner_zero_left]
      · rw [Subsingleton.elim b 0, HilbertTensor.tmul_zero, inner_zero_left, inner_zero_left]
  exact (hz u).trans (hz v).symm

private noncomputable def piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (j : ι) : E j →L[ℂ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ PiLp.single 2 j v
      map_add' := fun _ _ ↦ PiLp.single_add 2 j
      map_smul' := fun r v ↦ by
        ext m
        by_cases hm : m = j
        · subst hm; simp
        · simp [hm] }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        Finset.sum_eq_single j]
      · simp
      · intro m _ hmj; simp [hmj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim

@[simp] private theorem piLpSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (j : ι) (v : E j) :
    piLpSingleCLM E j v = PiLp.single 2 j v := rfl

private noncomputable def piLpProjCLM {ι : Type*} [Fintype ι]
    (E : ι → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (j : ι) : PiLp 2 E →L[ℂ] E j :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le x j

@[simp] private theorem piLpProjCLM_apply {ι : Type*} [Fintype ι]
    (E : ι → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    (j : ι) (x : PiLp 2 E) :
    piLpProjCLM E j x = x j := rfl

private theorem blockIntertwiner_offDiag {t : ℕ} (n c d : Fin t → ℕ)
    (O : BlockSpace n c →L[ℂ] BlockSpace n d)
    (hinter : ∀ A : ∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ,
      O.comp (blockSumRep n c A) = (blockSumRep n d A).comp O)
    (j k : Fin t) (hjk : j ≠ k)
    (v : HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j))) (EuclideanSpace ℂ (Fin (c j)))) :
    O (PiLp.single 2 j v) k = 0 := by
  let δ : ∀ m : Fin t, CStarMatrix (Fin (n m)) (Fin (n m)) ℂ :=
    fun m ↦ if m = j then 1 else 0
  have h1 := congrArg (fun f : BlockSpace n c →L[ℂ] BlockSpace n d ↦
    f (PiLp.single 2 j v) k) (hinter δ)
  have hL : blockSumRep n c δ (PiLp.single 2 j v) = PiLp.single 2 j v := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simp [δ]
    · simp [δ, hmj]
  have hR : blockSumRep n d δ (O (PiLp.single 2 j v)) k = 0 := by
    simp [blockSumRep_apply, blockDiagOp_apply, δ, Ne.symm hjk]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, hR] at h1
  exact h1

private theorem blockIntertwiner_diag {t : ℕ} (n c d : Fin t → ℕ)
    (O : BlockSpace n c →L[ℂ] BlockSpace n d)
    (hinter : ∀ A : ∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ,
      O.comp (blockSumRep n c A) = (blockSumRep n d A).comp O)
    (j : Fin t) :
    ∃ Qj : EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)),
      (piLpProjCLM (fun m ↦
          HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n m))) (EuclideanSpace ℂ (Fin (d m)))) j).comp
        (O.comp (piLpSingleCLM (fun m ↦
          HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n m))) (EuclideanSpace ℂ (Fin (c m)))) j)) =
        HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) Qj := by
  let Ec : Fin t → Type := fun m ↦
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n m))) (EuclideanSpace ℂ (Fin (c m)))
  let Ed : Fin t → Type := fun m ↦
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n m))) (EuclideanSpace ℂ (Fin (d m)))
  by_cases hnj : 0 < n j
  · have hinterj : ∀ A₀ : CStarMatrix (Fin (n j)) (Fin (n j)) ℂ,
        ((piLpProjCLM Ed j).comp (O.comp (piLpSingleCLM Ec j))).comp
          (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A₀))
            (.id ℂ (EuclideanSpace ℂ (Fin (c j))))) =
          (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm A₀))
            (.id ℂ (EuclideanSpace ℂ (Fin (d j))))).comp
          ((piLpProjCLM Ed j).comp (O.comp (piLpSingleCLM Ec j))) := fun A₀ ↦ by
      let δA : ∀ m : Fin t, CStarMatrix (Fin (n m)) (Fin (n m)) ℂ :=
        fun m ↦ if h : m = j then h ▸ A₀ else 0
      have h1 := hinter δA
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h2 := congrArg (fun f : BlockSpace n c →L[ℂ] BlockSpace n d ↦
        f (PiLp.single 2 j v) j) h1
      have hL : blockSumRep n c δA (PiLp.single 2 j v) =
          PiLp.single 2 j (matrixTensorLeftRep (n j) (c j) A₀ v) := by
        ext m
        by_cases hmj : m = j
        · subst hmj; simp [δA]
        · simp [δA, hmj]
      have hR : blockSumRep n d δA (O (PiLp.single 2 j v)) j =
          matrixTensorLeftRep (n j) (d j) A₀ (O (PiLp.single 2 j v) j) := by
        simp [δA]
      simp only [ContinuousLinearMap.comp_apply, piLpSingleCLM_apply,
        piLpProjCLM_apply] at h2 ⊢
      rw [hL, hR] at h2
      simpa only [← matrixTensorLeftRep_apply] using h2
    obtain ⟨Qj, hQj, _⟩ :=
      (intertwiner_matrixTensorLeft_eq hnj
        ((piLpProjCLM Ed j).comp (O.comp (piLpSingleCLM Ec j)))).mp hinterj
    exact ⟨Qj, hQj⟩
  · have hnj0 : n j = 0 := Nat.eq_zero_of_not_pos hnj
    have _ : Subsingleton (Ed j) := blockSpace_subsingleton_iff (Or.inl hnj0)
    exact ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Heterogeneous block-diagonal intertwiner characterization (Example 7.27 &
Remark 7.41): every `O : BlockSpace n c →L[ℂ] BlockSpace n d` intertwining
`blockSumRep n c` and `blockSumRep n d` has the block form `⊞_j (1_{n_j} ⊗ Q_j)`. -/
theorem blockIntertwiner_eq {t : ℕ} (n c d : Fin t → ℕ)
    (O : BlockSpace n c →L[ℂ] BlockSpace n d) :
    (∀ A : ∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ,
      O.comp (blockSumRep n c A) = (blockSumRep n d A).comp O) ↔
      ∃ Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)),
        O = blockDiagOp (fun j ↦
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j)) := by
  let Ec : Fin t → Type := fun j ↦
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j))) (EuclideanSpace ℂ (Fin (c j)))
  let Ed : Fin t → Type := fun j ↦
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j))) (EuclideanSpace ℂ (Fin (d j)))
  constructor
  · intro hinter
    have hblock : ∀ j : Fin t, ∃ Qj : EuclideanSpace ℂ (Fin (c j)) →L[ℂ]
        EuclideanSpace ℂ (Fin (d j)),
        (piLpProjCLM Ed j).comp (O.comp (piLpSingleCLM Ec j)) =
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) Qj :=
      fun j ↦ blockIntertwiner_diag n c d O hinter j
    choose Q hQ using hblock
    refine ⟨Q, ContinuousLinearMap.ext fun x ↦ ?_⟩
    ext k
    have hx : x = ∑ j : Fin t, PiLp.single 2 j (x j) := by
      ext m
      change x m = (∑ j : Fin t, PiLp.single 2 j (x j)).ofLp m
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm.symm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have hOx : O x = ∑ j : Fin t, O (PiLp.single 2 j (x j)) := by
      calc O x = O (∑ j : Fin t, PiLp.single 2 j (x j)) := congrArg O hx
        _ = ∑ j : Fin t, O (PiLp.single 2 j (x j)) := map_sum O _ _
    have hOx_k : (O x) k = ∑ j : Fin t, (O (PiLp.single 2 j (x j))) k := by
      have hcongr : (O x) k = (∑ j : Fin t, O (PiLp.single 2 j (x j))) k :=
        congrArg (fun u : BlockSpace n d ↦ u k) hOx
      rw [hcongr]
      change (∑ j : Fin t, O (PiLp.single 2 j (x j))).ofLp k = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hOx_k, Finset.sum_eq_single k]
    · simp only [blockDiagOp_apply]
      simpa only [ContinuousLinearMap.comp_apply, piLpSingleCLM_apply, piLpProjCLM_apply] using
        congrArg (fun f : Ec k →L[ℂ] Ed k ↦ f (x k)) (hQ k)
    · intro j _ hjk; exact blockIntertwiner_offDiag n c d O hinter j k hjk (x j)
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · rintro ⟨Q, rfl⟩ A
    ext x j
    simp only [ContinuousLinearMap.comp_apply, blockSumRep_apply, blockDiagOp_apply,
      matrixTensorLeftRep_apply]
    have hcomp : ∀ v : HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j)))
          (EuclideanSpace ℂ (Fin (c j))),
        HilbertTensor.mapL (.id ℂ _) (Q j)
          (HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (A j)))
            (.id ℂ _) v) =
          HilbertTensor.mapL
            (Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (A j)))
            (.id ℂ _) (HilbertTensor.mapL (.id ℂ _) (Q j) v) := fun v ↦ by
      rw [← ContinuousLinearMap.comp_apply (HilbertTensor.mapL (.id ℂ _) (Q j)),
        ← ContinuousLinearMap.comp_apply (HilbertTensor.mapL _ (.id ℂ _)),
        ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact hcomp (x j)

/-- Example 7.27 (part 4): the commutant of
$\bigboxplus_{j=1}^t (M_{n_j}(\mathbb{C}) \otimes \mathds{1}_{c_j})$ inside
$\mathcal{B}\big(\bigoplus_{j=1}^t \mathbb{C}^{n_j} \otimes \mathbb{C}^{c_j}\big)$ is
$\bigboxplus_{j=1}^t (\mathds{1}_{n_j} \otimes M_{c_j}(\mathbb{C}))$. -/
theorem commutant_blockSumRep_eq {t : ℕ} (n c : Fin t → ℕ)
    (T : BlockSpace n c →L[ℂ] BlockSpace n c) :
    T ∈ commutantSubalgebra (BlockSpace n c →L[ℂ] BlockSpace n c)
        (Set.range (blockSumRep n c)) ↔
      ∃ B : ∀ j : Fin t, CStarMatrix (Fin (c j)) (Fin (c j)) ℂ,
        T = blockDiagOp (fun j ↦
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j))))
            (Matrix.toEuclideanCLM (n := Fin (c j)) (𝕜 := ℂ)
              (CStarMatrix.ofMatrix.symm (B j)))) := by
  rw [mem_commutantSubalgebra_iff]
  have heq : (∀ s ∈ Set.range (blockSumRep n c), T * s = s * T) ↔
      (∀ A : ∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ,
        T.comp (blockSumRep n c A) = (blockSumRep n c A).comp T) := by
    constructor
    · intro h A; exact h _ ⟨A, rfl⟩
    · rintro h _ ⟨A, rfl⟩; exact h A
  rw [heq, blockIntertwiner_eq n c c T]
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨fun j ↦
      CStarMatrix.ofMatrix ((Matrix.toEuclideanCLM (n := Fin (c j)) (𝕜 := ℂ)).symm (Q j)), ?_⟩
    congr 1; funext j; simp
  · rintro ⟨B, rfl⟩
    exact ⟨fun j ↦
      Matrix.toEuclideanCLM (n := Fin (c j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (B j)), rfl⟩

end BlockSumCommutants

end Papers.arxiv_1807_02533
