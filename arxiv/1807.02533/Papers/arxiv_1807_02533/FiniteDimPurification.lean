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

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Papers.arxiv_1807_02533.Purification

/-!
# Finite-Dimensional $C^*$-Algebra Purification and Maximal Intertwiners

Formalizes the concluding results of Section 7 (Corollary 7.38 and Remark 7.41) of
Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"* (`arXiv:1807.02533v2`,
*Compositionality* 1, Issue 2 (2019)):

- `exists_unitary_commutant_extending_partialIsometry_finiteDimensional`: every partial isometry in
  the commutant of a finite-dimensional von Neumann algebra `M : VonNeumannAlgebra H` on a
  finite-dimensional Hilbert space `H` extends on its initial space to a unitary in `M.commutant`.
- `fdCAlgPurification_connectingIso`, `fdCAlgPurification`: Corollary 7.38 — the
  purification postulate holds for every finite-dimensional $C^*$-algebra `A` and finite-dimensional
  Hilbert spaces `K`, `H`, `I`.
- `isometry_isMaximal_partialIsometry`, `isCoisometry_isMaximal_partialIsometry`,
  `droppingEquivalenceDirectSum_maximal_extension`,
  `droppingEquivalenceDirectSum_counterexample`: Remark 7.41 — when
  unitary equivalence of $(\mathcal{H}, \pi)$ and $(\mathcal{I}, \rho)$ is dropped over a direct sum
  of matrix algebras $\bigoplus_{j=1}^t M_{n_j}(\mathbb{C})$, maximal intertwining extensions of the
  connecting partial isometry still have block form $\bigboxplus_{j=1}^t (\mathds{1}_{n_j} \otimes
  U_j)$ with each $U_j$ an isometry or co-isometry, and need not be an isometry or a co-isometry
  when $c_j - d_j$ changes sign (witnessed explicitly for $t = 2$, $n = (1, 1)$, $c = (1, 2)$,
  $d = (2, 1)$).
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct

section FdCAlgPurification

universe u v

private def repRangeStarSubalgebra {A : Type u} [CStarAlgebra A] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) where
  toSubalgebra :=
    { carrier := Set.range π
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul π a b⟩
      one_mem' := ⟨1, map_one π⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add π a b⟩
      zero_mem' := ⟨0, map_zero π⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ A c, π.commutes c⟩ }
  star_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨star a, map_star π a⟩

private lemma finiteDimensional_repRangeStarSubalgebra {A : Type u} [CStarAlgebra A]
    [FiniteDimensional ℂ A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    FiniteDimensional ℂ (repRangeStarSubalgebra π) := by
  let f : A →ₗ[ℂ] repRangeStarSubalgebra π :=
    { toFun := fun a ↦ ⟨π a, ⟨a, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add π a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul π c a) }
  exact FiniteDimensional.of_surjective f fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩

private lemma mul_init_of_star_mul_self_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v e₀ : H →L[ℂ] H}
    (he₀ : IsStarProjection e₀) (hinit : star v * v = e₀) : v * e₀ = v := by
  have h : star (v * (1 - e₀)) * (v * (1 - e₀)) = 0 := by
    simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (star v), hinit, mul_sub, mul_one, he₀.isIdempotentElem.eq, sub_self, mul_zero]
  have hn := CStarRing.norm_star_mul_self (x := v * (1 - e₀))
  rw [h, norm_zero, ← sq] at hn
  have h0 : v * (1 - e₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)
  exact (sub_eq_zero.mp (by simpa [mul_sub] using h0)).symm

private lemma lieCLM_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪e x, y⟫_ℂ = ⟪x, e.symm y⟫_ℂ
  rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

private lemma lift_block_unitary_commutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (M : VonNeumannAlgebra H) {z : H →L[ℂ] H} (hzM : M.center.IsMinimalProj z)
    {P : H →L[ℂ] H} (hP_pi : P.IsPartialIsometry) (hP_comm : P ∈ M.commutant) :
    ∃ Q : H →L[ℂ] H,
      Q ∈ M.commutant ∧ Q * z = Q ∧ z * Q = Q ∧
      star Q * Q = z ∧ Q * star Q = z ∧ Q * (star P * P) = z * P := by
  classical
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  obtain ⟨n, hn, v, hvM, hmin_e₀, hinit, horth, hsum, hexp⟩ :=
    VonNeumannAlgebra.exists_matrixUnits_of_isMinimalProj_center hzM
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : H →L[ℂ] H := star (v i₀) * v i₀
  have he₀_M : e₀ ∈ M := mul_mem (star_mem (hvM i₀)) (hvM i₀)
  have he₀ : IsStarProjection e₀ := hmin_e₀.2.1
  have hv_e₀ : ∀ i, v i * e₀ = v i := fun i ↦ mul_init_of_star_mul_self_clm he₀ (hinit i)
  have he₀_sv : ∀ i, e₀ * star (v i) = star (v i) := fun i ↦ by
    simpa [star_mul, he₀.isSelfAdjoint.star_eq] using congrArg star (hv_e₀ i)
  have hPstar_comm : star P ∈ M.commutant := star_mem hP_comm
  have he₀_P : e₀ * P = P * e₀ :=
    VonNeumannAlgebra.mem_commutant_iff.mp hP_comm e₀ he₀_M
  have he₀_Ps : e₀ * star P = star P * e₀ :=
    VonNeumannAlgebra.mem_commutant_iff.mp hPstar_comm e₀ he₀_M
  let E₀ : Submodule ℂ H := (ContinuousLinearMap.id ℂ H - e₀).ker
  let _ : CompleteSpace E₀ := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have he₀_mem : ∀ x : H, e₀ x ∈ E₀ := fun x ↦ by
    change (ContinuousLinearMap.id ℂ H - e₀) (e₀ x) = 0
    rw [sub_apply, ContinuousLinearMap.id_apply]
    change e₀ x - (e₀ * e₀) x = 0
    rw [he₀.isIdempotentElem.eq, sub_self]
  have hmem_e₀ : ∀ y : E₀, e₀ y.1 = y.1 := fun ⟨y, hy⟩ ↦ by
    change (ContinuousLinearMap.id ℂ H - e₀) y = 0 at hy
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hy
    exact hy.symm
  let e₀_proj : H →L[ℂ] E₀ :=
    LinearMap.toContinuousLinearMap (e₀.toLinearMap.codRestrict E₀ he₀_mem)
  have he₀_proj_sub : E₀.subtypeL.comp e₀_proj = e₀ := rfl
  have hsub_e₀_proj : e₀_proj.comp E₀.subtypeL = ContinuousLinearMap.id ℂ E₀ :=
    ContinuousLinearMap.ext fun y ↦ Subtype.ext (hmem_e₀ y)
  have he₀_proj_adj : e₀_proj.adjoint = E₀.subtypeL := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪e₀ x, y.1⟫_ℂ = ⟪x, y.1⟫_ℂ
    have h1 : ⟪e₀ x, y.1⟫_ℂ = ⟪x, e₀.adjoint y.1⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right e₀ x y.1).symm
    have h2 : e₀.adjoint = e₀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact he₀.isSelfAdjoint.star_eq
    rw [h1, h2, hmem_e₀ y]
  have hsub_adj : E₀.subtypeL.adjoint = e₀_proj := by
    rw [← he₀_proj_adj, ContinuousLinearMap.adjoint_adjoint]
  let P₀ : E₀ →L[ℂ] E₀ := e₀_proj.comp (P.comp E₀.subtypeL)
  have hP₀_coe : ∀ y : E₀, (P₀ y : H) = P y.1 := fun y ↦ by
    change e₀ (P y.1) = P y.1
    calc e₀ (P y.1) = (e₀ * P) y.1 := rfl
      _ = (P * e₀) y.1 := by rw [he₀_P]
      _ = P (e₀ y.1) := rfl
      _ = P y.1 := by rw [hmem_e₀ y]
  have hP₀adj_coe : ∀ y : E₀, (P₀.adjoint y : H) = P.adjoint y.1 := fun y ↦ by
    have hadj : P₀.adjoint = e₀_proj.comp (P.adjoint.comp E₀.subtypeL) := by
      dsimp only [P₀]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        hsub_adj, he₀_proj_adj, ContinuousLinearMap.comp_assoc]
    rw [hadj]
    change e₀ (P.adjoint y.1) = P.adjoint y.1
    rw [← ContinuousLinearMap.star_eq_adjoint]
    calc e₀ ((star P) y.1) = (e₀ * star P) y.1 := rfl
      _ = (star P * e₀) y.1 := by rw [he₀_Ps]
      _ = (star P) (e₀ y.1) := rfl
      _ = (star P) y.1 := by rw [hmem_e₀ y]
  have hP₀_pi : P₀.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    ext y
    change (P₀ (P₀.adjoint (P₀ y)) : H) = (P₀ y : H)
    rw [hP₀_coe, hP₀adj_coe, hP₀_coe]
    exact congrArg (fun f : H →L[ℂ] H ↦ f y.1) hP_pi.comp_adjoint_comp
  obtain ⟨U₀, hU₀_ext⟩ := exists_unitary_extends_partialIsometry_finDim
    (I := E₀) (J := E₀) rfl P₀ hP₀_pi
  have hU₀_comp : U₀.toLinearIsometry.toContinuousLinearMap.comp (P₀.adjoint.comp P₀) = P₀ :=
    (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace hP₀_pi _).mpr hU₀_ext
  let U₀clm : E₀ →L[ℂ] E₀ := U₀.toLinearIsometry.toContinuousLinearMap
  let U₀symm : E₀ →L[ℂ] E₀ := U₀.symm.toLinearIsometry.toContinuousLinearMap
  have hU₀_adj : U₀clm.adjoint = U₀symm := lieCLM_adjoint U₀
  have hU₀_left : U₀symm.comp U₀clm = ContinuousLinearMap.id ℂ E₀ := by ext y; simp [U₀clm, U₀symm]
  have hU₀_right : U₀clm.comp U₀symm = ContinuousLinearMap.id ℂ E₀ := by ext y; simp [U₀clm, U₀symm]
  let Ue₀ : H →L[ℂ] H := E₀.subtypeL.comp (U₀clm.comp e₀_proj)
  have he₀_Ue₀ : e₀ * Ue₀ = Ue₀ := by
    change (E₀.subtypeL.comp e₀_proj).comp (E₀.subtypeL.comp (U₀clm.comp e₀_proj)) = _
    simp only [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc e₀_proj E₀.subtypeL,
      hsub_e₀_proj, ContinuousLinearMap.id_comp]; rfl
  have hUe₀_e₀ : Ue₀ * e₀ = Ue₀ := by
    change (E₀.subtypeL.comp (U₀clm.comp e₀_proj)).comp (E₀.subtypeL.comp e₀_proj) = _
    simp only [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc e₀_proj E₀.subtypeL,
      hsub_e₀_proj, ContinuousLinearMap.id_comp]; rfl
  have hUe₀_star_mul : star Ue₀ * Ue₀ = e₀ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    have hadj : Ue₀.adjoint = E₀.subtypeL.comp (U₀symm.comp e₀_proj) := by
      dsimp only [Ue₀]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        he₀_proj_adj, hsub_adj, hU₀_adj, ContinuousLinearMap.comp_assoc]
    rw [hadj]
    calc (E₀.subtypeL.comp (U₀symm.comp e₀_proj)).comp (E₀.subtypeL.comp (U₀clm.comp e₀_proj))
        = E₀.subtypeL.comp
            (U₀symm.comp ((e₀_proj.comp E₀.subtypeL).comp (U₀clm.comp e₀_proj))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = E₀.subtypeL.comp ((U₀symm.comp U₀clm).comp e₀_proj) := by
            rw [hsub_e₀_proj, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = e₀ := by rw [hU₀_left, ContinuousLinearMap.id_comp, he₀_proj_sub]
  have hUe₀_mul_star : Ue₀ * star Ue₀ = e₀ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    have hadj : Ue₀.adjoint = E₀.subtypeL.comp (U₀symm.comp e₀_proj) := by
      dsimp only [Ue₀]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        he₀_proj_adj, hsub_adj, hU₀_adj, ContinuousLinearMap.comp_assoc]
    rw [hadj]
    calc (E₀.subtypeL.comp (U₀clm.comp e₀_proj)).comp (E₀.subtypeL.comp (U₀symm.comp e₀_proj))
        = E₀.subtypeL.comp
            (U₀clm.comp ((e₀_proj.comp E₀.subtypeL).comp (U₀symm.comp e₀_proj))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = E₀.subtypeL.comp ((U₀clm.comp U₀symm).comp e₀_proj) := by
            rw [hsub_e₀_proj, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = e₀ := by rw [hU₀_right, ContinuousLinearMap.id_comp, he₀_proj_sub]
  have hUe₀_P : Ue₀ * e₀ * (star P * P) = e₀ * P := by
    ext x
    have h1 : (star P * P) (e₀ x) = (P₀.adjoint (P₀ (e₀_proj x)) : H) := by
      rw [hP₀adj_coe, hP₀_coe]
      change (star P) (P (e₀ x)) = P.adjoint (P (e₀ x))
      rw [ContinuousLinearMap.star_eq_adjoint]
    have h2 : (Ue₀ * e₀ * (star P * P)) x = Ue₀ ((star P * P) (e₀ x)) := by
      have hcomm : e₀ * (star P * P) = (star P * P) * e₀ := by
        rw [← mul_assoc, he₀_Ps, mul_assoc, he₀_P, ← mul_assoc]
      calc (Ue₀ * e₀ * (star P * P)) x
          = (Ue₀ * (e₀ * (star P * P))) x := by rw [mul_assoc]
        _ = Ue₀ ((e₀ * (star P * P)) x) := rfl
        _ = Ue₀ (((star P * P) * e₀) x) := by rw [hcomm]
        _ = Ue₀ ((star P * P) (e₀ x)) := rfl
    change (Ue₀ * e₀ * (star P * P)) x = e₀ (P x)
    rw [h2, h1]
    change (U₀clm (e₀_proj (E₀.subtypeL (P₀.adjoint (P₀ (e₀_proj x))))) : H) = e₀ (P x)
    have hsub1 :
        e₀_proj (E₀.subtypeL (P₀.adjoint (P₀ (e₀_proj x)))) = P₀.adjoint (P₀ (e₀_proj x)) :=
      congrArg (fun f : E₀ →L[ℂ] E₀ ↦ f (P₀.adjoint (P₀ (e₀_proj x)))) hsub_e₀_proj
    rw [hsub1]
    have hU := congrArg (fun f : E₀ →L[ℂ] E₀ ↦ (f (e₀_proj x) : H)) hU₀_comp
    change (U₀clm (P₀.adjoint (P₀ (e₀_proj x))) : H) = (P₀ (e₀_proj x) : H) at hU
    rw [hU, hP₀_coe]
    change P (e₀ x) = e₀ (P x)
    calc P (e₀ x) = (P * e₀) x := rfl
      _ = (e₀ * P) x := by rw [he₀_P]
      _ = e₀ (P x) := rfl
  let Q : H →L[ℂ] H := ∑ i : Fin n, v i * Ue₀ * star (v i)
  have hmul_uv : ∀ i k : Fin n,
      (v i * star Ue₀ * star (v i)) * (v k * Ue₀ * star (v k)) =
        if i = k then v i * e₀ * star (v i) else 0 := fun i k ↦ by
    rw [mul_assoc (v i * star Ue₀), ← mul_assoc (star (v i)) (v k * Ue₀),
      ← mul_assoc (star (v i))]
    by_cases hik : i = k
    · subst hik
      rw [hinit i, he₀_Ue₀, ← mul_assoc (v i * star Ue₀), mul_assoc (v i), hUe₀_star_mul]
      simp [mul_assoc]
    · simp [hik, horth i k hik]
  have hmul_vu : ∀ i k : Fin n,
      (v i * Ue₀ * star (v i)) * (v k * star Ue₀ * star (v k)) =
        if i = k then v i * e₀ * star (v i) else 0 := fun i k ↦ by
    rw [mul_assoc (v i * Ue₀), ← mul_assoc (star (v i)) (v k * star Ue₀),
      ← mul_assoc (star (v i))]
    by_cases hik : i = k
    · subst hik
      have he₀_Us : e₀ * star Ue₀ = star Ue₀ := by
        simpa [star_mul, he₀.isSelfAdjoint.star_eq] using congrArg star hUe₀_e₀
      rw [hinit i, he₀_Us, ← mul_assoc (v i * Ue₀), mul_assoc (v i), hUe₀_mul_star]
      simp [mul_assoc]
    · simp [hik, horth i k hik]
  have hmul_Qu : ∀ i k b : Fin n,
      (v i * Ue₀ * star (v i)) * (v k * star (v b)) =
        if i = k then v i * Ue₀ * star (v b) else 0 := fun i k b ↦ by
    rw [mul_assoc (v i * Ue₀), ← mul_assoc (star (v i))]
    by_cases hik : i = k
    · subst hik; rw [hinit i, ← mul_assoc (v i * Ue₀), mul_assoc (v i), hUe₀_e₀]; simp
    · simp [hik, horth i k hik]
  have hmul_uQ : ∀ a b i : Fin n,
      (v a * star (v b)) * (v i * Ue₀ * star (v i)) =
        if b = i then v a * Ue₀ * star (v i) else 0 := fun a b i ↦ by
    rw [mul_assoc (v a), ← mul_assoc (star (v b)) (v i * Ue₀), ← mul_assoc (star (v b))]
    by_cases hbi : b = i
    · subst hbi; rw [hinit b, he₀_Ue₀, ← mul_assoc]; simp
    · simp [hbi, horth b i hbi]
  have hQz : Q * z = Q := by
    rw [← hsum]; simp only [Q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i
      (fun k _ hki ↦ by simpa [Ne.symm hki] using hmul_Qu i k k)
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simpa [hv_e₀ i] using hmul_Qu i i i
  have hzQ : z * Q = Q := by
    rw [← hsum]; simp only [Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_eq_single b
      (fun i _ hib ↦ by simpa [hib] using hmul_uQ i i b)
      (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simpa using hmul_uQ b b b
  have hQ_star_Q : star Q * Q = z := by
    have hs : star Q = ∑ i : Fin n, v i * star Ue₀ * star (v i) := by
      simp only [Q, star_sum, star_mul, star_star, mul_assoc]
    rw [hs, Finset.sum_mul]
    calc ∑ i : Fin n, (v i * star Ue₀ * star (v i)) * Q
        = ∑ i : Fin n, ∑ k : Fin n,
            (v i * star Ue₀ * star (v i)) * (v k * Ue₀ * star (v k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, v i * e₀ * star (v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hmul_uv i k, Ne.symm hki])
              (fun h ↦ (h (Finset.mem_univ i)).elim)]
            simp [hmul_uv i i]
      _ = z := by simp_rw [hv_e₀, hsum]
  have hQ_Q_star : Q * star Q = z := by
    have hs : star Q = ∑ k : Fin n, v k * star Ue₀ * star (v k) := by
      simp only [Q, star_sum, star_mul, star_star, mul_assoc]
    rw [hs, Finset.sum_mul]
    calc ∑ i : Fin n, (v i * Ue₀ * star (v i)) * ∑ k : Fin n, v k * star Ue₀ * star (v k)
        = ∑ i : Fin n, ∑ k : Fin n,
            (v i * Ue₀ * star (v i)) * (v k * star Ue₀ * star (v k)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, v i * e₀ * star (v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hmul_vu i k, Ne.symm hki])
              (fun h ↦ (h (Finset.mem_univ i)).elim)]
            simp [hmul_vu i i]
      _ = z := by simp_rw [hv_e₀, hsum]
  have hcomm_u : ∀ a b : Fin n, (v a * star (v b)) * Q = Q * (v a * star (v b)) := fun a b ↦ by
    have hl : (v a * star (v b)) * Q = v a * Ue₀ * star (v b) := by
      simp only [Q, Finset.mul_sum]
      rw [Finset.sum_eq_single b (fun i _ hib ↦ by simpa [Ne.symm hib] using hmul_uQ a b i)
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simpa using hmul_uQ a b b
    have hr : Q * (v a * star (v b)) = v a * Ue₀ * star (v b) := by
      simp only [Q, Finset.sum_mul]
      rw [Finset.sum_eq_single a (fun i _ hia ↦ by simpa [hia] using hmul_Qu i a b)
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
      simpa using hmul_Qu a a b
    exact hl.trans hr.symm
  have hQ_comm : Q ∈ M.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun T hTM ↦ by
    obtain ⟨C, hC, -⟩ := hexp T hTM
    have hzT_comm : (z * T) * Q = Q * (z * T) := by
      rw [hC, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_mul_assoc, mul_smul_comm, hcomm_u a b]
    calc T * Q = (T * z) * Q := by rw [mul_assoc, hzQ]
      _ = Q * T := by
          rw [← M.mul_comm_of_mem_center hzM.1 hTM, hzT_comm, ← mul_assoc, hQz]
  have hQ_P : Q * (star P * P) = z * P := by
    simp only [Q, Finset.sum_mul]
    calc ∑ i : Fin n, (v i * Ue₀ * star (v i)) * (star P * P)
        = ∑ i : Fin n, (v i * Ue₀ * (e₀ * star (v i))) * (star P * P) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [he₀_sv i]
      _ = ∑ i : Fin n, v i * (Ue₀ * e₀ * (star P * P)) * star (v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsv_P : star (v i) * (star P * P) = (star P * P) * star (v i) :=
              VonNeumannAlgebra.mem_commutant_iff.mp (mul_mem hPstar_comm hP_comm)
                (star (v i)) (star_mem (hvM i))
            rw [← mul_assoc (v i * Ue₀) e₀ (star (v i)),
              mul_assoc (v i * Ue₀ * e₀) (star (v i)) (star P * P), hsv_P]
            simp only [mul_assoc]
      _ = ∑ i : Fin n, v i * (e₀ * P) * star (v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hUe₀_P]
      _ = ∑ i : Fin n, (v i * star (v i)) * P := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsv_P : star (v i) * P = P * star (v i) :=
              VonNeumannAlgebra.mem_commutant_iff.mp hP_comm (star (v i)) (star_mem (hvM i))
            rw [← mul_assoc (v i) e₀ P, hv_e₀ i, mul_assoc (v i) P (star (v i)), ← hsv_P,
              ← mul_assoc]
      _ = z * P := by rw [← Finset.sum_mul, hsum]
  exact ⟨Q, hQ_comm, hQz, hzQ, hQ_star_Q, hQ_Q_star, hQ_P⟩

/-- For any finite-dimensional von Neumann algebra `M : VonNeumannAlgebra H` on a finite-dimensional
complex Hilbert space `H`, every partial isometry `P ∈ M.commutant` extends on its initial space to
a unitary `U ∈ M.commutant`. -/
theorem exists_unitary_commutant_extending_partialIsometry_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H) {P : H →L[ℂ] H}
    (hP_pi : P.IsPartialIsometry) (hP_comm : P ∈ M.commutant) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      U.toLinearIsometry.toContinuousLinearMap ∈ M.commutant ∧
      U.toLinearIsometry.toContinuousLinearMap.comp (P.adjoint.comp P) = P := by
  classical
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  obtain ⟨r, z, hz_min, hz_orth, hz_sum⟩ :=
    VonNeumannAlgebra.exists_central_decomp_of_finiteDimensional M
  choose Q hQ_comm hQz hzQ hQsQ hQQs hQP using
    fun k ↦ lift_block_unitary_commutant M (hz_min k) hP_pi hP_comm
  let Uop : H →L[ℂ] H := ∑ k : Fin r, Q k
  have hQ_orth : ∀ k l : Fin r, k ≠ l → star (Q k) * Q l = 0 := fun k l hkl ↦ by
    have hzkQ : star (Q k) * z k = star (Q k) := by
      simpa [star_mul, (hz_min k).2.1.isSelfAdjoint.star_eq] using congrArg star (hzQ k)
    rw [← hzkQ, ← hzQ l, mul_assoc (star (Q k)), ← mul_assoc (z k), hz_orth k l hkl,
      zero_mul, mul_zero]
  have hQQ_orth : ∀ k l : Fin r, k ≠ l → Q k * star (Q l) = 0 := fun k l hkl ↦ by
    have hQzl : z l * star (Q l) = star (Q l) := by
      simpa [star_mul, (hz_min l).2.1.isSelfAdjoint.star_eq] using congrArg star (hQz l)
    rw [← hQz k, ← hQzl, mul_assoc (Q k), ← mul_assoc (z k), hz_orth k l hkl, zero_mul, mul_zero]
  have hU_star_mul : star Uop * Uop = 1 := by
    rw [star_sum, Finset.sum_mul]
    calc ∑ k : Fin r, star (Q k) * ∑ l : Fin r, Q l
        = ∑ k : Fin r, ∑ l : Fin r, star (Q k) * Q l := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      _ = ∑ k : Fin r, z k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k (fun l _ hlk ↦ hQ_orth k l (Ne.symm hlk))
              (fun h ↦ (h (Finset.mem_univ k)).elim), hQsQ k]
      _ = 1 := hz_sum
  have hU_mul_star : Uop * star Uop = 1 := by
    rw [star_sum, Finset.sum_mul]
    calc ∑ k : Fin r, Q k * ∑ l : Fin r, star (Q l)
        = ∑ k : Fin r, ∑ l : Fin r, Q k * star (Q l) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      _ = ∑ k : Fin r, z k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k (fun l _ hlk ↦ hQQ_orth k l (Ne.symm hlk))
              (fun h ↦ (h (Finset.mem_univ k)).elim), hQQs k]
      _ = 1 := hz_sum
  have hU_iso : Isometry Uop := by
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_def]
    exact hU_star_mul
  have hU_surj : Function.Surjective Uop := fun y ↦
    ⟨(star Uop) y, congrArg (fun f : H →L[ℂ] H ↦ f y) hU_mul_star⟩
  let U : H ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := Uop.toLinearMap
        norm_map' := hU_iso.norm_map_of_map_zero (map_zero Uop) } hU_surj
  have hU_eq : U.toLinearIsometry.toContinuousLinearMap = Uop := by ext x; rfl
  refine ⟨U, hU_eq ▸ sum_mem fun k _ ↦ hQ_comm k, ?_⟩
  rw [hU_eq, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def]
  simp only [Uop, Finset.sum_mul]
  calc ∑ k : Fin r, Q k * (star P * P)
      = ∑ k : Fin r, z k * P := Finset.sum_congr rfl fun k _ ↦ hQP k
    _ = (∑ k : Fin r, z k) * P := (Finset.sum_mul _ _ _).symm
    _ = P := by rw [hz_sum, one_mul]

/-- Explicit unitary-extension form of Corollary 7.38: for every
finite-dimensional $C^*$-algebra `A` and finite-dimensional Hilbert spaces `K`, `S₁.hilbert`,
`S₂.hilbert`, any two Stinespring representations `S₁, S₂` with unitarily equivalent
representations admit a unitary `U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert` extending
`connectingPartialIsometry S₁ S₂` and forming an anchored-representation isomorphism
`S₁.toAnRep ⟶ S₂.toAnRep`. -/
theorem fdCAlgPurification_connectingIso (A : CAlg.{u}) [FiniteDimensional ℂ A]
    (K : Type (max u v)) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K))
    (S₁ S₂ : StinespringRep.{u, v} (A := A) ⟨K, φ⟩)
    [FiniteDimensional ℂ S₁.hilbert]
    (hrep : UnitaryEquivReps S₁.rep S₂.rep) :
    ∃ U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert,
      connectingPartialIsometry S₁ S₂ ≤
        ⟨U.toLinearIsometry.toContinuousLinearMap, linearIsometryEquiv_isPartialIsometry U⟩ ∧
      IsConnectingAnRepHom S₁ S₂ U.toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨W₀, hW₀⟩ := hrep
  let W₀clm := W₀.toLinearIsometry.toContinuousLinearMap
  let W₀symm := W₀.symm.toLinearIsometry.toContinuousLinearMap
  have hW₀_symm : ∀ a : A, W₀symm.comp (S₂.rep a) = (S₁.rep a).comp W₀symm := fun a ↦ by
    refine ContinuousLinearMap.ext fun y ↦ W₀.injective ?_
    have h1 := congrArg (fun f : S₁.hilbert →L[ℂ] S₂.hilbert ↦ f (W₀.symm y)) (hW₀ a)
    change W₀ (S₁.rep a (W₀.symm y)) = S₂.rep a (W₀ (W₀.symm y)) at h1
    rw [W₀.apply_symm_apply] at h1
    change W₀ (W₀.symm (S₂.rep a y)) = W₀ (S₁.rep a (W₀.symm y))
    rw [W₀.apply_symm_apply, h1]
  let L := connectingPartialIsometry S₁ S₂
  let P : S₁.hilbert →L[ℂ] S₁.hilbert := W₀symm.comp L.toCLM
  have hW₀_L_adj : W₀symm.adjoint = W₀clm := lieCLM_adjoint W₀.symm
  have hW₀_left : W₀clm.comp W₀symm = ContinuousLinearMap.id ℂ S₂.hilbert := by
    ext y; simp [W₀clm, W₀symm]
  have hW₀_symm_left : W₀symm.comp W₀clm = ContinuousLinearMap.id ℂ S₁.hilbert := by
    ext x; simp [W₀clm, W₀symm]
  have hP_pi : P.IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    dsimp only [P]
    rw [ContinuousLinearMap.adjoint_comp, hW₀_L_adj]
    calc (W₀symm.comp L.toCLM).comp ((L.toCLM.adjoint.comp W₀clm).comp (W₀symm.comp L.toCLM))
        = W₀symm.comp (L.toCLM.comp ((L.toCLM.adjoint.comp (W₀clm.comp W₀symm)).comp L.toCLM)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = W₀symm.comp (L.toCLM.comp (L.toCLM.adjoint.comp L.toCLM)) := by
            rw [hW₀_left, ContinuousLinearMap.comp_id]
      _ = W₀symm.comp L.toCLM := by rw [L.isPartialIsometry.comp_adjoint_comp]
  have : FiniteDimensional ℂ (repRangeStarSubalgebra S₁.rep) :=
    finiteDimensional_repRangeStarSubalgebra S₁.rep
  let M : VonNeumannAlgebra S₁.hilbert :=
    (repRangeStarSubalgebra S₁.rep).toVonNeumannAlgebraOfFiniteDimensional
  have hLint := (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1
  have hP_comm : P ∈ M.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    rintro _ ⟨a, rfl⟩
    change (S₁.rep a).comp (W₀symm.comp L.toCLM) = (W₀symm.comp L.toCLM).comp (S₁.rep a)
    rw [← ContinuousLinearMap.comp_assoc, ← hW₀_symm a, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
    exact congrArg (W₀symm.comp ·) (hLint a).symm
  obtain ⟨U₀, hU₀_comm, hU₀_ext⟩ :=
    exists_unitary_commutant_extending_partialIsometry_finiteDimensional M hP_pi hP_comm
  let U : S₁.hilbert ≃ₗᵢ[ℂ] S₂.hilbert := U₀.trans W₀
  let Uclm := U.toLinearIsometry.toContinuousLinearMap
  let U₀clm := U₀.toLinearIsometry.toContinuousLinearMap
  have hU_eq : Uclm = W₀clm.comp U₀clm := by ext x; rfl
  have hPP : P.adjoint.comp P = L.toCLM.adjoint.comp L.toCLM := by
    dsimp only [P]
    rw [ContinuousLinearMap.adjoint_comp, hW₀_L_adj, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc W₀clm W₀symm, hW₀_left, ContinuousLinearMap.id_comp]
  have hLU_comp : Uclm.comp (L.toCLM.adjoint.comp L.toCLM) = L.toCLM := by
    rw [hU_eq, ← hPP, ContinuousLinearMap.comp_assoc, hU₀_ext]
    dsimp only [P]
    rw [← ContinuousLinearMap.comp_assoc, hW₀_left, ContinuousLinearMap.id_comp]
  have hLU : L ≤ ⟨Uclm, linearIsometryEquiv_isPartialIsometry U⟩ :=
    (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace L.isPartialIsometry Uclm).mp hLU_comp
  have hUint : ∀ a : A, Uclm.comp (S₁.rep a) = (S₂.rep a).comp Uclm := fun a ↦ by
    have hU₀_int : U₀clm.comp (S₁.rep a) = (S₁.rep a).comp U₀clm :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hU₀_comm (S₁.rep a) ⟨a, rfl⟩).symm
    rw [hU_eq, ContinuousLinearMap.comp_assoc, hU₀_int, ← ContinuousLinearMap.comp_assoc,
      hW₀ a, ContinuousLinearMap.comp_assoc]
  have hConn := (intertwiningOrders_iff S₁ S₂
    ⟨Uclm, linearIsometryEquiv_isPartialIsometry U⟩).mpr ⟨hLU, hLint, hUint⟩
  exact ⟨U, hLU, hConn.2⟩

/-- Corollary 7.38: the purification postulate for OCP maps holds whenever
the $C^*$-algebra `A` is finite dimensional and all Hilbert spaces are finite dimensional. -/
theorem fdCAlgPurification (A : CAlg.{u}) [FiniteDimensional ℂ A]
    (K : Type (max u v)) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K] :
    PurificationPostulateFinDimFor A K := by
  intro φ
  refine ⟨purificationPostulateFinDim_existence A K φ, fun S₁ S₂ _ _ hrep ↦ ?_⟩
  obtain ⟨U, _, hConn⟩ := fdCAlgPurification_connectingIso A K φ S₁ S₂ hrep
  exact ⟨U, hConn.1, hConn.2.1⟩

end FdCAlgPurification

section DroppingEquivalenceDirectSum

private lemma initialSpace_eq_ker_orthogonal {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup I] [InnerProductSpace ℂ I] (L : H →L[ℂ] I) :
    initialSpace L = L.kerᗮ := rfl

/-- Every isometry is maximal in the extension partial order on `PartialIsometry H I`. -/
theorem isometry_isMaximal_partialIsometry {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] {U : PartialIsometry H I} (hU : Isometry U.toCLM) :
    ∀ M : PartialIsometry H I, U ≤ M → M = U := by
  intro M hUM
  ext x
  have hx_init : x ∈ initialSpace U.toCLM := by
    rw [initialSpace_eq_ker_orthogonal, Submodule.mem_orthogonal]
    intro y hy
    have hy0 : y = 0 := hU.injective ((hy : U.toCLM y = 0).trans (map_zero U.toCLM).symm)
    simp [hy0]
  exact hUM x hx_init

/-- Every co-isometry is maximal in the extension partial order on `PartialIsometry H I`. -/
theorem isCoisometry_isMaximal_partialIsometry {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] {U : PartialIsometry H I} (hU : IsCoisometry U.toCLM) :
    ∀ M : PartialIsometry H I, U ≤ M → M = U := by
  intro M hUM
  let _ : CompleteSpace (initialSpace M.toCLM) :=
    M.toCLM.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let _ : CompleteSpace (initialSpace U.toCLM) :=
    U.toCLM.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  have hadj_init : ∀ z : I, U.toCLM.adjoint z ∈ initialSpace U.toCLM := fun z w hw ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, show U.toCLM w = 0 from hw, inner_zero_left]
  have hinit_le : initialSpace U.toCLM ≤ initialSpace M.toCLM :=
    initialSpace_le_of_eqOn U.isPartialIsometry M.isPartialIsometry hUM
  have hUU : U.toCLM.comp U.toCLM.adjoint = ContinuousLinearMap.id ℂ I := by
    simpa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.isometry_iff_adjoint_comp_self U.toCLM.adjoint).mp hU
  ext x
  let x₁ : H := (initialSpace M.toCLM).starProjection x
  let x₀ : H := x - x₁
  have hx₁ : x₁ ∈ initialSpace M.toCLM := Submodule.starProjection_apply_mem _ x
  have hx₀ : x₀ ∈ M.toCLM.ker := by
    have h1 : x₀ ∈ (initialSpace M.toCLM)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [initialSpace_eq_ker_orthogonal, Submodule.orthogonal_orthogonal_eq_closure,
      IsClosed.submodule_topologicalClosure_eq M.toCLM.isClosed_ker] at h1
    exact h1
  by_cases hUinit : x ∈ initialSpace U.toCLM
  · exact hUM x hUinit
  · let y₁ : H := (initialSpace U.toCLM).starProjection x
    let y₀ : H := x - y₁
    have hy₁ : y₁ ∈ initialSpace U.toCLM := Submodule.starProjection_apply_mem _ x
    have hy₀ : y₀ ∈ U.toCLM.ker := by
      have h1 : y₀ ∈ (initialSpace U.toCLM)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rw [initialSpace_eq_ker_orthogonal, Submodule.orthogonal_orthogonal_eq_closure,
        IsClosed.submodule_topologicalClosure_eq U.toCLM.isClosed_ker] at h1
      exact h1
    have hM_y₀ : M.toCLM y₀ = 0 := by
      let u₁ : H := (initialSpace M.toCLM).starProjection y₀
      let u₀ : H := y₀ - u₁
      have hu₁ : u₁ ∈ initialSpace M.toCLM := Submodule.starProjection_apply_mem _ y₀
      have hu₀ : u₀ ∈ M.toCLM.ker := by
        have h1 : u₀ ∈ (initialSpace M.toCLM)ᗮ := Submodule.sub_starProjection_mem_orthogonal y₀
        rw [initialSpace_eq_ker_orthogonal, Submodule.orthogonal_orthogonal_eq_closure,
          IsClosed.submodule_topologicalClosure_eq M.toCLM.isClosed_ker] at h1
        exact h1
      have hMy₀ : M.toCLM y₀ = M.toCLM u₁ := by
        have hdec : y₀ = u₁ + u₀ := by dsimp [u₀]; abel
        rw [hdec, map_add, show M.toCLM u₀ = 0 from hu₀, add_zero]
      rw [hMy₀]
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [inner_zero_left]
      have hMz : z = M.toCLM (U.toCLM.adjoint z) := by
        have h1 := hUM (U.toCLM.adjoint z) (hadj_init z)
        have h2 : U.toCLM (U.toCLM.adjoint z) = z :=
          congrArg (fun f : I →L[ℂ] I ↦ f z) hUU
        exact (h1.trans h2).symm
      rw [hMz]
      have hM_inner : ⟪M.toCLM u₁, M.toCLM (U.toCLM.adjoint z)⟫_ℂ = ⟪u₁, U.toCLM.adjoint z⟫_ℂ := by
        let f : initialSpace M.toCLM →ₗᵢ[ℂ] I :=
          { toLinearMap := (M.toCLM.comp (initialSpace M.toCLM).subtypeL).toLinearMap
            norm_map' := fun w ↦
              (isPartialIsometry_isometry_on_initialSpace M.isPartialIsometry).norm_map_of_map_zero
                (map_zero _) w }
        exact f.inner_map_map ⟨u₁, hu₁⟩ ⟨U.toCLM.adjoint z, hinit_le (hadj_init z)⟩
      rw [hM_inner]
      have hdec : u₁ = y₀ - u₀ := by dsimp [u₀]; abel
      rw [hdec, inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
        show U.toCLM y₀ = 0 from hy₀, inner_zero_left, zero_sub]
      have hu₀_orth : ⟪u₀, U.toCLM.adjoint z⟫_ℂ = 0 :=
        (hinit_le (hadj_init z)) u₀ hu₀
      rw [hu₀_orth, neg_zero]
    have hdec : x = y₁ + y₀ := by dsimp [y₀]; abel
    rw [hdec, map_add, map_add, hM_y₀, show U.toCLM y₀ = 0 from hy₀, add_zero, add_zero]
    exact hUM y₁ hy₁

private lemma blockDiagOp_hilbertTensor_le_iff {t : ℕ} (n c d : Fin t → ℕ) (hn : ∀ j, 0 < n j)
    (P Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)))
    (hP : ∀ j, (P j).IsPartialIsometry)
    (hQ : ∀ j, (Q j).IsPartialIsometry) :
    (⟨blockDiagOp (fun j ↦ HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j)),
        (blockDiagOp_isPartialIsometry_iff _).mpr fun j ↦
          let _ : Nontrivial (EuclideanSpace ℂ (Fin (n j))) :=
            ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
              simp at h0⟩⟩
          (isPartialIsometry_hilbertTensor_id_left_iff (P j)).mpr (hP j)⟩ :
        PartialIsometry (BlockSpace n c) (BlockSpace n d)) ≤
      ⟨blockDiagOp (fun j ↦ HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j)),
        (blockDiagOp_isPartialIsometry_iff _).mpr fun j ↦
          let _ : Nontrivial (EuclideanSpace ℂ (Fin (n j))) :=
            ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
              simp at h0⟩⟩
          (isPartialIsometry_hilbertTensor_id_left_iff (Q j)).mpr (hQ j)⟩ ↔
      ∀ j : Fin t,
        (⟨P j, hP j⟩ : PartialIsometry (EuclideanSpace ℂ (Fin (c j)))
          (EuclideanSpace ℂ (Fin (d j)))) ≤ ⟨Q j, hQ j⟩ := by
  let Bp := blockDiagOp (fun j ↦ HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j))
  let Bq := blockDiagOp (fun j ↦ HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))
  have hBp_pi : Bp.IsPartialIsometry := (blockDiagOp_isPartialIsometry_iff _).mpr fun j ↦ by
    let _ : Nontrivial (EuclideanSpace ℂ (Fin (n j))) :=
      ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
        simp at h0⟩⟩
    exact (isPartialIsometry_hilbertTensor_id_left_iff (P j)).mpr (hP j)
  have hBq_pi : Bq.IsPartialIsometry := (blockDiagOp_isPartialIsometry_iff _).mpr fun j ↦ by
    let _ : Nontrivial (EuclideanSpace ℂ (Fin (n j))) :=
      ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
        simp at h0⟩⟩
    exact (isPartialIsometry_hilbertTensor_id_left_iff (Q j)).mpr (hQ j)
  constructor
  · intro hle j y hy
    let x₀ : EuclideanSpace ℂ (Fin (n j)) := EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ)
    let v : BlockSpace n c := PiLp.single 2 j (HilbertTensor.tmul ℂ x₀ y)
    have hv_init : v ∈ initialSpace Bp := by
      rw [initialSpace_eq_ker_orthogonal, Submodule.mem_orthogonal]
      intro w hw
      have hBwj : HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j) (w j) = 0 := by
        simpa [Bp, blockDiagOp_apply] using congrArg (fun z : BlockSpace n d ↦ z j) (hw : Bp w = 0)
      have hy_adj : (P j).adjoint ((P j) y) = y := (hP j).adjoint_apply_apply hy
      have htmul_eq : HilbertTensor.tmul ℂ x₀ y =
          (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j)).adjoint
            (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j)
              (HilbertTensor.tmul ℂ x₀ y)) := by
        rw [HilbertTensor.adjoint_mapL_id_left, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hy_adj]
      have hinner_j : ⟪w j, HilbertTensor.tmul ℂ x₀ y⟫_ℂ = 0 := by
        rw [htmul_eq, ContinuousLinearMap.adjoint_inner_right, hBwj, inner_zero_left]
      calc ⟪w, v⟫_ℂ = ⟪w j, HilbertTensor.tmul ℂ x₀ y⟫_ℂ := by
            simp only [v, PiLp.inner_apply]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hk; exact (hk (Finset.mem_univ j)).elim
        _ = 0 := hinner_j
    have hBv0 : Bq v = Bp v := hle v hv_init
    have hBv : HilbertTensor.tmul ℂ x₀ (Q j y) = HilbertTensor.tmul ℂ x₀ (P j y) := by
      have hj := congrArg (fun z : BlockSpace n d ↦ z.ofLp j) hBv0
      dsimp only [Bq, Bp, v] at hj
      rw [blockDiagOp_single, blockDiagOp_single] at hj
      simpa [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply] using hj
    have hx₀_norm : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun h ↦ by
      have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin (n j)) ↦ u ⟨0, hn j⟩) h
      simp [x₀] at h0
    refine ext_inner_left ℂ fun z ↦ ?_
    have htm := congrArg (fun w : HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j)))
        (EuclideanSpace ℂ (Fin (d j))) ↦ ⟪HilbertTensor.tmul ℂ x₀ z, w⟫_ℂ) hBv
    simp only [HilbertTensor.inner_tmul] at htm
    exact mul_left_cancel₀ hx₀_norm htm
  · intro hle
    have hcomp_j : ∀ j, (Q j).comp ((P j).adjoint.comp (P j)) = P j := fun j ↦
      (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace (hP j) (Q j)).mpr (hle j)
    have hcomp_B : Bq.comp (Bp.adjoint.comp Bp) = Bp := by
      dsimp only [Bp, Bq]
      rw [blockDiagOp_adjoint, blockDiagOp_comp, blockDiagOp_comp]
      congr 1; funext j
      rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
        ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp,
        hcomp_j j]
    exact (comp_adjoint_comp_self_eq_iff_eqOn_initialSpace hBp_pi Bq).mp hcomp_B

private lemma conj_clm_isPartialIsometry {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (e₁ : H₁ ≃ₗᵢ[ℂ] K₁) (e₂ : H₂ ≃ₗᵢ[ℂ] K₂) {T : H₁ →L[ℂ] H₂} (hT : T.IsPartialIsometry) :
    (e₂.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp e₁.symm.toLinearIsometry.toContinuousLinearMap)).IsPartialIsometry := by
  let e₁clm := e₁.toLinearIsometry.toContinuousLinearMap
  let e₁symm := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let e₂clm := e₂.toLinearIsometry.toContinuousLinearMap
  let e₂symm := e₂.symm.toLinearIsometry.toContinuousLinearMap
  have he₁_adj : e₁symm.adjoint = e₁clm := lieCLM_adjoint e₁.symm
  have he₂_adj : e₂clm.adjoint = e₂symm := lieCLM_adjoint e₂
  have he₁_right : e₁symm.comp e₁clm = ContinuousLinearMap.id ℂ H₁ := by
    ext x; simp [e₁clm, e₁symm]
  have he₂_right : e₂symm.comp e₂clm = ContinuousLinearMap.id ℂ H₂ := by
    ext x; simp [e₂clm, e₂symm]
  rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, he₂_adj, he₁_adj]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change e₂clm (T (e₁symm (e₁clm (T.adjoint (e₂symm (e₂clm (T (e₁symm x)))))))) =
    e₂clm (T (e₁symm x))
  have ha : e₂symm (e₂clm (T (e₁symm x))) = T (e₁symm x) := by
    simpa using congrArg (fun f : H₂ →L[ℂ] H₂ ↦ f (T (e₁symm x))) he₂_right
  have hb : e₁symm (e₁clm (T.adjoint (T (e₁symm x)))) = T.adjoint (T (e₁symm x)) := by
    simpa using congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f (T.adjoint (T (e₁symm x)))) he₁_right
  rw [ha, hb]
  exact congrArg e₂clm (congrArg (fun f : H₁ →L[ℂ] H₂ ↦ f (e₁symm x)) hT.comp_adjoint_comp)

private lemma conj_clm_partialIsometry_le_iff {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (e₁ : H₁ ≃ₗᵢ[ℂ] K₁) (e₂ : H₂ ≃ₗᵢ[ℂ] K₂)
    {T₁ T₂ : PartialIsometry H₁ H₂} {O₁ O₂ : PartialIsometry K₁ K₂}
    (h₁ : e₂.toLinearIsometry.toContinuousLinearMap.comp
      (T₁.toCLM.comp e₁.symm.toLinearIsometry.toContinuousLinearMap) = O₁.toCLM)
    (h₂ : e₂.toLinearIsometry.toContinuousLinearMap.comp
      (T₂.toCLM.comp e₁.symm.toLinearIsometry.toContinuousLinearMap) = O₂.toCLM) :
    O₁ ≤ O₂ ↔ T₁ ≤ T₂ := by
  let e₁clm := e₁.toLinearIsometry.toContinuousLinearMap
  let e₁symm := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let e₂clm := e₂.toLinearIsometry.toContinuousLinearMap
  let e₂symm := e₂.symm.toLinearIsometry.toContinuousLinearMap
  have he₁_adj : e₁symm.adjoint = e₁clm := lieCLM_adjoint e₁.symm
  have he₂_adj : e₂clm.adjoint = e₂symm := lieCLM_adjoint e₂
  have he₁_left : e₁clm.comp e₁symm = ContinuousLinearMap.id ℂ K₁ := by
    ext x; simp [e₁clm, e₁symm]
  have he₁_right : e₁symm.comp e₁clm = ContinuousLinearMap.id ℂ H₁ := by
    ext x; simp [e₁clm, e₁symm]
  have he₂_right : e₂symm.comp e₂clm = ContinuousLinearMap.id ℂ H₂ := by
    ext x; simp [e₂clm, e₂symm]
  have h1' : T₁.toCLM = e₂symm.comp (O₁.toCLM.comp e₁clm) := by
    rw [← h₁]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change T₁.toCLM x = e₂symm (e₂clm (T₁.toCLM (e₁symm (e₁clm x))))
    have ha : e₁symm (e₁clm x) = x := by
      simpa using congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f x) he₁_right
    rw [ha]
    simpa using (congrArg (fun f : H₂ →L[ℂ] H₂ ↦ f (T₁.toCLM x)) he₂_right).symm
  have h2' : T₂.toCLM = e₂symm.comp (O₂.toCLM.comp e₁clm) := by
    rw [← h₂]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change T₂.toCLM x = e₂symm (e₂clm (T₂.toCLM (e₁symm (e₁clm x))))
    have ha : e₁symm (e₁clm x) = x := by
      simpa using congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f x) he₁_right
    rw [ha]
    simpa using (congrArg (fun f : H₂ →L[ℂ] H₂ ↦ f (T₂.toCLM x)) he₂_right).symm
  have hO₁_adj : O₁.toCLM.adjoint.comp O₁.toCLM =
      e₁clm.comp ((T₁.toCLM.adjoint.comp T₁.toCLM).comp e₁symm) := by
    rw [← h₁, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      he₂_adj, he₁_adj]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change e₁clm (T₁.toCLM.adjoint (e₂symm (e₂clm (T₁.toCLM (e₁symm y))))) =
      e₁clm (T₁.toCLM.adjoint (T₁.toCLM (e₁symm y)))
    have ha : e₂symm (e₂clm (T₁.toCLM (e₁symm y))) = T₁.toCLM (e₁symm y) := by
      simpa using congrArg (fun f : H₂ →L[ℂ] H₂ ↦ f (T₁.toCLM (e₁symm y))) he₂_right
    rw [ha]
  have hT₁_adj : T₁.toCLM.adjoint.comp T₁.toCLM =
      e₁symm.comp ((O₁.toCLM.adjoint.comp O₁.toCLM).comp e₁clm) := by
    rw [hO₁_adj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change T₁.toCLM.adjoint (T₁.toCLM x) =
      e₁symm (e₁clm (T₁.toCLM.adjoint (T₁.toCLM (e₁symm (e₁clm x)))))
    have ha : e₁symm (e₁clm x) = x := by
      simpa using congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f x) he₁_right
    rw [ha]
    simpa using
      (congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f (T₁.toCLM.adjoint (T₁.toCLM x))) he₁_right).symm
  change (∀ x ∈ initialSpace O₁.toCLM, O₂.toCLM x = O₁.toCLM x) ↔
    (∀ x ∈ initialSpace T₁.toCLM, T₂.toCLM x = T₁.toCLM x)
  rw [← comp_adjoint_comp_self_eq_iff_eqOn_initialSpace O₁.isPartialIsometry O₂.toCLM,
    ← comp_adjoint_comp_self_eq_iff_eqOn_initialSpace T₁.isPartialIsometry T₂.toCLM]
  constructor
  · intro hO
    rw [hT₁_adj, h1', h2']
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change e₂symm (O₂.toCLM (e₁clm (e₁symm (O₁.toCLM.adjoint (O₁.toCLM (e₁clm x)))))) =
      e₂symm (O₁.toCLM (e₁clm x))
    have ha : e₁clm (e₁symm (O₁.toCLM.adjoint (O₁.toCLM (e₁clm x)))) =
        O₁.toCLM.adjoint (O₁.toCLM (e₁clm x)) := by
      simpa using congrArg (fun f : K₁ →L[ℂ] K₁ ↦ f (O₁.toCLM.adjoint (O₁.toCLM (e₁clm x))))
        he₁_left
    rw [ha]
    exact congrArg e₂symm (congrArg (fun f : K₁ →L[ℂ] K₂ ↦ f (e₁clm x)) hO)
  · intro hT
    rw [hO₁_adj, ← h₁, ← h₂]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change e₂clm (T₂.toCLM (e₁symm (e₁clm (T₁.toCLM.adjoint (T₁.toCLM (e₁symm y)))))) =
      e₂clm (T₁.toCLM (e₁symm y))
    have ha : e₁symm (e₁clm (T₁.toCLM.adjoint (T₁.toCLM (e₁symm y)))) =
        T₁.toCLM.adjoint (T₁.toCLM (e₁symm y)) := by
      simpa using congrArg (fun f : H₁ →L[ℂ] H₁ ↦ f (T₁.toCLM.adjoint (T₁.toCLM (e₁symm y))))
        he₁_right
    rw [ha]
    exact congrArg e₂clm (congrArg (fun f : H₁ →L[ℂ] H₂ ↦ f (e₁symm y)) hT)

private lemma blockDiagOp_hilbertTensor_isPartialIsometry_iff {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    (Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j))) :
    (blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))).IsPartialIsometry ↔
      ∀ j, (Q j).IsPartialIsometry := by
  have : ∀ j, Nontrivial (EuclideanSpace ℂ (Fin (n j))) := fun j ↦
    ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
      simp at h0⟩⟩
  rw [blockDiagOp_isPartialIsometry_iff]
  exact forall_congr' fun j ↦ isPartialIsometry_hilbertTensor_id_left_iff (Q j)

private lemma blockDiagOp_hilbertTensor_not_isometry_of_sign_change {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    (Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)))
    (j₁ j₂ : Fin t) (hj₁ : c j₁ < d j₁) (hj₂ : d j₂ < c j₂) :
    ¬ Isometry (blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))) ∧
    ¬ IsCoisometry (blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))) := by
  have : ∀ j, Nontrivial (EuclideanSpace ℂ (Fin (n j))) := fun j ↦
    ⟨⟨EuclideanSpace.single ⟨0, hn j⟩ (1 : ℂ), 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n j)) ↦ v ⟨0, hn j⟩) h
      simp at h0⟩⟩
  constructor
  · intro hB_isom
    have hQj₂ : Isometry (Q j₂) := by
      have hmap := (blockDiagOp_isometry_iff _).mp hB_isom j₂
      have h1 :
          (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j₂)))) (Q j₂)).adjoint.comp
          (HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j₂)))) (Q j₂)) =
          ContinuousLinearMap.id ℂ _ := by
        rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp hmap]; rfl
      rw [HilbertTensor.adjoint_mapL_id_left, ← HilbertTensor.mapL_comp,
        ContinuousLinearMap.id_comp] at h1
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin (n j₂)))
      have hnorm : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx₀
      rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
      have ht := congrArg (fun f : HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j₂)))
          (EuclideanSpace ℂ (Fin (c j₂))) →L[ℂ] _ ↦
        ⟪HilbertTensor.tmul ℂ x₀ z, f (HilbertTensor.tmul ℂ x₀ y)⟫_ℂ) h1
      simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
        HilbertTensor.inner_tmul] at ht
      exact mul_left_cancel₀ hnorm ht
    have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin (c j₂))) ≤
        Module.finrank ℂ (EuclideanSpace ℂ (Fin (d j₂))) :=
      LinearMap.finrank_le_finrank_of_injective hQj₂.injective
    simp only [finrank_euclideanSpace_fin] at hle
    omega
  · intro hB_coisom
    have hQj₁ : IsCoisometry (Q j₁) := by
      have hmap := (blockDiagOp_isCoisometry_iff _).mp hB_coisom j₁
      rw [isCoisometry_iff, ContinuousLinearMap.isometry_iff_adjoint_comp_self,
        ContinuousLinearMap.adjoint_adjoint, HilbertTensor.adjoint_mapL_id_left,
        ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp] at hmap
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin (n j₁)))
      have hnorm : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx₀
      rw [isCoisometry_iff, ContinuousLinearMap.isometry_iff_adjoint_comp_self,
        ContinuousLinearMap.adjoint_adjoint]
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
      have ht := congrArg (fun f : HilbertTensor ℂ (EuclideanSpace ℂ (Fin (n j₁)))
          (EuclideanSpace ℂ (Fin (d j₁))) →L[ℂ] _ ↦
        ⟪HilbertTensor.tmul ℂ x₀ z, f (HilbertTensor.tmul ℂ x₀ y)⟫_ℂ) hmap
      simp only [HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
        HilbertTensor.inner_tmul, one_apply_eq_self] at ht
      exact mul_left_cancel₀ hnorm ht
    have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin (d j₁))) ≤
        Module.finrank ℂ (EuclideanSpace ℂ (Fin (c j₁))) :=
      LinearMap.finrank_le_finrank_of_injective hQj₁.injective
    simp only [finrank_euclideanSpace_fin] at hle
    omega

private lemma droppingEquivalenceDirectSum_blockForm {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) →CP (K →L[ℂ] K))
    (S₁ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (S₂ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (e₁ : S₁.hilbert ≃ₗᵢ[ℂ] BlockSpace n c)
    (e₂ : S₂.hilbert ≃ₗᵢ[ℂ] BlockSpace n d)
    (he₁ : ∀ A, (e₁ : _ →L[ℂ] _) ∘L S₁.rep A ∘L (e₁.symm : _ →L[ℂ] _) = blockSumRep n c A)
    (he₂ : ∀ A, (e₂ : _ →L[ℂ] _) ∘L S₂.rep A ∘L (e₂.symm : _ →L[ℂ] _) = blockSumRep n d A)
    (M : IntertwiningPartialIsometry S₁.rep S₂.rep) :
    ∃ Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)),
      (∀ j, (Q j).IsPartialIsometry) ∧
      e₂.toLinearIsometry.toContinuousLinearMap.comp
          (M.toPI.toCLM.comp e₁.symm.toLinearIsometry.toContinuousLinearMap) =
        blockDiagOp (fun j ↦
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j)) := by
  let e₁clm := e₁.toLinearIsometry.toContinuousLinearMap
  let e₁symm := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let e₂clm := e₂.toLinearIsometry.toContinuousLinearMap
  have hinter : ∀ A, (e₂clm.comp (M.toPI.toCLM.comp e₁symm)).comp (blockSumRep n c A) =
      (blockSumRep n d A).comp (e₂clm.comp (M.toPI.toCLM.comp e₁symm)) := fun A ↦ by
    rw [← he₁ A, ← he₂ A]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change e₂ (M.toPI.toCLM (e₁.symm (e₁ (S₁.rep A (e₁.symm x))))) =
      e₂ (S₂.rep A (e₂.symm (e₂ (M.toPI.toCLM (e₁.symm x)))))
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact congrArg e₂ (congrArg (fun f : S₁.hilbert →L[ℂ] S₂.hilbert ↦ f (e₁.symm x))
      (M.intertwine A))
  obtain ⟨Q, hQ⟩ :=
    (blockIntertwiner_eq n c d (e₂clm.comp (M.toPI.toCLM.comp e₁symm))).mp hinter
  have hO_pi : (blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))).IsPartialIsometry :=
    hQ ▸ conj_clm_isPartialIsometry e₁ e₂ M.toPI.isPartialIsometry
  exact ⟨Q, (blockDiagOp_hilbertTensor_isPartialIsometry_iff n c d hn Q).mp hO_pi, hQ⟩

private lemma blockDiagOp_conj_intertwines {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) →CP (K →L[ℂ] K))
    (S₁ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (S₂ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (e₁ : S₁.hilbert ≃ₗᵢ[ℂ] BlockSpace n c)
    (e₂ : S₂.hilbert ≃ₗᵢ[ℂ] BlockSpace n d)
    (he₁ : ∀ A, (e₁ : _ →L[ℂ] _) ∘L S₁.rep A ∘L (e₁.symm : _ →L[ℂ] _) = blockSumRep n c A)
    (he₂ : ∀ A, (e₂ : _ →L[ℂ] _) ∘L S₂.rep A ∘L (e₂.symm : _ →L[ℂ] _) = blockSumRep n d A)
    (Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)))
    (hQ_pi : ∀ j, (Q j).IsPartialIsometry) :
    let B := blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))
    let Uclm := e₂.symm.toLinearIsometry.toContinuousLinearMap.comp
      (B.comp e₁.toLinearIsometry.toContinuousLinearMap)
    Uclm.IsPartialIsometry ∧
      e₂.toLinearIsometry.toContinuousLinearMap.comp
        (Uclm.comp e₁.symm.toLinearIsometry.toContinuousLinearMap) = B ∧
      ∀ A, Uclm.comp (S₁.rep A) = (S₂.rep A).comp Uclm := by
  let e₁clm := e₁.toLinearIsometry.toContinuousLinearMap
  let e₁symm := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let e₂clm := e₂.toLinearIsometry.toContinuousLinearMap
  let e₂symm := e₂.symm.toLinearIsometry.toContinuousLinearMap
  let B := blockDiagOp (fun j ↦
    HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))
  let Uclm := e₂symm.comp (B.comp e₁clm)
  have hB_pi : B.IsPartialIsometry :=
    (blockDiagOp_hilbertTensor_isPartialIsometry_iff n c d hn Q).mpr hQ_pi
  have hU_pi : Uclm.IsPartialIsometry := conj_clm_isPartialIsometry e₁.symm e₂.symm hB_pi
  have hconjU : e₂clm.comp (Uclm.comp e₁symm) = B := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change e₂ (e₂.symm (B (e₁ (e₁.symm x)))) = B x; simp
  have hS₁ : ∀ A, S₁.rep A = e₁symm.comp ((blockSumRep n c A).comp e₁clm) := fun A ↦ by
    rw [← he₁ A]; refine ContinuousLinearMap.ext fun x ↦ ?_
    change S₁.rep A x = e₁.symm (e₁ (S₁.rep A (e₁.symm (e₁ x)))); simp
  have hS₂ : ∀ A, S₂.rep A = e₂symm.comp ((blockSumRep n d A).comp e₂clm) := fun A ↦ by
    rw [← he₂ A]; refine ContinuousLinearMap.ext fun x ↦ ?_
    change S₂.rep A x = e₂.symm (e₂ (S₂.rep A (e₂.symm (e₂ x)))); simp
  have hU_int : ∀ A, Uclm.comp (S₁.rep A) = (S₂.rep A).comp Uclm := fun A ↦ by
    rw [hS₁ A, hS₂ A]
    have hcomm := (blockIntertwiner_eq n c d B).mpr ⟨Q, rfl⟩ A
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change e₂.symm (B (e₁ (e₁.symm (blockSumRep n c A (e₁ x))))) =
      e₂.symm (blockSumRep n d A (e₂ (e₂.symm (B (e₁ x)))))
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact congrArg e₂.symm (congrArg (fun f : BlockSpace n c →L[ℂ] BlockSpace n d ↦ f (e₁ x))
      hcomm)
  exact ⟨hU_pi, hconjU, hU_int⟩

private lemma conj_clm_isCoisometry {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂']
    (e₁ : H₁ ≃ₗᵢ[ℂ] H₁') (e₂ : H₂ ≃ₗᵢ[ℂ] H₂') (U : H₁ →L[ℂ] H₂)
    (hU : IsCoisometry U) :
    IsCoisometry (e₂.toLinearIsometry.toContinuousLinearMap.comp
      (U.comp e₁.symm.toLinearIsometry.toContinuousLinearMap)) := by
  have he₁_adj : e₁.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      e₁.toLinearIsometry.toContinuousLinearMap := lieCLM_adjoint e₁.symm
  have he₂_adj : e₂.toLinearIsometry.toContinuousLinearMap.adjoint =
      e₂.symm.toLinearIsometry.toContinuousLinearMap := lieCLM_adjoint e₂
  rw [isCoisometry_iff, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    he₁_adj, he₂_adj, ContinuousLinearMap.comp_assoc]
  exact e₁.isometry.comp (hU.comp e₂.symm.isometry)

private lemma droppingEquivalenceDirectSum_maximal_witness {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) →CP (K →L[ℂ] K))
    (S₁ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (S₂ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (e₁ : S₁.hilbert ≃ₗᵢ[ℂ] BlockSpace n c)
    (e₂ : S₂.hilbert ≃ₗᵢ[ℂ] BlockSpace n d)
    (he₁ : ∀ A, (e₁ : _ →L[ℂ] _) ∘L S₁.rep A ∘L (e₁.symm : _ →L[ℂ] _) = blockSumRep n c A)
    (he₂ : ∀ A, (e₂ : _ →L[ℂ] _) ∘L S₂.rep A ∘L (e₂.symm : _ →L[ℂ] _) = blockSumRep n d A) :
    ∃ U : IntertwiningPartialIsometry S₁.rep S₂.rep,
      connectingPartialIsometry S₁ S₂ ≤ U.toPI ∧
      IsConnectingAnRepHom S₁ S₂ U.toPI.toCLM ∧
      (∀ N : IntertwiningPartialIsometry S₁.rep S₂.rep, U ≤ N → N = U) ∧
      ((∃ j₁ j₂ : Fin t, c j₁ < d j₁ ∧ d j₂ < c j₂) →
        ¬ Isometry U.toPI.toCLM ∧ ¬ IsCoisometry U.toPI.toCLM) := by
  let e₁clm := e₁.toLinearIsometry.toContinuousLinearMap
  let e₁symm := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let e₂clm := e₂.toLinearIsometry.toContinuousLinearMap
  let e₂symm := e₂.symm.toLinearIsometry.toContinuousLinearMap
  have hblock_form := droppingEquivalenceDirectSum_blockForm n c d hn φ S₁ S₂ e₁ e₂ he₁ he₂
  let L := connectingPartialIsometry S₁ S₂
  let Lint : IntertwiningPartialIsometry S₁.rep S₂.rep :=
    ⟨L, (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1⟩
  obtain ⟨P, hP_pi, hLP⟩ := hblock_form Lint
  choose Qext hQext_iso hQext_le using fun j ↦
    exists_isometry_or_coisometry_extends_partialIsometry (P j) (hP_pi j)
  have hQext_pi : ∀ j, (Qext j).IsPartialIsometry := fun j ↦ by
    rcases hQext_iso j with h | h
    · exact isometry_isPartialIsometry h
    · exact isCoisometry_isPartialIsometry h
  obtain ⟨hU_pi, hconjU, hU_int⟩ :=
    blockDiagOp_conj_intertwines n c d hn φ S₁ S₂ e₁ e₂ he₁ he₂ Qext hQext_pi
  let B_P := blockDiagOp (fun j ↦
    HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (P j))
  have hB_P_pi : B_P.IsPartialIsometry :=
    (blockDiagOp_hilbertTensor_isPartialIsometry_iff n c d hn P).mpr hP_pi
  let B_U := blockDiagOp (fun j ↦
    HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Qext j))
  have hB_U_pi : B_U.IsPartialIsometry :=
    (blockDiagOp_hilbertTensor_isPartialIsometry_iff n c d hn Qext).mpr hQext_pi
  let Uclm := e₂symm.comp (B_U.comp e₁clm)
  have hLU : L ≤ ⟨Uclm, hU_pi⟩ :=
    (conj_clm_partialIsometry_le_iff e₁ e₂
      (T₁ := L) (T₂ := ⟨Uclm, hU_pi⟩) (O₁ := ⟨B_P, hB_P_pi⟩) (O₂ := ⟨B_U, hB_U_pi⟩)
      hLP hconjU).mp
      ((blockDiagOp_hilbertTensor_le_iff n c d hn P Qext hP_pi hQext_pi).mpr fun j y hy ↦
        hQext_le j y hy)
  have hConn := (intertwiningOrders_iff S₁ S₂ ⟨Uclm, hU_pi⟩).mpr
    ⟨hLU, (connectingPartialIsometry_isConnectingAnRepHom S₁ S₂).1, hU_int⟩
  refine ⟨⟨⟨Uclm, hU_pi⟩, hU_int⟩, hLU, hConn.2, fun N hUN ↦ ?_,
    fun ⟨j₁, j₂, hj₁, hj₂⟩ ↦ ?_⟩
  · obtain ⟨Q, hQ_pi, hNQ⟩ := hblock_form N
    let B_N := blockDiagOp (fun j ↦
      HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))
    have hB_N_pi : B_N.IsPartialIsometry :=
      (blockDiagOp_hilbertTensor_isPartialIsometry_iff n c d hn Q).mpr hQ_pi
    have hUN' : (⟨Uclm, hU_pi⟩ : PartialIsometry S₁.hilbert S₂.hilbert) ≤ N.toPI := hUN
    have hQ_le := (blockDiagOp_hilbertTensor_le_iff n c d hn Qext Q hQext_pi hQ_pi).mp
      ((conj_clm_partialIsometry_le_iff e₁ e₂
        (T₁ := ⟨Uclm, hU_pi⟩) (T₂ := N.toPI) (O₁ := ⟨B_U, hB_U_pi⟩) (O₂ := ⟨B_N, hB_N_pi⟩)
        hconjU hNQ).mpr hUN')
    have hQ_eq : Q = Qext := funext fun j ↦ by
      have hmax : (⟨Q j, hQ_pi j⟩ : PartialIsometry _ _) = ⟨Qext j, hQext_pi j⟩ := by
        rcases hQext_iso j with hj | hj
        · exact isometry_isMaximal_partialIsometry hj ⟨Q j, hQ_pi j⟩ (hQ_le j)
        · exact isCoisometry_isMaximal_partialIsometry hj ⟨Q j, hQ_pi j⟩ (hQ_le j)
      exact congrArg PartialIsometry.toCLM hmax
    refine IntertwiningPartialIsometry.ext (PartialIsometry.ext ?_)
    have hN_rec : N.toPI.toCLM = e₂symm.comp
        ((blockDiagOp (fun j ↦
          HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))).comp e₁clm) := by
      rw [← hNQ]; refine ContinuousLinearMap.ext fun x ↦ ?_
      change N.toPI.toCLM x = e₂.symm (e₂ (N.toPI.toCLM (e₁.symm (e₁ x)))); simp
    rw [hN_rec, hQ_eq]
  · obtain ⟨hB_notIso, hB_notCoiso⟩ :=
      blockDiagOp_hilbertTensor_not_isometry_of_sign_change n c d hn Qext j₁ j₂ hj₁ hj₂
    refine ⟨fun hU_isom ↦ hB_notIso ?_, fun hU_coisom ↦ hB_notCoiso ?_⟩
    · rw [← hconjU]; exact e₂.isometry.comp (hU_isom.comp e₁.symm.isometry)
    · rw [← hconjU]; exact conj_clm_isCoisometry e₁ e₂ Uclm hU_coisom

/-- Remark 7.41 (general statement): for two finite-dimensional
block-sum Stinespring representations `S₁, S₂` of the same OCP map `φ` over $\bigoplus_{j=1}^t
M_{n_j}(\mathbb{C})$ (with `0 < n j` and multiplicities `c j`, `d j`), every intertwining extension
`M` of `L = connectingPartialIsometry S₁ S₂` has the block form `⊞_j (1_{n_j} ⊗ Q_j)`, there
exists a maximal intertwining extension `U` where each `U_j` is an isometry (`c j ≤ d j`) or
co-isometry (`d j ≤ c j`), and if `c_j - d_j` changes sign (`∃ j₁ j₂, c j₁ < d j₁ ∧ d j₂ < c j₂`),
no intertwining partial isometry (in particular `U`) is an isometry or a co-isometry. -/
theorem droppingEquivalenceDirectSum_maximal_extension {t : ℕ} (n c d : Fin t → ℕ)
    (hn : ∀ j, 0 < n j)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) →CP (K →L[ℂ] K))
    (S₁ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (S₂ : StinespringRep.{0, 0}
      (A := CAlg.of (∀ j : Fin t, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)) ⟨K, φ⟩)
    (e₁ : S₁.hilbert ≃ₗᵢ[ℂ] BlockSpace n c)
    (e₂ : S₂.hilbert ≃ₗᵢ[ℂ] BlockSpace n d)
    (he₁ : ∀ A, (e₁ : _ →L[ℂ] _) ∘L S₁.rep A ∘L (e₁.symm : _ →L[ℂ] _) = blockSumRep n c A)
    (he₂ : ∀ A, (e₂ : _ →L[ℂ] _) ∘L S₂.rep A ∘L (e₂.symm : _ →L[ℂ] _) = blockSumRep n d A) :
    (∀ M : IntertwiningPartialIsometry S₁.rep S₂.rep,
      ∃ Q : ∀ j : Fin t, EuclideanSpace ℂ (Fin (c j)) →L[ℂ] EuclideanSpace ℂ (Fin (d j)),
        (∀ j, (Q j).IsPartialIsometry) ∧
        e₂.toLinearIsometry.toContinuousLinearMap.comp
            (M.toPI.toCLM.comp e₁.symm.toLinearIsometry.toContinuousLinearMap) =
          blockDiagOp (fun j ↦
            HilbertTensor.mapL (.id ℂ (EuclideanSpace ℂ (Fin (n j)))) (Q j))) ∧
    (∃ U : IntertwiningPartialIsometry S₁.rep S₂.rep,
      connectingPartialIsometry S₁ S₂ ≤ U.toPI ∧
      IsConnectingAnRepHom S₁ S₂ U.toPI.toCLM ∧
      (∀ N : IntertwiningPartialIsometry S₁.rep S₂.rep, U ≤ N → N = U) ∧
      ((∃ j₁ j₂ : Fin t, c j₁ < d j₁ ∧ d j₂ < c j₂) →
        ¬ Isometry U.toPI.toCLM ∧ ¬ IsCoisometry U.toPI.toCLM)) :=
  ⟨droppingEquivalenceDirectSum_blockForm n c d hn φ S₁ S₂ e₁ e₂ he₁ he₂,
    droppingEquivalenceDirectSum_maximal_witness n c d hn φ S₁ S₂ e₁ e₂ he₁ he₂⟩

private lemma refl_conj_clm_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    (LinearIsometryEquiv.refl ℂ H : H →L[ℂ] H) ∘L T ∘L
      ((LinearIsometryEquiv.refl ℂ H).symm : H →L[ℂ] H) = T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma blockDiagOp_compress_inner_eq {ι : Type*} [Fintype ι] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (E F : ι → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
    (V : K →L[ℂ] PiLp 2 E) (W : K →L[ℂ] PiLp 2 F)
    (TE : ∀ j, E j →L[ℂ] E j) (TF : ∀ j, F j →L[ℂ] F j)
    (h : ∀ (x y : K) (j : ι), ⟪W x j, TF j (W y j)⟫_ℂ = ⟪V x j, TE j (V y j)⟫_ℂ)
    (x y : K) :
    ⟪W x, blockDiagOp TF (W y)⟫_ℂ = ⟪V x, blockDiagOp TE (V y)⟫_ℂ := by
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ h x y j

private lemma euclideanSpace_single_inner_self {m : ℕ} (i : Fin m) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single i (1 : ℂ)⟫_ℂ = 1 := by
  simp

private noncomputable def counterexampleAnchor (n c : Fin 2 → ℕ)
    (hn_pos : ∀ j : Fin 2, 0 < n j) (hc : ∀ j : Fin 2, 0 < c j) :
    EuclideanSpace ℂ (Fin 1) →L[ℂ] BlockSpace n c :=
  let r2inv : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let e0_n : ∀ j : Fin 2, EuclideanSpace ℂ (Fin (n j)) := fun j ↦
    EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ)
  let e0_c : ∀ j : Fin 2, EuclideanSpace ℂ (Fin (c j)) := fun j ↦
    EuclideanSpace.single ⟨0, hc j⟩ (1 : ℂ)
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦
        (r2inv * z.ofLp 0) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j)
      map_add' := fun x y ↦ by
        ext j
        change (r2inv * (x.ofLp 0 + y.ofLp 0)) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j) =
          (r2inv * x.ofLp 0) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j) +
            (r2inv * y.ofLp 0) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j)
        rw [mul_add, add_smul]
      map_smul' := fun α x ↦ by
        ext j
        change (r2inv * (α * x.ofLp 0)) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j) =
          α • (r2inv * x.ofLp 0) • HilbertTensor.tmul ℂ (e0_n j) (e0_c j)
        rw [← mul_assoc, mul_comm r2inv α, mul_assoc, mul_smul] }

private lemma counterexampleAnchor_apply (n c : Fin 2 → ℕ)
    (hn_pos : ∀ j : Fin 2, 0 < n j) (hc : ∀ j : Fin 2, 0 < c j)
    (z : EuclideanSpace ℂ (Fin 1)) (j : Fin 2) :
    counterexampleAnchor n c hn_pos hc z j =
      (((Real.sqrt 2)⁻¹ : ℝ) * z.ofLp 0) •
        HilbertTensor.tmul ℂ (EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ))
          (EuclideanSpace.single ⟨0, hc j⟩ (1 : ℂ)) := rfl

private lemma inner_adjoint_comp_comp {K H : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : K →L[ℂ] H) (T : H →L[ℂ] H) (w z : K) :
    ⟪w, (V.adjoint.comp (T.comp V)) z⟫_ℂ = ⟪V w, T (V z)⟫_ℂ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

private lemma counterexampleAnchor_coord_inner_eq (n c : Fin 2 → ℕ)
    (hn_pos : ∀ j : Fin 2, 0 < n j) (hc : ∀ j : Fin 2, 0 < c j)
    (M : ∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)
    (w z : EuclideanSpace ℂ (Fin 1)) (j : Fin 2) :
    ⟪counterexampleAnchor n c hn_pos hc w j,
        blockSumRep n c M (counterexampleAnchor n c hn_pos hc z) j⟫_ℂ =
      (starRingEnd ℂ (((Real.sqrt 2)⁻¹ : ℝ) * w.ofLp 0)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) * z.ofLp 0) *
          ⟪EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ),
            Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (M j))
              (EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ))⟫_ℂ) := by
  have hsub : blockSumRep n c M (counterexampleAnchor n c hn_pos hc z) j =
      matrixTensorLeftRep (n j) (c j) (M j) (counterexampleAnchor n c hn_pos hc z j) :=
    congrArg (fun f : BlockSpace n c →L[ℂ] BlockSpace n c ↦
      f (counterexampleAnchor n c hn_pos hc z) j) (blockSumRep_apply n c M)
  rw [hsub, matrixTensorLeftRep_apply, counterexampleAnchor_apply, counterexampleAnchor_apply,
    map_smul, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, HilbertTensor.inner_tmul, euclideanSpace_single_inner_self, mul_one]

private lemma counterexampleAnchor_inner_eq (n c : Fin 2 → ℕ)
    (hn_pos : ∀ j : Fin 2, 0 < n j) (hc : ∀ j : Fin 2, 0 < c j)
    (M : ∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)
    (w z : EuclideanSpace ℂ (Fin 1)) :
    ⟪counterexampleAnchor n c hn_pos hc w,
        blockSumRep n c M (counterexampleAnchor n c hn_pos hc z)⟫_ℂ =
      ∑ j : Fin 2,
        (starRingEnd ℂ (((Real.sqrt 2)⁻¹ : ℝ) * w.ofLp 0)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) * z.ofLp 0) *
            ⟪EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ),
              Matrix.toEuclideanCLM (n := Fin (n j)) (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (M j))
                (EuclideanSpace.single ⟨0, hn_pos j⟩ (1 : ℂ))⟫_ℂ) := by
  exact (PiLp.inner_apply _ _).trans <|
    Finset.sum_congr rfl fun j _ ↦ counterexampleAnchor_coord_inner_eq n c hn_pos hc M w z j

private lemma counterexampleAnchor_compress_eq (n c d : Fin 2 → ℕ)
    (hn_pos : ∀ j : Fin 2, 0 < n j) (hc : ∀ j : Fin 2, 0 < c j) (hd : ∀ j : Fin 2, 0 < d j)
    (M : ∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ) :
    (counterexampleAnchor n d hn_pos hd).adjoint.comp
        ((blockSumRep n d M).comp (counterexampleAnchor n d hn_pos hd)) =
      CStarAlgebra.compressionCP (blockSumRep n c).toNonUnitalStarAlgHom
        (counterexampleAnchor n c hn_pos hc) M := by
  rw [CStarAlgebra.compressionCP_apply]
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun w ↦ ?_
  rw [inner_adjoint_comp_comp (counterexampleAnchor n d hn_pos hd) (blockSumRep n d M) w z,
    inner_adjoint_comp_comp (counterexampleAnchor n c hn_pos hc)
      ((blockSumRep n c).toNonUnitalStarAlgHom M) w z]
  exact (counterexampleAnchor_inner_eq n d hn_pos hd M w z).trans
    (counterexampleAnchor_inner_eq n c hn_pos hc M w z).symm

private theorem droppingEquivalenceDirectSum_counterexample_aux
    (n c d : Fin 2 → ℕ) (hn_pos : ∀ j : Fin 2, 0 < n j)
    (hc : ∀ j : Fin 2, 0 < c j) (hd : ∀ j : Fin 2, 0 < d j)
    (hsign : ∃ j₁ j₂ : Fin 2, c j₁ < d j₁ ∧ d j₂ < c j₂) :
    let A := CAlg.of (∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)
    let K := EuclideanSpace ℂ (Fin 1)
    ∃ (φ : A →CP (K →L[ℂ] K))
      (S₁ S₂ : StinespringRep.{0, 0} (A := A) ⟨K, φ⟩)
      (U : IntertwiningPartialIsometry S₁.rep S₂.rep),
      S₁.hilbert = BlockSpace n c ∧
      S₂.hilbert = BlockSpace n d ∧
      connectingPartialIsometry S₁ S₂ ≤ U.toPI ∧
      IsConnectingAnRepHom S₁ S₂ U.toPI.toCLM ∧
      (∀ N : IntertwiningPartialIsometry S₁.rep S₂.rep, U ≤ N → N = U) ∧
      ¬ Isometry U.toPI.toCLM ∧ ¬ IsCoisometry U.toPI.toCLM := by
  let A_type := ∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ
  let K := EuclideanSpace ℂ (Fin 1)
  let V := counterexampleAnchor n c hn_pos hc
  let W := counterexampleAnchor n d hn_pos hd
  let φ : A_type →CP (K →L[ℂ] K) :=
    CStarAlgebra.compressionCP (blockSumRep n c).toNonUnitalStarAlgHom V
  let S₁ : StinespringRep.{0, 0} (A := CAlg.of A_type) ⟨K, φ⟩ :=
    { hilbert := BlockSpace n c
      rep := blockSumRep n c
      anchor := V
      compress_eq := fun _ ↦ rfl }
  let S₂ : StinespringRep.{0, 0} (A := CAlg.of A_type) ⟨K, φ⟩ :=
    { hilbert := BlockSpace n d
      rep := blockSumRep n d
      anchor := W
      compress_eq := counterexampleAnchor_compress_eq n c d hn_pos hc hd }
  obtain ⟨-, U, hLU, hUconn, hUmax, hUnon⟩ :=
    droppingEquivalenceDirectSum_maximal_extension n c d hn_pos φ S₁ S₂
      (.refl ℂ _) (.refl ℂ _)
      (fun A ↦ refl_conj_clm_eq (blockSumRep n c A))
      (fun A ↦ refl_conj_clm_eq (blockSumRep n d A))
  obtain ⟨hnotIso, hnotCoiso⟩ := hUnon hsign
  exact ⟨φ, S₁, S₂, U, rfl, rfl, hLU, hUconn, hUmax, hnotIso, hnotCoiso⟩

/-- Explicit concrete counterexample for Remark 7.41:
for $A = M_1(\mathbb{C}) \oplus M_1(\mathbb{C})$ (`t = 2`, `n = ![1, 1]`), `c = ![1, 2]`,
`d = ![2, 1]`, and `K = EuclideanSpace ℂ (Fin 1)`, there exist two Stinespring representations
`S₁, S₂` of the same operator state `φ(A₀, A₁) = (1/2)(A₀ + A₁)` such that the maximal
intertwining extension `U` of `connectingPartialIsometry S₁ S₂` is a morphism of anchored
representations `(id_K, U)` that is neither an isometry nor a co-isometry. -/
theorem droppingEquivalenceDirectSum_counterexample :
    let n : Fin 2 → ℕ := ![1, 1]
    let c : Fin 2 → ℕ := ![1, 2]
    let d : Fin 2 → ℕ := ![2, 1]
    let A := CAlg.of (∀ j : Fin 2, CStarMatrix (Fin (n j)) (Fin (n j)) ℂ)
    let K := EuclideanSpace ℂ (Fin 1)
    ∃ (φ : A →CP (K →L[ℂ] K))
      (S₁ S₂ : StinespringRep.{0, 0} (A := A) ⟨K, φ⟩)
      (U : IntertwiningPartialIsometry S₁.rep S₂.rep),
      S₁.hilbert = BlockSpace n c ∧
      S₂.hilbert = BlockSpace n d ∧
      connectingPartialIsometry S₁ S₂ ≤ U.toPI ∧
      IsConnectingAnRepHom S₁ S₂ U.toPI.toCLM ∧
      (∀ N : IntertwiningPartialIsometry S₁.rep S₂.rep, U ≤ N → N = U) ∧
      ¬ Isometry U.toPI.toCLM ∧ ¬ IsCoisometry U.toPI.toCLM :=
  droppingEquivalenceDirectSum_counterexample_aux ![1, 1] ![1, 2] ![2, 1]
    (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    ⟨0, 1, by decide, by decide⟩

end DroppingEquivalenceDirectSum

end Papers.arxiv_1807_02533
