module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemah Mofarreh, Uday Chand De, "A note on
   Ricci soliton in almost Kenmotsu manifold", arXiv:1805.04451v2,
   https://arxiv.org/abs/1805.04451. Original paper copyright (c) 2018 Fatemah Mofarreh,
   Uday Chand De, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_1805_04451.NonExistence
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Kenmotsu's `(2n + 1)`-Dimensional Warped-Product Family and `1D` Dimension Sharpness

This module constructs Kenmotsu's smooth Hausdorff warped-product Riemannian manifolds
$\mathbb{R} \times_{c e^t} \mathbb{R}^{2n}$ under standard Lean axioms, verifying both the
non-degenerate `(2n + 1)`-dimensional ($n \ge 1$) hypotheses of the main non-existence theorem and
the `1`-dimensional ($n = 0$) boundary sharpness for `arXiv:1805.04451v2` (Fatemah Mofarreh and
Uday Chand De, *A note on Ricci soliton in almost Kenmotsu manifold*, `Revise_akm.tex`):

1. **Kenmotsu's `(2n + 1)`-dimensional warped-product family** $\mathbb{R} \times_{c e^t}
   \mathbb{R}^{2n}$ (`KenmotsuWarpedSpace n c`) for every $n \in \mathbb{N}$ and $c > 0$, realized
   via `TauCeti`'s smooth warped-product Riemannian metric and Levi-Civita connection
   infrastructure, with proofs of `IsKenmotsu`, `IsAlmostKenmotsu`, `IsNormal`, $h = 0$, and
   non-existence of Reeb Ricci solitons for every $n \ge 1$.
2. **One-dimensional (`n = 0`, `finrank = 1`) boundary sharpness**: on the $1$-dimensional member
   `KenmotsuWarpedSpace 0 c`, `IsKenmotsu`, `IsAlmostKenmotsu`, `TauCeti.Manifold.IsKillingField`,
   and `IsSteadyRicciSoliton` ($\lambda = 0$) all hold simultaneously, demonstrating that the
   positive contact-rank hypothesis $3 \le \mathrm{finrank}_{\mathbb{R}} E$ ($n \ge 1$) is
   indispensable when `AlmostContactMetricStructure` allows $n = 0$.

## Main declarations

* `Papers.arxiv_1805_04451.KenmotsuFiber`, `KenmotsuWarpedSpace`, `kenmotsuWarping`,
  `finrank_kenmotsuFiber`, `finrank_kenmotsuWarpedModel`,
  `three_le_finrank_kenmotsuWarpedModel`: smooth warped-product manifold carrier
  $\mathbb{R} \times_{c e^t} \mathbb{R}^{2n}$ of dimension $2n + 1$.
* `Papers.arxiv_1805_04451.kenmotsuWarpedStructure`, `isKenmotsu_kenmotsuWarpedStructure`,
  `isAlmostKenmotsu_kenmotsuWarpedStructure`, `isNormal_kenmotsuWarpedStructure`,
  `hOp_kenmotsuWarpedStructure_eq_zero`,
  `not_exists_isRicciSoliton_kenmotsuWarpedStructure`: Kenmotsu almost contact metric structure on
  `KenmotsuWarpedSpace n c` for all $n \in \mathbb{N}$ and $c > 0$, together with concrete
  non-existence of Reeb Ricci solitons for all $n \ge 1$.
* `Papers.arxiv_1805_04451.finrank_kenmotsuWarpedModel_zero`,
  `isKillingField_kenmotsuWarpedStructure_zero`, `ricciTensor_kenmotsuWarpedSpace_zero`,
  `isRicciSoliton_kenmotsuWarpedStructure_zero`,
  `isSteadyRicciSoliton_kenmotsuWarpedStructure_zero`,
  `kenmotsuWarpedStructure_zero_sharpness`: $1$-dimensional ($n = 0$) sharpness witness where $\xi$
  is simultaneously Kenmotsu, Killing, and a steady Ricci soliton.

## Source correspondence

* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2 (line 140): Kenmotsu warped products
  $I \times_{c e^t} \mathcal{N}^{2n}$ with warping function $f(t) = c e^t$, $c > 0$.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2 (line 130) and Section 3 (Theorem 3.1,
  lines 215–220): concrete non-vacuity for $n \ge 1$ and sharpness of positive horizontal rank
  $n \ge 1$ ($\dim \mathcal{M} = 2n + 1 \ge 3$) for $\xi$ not being Killing and for non-existence
  of Reeb Ricci solitons.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Finite-Sum Helpers and 1D Real Manifold Calculus -/

section Helpers

private theorem contMDiff_sum_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} (s : Finset ι) {W : ι → Π p : M, TangentSpace I p}
    (hW : ∀ i ∈ s, ContMDiff I I.tangent ∞ (T% (W i))) :
    ContMDiff I I.tangent ∞ (T% (∑ i ∈ s, W i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (0 : Cₛ^∞⟮I; E, fun p : M ↦ TangentSpace I p⟯).contMDiff
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hW a (Finset.mem_insert_self a s)).add_section
      (ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))

private theorem covDerivPhi_sum_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {ι : Type*} (s : Finset ι) (S : AlmostContactMetricStructure I M)
    (X : Π p : M, TangentSpace I p) {W : ι → Π p : M, TangentSpace I p}
    (hW : ∀ i ∈ s, ContMDiff I I.tangent ∞ (T% (W i))) (p : M) :
    S.covDerivPhi X (∑ i ∈ s, W i) p = ∑ i ∈ s, S.covDerivPhi X (W i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, AlmostContactMetricStructure.covDerivPhi_def]
    have h0 : (fun q ↦ S.φ q ((0 : Π r : M, TangentSpace I r) q)) = 0 := funext fun q ↦ by simp
    rw [h0, ((leviCivitaConnection I M).isCovariantDerivativeOnUniv).zero trivial]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      S.covDerivPhi_add_right X (hW a (Finset.mem_insert_self a s))
        (contMDiff_sum_section s fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)) p,
      ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem leviCivitaConnection_const_vectorSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (w : F) (x : F) (u : TangentSpace 𝓘(ℝ, F) x) :
    leviCivitaConnection 𝓘(ℝ, F) F
      (fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm w) x u = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
  have hu : u = (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (tangentSpaceCastModel 𝓘(ℝ, F) x u) := by
    simp
  conv_lhs => rw [hu]
  rw [leviCivitaConnection_eq_fderiv_model_space (F := F)
    (V := fun y : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm w) (differentiableAt_const w)]
  change fderiv ℝ (fun _ : F ↦ w) x (tangentSpaceCastModel 𝓘(ℝ, F) x u) = 0; simp

private theorem mvfderiv_real_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (u : TangentSpace 𝓘(ℝ) t) :
    mvfderiv 𝓘(ℝ) f t u = d * tangentSpaceCastModel 𝓘(ℝ) t u := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hf.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]; rfl

private theorem mgradient_real_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    mgradient 𝓘(ℝ) f t = (tangentSpaceCastModel 𝓘(ℝ) t).symm d := by
  apply ext_inner_right ℝ; intro w
  rw [inner_mgradient, mvfderiv_real_of_hasDerivAt hf, inner_tangentSpace_vectorSpace]
  change d * tangentSpaceCastModel 𝓘(ℝ) t w = inner ℝ d (tangentSpaceCastModel 𝓘(ℝ) t w)
  simp [mul_comm]

end Helpers

/-! ### 2. Kenmotsu's `(2n + 1)`-Dimensional Warped Product -/

section KenmotsuWarpedProduct

/-- The `2n`-dimensional Kähler fiber `ℝⁿ ×_{L²} ℝⁿ` of Kenmotsu's warped product
`ℝ ×_{c e^t} ℝ^{2n}`. -/
abbrev KenmotsuFiber (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The real dimension of the Kähler fiber `KenmotsuFiber n` is `2 * n`. -/
theorem finrank_kenmotsuFiber (n : ℕ) : Module.finrank ℝ (KenmotsuFiber n) = 2 * n := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
    Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]; omega

/-- The real dimension of the warped-product model space `ℝ × KenmotsuFiber n` is `2 * n + 1`. -/
theorem finrank_kenmotsuWarpedModel (n : ℕ) :
    Module.finrank ℝ (ℝ × KenmotsuFiber n) = 2 * n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_kenmotsuFiber]; omega

/-- For `1 ≤ n`, the model space `ℝ × KenmotsuFiber n` has dimension at least `3`. -/
theorem three_le_finrank_kenmotsuWarpedModel {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ Module.finrank ℝ (ℝ × KenmotsuFiber n) := by
  rw [finrank_kenmotsuWarpedModel]; omega

private theorem kenmotsuFiber_ext {n : ℕ} {u v : KenmotsuFiber n} (h : u.ofLp = v.ofLp) :
    u = v := by
  rw [← WithLp.toLp_ofLp 2 u, ← WithLp.toLp_ofLp 2 v, h]

private def kenmotsuFiberJ (n : ℕ) : KenmotsuFiber n ≃ₗᵢ[ℝ] KenmotsuFiber n where
  toFun u := WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1)
  invFun u := WithLp.toLp 2 (u.ofLp.2, -u.ofLp.1)
  left_inv u := kenmotsuFiber_ext (Prod.ext rfl (neg_neg u.ofLp.2))
  right_inv u := kenmotsuFiber_ext (Prod.ext (neg_neg u.ofLp.1) rfl)
  map_add' u v := by
    apply kenmotsuFiber_ext
    change (-((u + v).ofLp).2, ((u + v).ofLp).1) =
      ((WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) + WithLp.toLp 2 (-v.ofLp.2, v.ofLp.1)).ofLp)
    rw [WithLp.ofLp_add, WithLp.ofLp_add]
    exact Prod.ext (neg_add u.ofLp.2 v.ofLp.2) rfl
  map_smul' r u := by
    apply kenmotsuFiber_ext
    change (-((r • u).ofLp).2, ((r • u).ofLp).1) =
      ((r • WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1)).ofLp)
    rw [WithLp.ofLp_smul, WithLp.ofLp_smul]
    exact Prod.ext (smul_neg r u.ofLp.2).symm rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℝ (-u.ofLp.2) (-u.ofLp.2) + inner ℝ u.ofLp.1 u.ofLp.1 =
      inner ℝ u.ofLp.1 u.ofLp.1 + inner ℝ u.ofLp.2 u.ofLp.2
    simp only [inner_neg_left, inner_neg_right, neg_neg]
    exact add_comm _ _

private theorem kenmotsuFiberJ_sq (n : ℕ) (u : KenmotsuFiber n) :
    kenmotsuFiberJ n (kenmotsuFiberJ n u) = -u := by
  apply kenmotsuFiber_ext
  change (-u.ofLp.1, -u.ofLp.2) = (-u).ofLp
  rw [WithLp.ofLp_neg]
  rfl

private theorem inner_kenmotsuFiberJ_left (n : ℕ) (u v : KenmotsuFiber n) :
    inner ℝ (kenmotsuFiberJ n u) v = -inner ℝ u (kenmotsuFiberJ n v) := by
  rw [← (kenmotsuFiberJ n).inner_map_map (kenmotsuFiberJ n u) v, kenmotsuFiberJ_sq, inner_neg_left]

/-- The exponential warping function `f(t) = c * exp t` of Kenmotsu's warped product for `c > 0`. -/
@[expose] def kenmotsuWarping (c : {c : ℝ // 0 < c}) (t : ℝ) : ℝ := c.1 * Real.exp t

/-- Definitional unfolding of `kenmotsuWarping`. -/
theorem kenmotsuWarping_def (c : {c : ℝ // 0 < c}) (t : ℝ) :
    kenmotsuWarping c t = c.1 * Real.exp t := rfl

/-- Pointwise evaluation of `kenmotsuWarping`. -/
@[simp, grind =]
theorem kenmotsuWarping_apply (c : {c : ℝ // 0 < c}) (t : ℝ) :
    kenmotsuWarping c t = c.1 * Real.exp t := rfl

/-- Positivity of `kenmotsuWarping c t` for every `t : ℝ`. -/
theorem kenmotsuWarping_pos (c : {c : ℝ // 0 < c}) (t : ℝ) : 0 < kenmotsuWarping c t :=
  mul_pos c.2 (Real.exp_pos t)

/-- Nonvanishing of `kenmotsuWarping c t` for every `t : ℝ`. -/
theorem kenmotsuWarping_ne_zero (c : {c : ℝ // 0 < c}) (t : ℝ) : kenmotsuWarping c t ≠ 0 :=
  (kenmotsuWarping_pos c t).ne'

private theorem hasDerivAt_kenmotsuWarping (c : {c : ℝ // 0 < c}) (t : ℝ) :
    HasDerivAt (kenmotsuWarping c) (kenmotsuWarping c t) t :=
  (Real.hasDerivAt_exp t).const_mul c.1

private theorem contMDiff_kenmotsuWarping {k : ℕ∞ω} (c : {c : ℝ // 0 < c}) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) k (kenmotsuWarping c) := by
  rw [contMDiff_iff_contDiff]; change ContDiff ℝ k (fun t : ℝ ↦ c.1 * Real.exp t); fun_prop

/-- **Kenmotsu's warped-product manifold** $\mathbb{R} \times_{c e^t} \mathbb{R}^{2n}$ for
`n : ℕ` and `c > 0`, defined as a paper-namespaced type synonym for `ℝ × KenmotsuFiber n` carrying
the warped-product Riemannian metric $dt^2 + c^2 e^{2t}\,g_{\mathbb{R}^{2n}}$. -/
@[expose] def KenmotsuWarpedSpace (n : ℕ) (_c : {c : ℝ // 0 < c}) : Type := ℝ × KenmotsuFiber n

/-- Product topology on `KenmotsuWarpedSpace n c`. -/
instance instTopologicalSpaceKenmotsuWarpedSpace (n : ℕ) (c : {c : ℝ // 0 < c}) :
    TopologicalSpace (KenmotsuWarpedSpace n c) :=
  inferInstanceAs (TopologicalSpace (ℝ × KenmotsuFiber n))

/-- Hausdorff separation on `KenmotsuWarpedSpace n c`. -/
instance instT2SpaceKenmotsuWarpedSpace (n : ℕ) (c : {c : ℝ // 0 < c}) :
    T2Space (KenmotsuWarpedSpace n c) := inferInstanceAs (T2Space (ℝ × KenmotsuFiber n))

/-- Product charted-space structure on `KenmotsuWarpedSpace n c`. -/
instance instChartedSpaceKenmotsuWarpedSpace (n : ℕ) (c : {c : ℝ // 0 < c}) :
    ChartedSpace (ModelProd ℝ (KenmotsuFiber n)) (KenmotsuWarpedSpace n c) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ (KenmotsuFiber n)) (ℝ × KenmotsuFiber n))

/-- Smooth manifold structure on `KenmotsuWarpedSpace n c`. -/
instance instIsManifoldKenmotsuWarpedSpace {k : ℕ∞ω} (n : ℕ) (c : {c : ℝ // 0 < c}) :
    IsManifold (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) k (KenmotsuWarpedSpace n c) :=
  inferInstanceAs (IsManifold (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) k (ℝ × KenmotsuFiber n))

/-- Nonemptiness of `KenmotsuWarpedSpace n c`, witnessed by the origin `(0, 0)`. -/
instance instNonemptyKenmotsuWarpedSpace (n : ℕ) (c : {c : ℝ // 0 < c}) :
    Nonempty (KenmotsuWarpedSpace n c) := ⟨((0 : ℝ), 0)⟩

/-- Warped-product Riemannian metric $dt^2 + c^2 e^{2t}\,g_{\mathbb{R}^{2n}}$ on
`KenmotsuWarpedSpace n c`. -/
instance instRiemannianBundleKenmotsuWarpedSpace (n : ℕ) (c : {c : ℝ // 0 < c}) :
    RiemannianBundle
      (fun p : KenmotsuWarpedSpace n c ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) p) :=
  ⟨(RiemannianBundle.g (E := fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t)).warpedProdTangentSpace
    (kenmotsuWarping c) (kenmotsuWarping_ne_zero c)
    (RiemannianBundle.g (E := fun z : KenmotsuFiber n ↦ TangentSpace 𝓘(ℝ, KenmotsuFiber n) z))⟩

private theorem isWarpedProduct_kenmotsuWarpedSpace_aux (n : ℕ) (c : {c : ℝ // 0 < c}) :
    let _ : RiemannianBundle
        (fun p : ℝ × KenmotsuFiber n ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) p) :=
      instRiemannianBundleKenmotsuWarpedSpace n c
    IsWarpedProduct 𝓘(ℝ) 𝓘(ℝ, KenmotsuFiber n) (KenmotsuFiber n) (kenmotsuWarping c) := by
  let _ : RiemannianBundle
      (fun p : ℝ × KenmotsuFiber n ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) p) :=
    instRiemannianBundleKenmotsuWarpedSpace n c
  exact isWarpedProduct_of_eq (kenmotsuWarping_ne_zero c) rfl

/-- Smoothness (`C^k`) of the warped-product Riemannian metric on `KenmotsuWarpedSpace n c`. -/
instance instIsContMDiffRiemannianBundleKenmotsuWarpedSpace {k : ℕ∞ω} (n : ℕ)
    (c : {c : ℝ // 0 < c}) :
    IsContMDiffRiemannianBundle (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) k (ℝ × KenmotsuFiber n)
      (fun p : KenmotsuWarpedSpace n c ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) p) := by
  let _ : RiemannianBundle
      (fun p : ℝ × KenmotsuFiber n ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) p) :=
    instRiemannianBundleKenmotsuWarpedSpace n c
  exact (isWarpedProduct_kenmotsuWarpedSpace_aux n c).isContMDiffRiemannianBundle
    (contMDiff_kenmotsuWarping (k := k) c)

private abbrev kenmotsuModel (n : ℕ) := 𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)
private def toKenmotsuProd {n : ℕ} {c : {c : ℝ // 0 < c}} (p : KenmotsuWarpedSpace n c) :
    ℝ × KenmotsuFiber n := p

private def kenmotsuTangentEquiv (n : ℕ) (c : {c : ℝ // 0 < c}) (p : KenmotsuWarpedSpace n c) :
    TangentSpace (kenmotsuModel n) p ≃ₗ[ℝ] ℝ × KenmotsuFiber n where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def kenmotsuHorizField (n : ℕ) (c : {c : ℝ // 0 < c}) :
    Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p :=
  prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ, KenmotsuFiber n))
    (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm (1 : ℝ)) 0

private def kenmotsuVertField (n : ℕ) (c : {c : ℝ // 0 < c}) (w : KenmotsuFiber n) :
    Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p :=
  prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ, KenmotsuFiber n)) 0
    (fun z : KenmotsuFiber n ↦ (tangentSpaceCastModel 𝓘(ℝ, KenmotsuFiber n) z).symm w)

@[simp]
private theorem kenmotsuTangentEquiv_horiz (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace n c) :
    kenmotsuTangentEquiv n c p (kenmotsuHorizField n c p) = (1, 0) := by
  let q : ℝ × KenmotsuFiber n := p
  have h := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ, KenmotsuFiber n))
    (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm (1 : ℝ)) 0 q
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

@[simp]
private theorem kenmotsuTangentEquiv_vert (n : ℕ) (c : {c : ℝ // 0 < c}) (w : KenmotsuFiber n)
    (p : KenmotsuWarpedSpace n c) :
    kenmotsuTangentEquiv n c p (kenmotsuVertField n c w p) = (0, w) := by
  let q : ℝ × KenmotsuFiber n := p
  have h := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ)) (J := 𝓘(ℝ, KenmotsuFiber n))
    0 (fun z : KenmotsuFiber n ↦ (tangentSpaceCastModel 𝓘(ℝ, KenmotsuFiber n) z).symm w) q
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

private theorem contMDiff_kenmotsuHorizField (n : ℕ) (c : {c : ℝ // 0 < c}) :
    ContMDiff (kenmotsuModel n) (kenmotsuModel n).tangent ∞ (T% (kenmotsuHorizField n c)) :=
  contMDiff_prodVectorField
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2 contDiff_const)
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, KenmotsuFiber n)))

private theorem contMDiff_kenmotsuVertField (n : ℕ) (c : {c : ℝ // 0 < c}) (w : KenmotsuFiber n) :
    ContMDiff (kenmotsuModel n) (kenmotsuModel n).tangent ∞ (T% (kenmotsuVertField n c w)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : KenmotsuFiber n ↦ w)).2
      contDiff_const)

private def kenmotsuEta (n : ℕ) (c : {c : ℝ // 0 < c}) (p : KenmotsuWarpedSpace n c) :
    Module.Dual ℝ (TangentSpace (kenmotsuModel n) p) :=
  (LinearMap.fst ℝ ℝ (KenmotsuFiber n)).comp (kenmotsuTangentEquiv n c p).toLinearMap

private def kenmotsuPhi (n : ℕ) (c : {c : ℝ // 0 < c}) (p : KenmotsuWarpedSpace n c) :
    TangentSpace (kenmotsuModel n) p →ₗ[ℝ] TangentSpace (kenmotsuModel n) p :=
  (kenmotsuTangentEquiv n c p).symm.toLinearMap.comp
    ((LinearMap.inr ℝ ℝ (KenmotsuFiber n)).comp
      ((kenmotsuFiberJ n).toLinearMap.comp
        ((LinearMap.snd ℝ ℝ (KenmotsuFiber n)).comp (kenmotsuTangentEquiv n c p).toLinearMap)))

@[simp]
private theorem kenmotsuEta_apply (n : ℕ) (c : {c : ℝ // 0 < c}) (p : KenmotsuWarpedSpace n c)
    (u : TangentSpace (kenmotsuModel n) p) :
    kenmotsuEta n c p u = (kenmotsuTangentEquiv n c p u).1 := rfl

@[simp]
private theorem kenmotsuTangentEquiv_phi (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace n c) (u : TangentSpace (kenmotsuModel n) p) :
    kenmotsuTangentEquiv n c p (kenmotsuPhi n c p u) =
      (0, kenmotsuFiberJ n (kenmotsuTangentEquiv n c p u).2) := by simp [kenmotsuPhi]

private theorem inner_kenmotsuWarpedSpace_aux (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : ℝ × KenmotsuFiber n) (u v : TangentSpace (kenmotsuModel n) p) :
    let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
      instRiemannianBundleKenmotsuWarpedSpace n c
    inner ℝ u v =
      (kenmotsuTangentEquiv n c p u).1 * (kenmotsuTangentEquiv n c p v).1 +
        kenmotsuWarping c p.1 ^ 2 *
          inner ℝ (kenmotsuTangentEquiv n c p u).2 (kenmotsuTangentEquiv n c p v).2 := by
  let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
    instRiemannianBundleKenmotsuWarpedSpace n c
  have hw := (isWarpedProduct_kenmotsuWarpedSpace_aux n c).inner_eq p u v
  rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace] at hw
  exact hw.trans (by simp [RCLike.inner_apply, mul_comm]; rfl)

private theorem inner_kenmotsuWarpedSpace_eq (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace n c) (u v : TangentSpace (kenmotsuModel n) p) :
    inner ℝ u v =
      (kenmotsuTangentEquiv n c p u).1 * (kenmotsuTangentEquiv n c p v).1 +
        kenmotsuWarping c (toKenmotsuProd p).1 ^ 2 *
          inner ℝ (kenmotsuTangentEquiv n c p u).2 (kenmotsuTangentEquiv n c p v).2 :=
  inner_kenmotsuWarpedSpace_aux n c p u v

private def kenmotsuVertCoeff (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (w : KenmotsuFiber n) (p : KenmotsuWarpedSpace n c) : ℝ :=
  (c.1⁻¹ ^ 2 * Real.exp (-2 * (toKenmotsuProd p).1)) *
    inner ℝ (X p) (kenmotsuVertField n c w p)

private theorem kenmotsuVertCoeff_eq_inner (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (w : KenmotsuFiber n) (p : KenmotsuWarpedSpace n c) :
    kenmotsuVertCoeff n c X w p = inner ℝ (kenmotsuTangentEquiv n c p (X p)).2 w := by
  rw [kenmotsuVertCoeff, inner_kenmotsuWarpedSpace_eq]
  simp only [kenmotsuTangentEquiv_vert, mul_zero, zero_add, kenmotsuWarping_apply]
  set t := (toKenmotsuProd p).1
  have hexp : Real.exp (-2 * t) * Real.exp t ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -2 * t + (t + t) = 0 by ring, Real.exp_zero]
  have hc : c.1⁻¹ ^ 2 * c.1 ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ c.2.ne', one_pow]
  calc
    c.1⁻¹ ^ 2 * Real.exp (-2 * t) * ((c.1 * Real.exp t) ^ 2 * inner ℝ _ w) =
        (c.1⁻¹ ^ 2 * c.1 ^ 2) * (Real.exp (-2 * t) * Real.exp t ^ 2) * inner ℝ _ w := by ring
    _ = inner ℝ _ w := by rw [hc, hexp, one_mul, one_mul]

private theorem contMDiff_kenmotsuVertCoeff (n : ℕ) (c : {c : ℝ // 0 < c})
    {X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p}
    (hX : ContMDiff (kenmotsuModel n) (kenmotsuModel n).tangent ∞ (T% X)) (w : KenmotsuFiber n) :
    ContMDiff (kenmotsuModel n) 𝓘(ℝ) ∞ (kenmotsuVertCoeff n c X w) := by
  have hscale : ContDiff ℝ ∞ (fun t : ℝ ↦ c.1⁻¹ ^ 2 * Real.exp (-2 * t)) := by fun_prop
  have hfst : ContMDiff (kenmotsuModel n) 𝓘(ℝ) ∞
      (fun p : KenmotsuWarpedSpace n c ↦ (toKenmotsuProd p).1) := contMDiff_fst
  exact (((contMDiff_iff_contDiff.2 hscale) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ _).comp hfst).mul
    (ContMDiff.inner_bundle (IB := kenmotsuModel n) (F := ℝ × KenmotsuFiber n)
      (E := fun p : KenmotsuWarpedSpace n c ↦ TangentSpace (kenmotsuModel n) p)
      hX (contMDiff_kenmotsuVertField n c w))

private theorem kenmotsu_section_decomp (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (KenmotsuFiber n))) ℝ (KenmotsuFiber n))
    (p : KenmotsuWarpedSpace n c) :
    X p = kenmotsuEta n c p (X p) • kenmotsuHorizField n c p +
      ∑ i, kenmotsuVertCoeff n c X (b i) p • kenmotsuVertField n c (b i) p := by
  apply (kenmotsuTangentEquiv n c p).injective
  simp only [map_add, map_smul, map_sum, kenmotsuTangentEquiv_horiz, kenmotsuTangentEquiv_vert,
    kenmotsuEta_apply, kenmotsuVertCoeff_eq_inner]
  ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
    conv_lhs => rw [← b.sum_repr' (kenmotsuTangentEquiv n c p (X p)).2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [real_inner_comm]

private theorem kenmotsuPhi_eq_sum (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (KenmotsuFiber n))) ℝ (KenmotsuFiber n))
    (p : KenmotsuWarpedSpace n c) :
    kenmotsuPhi n c p (X p) =
      ∑ i, kenmotsuVertCoeff n c X (b i) p • kenmotsuVertField n c (kenmotsuFiberJ n (b i)) p := by
  conv_lhs => rw [kenmotsu_section_decomp n c X b p]
  rw [map_add, map_smul, map_sum]
  have hh : kenmotsuPhi n c p (kenmotsuHorizField n c p) = 0 :=
    (kenmotsuTangentEquiv n c p).injective (by simp)
  rw [hh, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; congr 1
  exact (kenmotsuTangentEquiv n c p).injective (by simp)

/-- **Kenmotsu's almost contact metric structure** on `KenmotsuWarpedSpace n c`
($\mathbb{R} \times_{c e^t} \mathbb{R}^{2n}$), with $\xi = \partial_t$, $\eta = dt$, and
$\phi(u_t, u_z) = (0, J_0 u_z)$. -/
def kenmotsuWarpedStructure (n : ℕ) (c : {c : ℝ // 0 < c}) :
    AlmostContactMetricStructure (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n)) (KenmotsuWarpedSpace n c) where
  toAlmostContact p :=
    { φ := kenmotsuPhi n c p
      ξ := kenmotsuHorizField n c p
      η := kenmotsuEta n c p
      η_ξ := by simp
      φ_apply_φ u := (kenmotsuTangentEquiv n c p).injective <| by
        ext <;> simp [kenmotsuFiberJ_sq] }
  contMDiff_ξ := contMDiff_kenmotsuHorizField n c
  contMDiff_φ_apply X hX := by
    let b := stdOrthonormalBasis ℝ (KenmotsuFiber n)
    have hsum := contMDiff_sum_section Finset.univ fun i _ ↦
      (contMDiff_kenmotsuVertCoeff n c hX (b i)).smul_section
        (contMDiff_kenmotsuVertField n c (kenmotsuFiberJ n (b i)))
    refine hsum.congr fun p ↦ congrArg (TotalSpace.mk' (ℝ × KenmotsuFiber n) p) ?_
    rw [kenmotsuPhi_eq_sum n c X b p, Finset.sum_apply]; rfl
  inner_φ_φ p u v := by
    rw [inner_kenmotsuWarpedSpace_eq, inner_kenmotsuWarpedSpace_eq]
    simp only [kenmotsuTangentEquiv_phi, kenmotsuEta_apply, zero_mul, zero_add,
      (kenmotsuFiberJ n).inner_map_map]; ring

private theorem leviCivita_kenmotsuHorizField_aux (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : ℝ × KenmotsuFiber n) (u : TangentSpace (kenmotsuModel n) p) :
    let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
      instRiemannianBundleKenmotsuWarpedSpace n c
    let _ : IsContMDiffRiemannianBundle (kenmotsuModel n) 1 (ℝ × KenmotsuFiber n)
        (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
      instIsContMDiffRiemannianBundleKenmotsuWarpedSpace n c
    kenmotsuTangentEquiv n c p
        (leviCivitaConnection (kenmotsuModel n) (ℝ × KenmotsuFiber n)
          (prodVectorField (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) 0) p u) =
      (0, (kenmotsuTangentEquiv n c p u).2) := by
  let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
    instRiemannianBundleKenmotsuWarpedSpace n c
  let _ : IsContMDiffRiemannianBundle (kenmotsuModel n) 1 (ℝ × KenmotsuFiber n)
      (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
    instIsContMDiffRiemannianBundleKenmotsuWarpedSpace n c
  have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (kenmotsuWarping c) p.1 :=
    (contMDiff_kenmotsuWarping (k := ∞) c p.1).mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm (1 : ℝ))) p.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ ↦ (1 : ℝ))).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hconn := (isWarpedProduct_kenmotsuWarpedSpace_aux n c
    ).tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf hW u
  rw [leviCivitaConnection_const_vectorSpace (F := ℝ) 1 p.1,
    mvfderiv_real_of_hasDerivAt (hasDerivAt_kenmotsuWarping c p.1),
    ContinuousLinearEquiv.apply_symm_apply, mul_one,
    div_self (kenmotsuWarping_ne_zero c p.1), one_smul,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply] at hconn
  exact hconn

private theorem leviCivita_kenmotsuHorizField (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace n c) (u : TangentSpace (kenmotsuModel n) p) :
    kenmotsuTangentEquiv n c p
        (leviCivitaConnection (kenmotsuModel n) (KenmotsuWarpedSpace n c)
          (kenmotsuHorizField n c) p u) =
      (0, (kenmotsuTangentEquiv n c p u).2) :=
  leviCivita_kenmotsuHorizField_aux n c p u

private theorem leviCivita_kenmotsuVertField_aux (n : ℕ) (c : {c : ℝ // 0 < c})
    (w : KenmotsuFiber n) (p : ℝ × KenmotsuFiber n) (u : TangentSpace (kenmotsuModel n) p) :
    let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
      instRiemannianBundleKenmotsuWarpedSpace n c
    let _ : IsContMDiffRiemannianBundle (kenmotsuModel n) 1 (ℝ × KenmotsuFiber n)
        (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
      instIsContMDiffRiemannianBundleKenmotsuWarpedSpace n c
    kenmotsuTangentEquiv n c p
        (leviCivitaConnection (kenmotsuModel n) (ℝ × KenmotsuFiber n)
          (prodVectorField 0
            (fun z : KenmotsuFiber n ↦ (tangentSpaceCastModel 𝓘(ℝ, KenmotsuFiber n) z).symm w))
          p u) =
      (-(kenmotsuWarping c p.1 ^ 2 * inner ℝ (kenmotsuTangentEquiv n c p u).2 w),
        (kenmotsuTangentEquiv n c p u).1 • w) := by
  let _ : RiemannianBundle (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
    instRiemannianBundleKenmotsuWarpedSpace n c
  let _ : IsContMDiffRiemannianBundle (kenmotsuModel n) 1 (ℝ × KenmotsuFiber n)
      (fun q : ℝ × KenmotsuFiber n ↦ TangentSpace (kenmotsuModel n) q) :=
    instIsContMDiffRiemannianBundleKenmotsuWarpedSpace n c
  have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (kenmotsuWarping c) p.1 :=
    (contMDiff_kenmotsuWarping (k := ∞) c p.1).mdifferentiableAt (by simp)
  have hY₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt one_ne_zero
  have hY₂ : MDifferentiableAt 𝓘(ℝ, KenmotsuFiber n) (𝓘(ℝ, KenmotsuFiber n)).tangent
      (T% (fun z : KenmotsuFiber n ↦ (tangentSpaceCastModel 𝓘(ℝ, KenmotsuFiber n) z).symm w))
      p.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : KenmotsuFiber n ↦ w)).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hconn := (isWarpedProduct_kenmotsuWarpedSpace_aux n c
    ).tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hf hY₁ hY₂ u
  rw [((leviCivitaConnection 𝓘(ℝ) ℝ).isCovariantDerivativeOnUniv).zero trivial,
    leviCivitaConnection_const_vectorSpace (F := KenmotsuFiber n) w p.2,
    mgradient_real_of_hasDerivAt (hasDerivAt_kenmotsuWarping c p.1),
    mvfderiv_real_of_hasDerivAt (hasDerivAt_kenmotsuWarping c p.1),
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply] at hconn
  refine hconn.trans (Prod.ext ?_ ?_)
  · apply (tangentSpaceCastModel 𝓘(ℝ) p.1).injective
    simp only [zero_apply, zero_sub, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      inner_tangentSpace_vectorSpace, smul_eq_mul]
    change -(kenmotsuWarping c p.1 * inner ℝ (kenmotsuTangentEquiv n c p u).2 w *
      kenmotsuWarping c p.1) =
      -(kenmotsuWarping c p.1 ^ 2 * inner ℝ (kenmotsuTangentEquiv n c p u).2 w)
    ring
  · simp only [zero_add, Pi.zero_apply, map_zero, zero_div, zero_smul, add_zero,
      mul_div_cancel_left₀ _ (kenmotsuWarping_ne_zero c p.1)]; rfl

private theorem leviCivita_kenmotsuVertField (n : ℕ) (c : {c : ℝ // 0 < c})
    (w : KenmotsuFiber n) (p : KenmotsuWarpedSpace n c)
    (u : TangentSpace (kenmotsuModel n) p) :
    kenmotsuTangentEquiv n c p
        (leviCivitaConnection (kenmotsuModel n) (KenmotsuWarpedSpace n c)
          (kenmotsuVertField n c w) p u) =
      (-(kenmotsuWarping c (toKenmotsuProd p).1 ^ 2 *
          inner ℝ (kenmotsuTangentEquiv n c p u).2 w),
        (kenmotsuTangentEquiv n c p u).1 • w) :=
  leviCivita_kenmotsuVertField_aux n c w p u

private theorem covDerivPhi_kenmotsuHorizField (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (p : KenmotsuWarpedSpace n c) :
    (kenmotsuWarpedStructure n c).covDerivPhi X (kenmotsuHorizField n c) p =
      inner ℝ ((kenmotsuWarpedStructure n c).φ p (X p)) (kenmotsuHorizField n c p) •
          (kenmotsuWarpedStructure n c).ξ p -
        (kenmotsuWarpedStructure n c).η p (kenmotsuHorizField n c p) •
          (kenmotsuWarpedStructure n c).φ p (X p) := by
  set S := kenmotsuWarpedStructure n c
  have hφ0 : (fun q ↦ S.φ q (kenmotsuHorizField n c q)) = 0 := funext S.φ_ξ
  have hξ : kenmotsuHorizField n c p = S.ξ p := rfl
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφ0,
    ((leviCivitaConnection (kenmotsuModel n) (KenmotsuWarpedSpace n c)).isCovariantDerivativeOnUniv
      ).zero trivial,
    hξ, S.inner_ξ_right, S.η_φ, zero_smul, S.η_ξ, one_smul, zero_apply, zero_sub, zero_sub]
  congr 1
  apply (kenmotsuTangentEquiv n c p).injective
  change kenmotsuTangentEquiv n c p
    (kenmotsuPhi n c p
      (leviCivitaConnection (kenmotsuModel n) (KenmotsuWarpedSpace n c)
        (kenmotsuHorizField n c) p (X p))) =
    kenmotsuTangentEquiv n c p (kenmotsuPhi n c p (X p))
  rw [kenmotsuTangentEquiv_phi, leviCivita_kenmotsuHorizField, kenmotsuTangentEquiv_phi]

private theorem covDerivPhi_kenmotsuVertField (n : ℕ) (c : {c : ℝ // 0 < c})
    (X : Π p : KenmotsuWarpedSpace n c, TangentSpace (kenmotsuModel n) p)
    (w : KenmotsuFiber n) (p : KenmotsuWarpedSpace n c) :
    (kenmotsuWarpedStructure n c).covDerivPhi X (kenmotsuVertField n c w) p =
      inner ℝ ((kenmotsuWarpedStructure n c).φ p (X p)) (kenmotsuVertField n c w p) •
          (kenmotsuWarpedStructure n c).ξ p -
        (kenmotsuWarpedStructure n c).η p (kenmotsuVertField n c w p) •
          (kenmotsuWarpedStructure n c).φ p (X p) := by
  set S := kenmotsuWarpedStructure n c
  have hφw : (fun q ↦ S.φ q (kenmotsuVertField n c w q)) =
      kenmotsuVertField n c (kenmotsuFiberJ n w) := by
    funext q; apply (kenmotsuTangentEquiv n c q).injective
    change kenmotsuTangentEquiv n c q (kenmotsuPhi n c q (kenmotsuVertField n c w q)) = _; simp
  have hηw : S.η p (kenmotsuVertField n c w p) = 0 := by
    change kenmotsuEta n c p (kenmotsuVertField n c w p) = 0; simp
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφw, hηw, zero_smul, sub_zero]
  apply (kenmotsuTangentEquiv n c p).injective
  rw [map_sub, map_smul, leviCivita_kenmotsuVertField, inner_kenmotsuWarpedSpace_eq]
  change (-(kenmotsuWarping c (toKenmotsuProd p).1 ^ 2 *
        inner ℝ (kenmotsuTangentEquiv n c p (X p)).2 (kenmotsuFiberJ n w)),
      (kenmotsuTangentEquiv n c p (X p)).1 • kenmotsuFiberJ n w) -
    kenmotsuTangentEquiv n c p
      (kenmotsuPhi n c p
        (leviCivitaConnection (kenmotsuModel n) (KenmotsuWarpedSpace n c)
          (kenmotsuVertField n c w) p (X p))) =
    ((kenmotsuTangentEquiv n c p (kenmotsuPhi n c p (X p))).1 *
        (kenmotsuTangentEquiv n c p (kenmotsuVertField n c w p)).1 +
      kenmotsuWarping c (toKenmotsuProd p).1 ^ 2 *
        inner ℝ (kenmotsuTangentEquiv n c p (kenmotsuPhi n c p (X p))).2
          (kenmotsuTangentEquiv n c p (kenmotsuVertField n c w p)).2) •
      kenmotsuTangentEquiv n c p (kenmotsuHorizField n c p)
  rw [kenmotsuTangentEquiv_phi, leviCivita_kenmotsuVertField, kenmotsuTangentEquiv_phi,
    kenmotsuTangentEquiv_vert, kenmotsuTangentEquiv_horiz]
  simp only [map_smul, zero_mul, zero_add, inner_kenmotsuFiberJ_left, mul_neg, Prod.mk_sub_mk,
    Prod.smul_mk, sub_zero, sub_self, smul_eq_mul, mul_one, smul_zero]

/-- **Kenmotsu's warped product is Kenmotsu**: for every `n : ℕ` and `c > 0`,
`kenmotsuWarpedStructure n c` satisfies `IsKenmotsu`. -/
theorem isKenmotsu_kenmotsuWarpedStructure (n : ℕ) (c : {c : ℝ // 0 < c}) :
    IsKenmotsu (kenmotsuWarpedStructure n c) := by
  set S := kenmotsuWarpedStructure n c
  let b := stdOrthonormalBasis ℝ (KenmotsuFiber n)
  rw [isKenmotsu_iff_covDerivPhi]
  intro X Y _ hY p
  have hY_eq : Y = (fun q ↦ S.η q (Y q)) • kenmotsuHorizField n c +
      ∑ i, kenmotsuVertCoeff n c Y (b i) • kenmotsuVertField n c (b i) := by
    funext q; rw [Pi.add_apply, Pi.smul_apply', Finset.sum_apply]
    exact kenmotsu_section_decomp n c Y b q
  have hηY : ContMDiff (kenmotsuModel n) 𝓘(ℝ) ∞ (fun q ↦ S.η q (Y q)) := S.contMDiff_η_apply hY
  have hsum_cmd := contMDiff_sum_section Finset.univ fun i _ ↦
    (contMDiff_kenmotsuVertCoeff n c hY (b i)).smul_section
      (contMDiff_kenmotsuVertField n c (b i))
  conv_lhs => rw [hY_eq]
  rw [S.covDerivPhi_add_right X (hηY.smul_section (contMDiff_kenmotsuHorizField n c)) hsum_cmd p,
    S.covDerivPhi_smul_right X hηY (contMDiff_kenmotsuHorizField n c) p,
    covDerivPhi_sum_right Finset.univ S X
      (fun i _ ↦ (contMDiff_kenmotsuVertCoeff n c hY (b i)).smul_section
        (contMDiff_kenmotsuVertField n c (b i))) p]
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (KenmotsuFiber n)))),
      S.covDerivPhi X (kenmotsuVertCoeff n c Y (b i) • kenmotsuVertField n c (b i)) p =
        kenmotsuVertCoeff n c Y (b i) p •
          (inner ℝ (S.φ p (X p)) (kenmotsuVertField n c (b i) p) • S.ξ p -
            S.η p (kenmotsuVertField n c (b i) p) • S.φ p (X p)) := fun i _ ↦ by
    rw [S.covDerivPhi_smul_right X (contMDiff_kenmotsuVertCoeff n c hY (b i))
      (contMDiff_kenmotsuVertField n c (b i)) p, covDerivPhi_kenmotsuVertField]
  rw [Finset.sum_congr rfl hterms, covDerivPhi_kenmotsuHorizField]
  conv_rhs => rw [kenmotsu_section_decomp n c Y b p]
  have hη_eq : kenmotsuEta n c p = S.η p := rfl
  rw [hη_eq]
  simp only [inner_add_right, inner_sum, inner_smul_right, map_add, map_sum, map_smul,
    smul_eq_mul, smul_sub, add_smul, Finset.sum_smul, mul_smul, Finset.sum_sub_distrib]
  abel

/-- Every member of Kenmotsu's warped-product family `KenmotsuWarpedSpace n c` is almost Kenmotsu.
-/
theorem isAlmostKenmotsu_kenmotsuWarpedStructure (n : ℕ) (c : {c : ℝ // 0 < c}) :
    IsAlmostKenmotsu (kenmotsuWarpedStructure n c) :=
  (isKenmotsu_kenmotsuWarpedStructure n c).isAlmostKenmotsu

/-- Every member of Kenmotsu's warped-product family `KenmotsuWarpedSpace n c` is normal. -/
theorem isNormal_kenmotsuWarpedStructure (n : ℕ) (c : {c : ℝ // 0 < c}) :
    (kenmotsuWarpedStructure n c).IsNormal :=
  (isKenmotsu_kenmotsuWarpedStructure n c).isNormal

/-- On Kenmotsu's warped product `KenmotsuWarpedSpace n c`, the operator
`h = (1 / 2) 𝓛_ξ φ` vanishes identically. -/
@[simp, grind =]
theorem hOp_kenmotsuWarpedStructure_eq_zero (n : ℕ) (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace n c) :
    hOp (kenmotsuWarpedStructure n c) p = 0 :=
  (isKenmotsu_kenmotsuWarpedStructure n c).hOp_eq_zero p

/-- Concrete specialization of the main non-existence theorem: for every `1 ≤ n` and `c > 0`,
`KenmotsuWarpedSpace n c` is a smooth `(2n + 1)`-dimensional Kenmotsu (hence almost Kenmotsu)
manifold of dimension at least `3` admitting no Reeb Ricci soliton `(g, ξ, λ)`. -/
theorem not_exists_isRicciSoliton_kenmotsuWarpedStructure {n : ℕ} (hn : 1 ≤ n)
    (c : {c : ℝ // 0 < c}) :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber n))
      (kenmotsuWarpedStructure n c).ξ lam :=
  (isKenmotsu_kenmotsuWarpedStructure n c).not_exists_isRicciSoliton_ξ
    (three_le_finrank_kenmotsuWarpedModel hn)

end KenmotsuWarpedProduct

/-! ### 3. One-Dimensional (`n = 0`) Sharpness Witness -/

section DimensionOneSharpness

/-- For `n = 0`, the model space `ℝ × KenmotsuFiber 0` has dimension `1`. -/
theorem finrank_kenmotsuWarpedModel_zero :
    Module.finrank ℝ (ℝ × KenmotsuFiber 0) = 1 := by
  simpa using finrank_kenmotsuWarpedModel 0

private instance instSubsingletonKenmotsuFiberZero : Subsingleton (KenmotsuFiber 0) :=
  ⟨fun _ _ ↦ kenmotsuFiber_ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩

private theorem eq_eta_smul_ξ_kenmotsuWarpedStructure_zero (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace 0 c) (u : TangentSpace (kenmotsuModel 0) p) :
    u = (kenmotsuWarpedStructure 0 c).η p u • (kenmotsuWarpedStructure 0 c).ξ p := by
  apply (kenmotsuTangentEquiv 0 c p).injective
  rw [map_smul]
  have hξ : (kenmotsuWarpedStructure 0 c).ξ p = kenmotsuHorizField 0 c p := rfl
  have hη : (kenmotsuWarpedStructure 0 c).η p = kenmotsuEta 0 c p := rfl
  rw [hξ, hη]
  exact Prod.ext (by simp) (Subsingleton.elim _ _)

/-- **1D Killing-field witness**: on the `1`-dimensional (`n = 0`) Kenmotsu manifold
`KenmotsuWarpedSpace 0 c`, the characteristic vector field `ξ` is a Killing vector field, showing
that `3 ≤ Module.finrank ℝ E` (`1 ≤ n`) is essential to rule out Killing Reeb fields on almost
Kenmotsu manifolds. -/
theorem isKillingField_kenmotsuWarpedStructure_zero (c : {c : ℝ // 0 < c}) :
    TauCeti.Manifold.IsKillingField (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0))
      (kenmotsuWarpedStructure 0 c).ξ := by
  set S₀ := kenmotsuWarpedStructure 0 c
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  refine ⟨S₀.contMDiff_ξ, fun p ↦ ?_⟩
  ext u v
  have hcov : ∀ w : TangentSpace (kenmotsuModel 0) p,
      leviCivitaConnection (kenmotsuModel 0) (KenmotsuWarpedSpace 0 c) S₀.ξ p w = 0 := fun w ↦ by
    rw [(isKenmotsu_kenmotsuWarpedStructure 0 c).covDeriv_ξ p w,
      ← eq_eta_smul_ξ_kenmotsuWarpedStructure_zero c p w, sub_self]
  rw [TauCeti.Manifold.lieDerivMetric_apply, hcov u, hcov v]; simp

/-- The `1`-dimensional (`n = 0`) Kenmotsu manifold `KenmotsuWarpedSpace 0 c` is Ricci-flat. -/
theorem ricciTensor_kenmotsuWarpedSpace_zero (c : {c : ℝ // 0 < c})
    (p : KenmotsuWarpedSpace 0 c)
    (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0)) p) :
    (leviCivitaConnection (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0)) (KenmotsuWarpedSpace 0 c)).ricciTensor
      p u v = 0 := by
  set cov := leviCivitaConnection (kenmotsuModel 0) (KenmotsuWarpedSpace 0 c)
  let b := stdOrthonormalBasis ℝ (TangentSpace (kenmotsuModel 0) p)
  rw [cov.ricciTensor_eq_sum_inner p b u v]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcurv : cov.curvatureTensor p (b i) u v = 0 := by
    rw [eq_eta_smul_ξ_kenmotsuWarpedStructure_zero c p (b i),
      eq_eta_smul_ξ_kenmotsuWarpedStructure_zero c p u]
    simp [cov.curvatureTensor_self]
  rw [hcurv, inner_zero_right]

/-- **1D Ricci soliton witness**: on the `1`-dimensional (`n = 0`) Kenmotsu manifold
`KenmotsuWarpedSpace 0 c`, `(g, ξ, 0)` is a Ricci soliton. -/
theorem isRicciSoliton_kenmotsuWarpedStructure_zero (c : {c : ℝ // 0 < c}) :
    TauCeti.Manifold.IsRicciSoliton (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0))
      (kenmotsuWarpedStructure 0 c).ξ 0 := by
  have hK := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp
    (isKillingField_kenmotsuWarpedStructure_zero c))
  rw [isRicciSoliton_iff_lieDerivMetric_add_two_ricci_sub_two_lam]
  refine ⟨hK.1, fun p u v ↦ ?_⟩
  rw [hK.2 p, ricciTensor_kenmotsuWarpedSpace_zero]; simp

/-- **1D steady Ricci soliton sharpness witness**: on `KenmotsuWarpedSpace 0 c`, `(g, ξ, 0)` is a
steady Ricci soliton, proving that positive contact rank `3 ≤ Module.finrank ℝ E` (`1 ≤ n`) is
indispensable for non-existence of Reeb Ricci solitons on almost Kenmotsu manifolds. -/
theorem isSteadyRicciSoliton_kenmotsuWarpedStructure_zero (c : {c : ℝ // 0 < c}) :
    IsSteadyRicciSoliton (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0))
      (kenmotsuWarpedStructure 0 c).ξ 0 :=
  isSteadyRicciSoliton_iff.mpr ⟨isRicciSoliton_kenmotsuWarpedStructure_zero c, rfl⟩

/-- Combined `1`-dimensional boundary-sharpness package on `KenmotsuWarpedSpace 0 c`:
dimension `1`, Kenmotsu, almost Kenmotsu, Killing Reeb field, and steady Reeb Ricci soliton hold
simultaneously. -/
theorem kenmotsuWarpedStructure_zero_sharpness (c : {c : ℝ // 0 < c}) :
    Module.finrank ℝ (ℝ × KenmotsuFiber 0) = 1 ∧
      IsKenmotsu (kenmotsuWarpedStructure 0 c) ∧
      IsAlmostKenmotsu (kenmotsuWarpedStructure 0 c) ∧
      TauCeti.Manifold.IsKillingField (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0))
        (kenmotsuWarpedStructure 0 c).ξ ∧
      IsSteadyRicciSoliton (𝓘(ℝ).prod 𝓘(ℝ, KenmotsuFiber 0))
        (kenmotsuWarpedStructure 0 c).ξ 0 :=
  ⟨finrank_kenmotsuWarpedModel_zero, isKenmotsu_kenmotsuWarpedStructure 0 c,
    isAlmostKenmotsu_kenmotsuWarpedStructure 0 c,
    isKillingField_kenmotsuWarpedStructure_zero c,
    isSteadyRicciSoliton_kenmotsuWarpedStructure_zero c⟩

end DimensionOneSharpness

end Papers.arxiv_1805_04451
