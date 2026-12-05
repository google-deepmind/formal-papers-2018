module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_1806_06060.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Module.HahnBanach

/-!
# Rank-One Lipschitz Operators, Lipschitz Transpose, Injective Hulls, and Direct Sums

Elementary rank-one Lipschitz operators, restricted Lipschitz transposes, canonical $\ell_\infty$
injective hulls, $\ell_p$-direct sums of real Banach spaces, and the weak-* compact unit ball
$B_{X^\#}$ of the Lipschitz dual.

## Main declarations

- `rankOne`, `precompLipDual`, `lipTranspose`, `dualAdj`: elementary rank-one Lipschitz operators
  $g \boxdot e$, precomposition $A^\#$, restricted Lipschitz transpose $T^\#|_{F^*}$, and
  Lemma 1 (`lipTranspose_rankOne`, `lipTranspose_finsetSum_rankOne`) and
  Lemma 2 (`lipTranspose_add`, `lipTranspose_comp`).
- `HasExtensionProperty`, `banachInj`, `injEmb`, `hasExtensionProperty_banachInj`,
  `exists_banachInj_extension`: canonical injective hull $F^{\mathrm{inj}} = \ell_\infty(B_{F^*})$
  and isometric embedding $J_F$.
- `lpSum1Two`, `lpSumPTwo`, `lpSum1`, `lpSum2`: binary and countable $\ell_p$-direct sums of real
  Banach spaces.
- `LipUnitBall`: weak-* compact Borel unit ball $B_{X^\#}$ with continuous evaluation maps and
  distance-attaining functionals.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Section 1 (lines 60–98) and
  Section 3 (Lemma 1 at lines 482–489, Lemma 2 at lines 492–514,
  and injective hulls at lines 595–605).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

section RankOneAndTranspose

variable {X X₀ : PointedMetricSpace} {F F₀ : RealBanachSpace}

/-- Elementary rank-one Lipschitz operator $g \boxdot e : x \mapsto g(x) \cdot e$. -/
def rankOne (g : LipDual X) (e : F) : LipOp X F :=
  LipOp.mkOfFun (fun x ↦ g x • e)
    (let ⟨K, hK⟩ := g.toLipMap.lipschitz
     ⟨K * ‖e‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ by
       rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_mul, mul_right_comm]
       have hdist : |g x - g y| ≤ K * dist x y := by
         change |g.toLipMap.toFun x - g.toLipMap.toFun y| ≤ K * dist x y
         simpa [Real.dist_eq] using hK.dist_le_mul x y
       exact mul_le_mul_of_nonneg_right hdist (norm_nonneg e)⟩)
    (by simp)

@[simp, grind =]
theorem rankOne_apply (g : LipDual X) (e : F) (x : X) : rankOne g e x = g x • e := rfl

/-- The Lipschitz norm of an elementary rank-one operator $g \boxdot e$ equals
$\mathrm{Lip}(g)\|e\|$. -/
@[simp]
theorem norm_rankOne (g : LipDual X) (e : F) : ‖rankOne g e‖ = ‖g‖ * ‖e‖ := by
  refine le_antisymm ?_ ?_
  · exact ((rankOne g e).norm_le_iff (mul_nonneg (norm_nonneg g) (norm_nonneg e))).2 fun x y ↦ by
      rw [rankOne_apply, rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_right_comm]
      have hgxy : |g x - g y| ≤ ‖g‖ * dist x y := by
        simpa [Real.norm_eq_abs] using g.norm_sub_le_norm_mul_dist x y
      exact mul_le_mul_of_nonneg_right hgxy (norm_nonneg e)
  · by_cases he : e = 0
    · subst he
      have h0 : rankOne g (0 : F) = 0 := by ext x; simp
      rw [h0, norm_zero, norm_zero, mul_zero]
    have hepos : 0 < ‖e‖ := norm_pos_iff.2 he
    have hg : ‖g‖ ≤ ‖rankOne g e‖ / ‖e‖ :=
      (g.norm_le_iff (div_nonneg (norm_nonneg _) hepos.le)).2 fun x y ↦ by
        have h := (rankOne g e).norm_sub_le_norm_mul_dist x y
        rw [rankOne_apply, rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
        rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hepos]
        linarith
    exact (le_div_iff₀ hepos).1 hg

theorem comp_rankOne (B : F →L[ℝ] F₀) (g : LipDual X) (e : F) (A : LipMap X₀ X) :
    LipOp.comp B (rankOne g e) A = rankOne (g.compRight A) (B e) := by
  ext x; simp

theorem compLeft_rankOne (B : F →L[ℝ] F₀) (g : LipDual X) (e : F) :
    (rankOne g e).compLeft B = rankOne g (B e) := by
  ext x; simp

theorem compRight_rankOne (g : LipDual X) (e : F) (A : LipMap X₀ X) :
    (rankOne g e).compRight A = rankOne (g.compRight A) e := by
  ext x; rfl

/-- The precomposition operator $A^\# : X^\# \to X_0^\#$, $g \mapsto g \circ A$. -/
def precompLipDual (A : LipMap X₀ X) : LipDual X →L[ℝ] LipDual X₀ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.compRight A
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    A.lipConst
    fun g ↦ by
      refine ((g.compRight A).norm_le_iff
        (mul_nonneg A.lipConst_nonneg (norm_nonneg g))).2 fun x y ↦ ?_
      calc
        ‖g (A x) - g (A y)‖ ≤ ‖g‖ * dist (A x) (A y) := g.norm_sub_le_norm_mul_dist (A x) (A y)
        _ ≤ ‖g‖ * (A.lipConst * dist x y) :=
          mul_le_mul_of_nonneg_left (A.dist_le_lipConst_mul_dist x y) (norm_nonneg g)
        _ = A.lipConst * ‖g‖ * dist x y := by ring

@[simp, grind =]
theorem precompLipDual_apply (A : LipMap X₀ X) (g : LipDual X) (x₀ : X₀) :
    precompLipDual A g x₀ = g (A x₀) := rfl

theorem norm_precompLipDual_le (A : LipMap X₀ X) : ‖precompLipDual A‖ ≤ A.lipConst :=
  LinearMap.mkContinuous_norm_le _ A.lipConst_nonneg _

/-- The restricted Lipschitz transpose $T^\#|_{F^*} : F^* \to X^\#$, sending
$b^* \mapsto b^* \circ T$. -/
def lipTranspose (T : LipOp X F) : StrongDual ℝ F →L[ℝ] LipDual X :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ T.compLeft (F₀ := realBanach) b
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    ‖T‖
    fun b ↦ by
      change ‖T.compLeft (F₀ := realBanach) b‖ ≤ ‖T‖ * ‖b‖
      rw [mul_comm]
      exact T.norm_compLeft_le (F₀ := realBanach) b

@[simp, grind =]
theorem lipTranspose_apply (T : LipOp X F) (b : StrongDual ℝ F) (x : X) :
    lipTranspose T b x = b (T x) := rfl

/-- Isometry of the Lipschitz transpose: $\|T^\#|_{F^*}\| = \mathrm{Lip}(T)$. -/
@[simp]
theorem norm_lipTranspose (T : LipOp X F) : ‖lipTranspose T‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  refine (T.norm_le_iff (norm_nonneg _)).2 fun x y ↦ ?_
  by_cases hxy : T x - T y = 0
  · rw [hxy, norm_zero]; positivity
  obtain ⟨b, hb_norm, hb_apply⟩ := exists_dual_vector ℝ (T x - T y) (norm_ne_zero_iff.2 hxy)
  have h1 : ‖T x - T y‖ = |b (T x) - b (T y)| := by
    rw [← map_sub b (T x) (T y), hb_apply]
    simp
  rw [h1]
  have h2 : |b (T x) - b (T y)| ≤ ‖lipTranspose T b‖ * dist x y := by
    simpa [Real.norm_eq_abs] using (lipTranspose T b).norm_sub_le_norm_mul_dist x y
  have h3 : ‖lipTranspose T b‖ ≤ ‖lipTranspose T‖ * ‖b‖ := (lipTranspose T).le_opNorm b
  rw [hb_norm, mul_one] at h3
  exact h2.trans (mul_le_mul_of_nonneg_right h3 dist_nonneg)

/-- Source Lemma 2 (part 1): additivity of the restricted Lipschitz transpose. -/
theorem lipTranspose_add (S T : LipOp X F) :
    lipTranspose (S + T) = lipTranspose S + lipTranspose T := by
  ext b x
  exact map_add b (S x) (T x)

/-- Homogeneity of the restricted Lipschitz transpose. -/
theorem lipTranspose_smul (c : ℝ) (T : LipOp X F) :
    lipTranspose (c • T) = c • lipTranspose T := by
  ext b x
  exact map_smul b c (T x)

/-- The Banach-space adjoint $B^* : F_0^* \to F^*$ of a bounded linear operator $B : F \to F_0$. -/
def dualAdj (B : F →L[ℝ] F₀) : StrongDual ℝ F₀ →L[ℝ] StrongDual ℝ F :=
  LinearMap.mkContinuous
    { toFun := fun b₀ ↦ b₀.comp B
      map_add' := fun _ _ ↦ by ext y; rfl
      map_smul' := fun _ _ ↦ by ext y; rfl }
    ‖B‖
    fun b₀ ↦ by
      change ‖b₀.comp B‖ ≤ ‖B‖ * ‖b₀‖
      rw [mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le b₀ B

@[simp, grind =]
theorem dualAdj_apply (B : F →L[ℝ] F₀) (b₀ : StrongDual ℝ F₀) (y : F) :
    dualAdj B b₀ y = b₀ (B y) := rfl

/-- Source Lemma 2 (part 2): contravariance of the restricted Lipschitz transpose,
$(B T A)^\#|_{F_0^*} = A^\# \circ T^\#|_{F^*} \circ B^*$. -/
theorem lipTranspose_comp (B : F →L[ℝ] F₀) (T : LipOp X F) (A : LipMap X₀ X) :
    lipTranspose (LipOp.comp B T A) =
      (precompLipDual A).comp ((lipTranspose T).comp (dualAdj B)) := by
  ext b₀ x₀
  rfl

/-- Source Lemma 1 (single term): $(g \boxdot e)^\#|_{F^*} = \hat{e} \otimes g$. -/
theorem lipTranspose_rankOne (g : LipDual X) (e : F) :
    lipTranspose (rankOne g e) = (NormedSpace.inclusionInDoubleDual ℝ F e).smulRight g := by
  ext b x
  change b (g x • e) = (NormedSpace.inclusionInDoubleDual ℝ F e b) * g x
  rw [map_smul, smul_eq_mul, NormedSpace.dual_def, mul_comm]

/-- Source Lemma 1 (finite sum):
$(\sum_j g_j \boxdot e_j)^\#|_{F^*} = \sum_j \hat{e}_j \otimes g_j$. -/
theorem lipTranspose_finsetSum_rankOne {ι : Type*} (s : Finset ι)
    (g : ι → LipDual X) (e : ι → F) :
    lipTranspose (∑ j ∈ s, rankOne (g j) (e j)) =
      ∑ j ∈ s, (NormedSpace.inclusionInDoubleDual ℝ F (e j)).smulRight (g j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext b x
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lipTranspose_add, lipTranspose_rankOne, ih]

end RankOneAndTranspose

/-! ### 4. Injective hull `F^{inj} = ℓ_∞(B_{F^*})` and the metric extension property -/

section InjectiveHull

/-- A real Banach space has the metric extension property (1-injectivity) if every bounded linear
operator from an isometrically embedded Banach space extends with the same norm. -/
def HasExtensionProperty (F : RealBanachSpace) : Prop :=
  ∀ (E₀ E : RealBanachSpace) (j : E₀ →ₗᵢ[ℝ] E) (B : E₀ →L[ℝ] F),
    ∃ Bext : E →L[ℝ] F, Bext.comp j.toContinuousLinearMap = B ∧ ‖Bext‖ = ‖B‖

/-- Definitional unfolding of `HasExtensionProperty`. -/
theorem hasExtensionProperty_def (F : RealBanachSpace) :
    HasExtensionProperty F ↔
      ∀ (E₀ E : RealBanachSpace) (j : E₀ →ₗᵢ[ℝ] E) (B : E₀ →L[ℝ] F),
        ∃ Bext : E →L[ℝ] F, Bext.comp j.toContinuousLinearMap = B ∧ ‖Bext‖ = ‖B‖ := Iff.rfl

/-- Norm-preserving linear extension into $\ell_\infty(I)$ for any index type `I`. -/
theorem exists_extension_lp_top {I : Type*} {E₀ E : RealBanachSpace}
    (j : E₀ →ₗᵢ[ℝ] E) (B : E₀ →L[ℝ] lp (fun _ : I ↦ ℝ) ⊤) :
    ∃ Bext : E →L[ℝ] lp (fun _ : I ↦ ℝ) ⊤,
      Bext.comp j.toContinuousLinearMap = B ∧ ‖Bext‖ = ‖B‖ := by
  have hcoord : ∀ i : I, ∃ φ : StrongDual ℝ E,
      (∀ x : E₀, φ (j x) = (B x : I → ℝ) i) ∧ ‖φ‖ ≤ ‖B‖ := by
    intro i
    let ψ : StrongDual ℝ E₀ :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ (B x : I → ℝ) i
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
        ‖B‖
        fun x ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (B x) i).trans (B.le_opNorm x)
    obtain ⟨φ, hφ_ext, hφ_norm⟩ := j.exists_extension_norm_eq ψ
    refine ⟨φ, fun x ↦ DFunLike.congr_fun hφ_ext x, ?_⟩
    rw [hφ_norm]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
  choose φ hφ_ext hφ_norm using hcoord
  have hmem (x : E) : Memℓp (fun i : I ↦ φ i x) ⊤ := by
    refine memℓp_infty ⟨‖B‖ * ‖x‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((φ i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ_norm i) (norm_nonneg x))
  let Bext : E →L[ℝ] lp (fun _ : I ↦ ℝ) ⊤ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun i ↦ φ i x, hmem x⟩
        map_add' := fun x y ↦ by ext i; exact map_add (φ i) x y
        map_smul' := fun c x ↦ by ext i; exact map_smul (φ i) c x }
      ‖B‖
      fun x ↦ lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg B) (norm_nonneg x)) fun i ↦
        ((φ i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ_norm i) (norm_nonneg x))
  have hcomp : Bext.comp j.toContinuousLinearMap = B := by
    ext x i
    exact hφ_ext i x
  refine ⟨Bext, hcomp, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _) ?_⟩
  refine B.opNorm_le_bound (norm_nonneg Bext) fun x ↦ ?_
  have hBx : B x = Bext (j x) := (DFunLike.congr_fun hcomp x).symm
  rw [hBx]
  simpa [j.norm_map x] using Bext.le_opNorm (j x)

/-- The canonical injective Banach space $F^{\mathrm{inj}} := \ell_\infty(B_{F^*})$. -/
abbrev banachInj (F : RealBanachSpace) : RealBanachSpace :=
  ⟨lp (fun _ : Metric.closedBall (0 : StrongDual ℝ F) 1 ↦ ℝ) ⊤⟩

/-- Boundedness of dual-ball evaluations at `x : F`. -/
lemma injEmb_memℓp (F : RealBanachSpace) (x : F) :
    Memℓp (fun a : Metric.closedBall (0 : StrongDual ℝ F) 1 ↦ a.1 x) ⊤ := by
  refine memℓp_infty ⟨‖x‖, ?_⟩
  rintro _ ⟨a, rfl⟩
  have ha : ‖a.1‖ ≤ 1 := mem_closedBall_zero_iff.1 a.2
  exact (a.1.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))

/-- The canonical isometric linear embedding $J_F : F \to F^{\mathrm{inj}}$,
$J_F(x) = (\langle x, a\rangle)_{a \in B_{F^*}}$. -/
def injEmb (F : RealBanachSpace) : F →ₗᵢ[ℝ] banachInj F where
  toLinearMap :=
    { toFun := fun x ↦ ⟨fun a ↦ a.1 x, injEmb_memℓp F x⟩
      map_add' := fun x y ↦ by ext a; exact map_add a.1 x y
      map_smul' := fun c x ↦ by ext a; exact map_smul a.1 c x }
  norm_map' x := by
    let v : lp (fun _ : Metric.closedBall (0 : StrongDual ℝ F) 1 ↦ ℝ) ⊤ :=
      ⟨fun a ↦ a.1 x, injEmb_memℓp F x⟩
    change ‖v‖ = ‖x‖
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg x) fun a ↦ ?_
      have ha : ‖a.1‖ ≤ 1 := mem_closedBall_zero_iff.1 a.2
      exact (a.1.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))
    · by_cases hx : x = 0
      · subst hx
        have hv0 : v = 0 := by ext a; simp [v]
        simp [hv0]
      obtain ⟨a, ha_norm, ha_apply⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
      have ha_mem : a ∈ Metric.closedBall (0 : StrongDual ℝ F) 1 := by
        rw [mem_closedBall_zero_iff, ha_norm]
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero v ⟨a, ha_mem⟩
      simpa [v, ha_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hle

/-- The canonical injective hull $F^{\mathrm{inj}} = \ell_\infty(B_{F^*})$ has the metric
extension property. -/
theorem hasExtensionProperty_banachInj (F : RealBanachSpace) :
    HasExtensionProperty (banachInj F) :=
  fun _ _ j B ↦ exists_extension_lp_top j B

/-- Given $B : F \to F_0$, there exists an extension $B^{\mathrm{inj}} : F^{\mathrm{inj}} \to
F_0^{\mathrm{inj}}$ with $B^{\mathrm{inj}} \circ J_F = J_{F_0} \circ B$ and
$\|B^{\mathrm{inj}}\| = \|B\|$. -/
theorem exists_banachInj_extension {F F₀ : RealBanachSpace} (B : F →L[ℝ] F₀) :
    ∃ Binj : banachInj F →L[ℝ] banachInj F₀,
      Binj.comp (injEmb F).toContinuousLinearMap = (injEmb F₀).toContinuousLinearMap.comp B ∧
      ‖Binj‖ = ‖B‖ := by
  obtain ⟨Binj, hcomp, hnorm⟩ :=
    hasExtensionProperty_banachInj F₀ F (banachInj F) (injEmb F)
      ((injEmb F₀).toContinuousLinearMap.comp B)
  refine ⟨Binj, hcomp, ?_⟩
  rw [hnorm]
  exact LinearIsometry.norm_toContinuousLinearMap_comp (injEmb F₀)

end InjectiveHull

/-! ### 5. Direct sums of real Banach spaces -/

section DirectSums

/-- Binary $\ell_1$-direct sum $G_1 \oplus_1 G_2$ of two real Banach spaces. -/
abbrev lpSum1Two (G₁ G₂ : RealBanachSpace) : RealBanachSpace :=
  ⟨WithLp 1 (G₁ × G₂)⟩

/-- First canonical isometric embedding $J_1 : G_1 \to G_1 \oplus_1 G_2$. -/
def lpSum1TwoInl (G₁ G₂ : RealBanachSpace) : G₁ →ₗᵢ[ℝ] lpSum1Two G₁ G₂ where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 1 (x, (0 : G₂))
      map_add' := fun x y ↦ by rw [WithLp.ext_iff]; ext <;> simp
      map_smul' := fun c x ↦ by rw [WithLp.ext_iff]; ext <;> simp }
  norm_map' x := by
    change ‖WithLp.toLp 1 (x, (0 : G₂))‖ = ‖x‖
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp

/-- Second canonical isometric embedding $J_2 : G_2 \to G_1 \oplus_1 G_2$. -/
def lpSum1TwoInr (G₁ G₂ : RealBanachSpace) : G₂ →ₗᵢ[ℝ] lpSum1Two G₁ G₂ where
  toLinearMap :=
    { toFun := fun y ↦ WithLp.toLp 1 ((0 : G₁), y)
      map_add' := fun x y ↦ by rw [WithLp.ext_iff]; ext <;> simp
      map_smul' := fun c y ↦ by rw [WithLp.ext_iff]; ext <;> simp }
  norm_map' y := by
    change ‖WithLp.toLp 1 ((0 : G₁), y)‖ = ‖y‖
    rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp

/-- Norm formula on $G_1 \oplus_1 G_2$: $\|J_1(x) + J_2(y)\| = \|x\| + \|y\|$. -/
theorem norm_lpSum1Two_add (G₁ G₂ : RealBanachSpace) (x : G₁) (y : G₂) :
    ‖lpSum1TwoInl G₁ G₂ x + lpSum1TwoInr G₁ G₂ y‖ = ‖x‖ + ‖y‖ := by
  have heq : lpSum1TwoInl G₁ G₂ x + lpSum1TwoInr G₁ G₂ y = WithLp.toLp 1 (x, y) := by
    rw [WithLp.ext_iff]
    ext <;> simp [lpSum1TwoInl, lpSum1TwoInr]
  rw [heq]
  change ‖WithLp.toLp 1 (x, y)‖ = ‖x‖ + ‖y‖
  rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

/-- First canonical projection $Q_1 : G_1 \oplus_1 G_2 \to G_1$. -/
def lpSum1TwoFst (G₁ G₂ : RealBanachSpace) : lpSum1Two G₁ G₂ →L[ℝ] G₁ :=
  LinearMap.mkContinuous
    (WithLp.fstₗ (𝕜 := ℝ) 1 G₁ G₂)
    1
    fun z ↦ by
      change ‖WithLp.fst z‖ ≤ 1 * ‖z‖
      rw [one_mul, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      linarith [norm_nonneg (WithLp.snd z)]

/-- Second canonical projection $Q_2 : G_1 \oplus_1 G_2 \to G_2$. -/
def lpSum1TwoSnd (G₁ G₂ : RealBanachSpace) : lpSum1Two G₁ G₂ →L[ℝ] G₂ :=
  LinearMap.mkContinuous
    (WithLp.sndₗ (𝕜 := ℝ) 1 G₁ G₂)
    1
    fun z ↦ by
      change ‖WithLp.snd z‖ ≤ 1 * ‖z‖
      rw [one_mul, WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      linarith [norm_nonneg (WithLp.fst z)]

@[simp]
theorem lpSum1TwoFst_inl (G₁ G₂ : RealBanachSpace) (x : G₁) :
    lpSum1TwoFst G₁ G₂ (lpSum1TwoInl G₁ G₂ x) = x := rfl

@[simp]
theorem lpSum1TwoFst_inr (G₁ G₂ : RealBanachSpace) (y : G₂) :
    lpSum1TwoFst G₁ G₂ (lpSum1TwoInr G₁ G₂ y) = 0 := rfl

@[simp]
theorem lpSum1TwoSnd_inl (G₁ G₂ : RealBanachSpace) (x : G₁) :
    lpSum1TwoSnd G₁ G₂ (lpSum1TwoInl G₁ G₂ x) = 0 := rfl

@[simp]
theorem lpSum1TwoSnd_inr (G₁ G₂ : RealBanachSpace) (y : G₂) :
    lpSum1TwoSnd G₁ G₂ (lpSum1TwoInr G₁ G₂ y) = y := rfl

/-- Binary $\ell_p$-direct sum $G_1 \oplus_p G_2$ for $1 \le p < \infty$. -/
abbrev lpSumPTwo (p : ℝ≥0∞) [Fact (1 ≤ p)] (G₁ G₂ : RealBanachSpace) : RealBanachSpace :=
  ⟨WithLp p (G₁ × G₂)⟩

/-- Pair constructor $(x, y) \in G_1 \oplus_p G_2$. -/
def lpSumPTwoMk (p : ℝ≥0∞) [Fact (1 ≤ p)] {G₁ G₂ : RealBanachSpace} (x : G₁) (y : G₂) :
    lpSumPTwo p G₁ G₂ :=
  WithLp.toLp p (x, y)

theorem lpSumPTwoMk_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] {G₁ G₂ : RealBanachSpace}
    (x₁ x₂ : G₁) (y₁ y₂ : G₂) :
    lpSumPTwoMk p x₁ y₁ - lpSumPTwoMk p x₂ y₂ = lpSumPTwoMk p (x₁ - x₂) (y₁ - y₂) := rfl

theorem lpSumPTwoMk_add (p : ℝ≥0∞) [Fact (1 ≤ p)] {G₁ G₂ : RealBanachSpace}
    (x₁ x₂ : G₁) (y₁ y₂ : G₂) :
    lpSumPTwoMk p x₁ y₁ + lpSumPTwoMk p x₂ y₂ = lpSumPTwoMk p (x₁ + x₂) (y₁ + y₂) := rfl

theorem lpSumPTwoMk_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] {G₁ G₂ : RealBanachSpace}
    (c : ℝ) (x : G₁) (y : G₂) :
    c • lpSumPTwoMk p x y = lpSumPTwoMk p (c • x) (c • y) := rfl

@[simp]
theorem lpSumPTwoMk_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (G₁ G₂ : RealBanachSpace) :
    lpSumPTwoMk p (0 : G₁) (0 : G₂) = 0 := rfl

/-- Norm power identity on $G_1 \oplus_p G_2$ for finite $p \ge 1$. -/
theorem norm_lpSumPTwoMk_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {G₁ G₂ : RealBanachSpace} (x : G₁) (y : G₂) :
    ‖lpSumPTwoMk p x y‖ ^ p.toReal = ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  change ‖WithLp.toLp p (x, y)‖ ^ p.toReal = ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal
  rw [WithLp.prod_norm_eq_add hp0, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
    Real.rpow_one]
  rfl

/-- Countable $\ell_1$-direct sum $\ell_1((G_n)_{n \in \mathbb{N}})$. -/
abbrev lpSum1 (G : ℕ → RealBanachSpace) : RealBanachSpace :=
  ⟨lp (fun n : ℕ ↦ (G n : Type)) 1⟩

/-- Canonical isometric embedding $J_n : G_n \to \ell_1((G_k))$ at coordinate $n$. -/
def lpSum1In (G : ℕ → RealBanachSpace) (n : ℕ) : G n →ₗᵢ[ℝ] lpSum1 G where
  toLinearMap := lp.lsingle (E := fun k : ℕ ↦ (G k : Type)) (𝕜 := ℝ) 1 n
  norm_map' x := lp.norm_single (E := fun k : ℕ ↦ (G k : Type)) zero_lt_one n x

/-- Coordinate evaluation on $\ell_1((G_k))$ as a contractive bounded linear map. -/
def lpSum1Proj (G : ℕ → RealBanachSpace) (n : ℕ) : lpSum1 G →L[ℝ] G n :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z : ∀ k, G k) n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun z ↦ by
      change ‖(z : ∀ k, G k) n‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact lp.norm_apply_le_norm one_ne_zero z n

@[simp]
theorem lpSum1Proj_apply (G : ℕ → RealBanachSpace) (n : ℕ) (z : lpSum1 G) :
    lpSum1Proj G n z = (z : ∀ k, G k) n := rfl

@[simp]
theorem lpSum1Proj_in_self (G : ℕ → RealBanachSpace) (n : ℕ) (x : G n) :
    lpSum1Proj G n (lpSum1In G n x) = x :=
  lp.single_apply_self (E := fun k : ℕ ↦ (G k : Type)) 1 n x

@[simp]
theorem lpSum1Proj_in_ne (G : ℕ → RealBanachSpace) {n k : ℕ} (h : k ≠ n) (x : G n) :
    lpSum1Proj G k (lpSum1In G n x) = 0 :=
  lp.single_apply_ne (E := fun m : ℕ ↦ (G m : Type)) 1 n x h

theorem norm_lpSum1Proj_le (G : ℕ → RealBanachSpace) (n : ℕ) : ‖lpSum1Proj G n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm formula on $\ell_1((G_k))$: $\|z\| = \sum_{n=0}^\infty \|lpSum1Proj G n z\|$. -/
theorem norm_lpSum1_eq_tsum (G : ℕ → RealBanachSpace) (z : lpSum1 G) :
    ‖z‖ = ∑' n : ℕ, ‖lpSum1Proj G n z‖ := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) z
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at h
  exact h

/-- Summability of coordinate norms for $z \in \ell_1((G_k))$. -/
theorem summable_norm_lpSum1Proj (G : ℕ → RealBanachSpace) (z : lpSum1 G) :
    Summable (fun n : ℕ ↦ ‖lpSum1Proj G n z‖) := by
  have h := lp.memℓp z
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at h
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h

/-- Countable $\ell_2$-direct sum $\ell_2((G_n)_{n \in \mathbb{N}})$. -/
abbrev lpSum2 (G : ℕ → RealBanachSpace) : RealBanachSpace :=
  ⟨lp (fun n : ℕ ↦ (G n : Type)) 2⟩

/-- Canonical isometric embedding $J_n : G_n \to \ell_2((G_k))$ at coordinate $n$. -/
def lpSum2In (G : ℕ → RealBanachSpace) (n : ℕ) : G n →ₗᵢ[ℝ] lpSum2 G where
  toLinearMap := lp.lsingle (E := fun k : ℕ ↦ (G k : Type)) (𝕜 := ℝ) 2 n
  norm_map' x := lp.norm_single (E := fun k : ℕ ↦ (G k : Type)) zero_lt_two n x

/-- Coordinate projection $Q_n : \ell_2((G_k)) \to G_n$ of norm at most $1$. -/
def lpSum2Proj (G : ℕ → RealBanachSpace) (n : ℕ) : lpSum2 G →L[ℝ] G n :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z : ∀ k, G k) n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun z ↦ by
      change ‖(z : ∀ k, G k) n‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact lp.norm_apply_le_norm two_ne_zero z n

@[simp]
theorem lpSum2Proj_apply (G : ℕ → RealBanachSpace) (n : ℕ) (z : lpSum2 G) :
    lpSum2Proj G n z = (z : ∀ k, G k) n := rfl

@[simp]
theorem lpSum2Proj_in_self (G : ℕ → RealBanachSpace) (n : ℕ) (x : G n) :
    lpSum2Proj G n (lpSum2In G n x) = x :=
  lp.single_apply_self (E := fun k : ℕ ↦ (G k : Type)) 2 n x

@[simp]
theorem lpSum2Proj_in_ne (G : ℕ → RealBanachSpace) {n k : ℕ} (h : k ≠ n) (x : G n) :
    lpSum2Proj G k (lpSum2In G n x) = 0 :=
  lp.single_apply_ne (E := fun m : ℕ ↦ (G m : Type)) 2 n x h

theorem norm_lpSum2Proj_le (G : ℕ → RealBanachSpace) (n : ℕ) : ‖lpSum2Proj G n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Squared norm formula on $\ell_2((G_k))$: $\|z\|^2 = \sum_{n=0}^\infty \|Q_n z\|^2$. -/
theorem norm_sq_lpSum2_eq_tsum (G : ℕ → RealBanachSpace) (z : lpSum2 G) :
    ‖z‖ ^ 2 = ∑' n : ℕ, ‖lpSum2Proj G n z‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

/-- Summability of squared coordinate norms for $z \in \ell_2((G_k))$. -/
theorem summable_norm_sq_lpSum2Proj (G : ℕ → RealBanachSpace) (z : lpSum2 G) :
    Summable (fun n : ℕ ↦ ‖lpSum2Proj G n z‖ ^ 2) := by
  have h := lp.memℓp z
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

end DirectSums

/-! ### 6. Weak-* compact Lipschitz unit ball `LipUnitBall X` ($B_{X^\#}$) -/

section LipUnitBall

/-- The closed unit ball $B_{X^\#}$ of the Lipschitz dual $X^\#$, equipped with the topology of
pointwise convergence (weak-* topology). -/
@[ext]
structure LipUnitBall (X : PointedMetricSpace) where
  /-- Underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Basepoint vanishing $f(o) = 0$. -/
  map_basepoint : toFun X.basepoint = 0
  /-- Unit Lipschitz bound $|f(x) - f(y)| \le d_X(x, y)$. -/
  dist_le : ∀ x y : X, |toFun x - toFun y| ≤ dist x y

namespace LipUnitBall

variable {X : PointedMetricSpace}

instance instFunLike : FunLike (LipUnitBall X) X ℝ where
  coe := LipUnitBall.toFun
  coe_injective _ _ h := LipUnitBall.ext h

@[simp]
theorem coe_mk (f : X → ℝ) (h0 : f X.basepoint = 0) (hd : ∀ x y : X, |f x - f y| ≤ dist x y)
    (x : X) : (⟨f, h0, hd⟩ : LipUnitBall X) x = f x := rfl

@[simp]
theorem apply_basepoint (f : LipUnitBall X) : f X.basepoint = 0 := f.map_basepoint

/-- Every element of $B_{X^\#}$ is $1$-Lipschitz. -/
theorem abs_sub_le_dist (f : LipUnitBall X) (x y : X) : |f x - f y| ≤ dist x y := f.dist_le x y

/-- Pointwise bound $|f(x)| \le d_X(x, o)$ for $f \in B_{X^\#}$. -/
theorem abs_apply_le_dist (f : LipUnitBall X) (x : X) : |f x| ≤ dist x X.basepoint := by
  simpa [apply_basepoint] using abs_sub_le_dist f x X.basepoint

instance instTopologicalSpace : TopologicalSpace (LipUnitBall X) :=
  TopologicalSpace.induced LipUnitBall.toFun Pi.topologicalSpace

theorem isEmbedding_toFun : Topology.IsEmbedding (LipUnitBall.toFun (X := X)) where
  eq_induced := rfl
  injective := DFunLike.coe_injective

instance instT2Space : T2Space (LipUnitBall X) :=
  isEmbedding_toFun.t2Space

instance instMeasurableSpace : MeasurableSpace (LipUnitBall X) :=
  borel (LipUnitBall X)

instance instBorelSpace : BorelSpace (LipUnitBall X) := ⟨rfl⟩

/-- The zero function lies in $B_{X^\#}$. -/
instance instZero : Zero (LipUnitBall X) :=
  ⟨⟨fun _ ↦ 0, rfl, fun _ _ ↦ by simp⟩⟩

@[simp]
theorem zero_apply (x : X) : (0 : LipUnitBall X) x = 0 := rfl

instance instNonempty : Nonempty (LipUnitBall X) := ⟨0⟩

/-- Compactness of $B_{X^\#}$ in the topology of pointwise convergence (Banach–Alaoglu /
Tychonoff). -/
instance instCompactSpace : CompactSpace (LipUnitBall X) :=
  isCompact_univ_iff.1 <| by
  let K : Set (X → ℝ) := Set.pi Set.univ fun x ↦ Set.Icc (-dist x X.basepoint) (dist x X.basepoint)
  have hK : IsCompact K := isCompact_univ_pi fun x ↦ isCompact_Icc
  let S : Set (X → ℝ) := {f : X → ℝ | f X.basepoint = 0 ∧ ∀ x y : X, |f x - f y| ≤ dist x y}
  have hS_sub : S ⊆ K := fun f hf x _ ↦ by
    have h := hf.2 x X.basepoint
    rw [hf.1, sub_zero] at h
    exact abs_le.1 h
  have hS_closed : IsClosed S := by
    have h0 : IsClosed {f : X → ℝ | f X.basepoint = 0} :=
      isClosed_eq (continuous_apply X.basepoint) continuous_const
    have h1 : IsClosed (⋂ x : X, ⋂ y : X, {f : X → ℝ | |f x - f y| ≤ dist x y}) :=
      isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le (((continuous_apply x).sub (continuous_apply y)).abs) continuous_const
    have heq : S = {f : X → ℝ | f X.basepoint = 0} ∩
        (⋂ x : X, ⋂ y : X, {f : X → ℝ | |f x - f y| ≤ dist x y}) := by
      ext f; simp [S]
    rw [heq]
    exact h0.inter h1
  have hS_compact : IsCompact S := hK.of_isClosed_subset hS_closed hS_sub
  have hrange : Set.range (LipUnitBall.toFun (X := X)) = S := by
    ext f
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.map_basepoint, g.dist_le⟩,
      fun ⟨h0, hd⟩ ↦ ⟨⟨f, h0, hd⟩, rfl⟩⟩
  have huniv : (Set.univ : Set (LipUnitBall X)) = LipUnitBall.toFun ⁻¹' S := by
    ext g; simp [S, g.map_basepoint, g.dist_le]
  rw [huniv]
  exact isEmbedding_toFun.isCompact_preimage' hS_compact (by rw [hrange])

/-- Convert an element of `LipUnitBall X` to an element of `LipDual X` of norm at most `1`. -/
def toLipDual (f : LipUnitBall X) : LipDual X :=
  LipOp.mkOfFun (fun x ↦ f x)
    ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact f.abs_sub_le_dist x y⟩
    f.apply_basepoint

@[simp]
theorem toLipDual_apply (f : LipUnitBall X) (x : X) : f.toLipDual x = f x := rfl

/-- The Lipschitz norm of `f.toLipDual` is at most `1`. -/
theorem norm_toLipDual_le_one (f : LipUnitBall X) : ‖f.toLipDual‖ ≤ 1 :=
  (f.toLipDual.norm_le_iff zero_le_one).2 fun x y ↦ by
    simpa [Real.norm_eq_abs] using f.abs_sub_le_dist x y

/-- Construct an element of `LipUnitBall X` from an element of `LipDual X` of norm at most `1`. -/
def ofLipDual (f : LipDual X) (hf : ‖f‖ ≤ 1) : LipUnitBall X :=
  ⟨fun x ↦ f x, f.apply_basepoint, fun x y ↦ by
    have h := f.norm_sub_le_norm_mul_dist x y
    change |f x - f y| ≤ ‖f‖ * dist x y at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hf dist_nonneg)⟩

@[simp]
theorem ofLipDual_apply (f : LipDual X) (hf : ‖f‖ ≤ 1) (x : X) :
    ofLipDual f hf x = f x := rfl

/-- Continuous evaluation map $f \mapsto f(x)$ on $B_{X^\#}$. -/
def evalCont (x : X) : C(LipUnitBall X, ℝ) where
  toFun f := f x
  continuous_toFun := (continuous_apply x).comp isEmbedding_toFun.continuous

@[simp]
theorem evalCont_apply (x : X) (f : LipUnitBall X) : evalCont x f = f x := rfl

/-- Continuous difference-power map $f \mapsto |f(x') - f(x'')|^p$ on $B_{X^\#}$ for $p \ge 0$. -/
def evalDiffRpow (x' x'' : X) {p : ℝ} (hp : 0 ≤ p) : C(LipUnitBall X, ℝ) where
  toFun f := |f x' - f x''| ^ p
  continuous_toFun :=
    (((evalCont x').continuous.sub (evalCont x'').continuous).abs).rpow_const fun _ ↦ Or.inr hp

@[simp]
theorem evalDiffRpow_apply (x' x'' : X) {p : ℝ} (hp : 0 ≤ p) (f : LipUnitBall X) :
    evalDiffRpow x' x'' hp f = |f x' - f x''| ^ p := rfl

/-- For any points `x', x'' : X`, there exists $f \in B_{X^\#}$ attaining
$|f(x') - f(x'')| = d_X(x', x'')$. -/
theorem exists_attaining_dist (x' x'' : X) :
    ∃ f : LipUnitBall X, |f x' - f x''| = dist x' x'' := by
  refine ⟨⟨fun x ↦ dist x x'' - dist X.basepoint x'', sub_self _, fun x y ↦ ?_⟩, ?_⟩
  · have h := abs_dist_sub_le x y x''
    simpa [sub_sub_sub_cancel_right] using h
  · rw [coe_mk, coe_mk]
    simp

end LipUnitBall

end LipUnitBall

end Papers.arxiv_1806_06060
