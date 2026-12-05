module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Factorization

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Pietsch Factorization and Nuclear Composition (Section 2.5)

Formalization of Section 2.5 (`\label{subsecPF}`) of Anar Dosi's paper
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement
breaking maps* (`arXiv:1811.01170`). See `Papers.«arxiv-1811.01170».RadonMeasures` for
Section 2.4 (`\label{subsecARM}`).

## Main declarations

* `Papers.«arxiv-1811.01170».lemAlP1`, `Papers.«arxiv-1811.01170».lemAlP1_general`,
  `Papers.«arxiv-1811.01170».lemAlP1_counterexample`,
  `Papers.«arxiv-1811.01170».nuclearGauge_comp_toLp_le_of_isHilbertSchmidt`:
  Pietsch nuclearity bound `‖T ∘ ι‖₁ ≤ √(μ(X)) * ‖T‖₂` for step-function finite-rank and
  general Hilbert–Schmidt operators `T : L²(X, μ) →L[ℂ] H`, together with the sharp bound under
  `μ(X) ≤ 1` and a counterexample when `μ(X) > 1`.
* `Papers.«arxiv-1811.01170».pietschFactorization_of_essential`,
  `Papers.«arxiv-1811.01170».isHilbertSchmidt_toLp_comp_of_continuousMap`,
  `Papers.«arxiv-1811.01170».comp_mem_nuclearOperators_of_absolutelySumming`:
  Pietsch factorization through `C(X) → L²(X, μ)` for an essential weak*-compact subset
  `X ⊆ ball V*`, the Hilbert–Schmidt property of `ι ∘ T` for `T ∈ B(H, C(X))`, and nuclearity of
  the composition of two absolutely `1`-summing operators.

## Source correspondence

* `main.tex`, Section 2.5 (`\label{subsecPF}`, lines 823–961):
  `lemAlP1`, `lemAlP1_general`, `nuclearGauge_comp_toLp_le_of_isHilbertSchmidt`,
  `pietschFactorization_of_essential`, `isHilbertSchmidt_toLp_comp_of_continuousMap`,
  `comp_mem_nuclearOperators_of_absolutelySumming`.

## Formalization notes

* In `main.tex` (`\label{lemAlP1}`, lines 868–876 and proof lines 904–907), the bound
  `‖T ∘ ι‖₁ ≤ ‖T‖₂` is stated for an arbitrary positive Radon measure `μ ∈ ℳ(X)_+`, while the
  proof omits the factor `(∑ μ(X_r))^(1/2) ≤ μ(X)^(1/2)` at line 907. For `X = Unit`,
  `μ = 4 • Measure.dirac ()`, `H = ℂ`, and `T f = ∫ f dμ`, one has `‖T‖₂ = 2` and
  `‖T ∘ ι‖₁ = 4 > 2` (`lemAlP1_counterexample`). The sharp inequality is
  `‖T ∘ ι‖₁ ≤ √(μ(X)) * ‖T‖₂` (`lemAlP1_general`), which reduces to `‖T ∘ ι‖₁ ≤ ‖T‖₂` when
  `μ(X) ≤ 1` (`lemAlP1`).
* In `main.tex` (`\label{propAlP2}`, lines 923–939), Pietsch factorization through `C(X) → L²(X, μ)`
  with `T₂ : L²(X, μ) → W` implicitly assumes that `X ⊆ ball V*` is weak*-compact (weak*-closed)
  and `W` is complete (`CompleteSpace W`).
-/

public section

namespace Papers.arxiv_1811_01170

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal NNReal InnerProductSpace ComplexOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 3. Pietsch Factorization and Nuclear Composition (Section 2.5) -/

section PietschFactorization

private theorem hilbertBasis_hasSum_norm_sq_inner {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h1 : HasSum (fun i ↦ Complex.re (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) (Complex.re ⟪x, x⟫_ℂ) :=
    (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)).congr_fun fun _ ↦ rfl
  have hre : Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hre] at h1
  refine h1.congr_fun fun i ↦ ?_
  calc ‖⟪b i, x⟫_ℂ‖ ^ 2 = ‖⟪x, b i⟫_ℂ‖ ^ 2 := by rw [← inner_conj_symm x (b i), RCLike.norm_conj]
    _ = Complex.re (⟪x, b i⟫_ℂ * (starRingEnd ℂ) ⟪x, b i⟫_ℂ) := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = Complex.re (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) := by rw [inner_conj_symm]

private theorem isHilbertSchmidt_innerSL_smulRight {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : E) (y : H) :
    ((innerSL ℂ u).smulRight y).IsHilbertSchmidt ∧
      ((innerSL ℂ u).smulRight y).hilbertSchmidtNorm = ‖u‖ * ‖y‖ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ E
  let T := (innerSL ℂ u).smulRight y
  have hhas : HasSum (fun i ↦ ‖T (b i)‖ ^ 2) (‖u‖ ^ 2 * ‖y‖ ^ 2) := by
    have h0 := (hilbertBasis_hasSum_norm_sq_inner b u).mul_right (‖y‖ ^ 2)
    refine h0.congr_fun fun i ↦ ?_
    simp only [T, smulRight_apply, innerSL_apply_apply, norm_smul, mul_pow,
      ← inner_conj_symm u (b i), RCLike.norm_conj]
  have henergy : T.hilbertSchmidtEnergy b = ENNReal.ofReal (‖u‖ ^ 2 * ‖y‖ ^ 2) := by
    rw [T.hilbertSchmidtEnergy_def]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable, hhas.tsum_eq]
  refine ⟨(T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).2
      (henergy ▸ ENNReal.ofReal_ne_top),
    ?_⟩
  rw [T.hilbertSchmidtNorm_eq_sqrt b, henergy, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg y)]

private theorem isHilbertSchmidt_add' {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : E →L[ℂ] H} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S + T).IsHilbertSchmidt ∧
      (S + T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ E
  have hSe := hS.hilbertSchmidtEnergy_ne_top b
  have hTe := hT.hilbertSchmidtEnergy_ne_top b
  have hrpow := ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le S T b
  have hfin : (S + T).hilbertSchmidtEnergy b ≠ ∞ := by
    have hlt : ((S + T).hilbertSchmidtEnergy b) ^ (1 / 2 : ℝ) < ∞ :=
      hrpow.trans_lt (ENNReal.add_lt_top.2
        ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hSe,
         ENNReal.rpow_lt_top_of_nonneg (by positivity) hTe⟩)
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ∞ hlt
  exact ⟨(ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).2 hfin,
    ContinuousLinearMap.hilbertSchmidtNorm_add_le S T b hSe⟩

private theorem isHilbertSchmidt_sub' {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : E →L[ℂ] H} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S - T).IsHilbertSchmidt ∧
      (S - T).hilbertSchmidtNorm ≤ S.hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ E
  have hneg : (-T).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b]
    simpa [ContinuousLinearMap.hilbertSchmidtEnergy_def] using hT.hilbertSchmidtEnergy_ne_top b
  have hneg_norm : (-T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
    simp [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have ⟨h1, h2⟩ := isHilbertSchmidt_add' hS hneg
  rw [← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2.trans_eq (by rw [hneg_norm])⟩

private theorem isHilbertSchmidt_finset_sum {E H ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset ι) (f : ι → E →L[ℂ] H) (hf : ∀ i ∈ s, (f i).IsHilbertSchmidt) :
    (∑ i ∈ s, f i).IsHilbertSchmidt ∧
      (∑ i ∈ s, f i).hilbertSchmidtNorm ≤ ∑ i ∈ s, (f i).hilbertSchmidtNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.isHilbertSchmidt_zero]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hrest := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ⟨hadd, hnorm⟩ := isHilbertSchmidt_add' hfa hrest.1
    exact ⟨hadd, hnorm.trans (by gcongr; exact hrest.2)⟩

private theorem sum_norm_sq_orthonormal_le_sq_hilbertSchmidtNorm
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : E →L[ℂ] H} (hT : T.IsHilbertSchmidt)
    {α : Type*} [Fintype α] {u : α → E} (hu : Orthonormal ℂ u) :
    ∑ i : α, ‖T (u i)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨ι, h, -⟩ := exists_hilbertBasis ℂ H
  have hterm (i : α) : HasSum (fun j : ι ↦ ‖⟪u i, ContinuousLinearMap.adjoint T (h j)⟫_ℂ‖ ^ 2)
      (‖T (u i)‖ ^ 2) := by
    refine (hilbertBasis_hasSum_norm_sq_inner h (T (u i))).congr_fun fun j ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right T (u i) (h j),
      ← inner_conj_symm (h j) (T (u i)), RCLike.norm_conj]
  have hsum : HasSum (fun j : ι ↦ ∑ i : α, ‖⟪u i, ContinuousLinearMap.adjoint T (h j)⟫_ℂ‖ ^ 2)
      (∑ i : α, ‖T (u i)‖ ^ 2) := hasSum_sum fun i _ ↦ hterm i
  have hBessel (j : ι) :
      ∑ i : α, ‖⟪u i, ContinuousLinearMap.adjoint T (h j)⟫_ℂ‖ ^ 2 ≤
        ‖ContinuousLinearMap.adjoint T (h j)‖ ^ 2 :=
    hu.sum_inner_products_le (ContinuousLinearMap.adjoint T (h j))
  have hadj : (ContinuousLinearMap.adjoint T).IsHilbertSchmidt := hT.adjoint
  have htsum_adj : HasSum (fun j : ι ↦ ‖ContinuousLinearMap.adjoint T (h j)‖ ^ 2)
      (T.hilbertSchmidtNorm ^ 2) := by
    rw [← T.hilbertSchmidtNorm_adjoint]
    simpa only [← hadj.tsum_norm_sq_apply h] using (hadj.summable_norm_sq_apply h).hasSum
  exact hasSum_le hBessel hsum htsum_adj

private theorem stepRank_isHilbertSchmidt
    {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X)
    {m : ℕ} (ζ : Fin m → H) (s : Fin m → Lp.simpleFunc ℂ 2 μ) :
    (∑ r : Fin m, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)).IsHilbertSchmidt :=
  (isHilbertSchmidt_finset_sum Finset.univ _ fun _ _ ↦
    (isHilbertSchmidt_innerSL_smulRight _ _).1).1

/-- General finite-measure nuclearity bound: if `T = ∑ r, ζ r ⊙ \overline{η r}` is a
finite-rank operator `L²(X, μ) → H` given by `μ`-step functions `η r` and vectors `ζ r ∈ H`, then
`T ∘ ι : C(X) → H` is nuclear with `‖T ∘ ι‖₁ ≤ √(μ(X)) * ‖T‖₂`. -/
theorem lemAlP1_general
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ]
    {m : ℕ} (ζ : Fin m → H) (s : Fin m → Lp.simpleFunc ℂ 2 μ) :
    let T : Lp ℂ 2 μ →L[ℂ] H := ∑ r : Fin m, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)
    TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp (ContinuousMap.toLp 2 μ ℂ)) ≤
      ENNReal.ofReal (√(μ.real Set.univ) * T.hilbertSchmidtNorm) := by
  intro T
  let ι : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let g (r : Fin m) : MeasureTheory.SimpleFunc X ℂ := Lp.simpleFunc.toSimpleFunc (s r)
  let κ := (r : Fin m) → (g r).range
  let A (c : κ) : Set X := ⋂ r : Fin m, g r ⁻¹' {(c r : ℂ)}
  have hA_meas (c : κ) : MeasurableSet (A c) :=
    MeasurableSet.iInter fun r ↦ (g r).measurableSet_fiber _
  have hA_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (A c₁) (A c₂)) := fun c₁ c₂ hne ↦ by
    obtain ⟨r, hr⟩ : ∃ r, c₁ r ≠ c₂ r := by
      by_contra h; push Not at h; exact hne (funext h)
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hr (Subtype.ext ?_)
    have h1 := (Set.mem_iInter.1 hx₁ r : g r x = (c₁ r : ℂ))
    have h2 := (Set.mem_iInter.1 hx₂ r : g r x = (c₂ r : ℂ))
    exact h1.symm.trans h2
  have hA_union : (⋃ c : κ, A c) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.2 ⟨fun r ↦ ⟨g r x, (g r).mem_range_self x⟩, Set.mem_iInter.2 fun _ ↦ rfl⟩
  let χ (c : κ) : Lp ℂ 2 μ :=
    (memLp_indicator_const 2 (hA_meas c).nullMeasurableSet (1 : ℂ)
      (Or.inr (measure_ne_top μ _))).toLp ((A c).indicator fun _ ↦ (1 : ℂ))
  have hχ_ae (c : κ) : (χ c : X → ℂ) =ᵐ[μ] (A c).indicator fun _ ↦ (1 : ℂ) :=
    MemLp.coeFn_toLp _
  have hχ_inner (c₁ c₂ : κ) :
      ⟪χ c₁, χ c₂⟫_ℂ = if c₁ = c₂ then (μ.real (A c₁) : ℂ) else 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(χ c₁ : X → ℂ) x, (χ c₂ : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        fun x ↦ if c₁ = c₂ then (A c₁).indicator (fun _ ↦ (1 : ℂ)) x else 0 := by
      filter_upwards [hχ_ae c₁, hχ_ae c₂] with x h1 h2
      rw [h1, h2, RCLike.inner_apply']
      by_cases heq : c₁ = c₂
      · subst heq; by_cases hx : x ∈ A c₁ <;> simp [hx]
      · simp only [heq, ↓reduceIte]
        by_cases hx₁ : x ∈ A c₁
        · have hx₂ : x ∉ A c₂ := fun hmem ↦ (Set.disjoint_left.1 (hA_disj heq) hx₁ hmem)
          simp [hx₁, hx₂]
        · simp [hx₁]
    rw [integral_congr_ae hae]
    by_cases heq : c₁ = c₂
    · subst heq
      simp [integral_indicator (hA_meas c₁), RCLike.real_smul_eq_coe_mul, measureReal_def]
    · simp [heq]
  have hs_decomp (r : Fin m) (f : Lp ℂ 2 μ) :
      ⟪(s r : Lp ℂ 2 μ), f⟫_ℂ = ∑ c : κ, star (c r : ℂ) * ⟪χ c, f⟫_ℂ := by
    have hsf : (fun x ↦ ⟪(s r : Lp ℂ 2 μ) x, f x⟫_ℂ) =ᵐ[μ]
        fun x ↦ ∑ c : κ, star (c r : ℂ) * ⟪(χ c : X → ℂ) x, f x⟫_ℂ := by
      have hae_s : (s r : X → ℂ) =ᵐ[μ] g r := (Lp.simpleFunc.toSimpleFunc_eq_toFun (s r)).symm
      have hae_χ : ∀ᵐ x ∂μ, ∀ c : κ, (χ c : X → ℂ) x = (A c).indicator (fun _ ↦ (1 : ℂ)) x :=
        ae_all_iff.2 hχ_ae
      filter_upwards [hae_s, hae_χ] with x hxs hxχ
      obtain ⟨c₀, hc₀⟩ := Set.mem_iUnion.1 (hA_union.symm ▸ Set.mem_univ x)
      have hother (c : κ) : (c = c₀) ↔ x ∈ A c := ⟨fun h ↦ h ▸ hc₀, fun h ↦ by
        by_contra hne; exact Set.disjoint_left.1 (hA_disj hne) h hc₀⟩
      rw [RCLike.inner_apply', hxs, show g r x = (c₀ r : ℂ) from Set.mem_iInter.1 hc₀ r,
        Finset.sum_eq_single c₀ (fun c _ hne ↦ by
          have hn : x ∉ A c := mt (hother c).2 hne
          simp [hxχ c, hn]) (fun h ↦ absurd (Finset.mem_univ c₀) h),
        RCLike.inner_apply', hxχ c₀, Set.indicator_of_mem hc₀, starRingEnd_apply]
      simp [mul_comm]
    have hint (c : κ) : Integrable (fun x ↦ star (c r : ℂ) * ⟪(χ c : X → ℂ) x, f x⟫_ℂ) μ :=
      ((L2.integrable_inner (χ c) f).const_mul (star (c r : ℂ)))
    rw [L2.inner_def, integral_congr_ae hsf, integral_finsetSum _ fun c _ ↦ hint c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, L2.inner_def]
  let v (c : κ) : H := ∑ r : Fin m, star (c r : ℂ) • ζ r
  have hT_decomp (f : Lp ℂ 2 μ) : T f = ∑ c : κ, ⟪χ c, f⟫_ℂ • v c := by
    simp only [T, sum_apply, smulRight_apply, innerSL_apply_apply, hs_decomp, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [v, Finset.smul_sum, smul_smul, mul_comm]
  let φ (c : κ) : StrongDual ℂ C(X, ℂ) := LinearMap.mkContinuous
    { toFun w := ∫ x in A c, w x ∂μ
      map_add' w₁ w₂ := by
        simpa [Pi.add_apply] using integral_add
          w₁.continuous.integrable_of_compactSpace.integrableOn
          w₂.continuous.integrable_of_compactSpace.integrableOn
      map_smul' a w := by
        simpa [Pi.smul_apply] using integral_smul a (w : X → ℂ) (μ := μ.restrict (A c)) }
    (μ.real (A c)) fun w ↦ by
      calc ‖∫ x in A c, w x ∂μ‖ ≤ ∫ x in A c, ‖w x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in A c, ‖w‖ ∂μ :=
            setIntegral_mono_on (w.continuous.integrable_of_compactSpace.norm.integrableOn)
              (integrable_const _).integrableOn (hA_meas c) fun x _ ↦ w.norm_coe_le_norm x
        _ = μ.real (A c) * ‖w‖ := by simp [smul_eq_mul]
  have hφ_apply (c : κ) (w : C(X, ℂ)) : φ c w = ⟪χ c, ι w⟫_ℂ := by
    change ∫ x in A c, w x ∂μ = ⟪χ c, ι w⟫_ℂ
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(χ c : X → ℂ) x, (ι w : X → ℂ) x⟫_ℂ) =ᵐ[μ]
        (A c).indicator (fun x ↦ w x) := by
      filter_upwards [hχ_ae c, ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) μ w (p := 2)]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply']
      by_cases hx : x ∈ A c <;> simp [hx]
    rw [integral_congr_ae hae, integral_indicator (hA_meas c)]
  have hφ_norm (c : κ) : ‖φ c‖ ≤ μ.real (A c) :=
    LinearMap.mkContinuous_norm_le _ measureReal_nonneg _
  have h_gauge_le : TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp ι) ≤
      ∑ c : κ, ‖φ c‖ₑ * ‖v c‖ₑ := by
    refine (TauCeti.nuclearGauge_le_tsum_of_hasSum (T := T.comp ι) (f := φ) (y := v) fun w ↦ ?_
      ).trans_eq (tsum_fintype _)
    rw [ContinuousLinearMap.comp_apply, hT_decomp (ι w)]
    simp_rw [← hφ_apply _ w]
    exact hasSum_fintype _
  let κPos := {c : κ // 0 < μ.real (A c)}
  let e (c : κPos) : Lp ℂ 2 μ := ((√(μ.real (A c.1)))⁻¹ : ℂ) • χ c.1
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro c₁ c₂
    simp only [e, inner_smul_left, inner_smul_right, hχ_inner c₁.1 c₂.1]
    by_cases h : c₁ = c₂
    · subst h; simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
      have hpos : 0 < μ.real (A c₁.1) := c₁.2
      norm_cast
      rw [← mul_assoc]
      field_simp [Real.sqrt_ne_zero'.2 hpos]
      exact (Real.sq_sqrt hpos.le).symm
    · have hne : c₁.1 ≠ c₂.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, hne]
  have hTe (c : κPos) : ‖T (e c)‖ = √(μ.real (A c.1)) * ‖v c.1‖ := by
    have hTe_eq : T (e c) = (√(μ.real (A c.1)) : ℂ) • v c.1 := by
      rw [hT_decomp, Finset.sum_eq_single c.1 (fun c' _ hne ↦ by
        simp [e, inner_smul_right, hχ_inner c' c.1, hne]) (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      simp only [e, inner_smul_right, hχ_inner c.1 c.1, ↓reduceIte]
      congr 1
      norm_cast
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [hTe_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_meas : ∑ c : κPos, μ.real (A c.1) ≤ μ.real Set.univ := by
    have hle : ∑ c : κPos, μ.real (A c.1) ≤ ∑ c : κ, μ.real (A c) := by
      rw [← Finset.sum_image (f := fun c : κ ↦ μ.real (A c))
        (g := Subtype.val) (s := Finset.univ) (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    have hunion : ∑ c : κ, μ (A c) = μ Set.univ := by
      rw [← measure_biUnion_finset (fun c₁ _ c₂ _ h ↦ hA_disj h) (fun c _ ↦ hA_meas c)]
      simp [hA_union]
    have hreal : ∑ c : κ, μ.real (A c) = μ.real Set.univ := by
      simp only [measureReal_def, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), hunion]
    exact hle.trans_eq hreal
  have hHS_sub : ∑ c : κPos, ‖T (e c)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 :=
    sum_norm_sq_orthonormal_le_sq_hilbertSchmidtNorm (stepRank_isHilbertSchmidt μ ζ s) he_ortho
  have hCS_sq : (∑ c : κPos, μ.real (A c.1) * ‖v c.1‖) ^ 2 ≤
      μ.real Set.univ * T.hilbertSchmidtNorm ^ 2 := by
    have hrew : ∑ c : κPos, μ.real (A c.1) * ‖v c.1‖ =
        ∑ c : κPos, √(μ.real (A c.1)) * (√(μ.real (A c.1)) * ‖v c.1‖) :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
    rw [hrew]
    calc (∑ c : κPos, √(μ.real (A c.1)) * (√(μ.real (A c.1)) * ‖v c.1‖)) ^ 2
        ≤ (∑ c : κPos, (√(μ.real (A c.1))) ^ 2) *
            (∑ c : κPos, (√(μ.real (A c.1)) * ‖v c.1‖) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ c : κPos, μ.real (A c.1)) * (∑ c : κPos, ‖T (e c)‖ ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt measureReal_nonneg
          · exact Finset.sum_congr rfl fun c _ ↦ by rw [hTe]
      _ ≤ μ.real Set.univ * T.hilbertSchmidtNorm ^ 2 :=
          mul_le_mul hsum_meas hHS_sub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) measureReal_nonneg
  have hCS : ∑ c : κ, μ.real (A c) * ‖v c‖ ≤ √(μ.real Set.univ) * T.hilbertSchmidtNorm := by
    have hsplit : ∑ c : κ, μ.real (A c) * ‖v c‖ = ∑ c : κPos, μ.real (A c.1) * ‖v c.1‖ := by
      rw [← Finset.sum_image (f := fun c : κ ↦ μ.real (A c) * ‖v c‖)
        (g := Subtype.val) (s := Finset.univ) (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
      have hle0 : μ.real (A c) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hc (Finset.mem_image.2 ⟨⟨c, hgt⟩, Finset.mem_univ _, rfl⟩)
      rw [le_antisymm hle0 measureReal_nonneg, zero_mul]
    rw [hsplit]
    calc ∑ c : κPos, μ.real (A c.1) * ‖v c.1‖
        = √((∑ c : κPos, μ.real (A c.1) * ‖v c.1‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg measureReal_nonneg (norm_nonneg _))).symm
      _ ≤ √(μ.real Set.univ * T.hilbertSchmidtNorm ^ 2) := Real.sqrt_le_sqrt hCS_sq
      _ = √(μ.real Set.univ) * T.hilbertSchmidtNorm := by
          rw [Real.sqrt_mul measureReal_nonneg,
            Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T)]
  calc TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp ι)
      ≤ ∑ c : κ, ‖φ c‖ₑ * ‖v c‖ₑ := h_gauge_le
    _ ≤ ∑ c : κ, ENNReal.ofReal (μ.real (A c) * ‖v c‖) := Finset.sum_le_sum fun c _ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφ_norm c) (norm_nonneg _))
    _ = ENNReal.ofReal (∑ c : κ, μ.real (A c) * ‖v c‖) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)).symm
    _ ≤ ENNReal.ofReal (√(μ.real Set.univ) * T.hilbertSchmidtNorm) :=
        ENNReal.ofReal_le_ofReal hCS

/-- Unit-mass nuclearity bound: under the standing hypothesis `μ(X) ≤ 1`,
`‖T ∘ ι‖₁ ≤ ‖T‖₂` for any step-function finite-rank operator `T : L²(X, μ) →L[ℂ] H`. -/
theorem lemAlP1
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    {m : ℕ} (ζ : Fin m → H) (s : Fin m → Lp.simpleFunc ℂ 2 μ) :
    let T : Lp ℂ 2 μ →L[ℂ] H := ∑ r : Fin m, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)
    TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp (ContinuousMap.toLp 2 μ ℂ)) ≤
      ENNReal.ofReal T.hilbertSchmidtNorm := by
  intro T
  refine (lemAlP1_general μ ζ s).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : √(μ.real Set.univ) ≤ 1 := Real.sqrt_le_one.2 hμ
  exact mul_le_of_le_one_left (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T) hsq

/-- Counterexample showing the necessity of `μ(X) ≤ 1`: when `μ(X) > 1`, the unnormalized bound
`‖T ∘ ι‖₁ ≤ ‖T‖₂` fails. For `X = Unit`, `μ = 4 • δ_{()}`, `H = ℂ`, and `T f = ∫ f dμ`, we have
`‖T‖₂ = 2` while `‖T ∘ ι‖₁ ≥ ‖T ∘ ι‖ = 4 > 2`. -/
theorem lemAlP1_counterexample :
    let μ : Measure Unit := (4 : ℝ≥0∞) • Measure.dirac ()
    let _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let s₀ : Lp.simpleFunc ℂ 2 μ :=
      Lp.simpleFunc.indicatorConst 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)
    let ζ : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
    let s : Fin 1 → Lp.simpleFunc ℂ 2 μ := fun _ ↦ s₀
    let T : Lp ℂ 2 μ →L[ℂ] ℂ := ∑ r : Fin 1, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)
    ENNReal.ofReal T.hilbertSchmidtNorm <
      TauCeti.nuclearGauge ℂ C(Unit, ℂ) ℂ (T.comp (ContinuousMap.toLp 2 μ ℂ)) := by
  intro μ _ s₀ ζ s T
  have hμ_univ : μ.real Set.univ = 4 := by simp [μ, measureReal_def]
  have hs₀_coe : (s₀ : Lp ℂ 2 μ) =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) :=
    Lp.simpleFunc.coe_indicatorConst _ _ _
  have hs₀_ae : (s₀ : Unit → ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    have hae := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ))
    rw [← hs₀_coe] at hae
    exact hae.mono fun x hx ↦ by simp [hx]
  have hs₀_norm : ‖(s₀ : Lp ℂ 2 μ)‖ = 2 := by
    rw [hs₀_coe, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, hμ_univ]
    norm_num
  have hT_eq : T = (innerSL ℂ (s₀ : Lp ℂ 2 μ)).smulRight (1 : ℂ) := by
    simp [T, ζ, s]
  have hHS : T.hilbertSchmidtNorm = 2 := by
    rw [hT_eq, (isHilbertSchmidt_innerSL_smulRight _ _).2, hs₀_norm, norm_one, mul_one]
  let ι : C(Unit, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have h_op : 4 ≤ ‖T.comp ι‖ := by
    let g : C(Unit, ℂ) := 1
    have hg_norm : ‖g‖ = 1 := by simp [g]
    have hval : T (ι g) = 4 := by
      rw [hT_eq, smulRight_apply, innerSL_apply_apply, L2.inner_def]
      have hg_ae : (ι g : Unit → ℂ) =ᵐ[μ] g := ContinuousMap.coeFn_toLp μ g
      have hae : (fun x : Unit ↦ ⟪(s₀ : Unit → ℂ) x, (ι g : Unit → ℂ) x⟫_ℂ)
          =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [hs₀_ae, hg_ae] with x h1 h2
        simp [h1, h2, g]
      rw [integral_congr_ae hae, integral_const, RCLike.real_smul_eq_coe_mul, mul_one, hμ_univ]
      norm_num
    have hle := (T.comp ι).le_opNorm g
    rw [ContinuousLinearMap.comp_apply, hval, hg_norm, mul_one] at hle
    simpa using hle
  have h_op_enorm : ENNReal.ofReal 4 ≤ ‖T.comp ι‖ₑ := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h_op
  calc ENNReal.ofReal T.hilbertSchmidtNorm = ENNReal.ofReal 2 := by rw [hHS]
    _ < ENNReal.ofReal 4 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    _ ≤ ‖T.comp (ContinuousMap.toLp 2 μ ℂ)‖ₑ := h_op_enorm
    _ ≤ TauCeti.nuclearGauge ℂ C(Unit, ℂ) ℂ (T.comp (ContinuousMap.toLp 2 μ ℂ)) :=
        (TauCeti.nuclearGauge ℂ C(Unit, ℂ) ℂ).enorm_le _

private theorem exists_stepRank_approx_of_isHilbertSchmidt
    {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X)
    {T : Lp ℂ 2 μ →L[ℂ] H} (hT : T.IsHilbertSchmidt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ζ : Fin m → H) (s : Fin m → Lp.simpleFunc ℂ 2 μ),
      (T - ∑ r : Fin m, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)).hilbertSchmidtNorm < ε := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have hsum := hT.summable_norm_sq_apply b
  have htend : Tendsto (fun F : Finset ι ↦ ∑ k ∈ F, ‖T (b k)‖ ^ 2) atTop
      (𝓝 (∑' k, ‖T (b k)‖ ^ 2)) := hsum.hasSum
  obtain ⟨F, hF⟩ := (htend.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < (ε / 2) ^ 2))).exists
  let T_F : Lp ℂ 2 μ →L[ℂ] H := ∑ k ∈ F, (innerSL ℂ (b k)).smulRight (T (b k))
  have hT_F_HS : T_F.IsHilbertSchmidt :=
    (isHilbertSchmidt_finset_sum F _ fun k _ ↦ (isHilbertSchmidt_innerSL_smulRight _ _).1).1
  have hdiff1_sq : (T - T_F).hilbertSchmidtNorm ^ 2 < (ε / 2) ^ 2 := by
    have hdiff_HS := (isHilbertSchmidt_sub' hT hT_F_HS).1
    rw [← hdiff_HS.tsum_norm_sq_apply b]
    have hval (k : ι) : (T - T_F) (b k) = if k ∈ F then 0 else T (b k) := by
      simp only [T_F, sub_apply, sum_apply, smulRight_apply, innerSL_apply_apply]
      by_cases hk : k ∈ F
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hk h), Finset.sum_eq_single k (fun j _ hne ↦ by
          simp [b.orthonormal.2 hne]) (fun h ↦ absurd hk h)]
        simp [b.orthonormal.1 k]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk), Finset.sum_eq_zero fun j hj ↦ by
          have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
          simp [b.orthonormal.2 hne], sub_zero]
    have htsum_eq : (∑' k, ‖(T - T_F) (b k)‖ ^ 2) =
        (∑' k, ‖T (b k)‖ ^ 2) - ∑ k ∈ F, ‖T (b k)‖ ^ 2 := by
      have h1 : HasSum (fun k ↦ if k ∈ F then ‖T (b k)‖ ^ 2 else 0) (∑ k ∈ F, ‖T (b k)‖ ^ 2) := by
        refine (hasSum_sum fun j _ ↦ hasSum_ite_eq j (‖T (b j)‖ ^ 2)).congr_fun fun k ↦ ?_
        by_cases hk : k ∈ F <;> simp [hk]
      have h2 : HasSum (fun k ↦ ‖(T - T_F) (b k)‖ ^ 2)
          ((∑' k, ‖T (b k)‖ ^ 2) - ∑ k ∈ F, ‖T (b k)‖ ^ 2) := by
        have hadd := hsum.hasSum.sub h1
        refine hadd.congr_fun fun k ↦ ?_
        by_cases hk : k ∈ F <;> simp [hval k, hk]
      exact h2.tsum_eq
    rw [htsum_eq]
    have hdist : |∑ k ∈ F, ‖T (b k)‖ ^ 2 - ∑' k, ‖T (b k)‖ ^ 2| < (ε / 2) ^ 2 := by
      simpa [Real.dist_eq] using hF
    linarith [abs_lt.1 hdist]
  have hdiff1 : (T - T_F).hilbertSchmidtNorm < ε / 2 := by
    rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _),
      ← Real.sqrt_sq (half_pos hε).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff1_sq
  let eF := F.equivFin
  let k₀ : Fin F.card → ι := fun r ↦ (eF.symm r).1
  let δ : Fin F.card → ℝ := fun r ↦ (ε / 2) / ((F.card : ℝ) * (‖T (b (k₀ r))‖ + 1) + 1)
  have hδ (r : Fin F.card) : 0 < δ r := by positivity
  have happrox (r : Fin F.card) : ∃ s_r : Lp.simpleFunc ℂ 2 μ,
      ‖b (k₀ r) - (s_r : Lp ℂ 2 μ)‖ < δ r := by
    have hmem : MemLp (b (k₀ r) : X → ℂ) 2 μ := Lp.memLp (b (k₀ r))
    obtain ⟨g_r, hg_norm, hg_mem⟩ :=
      hmem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 (hδ r)).ne'
    refine ⟨SimpleFunc.toLp g_r hg_mem, ?_⟩
    have hsub : ((b (k₀ r) - (SimpleFunc.toLp g_r hg_mem : Lp ℂ 2 μ) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        (b (k₀ r) : X → ℂ) - ⇑g_r := by
      filter_upwards [Lp.coeFn_sub (b (k₀ r)) (SimpleFunc.toLp g_r hg_mem : Lp ℂ 2 μ),
        Lp.simpleFunc.toSimpleFunc_eq_toFun (SimpleFunc.toLp g_r hg_mem),
        Lp.simpleFunc.toSimpleFunc_toLp g_r hg_mem] with x h1 h2 h3
      change ((b (k₀ r) - (SimpleFunc.toLp g_r hg_mem : Lp ℂ 2 μ) : Lp ℂ 2 μ) : X → ℂ) x =
        (b (k₀ r) : X → ℂ) x - g_r x
      rw [h1]; simp only [Pi.sub_apply] at *; rw [← h2, h3]
    rw [Lp.norm_def, eLpNorm_congr_ae hsub]
    exact ENNReal.toReal_lt_of_lt_ofReal hg_norm
  choose s hs_norm using happrox
  let ζ : Fin F.card → H := fun r ↦ T (b (k₀ r))
  let S : Lp ℂ 2 μ →L[ℂ] H := ∑ r : Fin F.card, (innerSL ℂ (s r : Lp ℂ 2 μ)).smulRight (ζ r)
  have hT_F_rew : T_F = ∑ r : Fin F.card, (innerSL ℂ (b (k₀ r))).smulRight (ζ r) :=
    (Finset.sum_coe_sort F fun k ↦ (innerSL ℂ (b k)).smulRight (T (b k))).symm.trans
      (Fintype.sum_equiv eF (fun i : F ↦ (innerSL ℂ (b i.1)).smulRight (T (b i.1)))
        (fun r ↦ (innerSL ℂ (b (k₀ r))).smulRight (ζ r))
        fun i ↦ by simp [k₀, ζ])
  have hdiff2 : (T_F - S).hilbertSchmidtNorm < ε / 2 := by
    have hsub_eq : T_F - S =
        ∑ r : Fin F.card, (innerSL ℂ (b (k₀ r) - (s r : Lp ℂ 2 μ))).smulRight (ζ r) := by
      rw [hT_F_rew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ext x; simp [smulRight_apply, sub_smul]
    rw [hsub_eq]
    calc (∑ r : Fin F.card, (innerSL ℂ (b (k₀ r) - (s r : Lp ℂ 2 μ))).smulRight (ζ r)
          ).hilbertSchmidtNorm
        ≤ ∑ r : Fin F.card,
            ((innerSL ℂ (b (k₀ r) - (s r : Lp ℂ 2 μ))).smulRight (ζ r)).hilbertSchmidtNorm :=
          (isHilbertSchmidt_finset_sum Finset.univ _ fun r _ ↦
            (isHilbertSchmidt_innerSL_smulRight _ _).1).2
      _ = ∑ r : Fin F.card, ‖b (k₀ r) - (s r : Lp ℂ 2 μ)‖ * ‖ζ r‖ :=
          Finset.sum_congr rfl fun r _ ↦ (isHilbertSchmidt_innerSL_smulRight _ _).2
      _ < ε / 2 := by
          by_cases hcard : F.card = 0
          · simp [hcard, half_pos hε]
          · have hpos : (0 : ℝ) < F.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard)
            have hterm (r : Fin F.card) : ‖b (k₀ r) - (s r : Lp ℂ 2 μ)‖ * ‖ζ r‖ <
                (ε / 2) / (F.card : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right (hs_norm r).le (norm_nonneg (ζ r))
              have h2 : δ r * ‖ζ r‖ < (ε / 2) / (F.card : ℝ) := by
                dsimp only [δ]
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) hpos]
                nlinarith [norm_nonneg (ζ r)]
              exact h1.trans_lt h2
            calc ∑ r : Fin F.card, ‖b (k₀ r) - (s r : Lp ℂ 2 μ)‖ * ‖ζ r‖
                < ∑ _ : Fin F.card, (ε / 2) / (F.card : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hcard⟩, Finset.mem_univ _⟩
                    fun r _ ↦ hterm r
              _ = ε / 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]; field_simp [hpos.ne']
  refine ⟨F.card, ζ, s, ?_⟩
  have hS_HS : S.IsHilbertSchmidt := stepRank_isHilbertSchmidt μ ζ s
  rw [show T - S = (T - T_F) + (T_F - S) by abel]
  have h1 := (isHilbertSchmidt_sub' hT hT_F_HS).1
  have h2 := (isHilbertSchmidt_sub' hT_F_HS hS_HS).1
  exact (isHilbertSchmidt_add' h1 h2).2.trans_lt (by linarith)

/-- Nuclearity of Hilbert–Schmidt operators precomposed with `C(X) → L²(X, μ)`: for every
`T ∈ B²(L²(X, μ), H)`, `T ∘ ι` is nuclear with `‖T ∘ ι‖₁ ≤ √(μ(X)) * ‖T‖₂`. -/
theorem nuclearGauge_comp_toLp_le_of_isHilbertSchmidt
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ]
    {T : Lp ℂ 2 μ →L[ℂ] H} (hT : T.IsHilbertSchmidt) :
    TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp (ContinuousMap.toLp 2 μ ℂ)) ≤
      ENNReal.ofReal (√(μ.real Set.univ) * T.hilbertSchmidtNorm) := by
  let ι : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  let M : ℝ := √(μ.real Set.univ) + 1
  have hM : 0 < M := by positivity
  let δ : ℕ → ℝ := fun n ↦ ((ε : ℝ) / (8 * M)) / (2 : ℝ) ^ n
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hseq (n : ℕ) := exists_stepRank_approx_of_isHilbertSchmidt μ hT (hδ n)
  choose m ζ s hS_approx using hseq
  let S (n : ℕ) : Lp ℂ 2 μ →L[ℂ] H :=
    ∑ r : Fin (m n), (innerSL ℂ (s n r : Lp ℂ 2 μ)).smulRight (ζ n r)
  have hS_HS (n : ℕ) : (S n).IsHilbertSchmidt := stepRank_isHilbertSchmidt μ (ζ n) (s n)
  have hD_step (n : ℕ) : ∃ (m' : ℕ) (ζ' : Fin m' → H) (s' : Fin m' → Lp.simpleFunc ℂ 2 μ),
      S (n + 1) - S n = ∑ r : Fin m', (innerSL ℂ (s' r : Lp ℂ 2 μ)).smulRight (ζ' r) := by
    refine ⟨m (n + 1) + m n, Fin.append (ζ (n + 1)) (fun r ↦ -ζ n r),
      Fin.append (s (n + 1)) (s n), ?_⟩
    rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp_rw [Fin.append_left]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.append_right, Fin.append_right]
    ext x; simp [smulRight_apply]
  have hS0_gauge : TauCeti.nuclearGauge ℂ C(X, ℂ) H ((S 0).comp ι) ≤
      ENNReal.ofReal (√(μ.real Set.univ) * (S 0).hilbertSchmidtNorm) :=
    lemAlP1_general μ (ζ 0) (s 0)
  have hD_gauge (n : ℕ) : TauCeti.nuclearGauge ℂ C(X, ℂ) H ((S (n + 1) - S n).comp ι) ≤
      ENNReal.ofReal (√(μ.real Set.univ) * (S (n + 1) - S n).hilbertSchmidtNorm) := by
    obtain ⟨m', ζ', s', hD_eq⟩ := hD_step n
    simpa only [← hD_eq] using lemAlP1_general μ ζ' s'
  have hS0_norm : (S 0).hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm + δ 0 := by
    rw [show S 0 = T - (T - S 0) by abel]
    exact (isHilbertSchmidt_sub' hT (isHilbertSchmidt_sub' hT (hS_HS 0)).1).2.trans
      (by gcongr; exact (hS_approx 0).le)
  have hD_norm (n : ℕ) : (S (n + 1) - S n).hilbertSchmidtNorm < 2 * δ n := by
    rw [show S (n + 1) - S n = (T - S n) - (T - S (n + 1)) by abel]
    have hle := (isHilbertSchmidt_sub' (isHilbertSchmidt_sub' hT (hS_HS n)).1
      (isHilbertSchmidt_sub' hT (hS_HS (n + 1))).1).2
    have hδ_next : δ (n + 1) ≤ δ n := by
      simp only [δ, pow_succ]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
    linarith [hS_approx n, hS_approx (n + 1)]
  let c0 : ℝ≥0∞ := ENNReal.ofReal (√(μ.real Set.univ) * (S 0).hilbertSchmidtNorm + (ε : ℝ) / 8)
  have hc0_pos : 0 < √(μ.real Set.univ) * (S 0).hilbertSchmidtNorm + (ε : ℝ) / 8 := by
    have := ContinuousLinearMap.hilbertSchmidtNorm_nonneg (S 0)
    nlinarith [Real.sqrt_nonneg (μ.real Set.univ), hε_pos]
  have hc0 : TauCeti.nuclearGauge ℂ C(X, ℂ) H ((S 0).comp ι) < c0 :=
    hS0_gauge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc0_pos).2 (by linarith))
  obtain ⟨u₀, hu₀_eq, hu₀_norm⟩ := TauCeti.exists_toContinuousLinearMap_eq_of_nuclearGauge_lt hc0
  let cn (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal
    (√(μ.real Set.univ) * (2 * δ n) + ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1))
  have hcn (n : ℕ) : TauCeti.nuclearGauge ℂ C(X, ℂ) H ((S (n + 1) - S n).comp ι) < cn n :=
    (hD_gauge n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by
      have := mul_le_mul_of_nonneg_left (hD_norm n).le (Real.sqrt_nonneg (μ.real Set.univ))
      linarith [show 0 < ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1) by positivity]))
  choose u hu_eq hu_norm using fun n ↦
    TauCeti.exists_toContinuousLinearMap_eq_of_nuclearGauge_lt (hcn n)
  have h_norm_un (n : ℕ) :
      ‖u n‖ ≤ √(μ.real Set.univ) * (2 * δ n) + ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1) := by
    have hlt := hu_norm n
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    exact hlt.le
  have hs1 : Summable fun n : ℕ ↦ √(μ.real Set.univ) * (2 * δ n) :=
    (summable_geometric_two.mul_left (2 * √(μ.real Set.univ) * ((ε : ℝ) / (8 * M)))).congr
      fun n ↦ by simp only [δ, div_eq_mul_inv, one_mul, inv_pow]; ring
  have hs2 : Summable fun n : ℕ ↦ ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1) :=
    (summable_geometric_two.mul_left ((ε : ℝ) / 16)).congr
      fun n ↦ by simp only [div_eq_mul_inv, pow_succ, one_mul, inv_pow]; ring
  have h_summ : Summable fun n : ℕ ↦
      √(μ.real Set.univ) * (2 * δ n) + ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1) := hs1.add hs2
  have hu_norm_summ : Summable fun n : ℕ ↦ ‖u n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_norm_un h_summ
  have hu_summ : Summable u := Summable.of_norm_bounded h_summ h_norm_un
  let u_tot := u₀ + ∑' n, u n
  have h_map : TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℂ C(X, ℂ) H u_tot =
      T.comp ι := by
    have h_tel : Tendsto (fun N ↦ (S 0).comp ι + ∑ n ∈ Finset.range N, (S (n + 1) - S n).comp ι)
        atTop (𝓝 (T.comp ι)) := by
      have h_eq (N : ℕ) : (S 0).comp ι + ∑ n ∈ Finset.range N, (S (n + 1) - S n).comp ι =
          (S N).comp ι := by
        induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ext x; simp [sub_eq_add_neg]
      simp_rw [h_eq]
      have h_tend_S : Tendsto (fun N ↦ S N) atTop (𝓝 T) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := δ) (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · obtain ⟨ι₀, b₀, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
          rw [norm_sub_rev]
          exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b₀
            ((isHilbertSchmidt_sub' hT (hS_HS N)).1.hilbertSchmidtEnergy_ne_top b₀)).trans
            (hS_approx N).le
        · exact ((summable_geometric_two.mul_left ((ε : ℝ) / (8 * M))).congr fun n ↦ by
            simp only [δ, div_eq_mul_inv, one_mul, inv_pow]).tendsto_atTop_zero
      exact (ContinuousLinearMap.precomp H ι).continuous.continuousAt.tendsto.comp h_tend_S
    have h_sum_L : HasSum (fun n ↦ (S (n + 1) - S n).comp ι)
        (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℂ C(X, ℂ) H (∑' n, u n)) :=
      (hu_summ.hasSum.mapL
        (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℂ C(X, ℂ) H)).congr_fun
        fun n ↦ (hu_eq n).symm
    have htot := tendsto_nhds_unique (h_sum_L.tendsto_sum_nat.const_add ((S 0).comp ι)) h_tel
    simpa only [u_tot, map_add, hu₀_eq] using htot
  have hu_tot_norm : ‖u_tot‖ ≤ √(μ.real Set.univ) * T.hilbertSchmidtNorm + ε := by
    have hsum_bd : ∑' n, ‖u n‖ ≤ √(μ.real Set.univ) * (2 * ((ε : ℝ) / (8 * M)) * 2) +
        ((ε : ℝ) / 8) * 1 := by
      have hgeom : (∑' x : ℕ, (2 ^ x : ℝ)⁻¹) = 2 := by
        simpa only [← one_div, ← one_div_pow] using tsum_geometric_two
      have h1 : ∑' n : ℕ, (√(μ.real Set.univ) * (2 * δ n) + ((ε : ℝ) / 8) / (2 : ℝ) ^ (n + 1)) =
          √(μ.real Set.univ) * (2 * ((ε : ℝ) / (8 * M)) * 2) + ((ε : ℝ) / 8) * 1 := by
        rw [hs1.tsum_add hs2]
        congr 1
        · simp only [δ, div_eq_mul_inv]
          rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, hgeom]; ring
        · simp only [div_eq_mul_inv, pow_succ]
          rw [tsum_mul_left, show (∑' x : ℕ, (2 ^ x * 2 : ℝ)⁻¹) = 1 from by
            simp_rw [mul_inv, tsum_mul_right, hgeom]; norm_num]
      exact (hu_norm_summ.tsum_le_tsum h_norm_un h_summ).trans_eq h1
    have hu₀_le : ‖u₀‖ ≤ √(μ.real Set.univ) * (S 0).hilbertSchmidtNorm + (ε : ℝ) / 8 := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hc0_pos] at hu₀_norm
      exact hu₀_norm.le
    calc ‖u_tot‖ ≤ ‖u₀‖ + ∑' n, ‖u n‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_tsum_le_tsum_norm hu_norm_summ)
      _ ≤ √(μ.real Set.univ) * (T.hilbertSchmidtNorm + δ 0) + (ε : ℝ) / 8 +
            (√(μ.real Set.univ) * (2 * ((ε : ℝ) / (8 * M)) * 2) + (ε : ℝ) / 8) :=
          add_le_add (hu₀_le.trans (by gcongr)) (hsum_bd.trans_eq (by ring))
      _ ≤ √(μ.real Set.univ) * T.hilbertSchmidtNorm + (ε : ℝ) := by
          have h1 : √(μ.real Set.univ) * δ 0 ≤ (ε : ℝ) / 8 := by
            simp only [δ, pow_zero, div_one]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            have hM_ge : √(μ.real Set.univ) ≤ M := by simp [M]
            nlinarith [Real.sqrt_nonneg (μ.real Set.univ)]
          have h2 : √(μ.real Set.univ) * (2 * ((ε : ℝ) / (8 * M)) * 2) ≤ 4 * ((ε : ℝ) / 8) := by
            have : √(μ.real Set.univ) * ((ε : ℝ) / (8 * M)) ≤ (ε : ℝ) / 8 := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              have hM_ge : √(μ.real Set.univ) ≤ M := by simp [M]
              nlinarith [Real.sqrt_nonneg (μ.real Set.univ)]
            linarith
          rw [mul_add]; linarith
  calc TauCeti.nuclearGauge ℂ C(X, ℂ) H (T.comp ι)
      = TauCeti.nuclearGauge ℂ C(X, ℂ) H
          (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap ℂ C(X, ℂ) H u_tot) := by
        rw [h_map]
    _ ≤ ‖u_tot‖ₑ := TauCeti.nuclearGauge_toContinuousLinearMap_le u_tot
    _ ≤ ENNReal.ofReal (√(μ.real Set.univ) * T.hilbertSchmidtNorm + ε) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hu_tot_norm
    _ ≤ ENNReal.ofReal (√(μ.real Set.univ) * T.hilbertSchmidtNorm) + (ε : ℝ≥0∞) :=
        ENNReal.ofReal_add_le.trans (by simp)

private theorem le_norm_on_dualBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Set (WeakDual ℂ V)} (hX_sub : X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (v : V) (f : X) : ‖(f : WeakDual ℂ V) v‖ ≤ ‖v‖ := by
  have hf : WeakDual.toStrongDual (f : WeakDual ℂ V) ∈ Metric.closedBall (0 : StrongDual ℂ V) 1 :=
    hX_sub f.2
  exact ((WeakDual.toStrongDual (f : WeakDual ℂ V)).le_opNorm v).trans <|
    mul_le_of_le_one_left (norm_nonneg v) (by simpa using hf)

private theorem weakLpNorm_one_le_of_essential
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Set (WeakDual ℂ V)} (hX_sub : X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hX_ne : X.Nonempty) (hX_ess : ∀ v : V, ‖v‖ = ⨆ f : X, ‖(f : WeakDual ℂ V) v‖)
    {ι : Type*} [Fintype ι] (y : ι → V) :
    TauCeti.weakLpNorm (𝕜 := ℂ) 1 y ≤ ⨆ f : X, ∑ i : ι, ‖(f : WeakDual ℂ V) (y i)‖ := by
  have : Nonempty X := hX_ne.to_subtype
  have hbdd : BddAbove (Set.range fun f : X ↦ ∑ i : ι, ‖(f : WeakDual ℂ V) (y i)‖) :=
    ⟨∑ i : ι, ‖y i‖, by
      rintro _ ⟨f, rfl⟩
      exact Finset.sum_le_sum fun i _ ↦ le_norm_on_dualBall hX_sub (y i) f⟩
  refine (TauCeti.weakLpNorm_le_iff_unitBall 1 y).2 fun g hg ↦ ?_
  let α : ι → ℂ := fun i ↦ if g (y i) = 0 then 1 else star (g (y i)) / (‖g (y i)‖ : ℂ)
  have hα_norm (i : ι) : ‖α i‖ = 1 := by
    by_cases h : g (y i) = 0
    · simp [α, h]
    · simp [α, h, norm_ne_zero_iff.2 h]
  have hα_mul (i : ι) : α i * g (y i) = (‖g (y i)‖ : ℂ) := by
    by_cases h : g (y i) = 0
    · simp [α, h]
    · simp only [α, h, ↓reduceIte, div_mul_eq_mul_div]
      have hsq : star (g (y i)) * g (y i) = ((‖g (y i)‖ ^ 2 : ℝ) : ℂ) := by
        simp [RCLike.conj_mul]
      rw [hsq]
      norm_cast
      rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  calc ∑ i : ι, ‖g (y i)‖
      = ‖∑ i : ι, (‖g (y i)‖ : ℂ)‖ := by
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ = ‖g (∑ i : ι, α i • y i)‖ := by
        simp_rw [← hα_mul, map_sum, map_smul, smul_eq_mul]
    _ ≤ ‖g‖ * ‖∑ i : ι, α i • y i‖ := g.le_opNorm _
    _ ≤ 1 * ‖∑ i : ι, α i • y i‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ = ‖∑ i : ι, α i • y i‖ := one_mul _
    _ = ⨆ f : X, ‖(f : WeakDual ℂ V) (∑ i : ι, α i • y i)‖ := hX_ess _
    _ ≤ ⨆ f : X, ∑ i : ι, ‖(f : WeakDual ℂ V) (y i)‖ := by
        refine ciSup_le fun f ↦ (le_ciSup hbdd f).trans' ?_
        rw [map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_smul, norm_smul, hα_norm i, one_mul]

private theorem exists_isProbabilityMeasure_on_essential
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [MeasurableSpace (WeakDual ℂ V)] [BorelSpace (WeakDual ℂ V)]
    {X : Set (WeakDual ℂ V)} [CompactSpace X]
    (hX_sub : X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hX_ne : X.Nonempty) (hX_ess : ∀ v : V, ‖v‖ = ⨆ f : X, ‖(f : WeakDual ℂ V) v‖)
    {T : V →L[ℂ] W} {C : ℝ} (hC : 0 ≤ C) (hT : T.summingENorm 1 ≤ ENNReal.ofReal C) :
    ∃ (μ : Measure X), IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ v : V, ‖T v‖ ≤ C * ∫ f : X, ‖(f : WeakDual ℂ V) v‖ ∂μ := by
  let evalNorm (v : V) : C(X, ℝ) :=
    ⟨fun f ↦ ‖(f : WeakDual ℂ V) v‖,
      ((WeakDual.eval_continuous v).comp continuous_subtype_val).norm⟩
  let g : V → C(X, ℝ) := fun v ↦ ‖T v‖ • 1 - C • evalNorm v
  let Φ : (V →₀ ℝ) →ₗ[ℝ] C(X, ℝ) := Finsupp.linearCombination ℝ g
  have hΦ (w : V →₀ ℝ) (f : X) : Φ w f =
      ∑ x ∈ w.support, w x * (‖T x‖ - C * ‖(f : WeakDual ℂ V) x‖) := by
    simp [Φ, g, evalNorm, Finsupp.linearCombination_apply, Finsupp.sum]
  have hdisj : Disjoint {h : C(X, ℝ) | ∃ δ > 0, ∀ f, δ ≤ h f} (Φ '' Set.Ici 0) := by
    rw [Set.disjoint_left]
    rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
    have hge (f : X) : δ ≤ ∑ x ∈ w.support, w x * (‖T x‖ - C * ‖(f : WeakDual ℂ V) x‖) :=
      (hhδ f).trans_eq (hΦ w f)
    have hw_nn : ∀ x, 0 ≤ w x := Finsupp.le_def.1 hw
    set s := w.support
    let y : s → V := fun x ↦ ((w x : ℝ) : ℂ) • (x : V)
    set A := ∑ x ∈ s, w x * ‖T x‖
    have hA : ‖WithLp.toLp 1 (fun i ↦ T (y i))‖ = A := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, y, map_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn _)]
      exact Finset.sum_coe_sort s fun x ↦ w x * ‖T x‖
    have hge' (f : X) : C * ∑ x : s, ‖(f : WeakDual ℂ V) (y x)‖ ≤ A - δ := by
      have hf := hge f
      have hrew : ∑ x ∈ s, w x * (‖T x‖ - C * ‖(f : WeakDual ℂ V) x‖) =
          A - C * ∑ x : s, ‖(f : WeakDual ℂ V) (y x)‖ := by
        simp only [A, y, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hw_nn _), mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm C]
        rw [Finset.sum_coe_sort s fun x ↦ w x * (C * ‖(f : WeakDual ℂ V) x‖)]
      linarith
    have : Nonempty X := hX_ne.to_subtype
    have hAδ : 0 ≤ A - δ := by
      obtain ⟨f₀⟩ := ‹Nonempty X›
      exact (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (hge' f₀)
    have hweak : C * TauCeti.weakLpNorm (𝕜 := ℂ) 1 y ≤ A - δ :=
      (mul_le_mul_of_nonneg_left (weakLpNorm_one_le_of_essential hX_sub hX_ne hX_ess y) hC).trans
        (by
          rcases hC.eq_or_lt with rfl | hCpos
          · simpa using hAδ
          · rw [← le_div_iff₀' hCpos]
            exact ciSup_le fun f ↦ (le_div_iff₀' hCpos).2 (hge' f))
    have hne : T.summingENorm 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    have hsum : A ≤ A - δ :=
      calc A ≤ (T.summingENorm 1).toReal * TauCeti.weakLpNorm (𝕜 := ℂ) 1 y :=
            hA ▸ ContinuousLinearMap.norm_toLp_le_toReal_summingENorm_mul hne y
        _ ≤ C * TauCeti.weakLpNorm (𝕜 := ℂ) 1 y :=
            mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hC hT) (apply_nonneg _ _)
        _ ≤ A - δ := hweak
    linarith
  obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
    ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
  have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
  have hL1 : L 1 < 0 := (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu
  have hLpos : ∀ h : C(X, ℝ), 0 ≤ h → L h ≤ 0 :=
    fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh
  obtain ⟨μ, hμ, hreg, hμL⟩ := (-L.toLinearMap).exists_isProbabilityMeasure_integral_eq_div
    (neg_pos.2 hL1) fun h hh ↦ neg_nonneg.2 (hLpos h hh)
  refine ⟨μ, hμ, hreg, fun v ↦ ?_⟩
  have hgx := LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
    (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single v 1) (Finsupp.single_nonneg.2 zero_le_one)
  have hLv : C * L (evalNorm v) ≤ ‖T v‖ * L 1 := by
    simpa [Φ, g, Finsupp.linearCombination_single, one_smul, map_sub, map_smul, smul_eq_mul,
      sub_nonneg] using hgx
  have hI : ∫ f : X, ‖(f : WeakDual ℂ V) v‖ ∂μ = L (evalNorm v) / L 1 := by
    simpa [evalNorm, neg_div_neg_eq] using hμL (evalNorm v)
  rw [hI, mul_div_assoc', le_div_iff_of_neg hL1]
  simpa only [mul_comm (L 1)] using hLv

private theorem pietschFactorization_of_compact_essential
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [MeasurableSpace (WeakDual ℂ V)] [BorelSpace (WeakDual ℂ V)]
    {X : Set (WeakDual ℂ V)} [CompactSpace X]
    (hX_sub : X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hX_ess : ∀ v : V, ‖v‖ = ⨆ f : X, ‖(f : WeakDual ℂ V) v‖)
    {T : V →L[ℂ] W} (hT : T ∈ TauCeti.absolutelySummingOperators ℂ 1 V W) :
    ∃ (μ : Measure X) (_ : IsFiniteMeasure μ) (_ : μ.Regular),
      μ.real Set.univ ≤ 1 ∧
      ∃ (T₁ : V →L[ℂ] C(X, ℂ)) (T₂ : Lp ℂ 2 μ →L[ℂ] W),
        ‖T₁‖ ≤ 1 ∧ (∀ v : V, ‖T₁ v‖ = ‖v‖) ∧
        ‖T₂‖ ≤ (T.summingENorm 1).toReal ∧
        T = T₂.comp ((ContinuousMap.toLp 2 μ ℂ).comp T₁) := by
  let T₁ : V →L[ℂ] C(X, ℂ) := LinearMap.mkContinuous
    { toFun v := ⟨fun f ↦ (f : WeakDual ℂ V) v,
        (WeakDual.eval_continuous v).comp continuous_subtype_val⟩
      map_add' u v := by ext f; simp
      map_smul' c v := by ext f; simp }
    1 fun v ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun f ↦ le_norm_on_dualBall hX_sub v f
  have hT₁_norm : ‖T₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hT₁_iso (v : V) : ‖T₁ v‖ = ‖v‖ := by
    refine le_antisymm ?_ ?_
    · calc ‖T₁ v‖ ≤ ‖T₁‖ * ‖v‖ := T₁.le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hT₁_norm (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    · by_cases hX_ne : X.Nonempty
      · have : Nonempty X := hX_ne.to_subtype
        rw [hX_ess v]
        exact ciSup_le fun f ↦ (T₁ v).norm_coe_le_norm f
      · rw [Set.not_nonempty_iff_eq_empty] at hX_ne
        have hv0 : ‖v‖ = 0 := by simpa [hX_ne] using hX_ess v
        rw [hv0]; exact norm_nonneg _
  have hC : 0 ≤ (T.summingENorm 1).toReal := ENNReal.toReal_nonneg
  by_cases hX_ne : X.Nonempty
  · have hT_le : T.summingENorm 1 ≤ ENNReal.ofReal (T.summingENorm 1).toReal := by
      rw [ENNReal.ofReal_toReal ((TauCeti.mem_absolutelySummingOperators.1 hT).ne)]
    obtain ⟨μ, hprob, hreg, hdom⟩ :=
      exists_isProbabilityMeasure_on_essential hX_sub hX_ne hX_ess hC hT_le
    let ι : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
    let j : V →L[ℂ] Lp ℂ 2 μ := ι.comp T₁
    have hdom_L2 (v : V) : ‖T v‖ ≤ (T.summingENorm 1).toReal * ‖j v‖ := by
      refine (hdom v).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hcont : AEStronglyMeasurable (T₁ v : X → ℂ) μ :=
        (T₁ v).continuous.aestronglyMeasurable
      have hint_eq : ∫ f : X, ‖(f : WeakDual ℂ V) v‖ ∂μ =
          (eLpNorm (T₁ v : X → ℂ) 1 μ).toReal := by
        have h_eq : ENNReal.ofReal (∫ f : X, ‖(f : WeakDual ℂ V) v‖ ∂μ) =
            eLpNorm (T₁ v : X → ℂ) 1 μ := by
          change ENNReal.ofReal (∫ x : X, ‖(T₁ v) x‖ ∂μ) = _
          rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_norm_eq_lintegral_eNorm
            ((T₁ v).continuous.integrable_of_compactSpace)]
          exact hcont
        rw [← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hLp_le : eLpNorm (T₁ v : X → ℂ) 1 μ ≤ eLpNorm (T₁ v : X → ℂ) 2 μ := by
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
          (by norm_num) hcont
        simpa [measure_univ] using h1
      have hmemLp : MemLp (T₁ v : X → ℂ) 2 μ :=
        MemLp.of_bound hcont ‖T₁ v‖ (ae_of_all _ fun x ↦ (T₁ v).norm_coe_le_norm x)
      rw [hint_eq]
      refine (ENNReal.toReal_mono hmemLp.eLpNorm_lt_top.ne hLp_le).trans_eq ?_
      rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) μ (T₁ v) (p := 2)).symm]
      exact (Lp.norm_def (j v)).symm
    let K := (LinearMap.range (j : V →ₗ[ℂ] Lp ℂ 2 μ)).topologicalClosure
    obtain ⟨S, hS_norm, hTS⟩ :=
      (ContinuousLinearMap.exists_eq_comp_codRestrict_topologicalClosure_iff hC).2 hdom_L2
    let T₂ : Lp ℂ 2 μ →L[ℂ] W := S.comp K.orthogonalProjectionOnto
    have hT₂_norm : ‖T₂‖ ≤ (T.summingENorm 1).toReal :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul_of_nonneg_left K.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
          ((mul_one _).trans_le hS_norm)
    have hT_fac : T = T₂.comp j := by
      ext v
      have hv_mem : j v ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ v)
      calc T v = S (j.codRestrict K (fun w ↦ Submodule.le_topologicalClosure _
            (LinearMap.mem_range_self _ w)) v) := congrArg (fun f ↦ f v) hTS
        _ = S (K.orthogonalProjectionOnto (j v)) := by
            congr 1; exact Subtype.ext (K.starProjection_eq_self_iff.2 hv_mem).symm
        _ = T₂ (j v) := rfl
    refine ⟨μ, inferInstance, hreg, by simp, T₁, T₂, hT₁_norm, hT₁_iso, hT₂_norm, hT_fac⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hX_ne
    have hV0 (v : V) : v = 0 := norm_eq_zero.1 (by simpa [hX_ne] using hX_ess v)
    have hT0 : T = 0 := ContinuousLinearMap.ext fun v ↦ by simp [hV0 v]
    refine ⟨0, inferInstance, inferInstance, by simp, T₁, 0, hT₁_norm, hT₁_iso, by simp [hC], ?_⟩
    rw [hT0]; ext v; simp

/-- Pietsch factorization through `C(X) → L²(X, μ)`: for `T ∈ 𝒜(V, W)` with `CompleteSpace W` and
a weak*-closed essential subset `X ⊆ ball V*`, there exists a finite regular Borel measure `μ` on
`X` with `μ(X) ≤ 1` (a regular probability measure when `X` is nonempty) and bounded operators
`T₁ : V → C(X)` (`‖T₁‖ ≤ 1`, isometry) and `T₂ : L²(X, μ) → W` (`‖T₂‖ ≤ π(T)`) such that
`T = T₂ ∘ ι ∘ T₁`. -/
theorem pietschFactorization_of_essential
    (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [MeasurableSpace (WeakDual ℂ V)] [BorelSpace (WeakDual ℂ V)]
    {X : Set (WeakDual ℂ V)} (hX_sub : X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1)
    (hX_closed : IsClosed X)
    (hX_ess : ∀ v : V, ‖v‖ = ⨆ f : X, ‖(f : WeakDual ℂ V) v‖)
    {T : V →L[ℂ] W} (hT : T ∈ TauCeti.absolutelySummingOperators ℂ 1 V W) :
    let _ : CompactSpace X := isCompact_iff_compactSpace.mp
      ((WeakDual.isCompact_closedBall (0 : StrongDual ℂ V) 1).of_isClosed_subset hX_closed hX_sub)
    ∃ (μ : Measure X) (_ : IsFiniteMeasure μ) (_ : μ.Regular),
      μ.real Set.univ ≤ 1 ∧
      ∃ (T₁ : V →L[ℂ] C(X, ℂ)) (T₂ : Lp ℂ 2 μ →L[ℂ] W),
        ‖T₁‖ ≤ 1 ∧ (∀ v : V, ‖T₁ v‖ = ‖v‖) ∧
        ‖T₂‖ ≤ (T.summingENorm 1).toReal ∧
        T = T₂.comp ((ContinuousMap.toLp 2 μ ℂ).comp T₁) := by
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp
    ((WeakDual.isCompact_closedBall (0 : StrongDual ℂ V) 1).of_isClosed_subset hX_closed hX_sub)
  exact pietschFactorization_of_compact_essential hX_sub hX_ess hT

/-- If `T : H →L[ℂ] C(X)` for a Hilbert space `H` and a compact Hausdorff space `X` with a finite
positive Borel measure `μ`, then `ι ∘ T` is Hilbert–Schmidt with `‖ι ∘ T‖₂ ≤ √(μ(X)) * ‖T‖`. -/
theorem isHilbertSchmidt_toLp_comp_of_continuousMap
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ]
    (T : H →L[ℂ] C(X, ℂ)) :
    ((ContinuousMap.toLp 2 μ ℂ).comp T).IsHilbertSchmidt ∧
      ((ContinuousMap.toLp 2 μ ℂ).comp T).hilbertSchmidtNorm ≤ √(μ.real Set.univ) * ‖T‖ := by
  let ι : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ H
  have hpoint (t : X) : ∃ k : H, (∀ h : H, ⟪k, h⟫_ℂ = (T h) t) ∧ ‖k‖ ≤ ‖T‖ := by
    let ev : StrongDual ℂ H := LinearMap.mkContinuous
      { toFun h := (T h) t
        map_add' h₁ h₂ := by simp
        map_smul' c h := by simp }
      ‖T‖ fun h ↦ ((T h).norm_coe_le_norm t).trans (T.le_opNorm h)
    refine ⟨(InnerProductSpace.toDual ℂ H).symm ev, fun h ↦ ?_, ?_⟩
    · rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ)]; simp [ev]
    · simpa using (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _)
  choose k hk_eq hk_norm using hpoint
  have hfin_sum (F : Finset κ) : ∑ i ∈ F, ‖(ι.comp T) (b i)‖ ^ 2 ≤ μ.real Set.univ * ‖T‖ ^ 2 := by
    have hnorm_eq (i : κ) : ‖(ι.comp T) (b i)‖ ^ 2 = ∫ t : X, ‖(T (b i)) t‖ ^ 2 ∂μ := by
      have hre : ‖ι (T (b i))‖ ^ 2 = Complex.re ⟪ι (T (b i)), ι (T (b i))⟫_ℂ :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (ι (T (b i)))).symm
      change ‖ι (T (b i))‖ ^ 2 = _
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (ι (T (b i))) (ι (T (b i))))]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) μ (T (b i)) (p := 2)] with t ht
      change Complex.re ⟪(ι (T (b i)) : X → ℂ) t, (ι (T (b i)) : X → ℂ) t⟫_ℂ = ‖(T (b i)) t‖ ^ 2
      rw [ht]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp_rw [hnorm_eq]
    have hint (i : κ) : Integrable (fun t : X ↦ ‖(T (b i)) t‖ ^ 2) μ :=
      ((T (b i)).continuous.norm.pow 2).integrable_of_compactSpace
    rw [← integral_finsetSum F fun i _ ↦ hint i]
    calc ∫ t : X, ∑ i ∈ F, ‖(T (b i)) t‖ ^ 2 ∂μ
        ≤ ∫ _ : X, ‖T‖ ^ 2 ∂μ := by
          refine integral_mono (integrable_finsetSum F fun i _ ↦ hint i) (integrable_const _)
            fun t ↦ ?_
          have h1 : ∑ i ∈ F, ‖(T (b i)) t‖ ^ 2 = ∑ i ∈ F, ‖⟪b i, k t⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← hk_eq t (b i), ← inner_conj_symm, RCLike.norm_conj]
          rw [h1]
          exact (b.orthonormal.sum_inner_products_le (k t)).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hk_norm t) 2)
      _ = μ.real Set.univ * ‖T‖ ^ 2 := by simp [smul_eq_mul]
  have hsumm : Summable fun i : κ ↦ ‖(ι.comp T) (b i)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_sum
  have henergy_eq : (ι.comp T).hilbertSchmidtEnergy b =
      ENNReal.ofReal (∑' i : κ, ‖(ι.comp T) (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨((ι.comp T).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).2
    (henergy_eq ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [(ι.comp T).hilbertSchmidtNorm_eq_sqrt b, henergy_eq,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  calc √(∑' i : κ, ‖(ι.comp T) (b i)‖ ^ 2)
      ≤ √(μ.real Set.univ * ‖T‖ ^ 2) :=
        Real.sqrt_le_sqrt (hsumm.tsum_le_of_sum_le hfin_sum)
    _ = √(μ.real Set.univ) * ‖T‖ := by
        rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg T)]

private theorem norm_eq_iSup_dualBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) :
    ‖x‖ = ⨆ f : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1),
      ‖(f : WeakDual ℂ E) x‖ := by
  have : Nonempty (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1) :=
    ⟨⟨0, by simp⟩⟩
  refine le_antisymm ?_ (ciSup_le fun f ↦ le_norm_on_dualBall Set.Subset.rfl x f)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.2 hx)
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℂ E) 1 := by simp [hg_norm]
    let f : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1) :=
      ⟨StrongDual.toWeakDual g, by simpa using hg_mem⟩
    have hbdd : BddAbove (Set.range fun f' :
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1) ↦
        ‖(f' : WeakDual ℂ E) x‖) :=
      ⟨‖x‖, by rintro _ ⟨f', rfl⟩; exact le_norm_on_dualBall Set.Subset.rfl x f'⟩
    calc ‖x‖ = ‖g x‖ := by simp [hgx]
      _ = ‖(f : WeakDual ℂ E) x‖ := rfl
      _ ≤ ⨆ f' : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) 1),
            ‖(f' : WeakDual ℂ E) x‖ := le_ciSup hbdd f

private theorem comp_nuclearGauge_le_of_factorization
    {U V' W BU BV : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [TopologicalSpace BU] [CompactSpace BU] [MeasurableSpace BU] [BorelSpace BU]
    [TopologicalSpace BV] [CompactSpace BV] [MeasurableSpace BV] [BorelSpace BV]
    (μ₁ : Measure BU) [IsFiniteMeasure μ₁] (hμ₁ : μ₁.real Set.univ ≤ 1)
    (μ₂ : Measure BV) [IsFiniteMeasure μ₂] (hμ₂ : μ₂.real Set.univ ≤ 1)
    (T₁ : U →L[ℂ] C(BU, ℂ)) (hT₁ : ‖T₁‖ ≤ 1)
    (T₂ : Lp ℂ 2 μ₁ →L[ℂ] V') {C_T : ℝ} (hT₂ : ‖T₂‖ ≤ C_T)
    (S₁_hat : V' →L[ℂ] C(BV, ℂ)) (hS₁ : ‖S₁_hat‖ ≤ 1)
    (S₂ : Lp ℂ 2 μ₂ →L[ℂ] W) {C_S : ℝ} (hS₂ : ‖S₂‖ ≤ C_S)
    (f : U →L[ℂ] W)
    (hf : ∀ u, f u = S₂ ((ContinuousMap.toLp 2 μ₂ ℂ)
      (S₁_hat (T₂ ((ContinuousMap.toLp 2 μ₁ ℂ) (T₁ u)))))) :
    TauCeti.nuclearGauge ℂ U W f ≤ ENNReal.ofReal C_S * ENNReal.ofReal C_T := by
  let ι₁ : C(BU, ℂ) →L[ℂ] Lp ℂ 2 μ₁ := ContinuousMap.toLp 2 μ₁ ℂ
  let ι₂ : C(BV, ℂ) →L[ℂ] Lp ℂ 2 μ₂ := ContinuousMap.toLp 2 μ₂ ℂ
  let M : Lp ℂ 2 μ₁ →L[ℂ] Lp ℂ 2 μ₂ := ι₂.comp (S₁_hat.comp T₂)
  obtain ⟨hM_HS, hM_norm⟩ := isHilbertSchmidt_toLp_comp_of_continuousMap μ₂ (S₁_hat.comp T₂)
  have hMι₁ := nuclearGauge_comp_toLp_le_of_isHilbertSchmidt μ₁ hM_HS
  have hM_le : √(μ₁.real Set.univ) * M.hilbertSchmidtNorm ≤ C_T := by
    have h1 : M.hilbertSchmidtNorm ≤ C_T := by
      calc M.hilbertSchmidtNorm ≤ √(μ₂.real Set.univ) * ‖S₁_hat.comp T₂‖ := hM_norm
        _ ≤ 1 * (‖S₁_hat‖ * ‖T₂‖) := mul_le_mul (Real.sqrt_le_one.2 hμ₂)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * C_T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hS₁ hT₂ (norm_nonneg _) zero_le_one) zero_le_one
        _ = C_T := by ring
    calc √(μ₁.real Set.univ) * M.hilbertSchmidtNorm
        ≤ 1 * C_T := mul_le_mul (Real.sqrt_le_one.2 hμ₁) h1
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) zero_le_one
      _ = C_T := one_mul _
  have hf_eq : f = S₂.comp ((M.comp ι₁).comp T₁) := ContinuousLinearMap.ext hf
  rw [hf_eq]
  have h1 : TauCeti.nuclearGauge ℂ U W (S₂.comp ((M.comp ι₁).comp T₁)) ≤
      ‖S₂‖ₑ * TauCeti.nuclearGauge ℂ C(BU, ℂ) (Lp ℂ 2 μ₂) (M.comp ι₁) * ‖T₁‖ₑ := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      TauCeti.nuclearGauge_comp_comp_le S₂ (M.comp ι₁) T₁
  have hS₂_e : ‖S₂‖ₑ ≤ ENNReal.ofReal C_S := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hS₂
  have hM_e : TauCeti.nuclearGauge ℂ C(BU, ℂ) (Lp ℂ 2 μ₂) (M.comp ι₁) ≤ ENNReal.ofReal C_T :=
    hMι₁.trans (ENNReal.ofReal_le_ofReal hM_le)
  have hT₁_e : ‖T₁‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hT₁
  exact h1.trans ((mul_le_mul' (mul_le_mul' hS₂_e hM_e) hT₁_e).trans_eq (mul_one _))

/-- Composition of two absolutely `1`-summing maps is nuclear: for `T ∈ 𝒜(U, V)` and
`S ∈ 𝒜(V, W)` with `CompleteSpace W`, `S ∘ T ∈ 𝒩(U, W)` and `‖S ∘ T‖₁ ≤ π(S) * π(T)`. -/
theorem comp_mem_nuclearOperators_of_absolutelySumming
    {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {T : U →L[ℂ] V} {S : V →L[ℂ] W}
    (hT : T ∈ TauCeti.absolutelySummingOperators ℂ 1 U V)
    (hS : S ∈ TauCeti.absolutelySummingOperators ℂ 1 V W) :
    S.comp T ∈ TauCeti.nuclearOperators ℂ U W ∧
      TauCeti.nuclearGauge ℂ U W (S.comp T) ≤ S.summingENorm 1 * T.summingENorm 1 := by
  borelize (WeakDual ℂ U)
  borelize (WeakDual ℂ V)
  have : CompactSpace (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ U) 1) :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℂ U) 1)
  have : CompactSpace (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ V) 1) :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℂ V) 1)
  let ι_V : V →L[ℂ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hι_V_norm : ‖ι_V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [ι_V, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe]
  have hιT_mem : ι_V.comp T ∈ TauCeti.absolutelySummingOperators ℂ 1 U
      (UniformSpace.Completion V) :=
    TauCeti.comp_left_mem_absolutelySummingOperators ι_V hT
  have hιT_enorm : (ι_V.comp T).summingENorm 1 ≤ T.summingENorm 1 := by
    refine (ContinuousLinearMap.summingENorm_comp_left_le (p := 1) ι_V T).trans ?_
    calc ‖ι_V‖ₑ * T.summingENorm 1 ≤ 1 * T.summingENorm 1 := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hι_V_norm
      _ = T.summingENorm 1 := one_mul _
  obtain ⟨μ₁, _, _, hμ₁_le, T₁, T₂, hT₁_norm, _, hT₂_norm, hT_fac⟩ :=
    pietschFactorization_of_compact_essential Set.Subset.rfl norm_eq_iSup_dualBall hιT_mem
  obtain ⟨μ₂, _, _, hμ₂_le, S₁, S₂, hS₁_norm, _, hS₂_norm, hS_fac⟩ :=
    pietschFactorization_of_compact_essential Set.Subset.rfl norm_eq_iSup_dualBall hS
  let S₁_hat := S₁.fromCompletion
  have hS₁_hat_norm : ‖S₁_hat‖ ≤ 1 := by
    rw [show S₁_hat = S₁.fromCompletion from rfl, S₁.norm_fromCompletion]; exact hS₁_norm
  have hT_fin : T.summingENorm 1 ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 hT).ne
  have hS_fin : S.summingENorm 1 ≠ ∞ := (TauCeti.mem_absolutelySummingOperators.1 hS).ne
  have hT₂_le : ‖T₂‖ ≤ (T.summingENorm 1).toReal :=
    hT₂_norm.trans (ENNReal.toReal_mono hT_fin hιT_enorm)
  have hST_pt (u : U) : (S.comp T) u =
      S₂ ((ContinuousMap.toLp 2 μ₂ ℂ)
        (S₁_hat (T₂ ((ContinuousMap.toLp 2 μ₁ ℂ) (T₁ u))))) := by
    have h1 := congrArg (fun f ↦ f u) hT_fac
    have h2 : S (T u) = S₂ ((ContinuousMap.toLp 2 μ₂ ℂ) (S₁ (T u))) :=
      congrArg (fun f ↦ f (T u)) hS_fac
    have h3 : S₁ (T u) = S₁_hat (ι_V (T u)) := by
      simp [S₁_hat, ι_V, UniformSpace.Completion.coe_toComplL,
        ContinuousLinearMap.fromCompletion_apply_coe]
    change S (T u) = S₂ ((ContinuousMap.toLp 2 μ₂ ℂ)
      (S₁_hat (T₂ ((ContinuousMap.toLp 2 μ₁ ℂ) (T₁ u)))))
    rw [h2, h3]
    change S₂ ((ContinuousMap.toLp 2 μ₂ ℂ) (S₁_hat ((ι_V.comp T) u))) = _
    rw [h1]; rfl
  have hgauge_bound : TauCeti.nuclearGauge ℂ U W (S.comp T) ≤
      S.summingENorm 1 * T.summingENorm 1 := by
    calc TauCeti.nuclearGauge ℂ U W (S.comp T)
        ≤ ENNReal.ofReal (S.summingENorm 1).toReal * ENNReal.ofReal (T.summingENorm 1).toReal :=
            comp_nuclearGauge_le_of_factorization μ₁ hμ₁_le μ₂ hμ₂_le T₁ hT₁_norm T₂
              hT₂_le S₁_hat hS₁_hat_norm S₂ hS₂_norm (S.comp T) hST_pt
      _ = S.summingENorm 1 * T.summingENorm 1 := by
            rw [ENNReal.ofReal_toReal hS_fin, ENNReal.ofReal_toReal hT_fin]
  exact ⟨TauCeti.nuclearGauge_lt_top_iff.1 (hgauge_bound.trans_lt (ENNReal.mul_lt_top
    ((TauCeti.mem_absolutelySummingOperators.1 hS).lt_top)
    ((TauCeti.mem_absolutelySummingOperators.1 hT).lt_top))), hgauge_bound⟩

end PietschFactorization

end

end Papers.arxiv_1811_01170
