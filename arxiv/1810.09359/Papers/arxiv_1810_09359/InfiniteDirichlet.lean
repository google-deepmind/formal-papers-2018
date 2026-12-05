module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Zhang, "Weighted Super Poincare
   Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution",
   arXiv:1810.09359, https://arxiv.org/abs/1810.09359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_09359.InfiniteSimplex
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Infinite-Dimensional Dirichlet Measure `μ^{(∞)}_{α, α_∞}`

This module constructs the infinite-dimensional Dirichlet distribution `μ^{(∞)}_{α, α_∞}` on
`InfiniteSimplex` (`main.tex:97-103`) via Kolmogorov extension
(`MeasureTheory.projectiveLimitExtension`) of consistent finite-dimensional Dirichlet marginals,
and establishes its finite-dimensional projections and full-measure support on
`openInfiniteSimplex`.

* `infiniteDirichletMeasure`: canonical Borel probability measure `μ^{(∞)}_{α, α_∞}` on
  `InfiniteSimplex`.
* `map_truncCoord_infiniteDirichletMeasure`: finite-prefix projection formula.
* `dirichlet_weak_limit_eq`: weak-limit criterion for finite-dimensional Dirichlet pushforwards.
* `map_sum_oneSubNorm_infiniteDirichletMeasure`, `ae_mem_openInfiniteSimplex`: law of
  `(∑' i, x.coord i, x.oneSubNorm)` and full-measure support on `openInfiniteSimplex`.
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory ProbabilityTheory Set Finset

namespace Papers.arxiv_1810_09359

/-! ### Projective family of finite-dimensional marginals -/

/-- Tail parameter sum `∑' k, (if k ∈ I then 0 else α k)` outside a finite index set `I`. -/
def remParam (α : ℕ → ℝ) (I : Finset ℕ) : ℝ :=
  ∑' k : ℕ, if k ∈ I then 0 else α k

theorem summable_ite_notMem {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (I : Finset ℕ) :
    Summable fun k : ℕ ↦ if k ∈ I then 0 else α k :=
  hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact le_rfl; exact (hα k).le])
    (fun k ↦ by split_ifs <;> [exact (hα k).le; exact le_rfl])

theorem remParam_nonneg {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (I : Finset ℕ) : 0 ≤ remParam α I :=
  tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (hα k).le]

theorem remParam_add_sum {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (I : Finset ℕ) :
    remParam α I + ∑ i ∈ I, α i = ∑' k, α k := by
  have hs1 := summable_ite_notMem hα hsum I
  have hs2 : Summable fun k : ℕ ↦ if k ∈ I then α k else 0 :=
    hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact (hα k).le; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact (hα k).le])
  have hsum_ite : ∑' k : ℕ, (if k ∈ I then α k else 0) = ∑ i ∈ I, α i := by
    rw [tsum_eq_sum (s := I) fun k hk ↦ ite_eq_right hk]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
  rw [remParam, ← hsum_ite, ← hs1.tsum_add hs2]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ I <;> simp [hk]

theorem remParam_range {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α) (m : ℕ) :
    remParam α (range m) = ∑' k, α (m + k) := by
  have h1 := remParam_add_sum hα hsum (range m)
  have h2 := hsum.sum_add_tsum_nat_add m
  simp_rw [add_comm _ m] at h2
  linarith

theorem remParam_sdiff {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {J I : Finset ℕ} (hJI : J ⊆ I) :
    remParam α I + ∑ k ∈ I \ J, α k = remParam α J := by
  have hI := remParam_add_sum hα hsum I
  have hJ := remParam_add_sum hα hsum J
  have hs := Finset.sum_sdiff hJI (f := α)
  linarith

/-- Concentration parameter vector on `Option I` for the marginal on `I : Finset ℕ`. -/
def dirichletMarginalParam (α : ℕ → ℝ) (αInf : ℝ) (I : Finset ℕ) (u : Option I) : ℝ :=
  match u with
  | none => remParam α I + αInf
  | some i => α i.1

theorem dirichletMarginalParam_pos {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (I : Finset ℕ) (u : Option I) :
    0 < dirichletMarginalParam α αInf I u := by
  rcases u with none | i
  · obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
    have hs := summable_ite_notMem hα hsum I
    have hrem : 0 < remParam α I :=
      hs.tsum_pos (fun k ↦ by split_ifs <;> [exact le_rfl; exact (hα k).le]) j
        (by rw [ite_eq_right hj]; exact hα j)
    exact add_pos hrem hαInf
  · exact hα i.1

/-- Drop the slack coordinate `none` from `EuclideanSpace ℝ (Option I)` to obtain `∀ _ : I, ℝ`. -/
def dropNone (I : Finset ℕ) (x : EuclideanSpace ℝ (Option I)) : ∀ _ : I, ℝ :=
  fun i ↦ x (some i)

@[fun_prop]
theorem continuous_dropNone (I : Finset ℕ) : Continuous (dropNone I) :=
  continuous_pi fun i ↦ (EuclideanSpace.proj (some i)).continuous

@[fun_prop]
theorem measurable_dropNone (I : Finset ℕ) : Measurable (dropNone I) :=
  (continuous_dropNone I).measurable

/-- Finite-dimensional Dirichlet marginal on `∀ _ : I, ℝ` for `I : Finset ℕ`. -/
def dirichletMarginal (α : ℕ → ℝ) (αInf : ℝ) (I : Finset ℕ) : Measure (∀ _ : I, ℝ) :=
  (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I)).map (dropNone I)

theorem isProbabilityMeasure_dirichletMarginal {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (I : Finset ℕ) :
    IsProbabilityMeasure (dirichletMarginal α αInf I) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (dirichletMarginalParam_pos hα hsum hαInf I)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_dropNone I).aemeasurable).2 inferInstance

theorem isProjectiveMeasureFamily_dirichletMarginal {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ) (dirichletMarginal α αInf) := by
  intro I J hJI
  let f : Option I → Option J := fun u ↦
    match u with
    | none => none
    | some i => if hi : i.1 ∈ J then some ⟨i.1, hi⟩ else none
  have hf_surj : Function.Surjective f := by
    rintro (none | j)
    · exact ⟨none, rfl⟩
    · refine ⟨some ⟨j.1, hJI j.2⟩, ?_⟩
      dsimp only [f]
      exact dite_eq_left j.2
  have hcomp : Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI ∘ dropNone I =
      dropNone J ∘ TauCeti.euclideanFiberSum f := by
    funext x j
    simp only [Function.comp_apply, Finset.restrict₂_def, dropNone,
      TauCeti.euclideanFiberSum_apply]
    symm
    refine Finset.sum_eq_single (some (⟨j.1, hJI j.2⟩ : I)) (fun u hu hne ↦ ?_) (fun hnot ↦ ?_)
    · rcases u with none | ⟨u, huI⟩
      · simp [f] at hu
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hu
        split_ifs at hu with huJ
        simp only [Option.some.injEq] at hu
        subst hu
        exact absurd rfl hne
    · exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact dite_eq_left j.2
  have hparam : (fun u ↦ ∑ v with f v = u, dirichletMarginalParam α αInf I v) =
      dirichletMarginalParam α αInf J := by
    funext u
    rcases u with none | j
    · rw [Finset.sum_filter, Fintype.sum_option]
      simp only [f, dirichletMarginalParam, ite_true]
      have hsub : (∑ i : I, if (if hi : i.1 ∈ J then (some ⟨i.1, hi⟩ : Option J) else none) = none
            then α i.1 else 0) = ∑ k ∈ I \ J, α k := by
        have hstep : ∀ i : I, (if (if hi : i.1 ∈ J then (some ⟨i.1, hi⟩ : Option J) else none) =
              none then α i.1 else 0) = if i.1 ∉ J then α i.1 else 0 := fun i ↦ by
          by_cases hi : i.1 ∈ J
          · simp [hi]
          · simp [hi]
        simp_rw [hstep]
        rw [Finset.univ_eq_attach, Finset.sum_attach I (fun k ↦ if k ∉ J then α k else 0),
          ← Finset.sum_filter, Finset.sdiff_eq_filter]
      rw [hsub, add_comm (remParam α I) αInf, add_assoc, remParam_sdiff hα hsum hJI, add_comm]
    · refine Finset.sum_eq_single (some (⟨j.1, hJI j.2⟩ : I)) (fun v hv hne ↦ ?_) (fun hnot ↦ ?_)
      · rcases v with none | ⟨v, hvI⟩
        · simp [f] at hv
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hv
          split_ifs at hv with hvJ
          simp only [Option.some.injEq] at hv
          subst hv
          exact absurd rfl hne
      · exfalso
        apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        exact dite_eq_left j.2
  have hmr1 : Measure.map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI)
      (Measure.map (dropNone I)
        (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I))) =
      Measure.map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI ∘ dropNone I)
        (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I)) :=
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ ℝ) hJI) (measurable_dropNone I)
  have hmr2 : Measure.map (dropNone J)
      (Measure.map (TauCeti.euclideanFiberSum f)
        (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I))) =
      Measure.map (dropNone J ∘ TauCeti.euclideanFiberSum f)
        (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I)) :=
    Measure.map_map (measurable_dropNone J) (TauCeti.measurable_euclideanFiberSum f)
  change Measure.map (dropNone J)
      (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf J)) =
    Measure.map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hJI)
      (Measure.map (dropNone I)
        (TauCeti.Probability.dirichletMeasure (dirichletMarginalParam α αInf I)))
  rw [hmr1, hcomp, ← hmr2,
    TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hf_surj
      (dirichletMarginalParam_pos hα hsum hαInf I),
    hparam]

/-! ### Construction of `μ^{(∞)}_{α, α_∞}` (`main.tex:103`) -/

private theorem measurable_clipSeq : Measurable InfiniteSimplex.clipSeq := by
  rw [InfiniteSimplex.measurable_iff_forall_coord]
  intro i
  simp_rw [InfiniteSimplex.coord_clipSeq]
  have hmax (k : ℕ) : Measurable fun x : ℕ → ℝ ↦ max (x k) 0 :=
    (measurable_pi_apply k).max measurable_const
  exact (hmax i).min
    ((measurable_const.sub (Finset.measurable_sum _ fun k _ ↦ hmax k)).max measurable_const)

private def rangeEquivFin (m : ℕ) : Finset.range m ≃ Fin m where
  toFun i := ⟨i.1, Finset.mem_range.1 i.2⟩
  invFun j := ⟨j.1, Finset.mem_range.2 j.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

private def optRangeEquivFin (m : ℕ) : Option (Finset.range m) ≃ Fin (m + 1) where
  toFun u := match u with
    | none => Fin.last m
    | some i => (rangeEquivFin m i).castSucc
  invFun := Fin.lastCases none fun j ↦ some ((rangeEquivFin m).symm j)
  left_inv u := by rcases u with none | i <;> simp
  right_inv idx := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · simp
    · simp

private theorem map_rangeEquivFin_dirichletMarginal {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (m : ℕ) :
    (dirichletMarginal α αInf (range m)).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (rangeEquivFin m)) =
      finiteDirichletMeasure m (fun i : Fin m ↦ α i.1) ((∑' k, α (m + k)) + αInf) := by
  let eFin := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) (rangeEquivFin m)
  let eOpt := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (optRangeEquivFin m)
  have hcomp : (eFin ∘ dropNone (range m)) = (dropLastCoord m ∘ eOpt) := by
    funext x j
    simp only [Function.comp_apply, eFin, dropLastCoord_apply, eOpt]
    conv_lhs => rw [← Equiv.apply_symm_apply (rangeEquivFin m) j]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have h1 : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (optRangeEquivFin m) x) j.castSucc =
        x ((optRangeEquivFin m).symm j.castSucc) := rfl
    have hinv : (optRangeEquivFin m).symm j.castSucc = some ((rangeEquivFin m).symm j) := by
      simp [optRangeEquivFin]
    rw [hinv] at h1
    simpa [dropNone] using h1.symm
  have hparam : (dirichletMarginalParam α αInf (range m) ∘ (optRangeEquivFin m).symm) =
      appendParam m (fun i : Fin m ↦ α i.1) ((∑' k, α (m + k)) + αInf) := by
    funext idx
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, optRangeEquivFin, Equiv.coe_fn_symm_mk,
        Fin.lastCases_last, dirichletMarginalParam, appendParam_last, remParam_range hα hsum m]
    · simp only [Function.comp_apply, optRangeEquivFin, Equiv.coe_fn_symm_mk,
        Fin.lastCases_castSucc, dirichletMarginalParam, appendParam_castSucc, rangeEquivFin]
  have hfin_eq : Measure.map (dropLastCoord m)
      (TauCeti.Probability.dirichletMeasure
        (appendParam m (fun i : Fin m ↦ α i.1) ((∑' k, α (m + k)) + αInf))) =
      finiteDirichletMeasure m (fun i : Fin m ↦ α i.1) ((∑' k, α (m + k)) + αInf) := by
    rw [← map_liftSimplexCoord_finiteDirichletMeasure,
      Measure.map_map (measurable_dropLastCoord m) (measurable_liftSimplexCoord m)]
    simp [Function.comp_def]
  rw [dirichletMarginal, Measure.map_map eFin.measurable (measurable_dropNone (range m)), hcomp,
    ← Measure.map_map (measurable_dropLastCoord m) eOpt.continuous.measurable,
    TauCeti.Probability.map_reindex_dirichletMeasure, hparam, hfin_eq]

/-- **Infinite-dimensional Dirichlet measure `μ^{(∞)}_{α, α_∞}`** (`main.tex:103`) on
`InfiniteSimplex`, constructed via Kolmogorov extension of the consistent finite-dimensional
Dirichlet marginals `dirichletMarginal α αInf`. -/
def infiniteDirichletMeasure (α : ℕ → ℝ) (αInf : ℝ)
    (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf) :
    Measure InfiniteSimplex :=
  have (I : Finset ℕ) : IsProbabilityMeasure (dirichletMarginal α αInf I) :=
    isProbabilityMeasure_dirichletMarginal hα hsum hαInf I
  (MeasureTheory.projectiveLimitExtension (α := fun _ : ℕ ↦ ℝ) (dirichletMarginal α αInf)
    (isProjectiveMeasureFamily_dirichletMarginal hα hsum hαInf)).map InfiniteSimplex.clipSeq

theorem isProbabilityMeasure_infiniteDirichletMeasure (α : ℕ → ℝ) (αInf : ℝ)
    (hα : ∀ i, 0 < α i) (hsum : Summable α) (hαInf : 0 < αInf) :
    IsProbabilityMeasure (infiniteDirichletMeasure α αInf hα hsum hαInf) := by
  have (I : Finset ℕ) : IsProbabilityMeasure (dirichletMarginal α αInf I) :=
    isProbabilityMeasure_dirichletMarginal hα hsum hαInf I
  have : IsProbabilityMeasure
      (MeasureTheory.projectiveLimitExtension (α := fun _ : ℕ ↦ ℝ) (dirichletMarginal α αInf)
        (isProjectiveMeasureFamily_dirichletMarginal hα hsum hαInf)) :=
    MeasureTheory.instIsProbabilityMeasureProjectiveLimit _ _
  exact (Measure.isProbabilityMeasure_map_iff measurable_clipSeq.aemeasurable).2 inferInstance

/-- Finite-prefix projection of `infiniteDirichletMeasure`: pushing along `truncCoord m` yields
`D(α_0, ..., α_{m-1}, ∑_{k ≥ m} α_k + α_∞)`. -/
theorem map_truncCoord_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (m : ℕ) :
    (infiniteDirichletMeasure α αInf hα hsum hαInf).map (InfiniteSimplex.truncCoord m) =
      finiteDirichletMeasure m (fun i : Fin m ↦ α i.1) ((∑' k, α (m + k)) + αInf) := by
  have (I : Finset ℕ) : IsProbabilityMeasure (dirichletMarginal α αInf I) :=
    isProbabilityMeasure_dirichletMarginal hα hsum hαInf I
  let Pseq := MeasureTheory.projectiveLimitExtension (α := fun _ : ℕ ↦ ℝ) (dirichletMarginal α αInf)
    (isProjectiveMeasureFamily_dirichletMarginal hα hsum hαInf)
  have hmarg (k : ℕ) : Pseq.map (fun x : ℕ → ℝ ↦ fun i : Fin k ↦ x i.1) =
      finiteDirichletMeasure k (fun i : Fin k ↦ α i.1) ((∑' r, α (k + r)) + αInf) := by
    let eFin := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (rangeEquivFin k)
    have hcomp : (fun x : ℕ → ℝ ↦ fun i : Fin k ↦ x i.1) = eFin ∘ (range k).restrict := by
      funext x j
      conv_rhs => rw [← Equiv.apply_symm_apply (rangeEquivFin k) j]
      rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
      simp [rangeEquivFin]
    rw [hcomp, ← Measure.map_map eFin.measurable (Finset.measurable_restrict (range k)),
      MeasureTheory.map_restrict_projectiveLimit,
      map_rangeEquivFin_dirichletMarginal hα hsum k]
  have hae_fin (k : ℕ) : ∀ᵐ x ∂Pseq, (fun i : Fin k ↦ x i.1) ∈ finiteSimplex k := by
    refine (ae_map_iff (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable
      (measurableSet_finiteSimplex k)).1 ?_
    rw [hmarg k]
    exact ae_mem_finiteSimplex _ _
  have hae_bounds : ∀ᵐ x ∂Pseq, (∀ i, 0 ≤ x i) ∧ ∀ k, ∑ i ∈ range k, x i ≤ 1 := by
    filter_upwards [ae_all_iff.2 hae_fin] with x hx
    refine ⟨fun i ↦ (mem_finiteSimplex_iff.1 (hx (i + 1))).1 ⟨i, Nat.lt_succ_self i⟩, fun k ↦ ?_⟩
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ x i)]
    exact (mem_finiteSimplex_iff.1 (hx k)).2
  rw [infiniteDirichletMeasure,
    Measure.map_map (InfiniteSimplex.measurable_truncCoord m) measurable_clipSeq, ← hmarg m]
  refine Measure.map_congr ?_
  filter_upwards [hae_bounds] with x hx
  ext i
  rw [Function.comp_apply, InfiniteSimplex.truncCoord_apply,
    InfiniteSimplex.coord_clipSeq_of_bounds hx.1 hx.2 i.1]

/-! ### Weak limits and open-simplex support -/

/-- General weak-limit criterion identifying `μ.map φ` with `dirichletMeasure a` whenever
continuous approximations `φm m → φ` pointwise and `μ.map (φm m) = dirichletMeasure (am m)` with
`am m → a`. -/
theorem dirichlet_weak_limit_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure InfiniteSimplex} [IsProbabilityMeasure μ]
    {φm : ℕ → InfiniteSimplex → EuclideanSpace ℝ ι}
    {φ : InfiniteSimplex → EuclideanSpace ℝ ι}
    (hφm_cont : ∀ m, Continuous (φm m)) (hφ_cont : Continuous φ)
    (hφ_tend : ∀ x, Tendsto (fun m ↦ φm m x) atTop (𝓝 (φ x)))
    {am : ℕ → ι → ℝ} {a : ι → ℝ}
    (ham_pos : ∀ m i, 0 < am m i) (ha_pos : ∀ i, 0 < a i)
    (ha_tend : ∀ i, Tendsto (fun m ↦ am m i) atTop (𝓝 (a i)))
    (hmarg : ∀ m, μ.map (φm m) = TauCeti.Probability.dirichletMeasure (am m)) :
    μ.map φ = TauCeti.Probability.dirichletMeasure a := by
  let lhsSeq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun m ↦
    ⟨μ.map (φm m), (Measure.isProbabilityMeasure_map_iff
      (hφm_cont m).measurable.aemeasurable).2 inferInstance⟩
  let lhsLim : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    ⟨μ.map φ,
      (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).2 inferInstance⟩
  let rhsSeq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun m ↦
    ⟨TauCeti.Probability.dirichletMeasure (am m),
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (ham_pos m)⟩
  let rhsLim : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    ⟨TauCeti.Probability.dirichletMeasure a,
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha_pos⟩
  have h1 : Tendsto lhsSeq atTop (𝓝 lhsLim) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hint_m (m : ℕ) : ∫ y, g y ∂(lhsSeq m : Measure (EuclideanSpace ℝ ι)) =
        ∫ x, g (φm m x) ∂μ :=
      integral_map (hφm_cont m).measurable.aemeasurable g.continuous.aestronglyMeasurable
    have hint_lim : ∫ y, g y ∂(lhsLim : Measure (EuclideanSpace ℝ ι)) = ∫ x, g (φ x) ∂μ :=
      integral_map hφ_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable
    simp_rw [hint_m, hint_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
      (fun m ↦ (g.continuous.comp (hφm_cont m)).measurable.aestronglyMeasurable)
      (integrable_const ‖g‖) (fun m ↦ ae_of_all _ fun x ↦ g.norm_coe_le_norm _)
      (ae_of_all _ fun x ↦ g.continuous.continuousAt.tendsto.comp (hφ_tend x))
  have h2 : Tendsto rhsSeq atTop (𝓝 rhsLim) := by
    have hcont := TauCeti.Probability.continuous_dirichletMeasure (ι := ι)
    let vm : ℕ → ι → Ioi (0 : ℝ) := fun m i ↦ ⟨am m i, ham_pos m i⟩
    let v : ι → Ioi (0 : ℝ) := fun i ↦ ⟨a i, ha_pos i⟩
    have hvtend : Tendsto vm atTop (𝓝 v) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_subtype_rng.2 (ha_tend i)
    exact hcont.continuousAt.tendsto.comp hvtend
  have heq : lhsSeq = rhsSeq := funext fun m ↦ Subtype.ext (hmarg m)
  rw [heq] at h1
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 h2)

/-- Helper to evaluate `Tendsto (fun m ↦ ∑' r, α (m + r)) atTop (𝓝 0)`. -/
theorem tendsto_tail_tsum_zero {α : ℕ → ℝ} (hsum : Summable α) :
    Tendsto (fun m ↦ ∑' r, α (m + r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ ∑ i ∈ range m, α i) atTop (𝓝 (∑' i, α i)) :=
    hsum.hasSum.tendsto_sum_nat
  have hsub : (fun m ↦ ∑' r, α (m + r)) = fun m ↦ (∑' i, α i) - ∑ i ∈ range m, α i := by
    funext m
    have hadd := hsum.sum_add_tsum_nat_add m
    simp_rw [add_comm _ m] at hadd
    linarith
  rw [hsub]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, α i)).sub h1

/-- Joint law of `(∑' i, x.coord i, x.oneSubNorm)` under `infiniteDirichletMeasure` is
`dirichletMeasure ![∑' i, α i, αInf]`. -/
theorem map_sum_oneSubNorm_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) :
    (infiniteDirichletMeasure α αInf hα hsum hαInf).map
        (fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![∑' i, x.coord i, x.oneSubNorm]) =
      TauCeti.Probability.dirichletMeasure ![∑' i, α i, αInf] := by
  let μ := infiniteDirichletMeasure α αInf hα hsum hαInf
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
  let φm : ℕ → InfiniteSimplex → EuclideanSpace ℝ (Fin 2) := fun m x ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![∑ i ∈ range (m + 1), x.coord i, 1 - ∑ i ∈ range (m + 1), x.coord i]
  let φ : InfiniteSimplex → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![∑' i, x.coord i, x.oneSubNorm]
  let am : ℕ → Fin 2 → ℝ := fun m ↦ ![∑ i ∈ range (m + 1), α i, (∑' r, α (m + 1 + r)) + αInf]
  let a : Fin 2 → ℝ := ![∑' i, α i, αInf]
  have hφm_cont (m : ℕ) : Continuous (φm m) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hc (k : ℕ) : Continuous fun x : InfiniteSimplex ↦ x.coord k :=
      InfiniteSimplex.continuous_coord k
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      fun_prop
    · dsimp only [Matrix.cons_val_one]
      exact continuous_const.sub (by fun_prop)
  have hφ_cont : Continuous φ := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using InfiniteSimplex.continuous_tsum_coord
    · simpa using InfiniteSimplex.continuous_oneSubNorm
  have hφ_tend (x : InfiniteSimplex) : Tendsto (fun m ↦ φm m x) atTop (𝓝 (φ x)) := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.2 fun i ↦ ?_)
    have hS : Tendsto (fun m ↦ ∑ k ∈ range (m + 1), x.coord k) atTop (𝓝 (∑' k, x.coord k)) :=
      x.summable_coord.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    fin_cases i
    · simpa using hS
    · simpa [InfiniteSimplex.oneSubNorm_def] using tendsto_const_nhds.sub hS
  have ham_pos (m : ℕ) (i : Fin 2) : 0 < am m i := by
    fin_cases i
    · exact Finset.sum_pos (fun k _ ↦ hα k) ⟨0, Finset.mem_range.2 (Nat.succ_pos m)⟩
    · exact add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf
  have ha_pos (i : Fin 2) : 0 < a i := by
    fin_cases i
    · exact hsum.tsum_pos (fun k ↦ (hα k).le) 0 (hα 0)
    · exact hαInf
  have ha_tend (i : Fin 2) : Tendsto (fun m ↦ am m i) atTop (𝓝 (a i)) := by
    fin_cases i
    · exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    · simpa [am, a] using ((tendsto_tail_tsum_zero hsum).comp (tendsto_add_atTop_nat 1)).add
        tendsto_const_nhds
  have hmarg (m : ℕ) : μ.map (φm m) = TauCeti.Probability.dirichletMeasure (am m) := by
    let A : Fin 2 → Finset (Fin (m + 2)) :=
      ![Finset.univ.image Fin.castSucc, {Fin.last (m + 1)}]
    have hAne (j : Fin 2) : (A j).Nonempty := by
      fin_cases j
      · exact ⟨(0 : Fin (m + 1)).castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · exact ⟨Fin.last (m + 1), Finset.mem_singleton_self _⟩
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, A]
    have hcov : ∀ i : Fin (m + 2), ∃ j : Fin 2, i ∈ A j := fun i ↦ by
      refine Fin.lastCases ⟨1, by simp [A]⟩ (fun r ↦ ⟨0, ?_⟩) i
      simp [A]
    have hlift : (μ.map (InfiniteSimplex.truncCoord (m + 1))).map
        (liftSimplexCoord (m + 1)) =
        TauCeti.Probability.dirichletMeasure (appendParam (m + 1)
          (fun i : Fin (m + 1) ↦ α i.1) ((∑' r, α (m + 1 + r)) + αInf)) := by
      rw [map_truncCoord_infiniteDirichletMeasure hα hsum hαInf (m + 1),
        map_liftSimplexCoord_finiteDirichletMeasure]
    have hcomp : φm m =
        blockSum A ∘ liftSimplexCoord (m + 1) ∘ InfiniteSimplex.truncCoord (m + 1) := by
      funext x
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [φm, Function.comp_apply, blockSum_apply, A, Matrix.cons_val_zero,
          PiLp.continuousLinearEquiv_symm_apply]
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
        simp [Fin.sum_univ_eq_sum_range]
      · obtain rfl := Fin.eq_zero j
        simp [φm, blockSum_apply, A, Fin.sum_univ_eq_sum_range]
    rw [hcomp, ← Measure.map_map (measurable_blockSum A)
        ((measurable_liftSimplexCoord (m + 1)).comp
          (InfiniteSimplex.measurable_truncCoord (m + 1))),
      ← Measure.map_map (measurable_liftSimplexCoord (m + 1))
        (InfiniteSimplex.measurable_truncCoord (m + 1)), hlift,
      dirichletPartitionProperty A hAne hdisj hcov
        (appendParam_pos (fun i ↦ hα i.1)
          (add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf))]
    congr 1
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp only [A, Matrix.cons_val_zero]
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
      simp [am, Fin.sum_univ_eq_sum_range]
    · obtain rfl := Fin.eq_zero j'
      simp [A, am]
  exact dirichlet_weak_limit_eq hφm_cont hφ_cont hφ_tend ham_pos ha_pos ha_tend hmarg

/-- `infiniteDirichletMeasure` assigns full measure `1` to `openInfiniteSimplex`. -/
theorem ae_mem_openInfiniteSimplex {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) :
    ∀ᵐ x ∂infiniteDirichletMeasure α αInf hα hsum hαInf,
      x ∈ InfiniteSimplex.openInfiniteSimplex := by
  let μ := infiniteDirichletMeasure α αInf hα hsum hαInf
  have hpos_coord (i : ℕ) : ∀ᵐ x ∂μ, 0 < x.coord i := by
    have htrunc : ∀ᵐ z ∂(μ.map (InfiniteSimplex.truncCoord (i + 1))),
        z ∈ openFiniteSimplex (i + 1) := by
      rw [map_truncCoord_infiniteDirichletMeasure]
      exact ae_mem_openFiniteSimplex _ _
    have hpre := (ae_map_iff (InfiniteSimplex.measurable_truncCoord (i + 1)).aemeasurable
      (isOpen_openFiniteSimplex (i + 1)).measurableSet).1 htrunc
    exact hpre.mono fun x hx ↦ by
      simpa only [InfiniteSimplex.truncCoord_apply] using
        (mem_openFiniteSimplex_iff.1 hx).1 ⟨i, Nat.lt_succ_self i⟩
  have hlt_one : ∀ᵐ x ∂μ, ∑' i, x.coord i < 1 := by
    let ψ : InfiniteSimplex → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![∑' i, x.coord i, x.oneSubNorm]
    have hm : Measurable ψ :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun j ↦ by
          fin_cases j <;>
            [exact InfiniteSimplex.continuous_tsum_coord.measurable;
             exact InfiniteSimplex.measurable_oneSubNorm])
    have hae : ∀ᵐ y ∂(μ.map ψ), ∀ j : Fin 2, 0 < y j := by
      rw [map_sum_oneSubNorm_infiniteDirichletMeasure]
      exact TauCeti.Probability.ae_pos_dirichletMeasure
    have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, 0 < y j} := by
      have hi : MeasurableSet (⋂ j : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | 0 < y j}) :=
        MeasurableSet.iInter fun j : Fin 2 ↦ measurableSet_lt measurable_const
          (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      simpa only [Set.iInter_ofPred] using hi
    have hpre := (ae_map_iff hm.aemeasurable hset).1 hae
    filter_upwards [hpre] with x hx
    have h1 := hx 1
    dsimp only [ψ] at h1
    simp only [PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, InfiniteSimplex.oneSubNorm_def] at h1
    linarith
  filter_upwards [ae_all_iff.2 hpos_coord, hlt_one] with x hx hsum1
  rw [InfiniteSimplex.mem_openInfiniteSimplex_iff]
  exact ⟨hx, hsum1⟩

end Papers.arxiv_1810_09359
