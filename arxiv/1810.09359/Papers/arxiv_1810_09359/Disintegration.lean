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

public import Papers.arxiv_1810_09359.WeakApproximation
public import Papers.arxiv_1810_09359.CylindricalForms
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Infinite-Dimensional Disintegration and Proposition 2.1

This module formalizes the infinite-dimensional concatenation-scaling map `T`, the component
measures `μ_1`, `μ_2^{(m)}`, and `μ_2^{(∞)}`, and Proposition 2.1 (`\label{projection}`,
`main.tex:135-145`) from Weiwei Zhang (`arXiv:1810.09359`):

* `T_map`: the map `T : Δ^{(n)} × Δ^{(∞)} → Δ^{(∞)}` scaling `x ∈ Δ^{(n)}` by
  `1 - |y|_1` and concatenating `y ∈ Δ^{(∞)}`.
* `mu1`, `mu2Fin`, `mu2Inf`: the component Dirichlet measures `μ_1`, `μ_2^{(m)}`, and
  `μ_2^{(∞)}`.
* `T_map_lumpTail` and `map_T_map_prod_infiniteDirichletMeasure`: intertwining of `T_map` with
  `InfiniteSimplex.lumpTail` and the exact pushforward identity
  `(mu1 ×ˢ mu2Inf).map T_map = infiniteDirichletMeasure`.
* `proposition_2_1_projection_boundedContinuous` and `proposition_2_1_projection`: disintegration
  of integrals against `infiniteDirichletMeasure` for bounded continuous and `C^1` cylindrical
  functions.

Source correspondence: `main.tex:135-145`, `\label{projection}` (`arXiv:1810.09359`).
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory ProbabilityTheory Set Finset

namespace Papers.arxiv_1810_09359

/-! ### Concatenation-scaling map `T : Δ^{(n)} × Δ^{(∞)} → Δ^{(∞)}` -/

/-- Concatenation-scaling map `T` on `(Fin n → ℝ) × InfiniteSimplex`, sending `(x, y)` to the
clipped sequence `(x_0 (1 - |y|_1), ..., x_{n-1} (1 - |y|_1), y_0, y_1, ...)`. -/
def T_map (n : ℕ) (x : Fin n → ℝ) (y : InfiniteSimplex) : InfiniteSimplex :=
  InfiniteSimplex.clipSeq fun i ↦
    if hi : i < n then x ⟨i, hi⟩ * y.oneSubNorm else y.coord (i - n)

theorem T_map_def (n : ℕ) (x : Fin n → ℝ) (y : InfiniteSimplex) :
    T_map n x y =
      InfiniteSimplex.clipSeq fun i ↦
        if hi : i < n then x ⟨i, hi⟩ * y.oneSubNorm else y.coord (i - n) := by
  simp only [T_map]

@[fun_prop]
theorem measurable_T_map (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × InfiniteSimplex ↦ T_map n p.1 p.2) := by
  rw [InfiniteSimplex.measurable_iff_forall_coord]
  intro i
  have hterm (k : ℕ) :
      Measurable fun p : (Fin n → ℝ) × InfiniteSimplex ↦
        if hk : k < n then p.1 ⟨k, hk⟩ * p.2.oneSubNorm else p.2.coord (k - n) := by
    by_cases hk : k < n
    · simp_rw [dite_eq_left hk]
      exact ((measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst).mul
        (InfiniteSimplex.measurable_oneSubNorm.comp measurable_snd)
    · simp_rw [dite_eq_right hk]
      exact (InfiniteSimplex.measurable_coord (k - n)).comp measurable_snd
  have hmax (k : ℕ) :
      Measurable fun p : (Fin n → ℝ) × InfiniteSimplex ↦
        max (if hk : k < n then p.1 ⟨k, hk⟩ * p.2.oneSubNorm else p.2.coord (k - n)) 0 :=
    (hterm k).max measurable_const
  simp_rw [T_map, InfiniteSimplex.coord_clipSeq]
  exact (hmax i).min
    ((measurable_const.sub (Finset.measurable_sum _ fun k _ ↦ hmax k)).max measurable_const)

theorem coord_T_map_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ finiteSimplex n)
    (y : InfiniteSimplex) (i : ℕ) :
    (T_map n x y).coord i =
      if hi : i < n then x ⟨i, hi⟩ * y.oneSubNorm else y.coord (i - n) := by
  have hx' := mem_finiteSimplex_iff.1 hx
  let u : ℕ → ℝ := fun k ↦ if hk : k < n then x ⟨k, hk⟩ * y.oneSubNorm else y.coord (k - n)
  have hu0 (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    split_ifs with hk
    · exact mul_nonneg (hx'.1 ⟨k, hk⟩) y.oneSubNorm_nonneg
    · exact y.coord_nonneg (k - n)
  have hsum_n : ∑ k ∈ range n, u k = (∑ j : Fin n, x j) * y.oneSubNorm := by
    rw [← Fin.sum_univ_eq_sum_range u n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, j.isLt]
  have hu_n_le : ∑ k ∈ range n, u k ≤ y.oneSubNorm := by
    rw [hsum_n]
    exact mul_le_of_le_one_left y.oneSubNorm_nonneg hx'.2
  have hu1 (M : ℕ) : ∑ k ∈ range M, u k ≤ 1 := by
    rcases le_or_gt M n with hMn | hnM
    · calc ∑ k ∈ range M, u k
          ≤ ∑ k ∈ range n, u k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMn) fun k _ _ ↦ hu0 k
        _ ≤ y.oneSubNorm := hu_n_le
        _ ≤ 1 := y.oneSubNorm_le_one
    · have hM : M = n + (M - n) := by omega
      have htail : ∑ r ∈ range (M - n), u (n + r) ≤ ∑' r, y.coord r := by
        have heq : ∑ r ∈ range (M - n), u (n + r) = ∑ r ∈ range (M - n), y.coord r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hnot : ¬ n + r < n := by omega
          simp [u, hnot]
        rw [heq]
        exact y.summable_coord.sum_le_tsum (range (M - n)) fun _ _ ↦ y.coord_nonneg _
      rw [hM, Finset.sum_range_add]
      have h1 : y.oneSubNorm + ∑' r, y.coord r = 1 := by
        rw [InfiniteSimplex.oneSubNorm_def]
        ring
      linarith [hu_n_le, htail, h1]
  rw [T_map_def]
  exact InfiniteSimplex.coord_clipSeq_of_bounds hu0 hu1 i

/-! ### Component measures `μ_1`, `μ_2^{(m)}`, and `μ_2^{(∞)}` -/

/-- First-block Dirichlet marginal `μ_1 = D(α_0, ..., α_{n-1}; α_∞)` on `Fin n → ℝ`. -/
def mu1 (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf

theorem mu1_def (α : ℕ → ℝ) (αInf : ℝ) (n : ℕ) :
    mu1 α αInf n = finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf := by
  simp only [mu1]

theorem isProbabilityMeasure_mu1 {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) {αInf : ℝ}
    (hαInf : 0 < αInf) (n : ℕ) : IsProbabilityMeasure (mu1 α αInf n) := by
  rw [mu1_def]
  exact isProbabilityMeasure_finiteDirichletMeasure (fun i ↦ hα i.1) hαInf

/-- Finite-dimensional residual Dirichlet measure `μ_2^{(n + k)}` on `Fin k → ℝ`. -/
def mu2Fin (α : ℕ → ℝ) (αInf : ℝ) (n k : ℕ) : Measure (Fin k → ℝ) :=
  finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2

theorem mu2Fin_def (α : ℕ → ℝ) (αInf : ℝ) (n k : ℕ) :
    mu2Fin α αInf n k =
      finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2 := by
  simp only [mu2Fin]

theorem isProbabilityMeasure_mu2Fin {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) : IsProbabilityMeasure (mu2Fin α αInf n k) := by
  rw [mu2Fin_def]
  exact isProbabilityMeasure_finiteDirichletMeasure
    (mu2FinParam_fst_pos hα hsum αInf n k) (mu2FinParam_snd_pos hα hαInf n k)

/-- Infinite-dimensional residual Dirichlet measure `μ_2^{(∞)}` on `InfiniteSimplex` with
shifted parameters `r ↦ α (n + r)` and slack parameter `(∑ i ∈ range n, α i) + αInf`. -/
def mu2Inf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (n : ℕ) : Measure InfiniteSimplex :=
  infiniteDirichletMeasure (fun r ↦ α (n + r)) ((∑ i ∈ range n, α i) + αInf)
    (fun r ↦ hα (n + r)) (hsum.comp_injective (add_right_injective n))
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf)

theorem mu2Inf_def (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i) (hsum : Summable α)
    (hαInf : 0 < αInf) (n : ℕ) :
    mu2Inf α αInf hα hsum hαInf n =
      infiniteDirichletMeasure (fun r ↦ α (n + r)) ((∑ i ∈ range n, α i) + αInf)
        (fun r ↦ hα (n + r)) (hsum.comp_injective (add_right_injective n))
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf) := by
  simp only [mu2Inf]

/-- `mu2Inf` is a Borel probability measure on `InfiniteSimplex`. -/
theorem isProbabilityMeasure_mu2Inf (α : ℕ → ℝ) (αInf : ℝ) (hα : ∀ i, 0 < α i)
    (hsum : Summable α) (hαInf : 0 < αInf) (n : ℕ) :
    IsProbabilityMeasure (mu2Inf α αInf hα hsum hαInf n) := by
  rw [mu2Inf_def]
  exact isProbabilityMeasure_infiniteDirichletMeasure _ _ _ _ _

private theorem tailParam_cast {α : ℕ → ℝ} {m₁ m₂ : ℕ} (hm : m₁ = m₂) (i : Fin m₁) :
    tailParam α m₁ i = tailParam α m₂ (Fin.cast hm i) := by
  subst hm
  rfl

private theorem finiteDirichletMeasure_mu2FinParam {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) :
    finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2 =
      finiteDirichletMeasure k (tailParam (fun r ↦ α (n + r)) k)
        ((∑ i ∈ range n, α i) + αInf) := by
  rcases k with _ | k'
  · have _ : IsProbabilityMeasure
        (finiteDirichletMeasure 0 (mu2FinParam α αInf n 0).1 (mu2FinParam α αInf n 0).2) :=
      isProbabilityMeasure_finiteDirichletMeasure
        (mu2FinParam_fst_pos hα hsum αInf n 0) (mu2FinParam_snd_pos hα hαInf n 0)
    have _ : IsProbabilityMeasure
        (finiteDirichletMeasure 0 (tailParam (fun r ↦ α (n + r)) 0)
          ((∑ i ∈ range n, α i) + αInf)) :=
      isProbabilityMeasure_finiteDirichletMeasure
        (tailParam_pos (fun r ↦ hα (n + r)) (hsum.comp_injective (add_right_injective n)) 0)
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hα i).le) hαInf)
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | hs
    · simp
    · have hsu : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hs
        rwa [Subsingleton.elim x y]
      rw [hsu]
      simp
  · let k := k' + 1
    have hk : 0 < k := Nat.succ_pos k'
    let μ₁ := finiteDirichletMeasure n (fun i : Fin n ↦ α i.1) αInf
    let μ₂ := finiteDirichletMeasure k (mu2FinParam α αInf n k).1 (mu2FinParam α αInf n k).2
    have _ : IsProbabilityMeasure μ₁ :=
      isProbabilityMeasure_finiteDirichletMeasure (fun i ↦ hα i.1) hαInf
    have _ : IsProbabilityMeasure μ₂ :=
      isProbabilityMeasure_finiteDirichletMeasure
        (mu2FinParam_fst_pos hα hsum αInf n k) (mu2FinParam_snd_pos hα hαInf n k)
    let π : (Fin (n + k) → ℝ) → (Fin k → ℝ) := fun z j ↦ z (Fin.natAdd n j)
    have hπ : Measurable π := Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd n j)
    have hT := congrArg (Measure.map π) (map_TFin_finiteDirichletMeasure hα hsum hαInf n k hk)
    have hcomp_snd : (π ∘ fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ TFin n k p.1 p.2) = Prod.snd := by
      funext ⟨x, y⟩
      ext j
      simp [π]
    rw [Measure.map_map hπ (measurable_TFin n k), hcomp_snd, Measure.map_snd_prod,
      measure_univ, one_smul] at hT
    let A : Fin (k + 1) → Finset (Fin (n + k + 1)) :=
      Fin.lastCases
        (insert (Fin.last (n + k))
          (Finset.univ.image fun i : Fin n ↦ (Fin.castAdd k i).castSucc))
        (fun j : Fin k ↦ {(Fin.natAdd n j).castSucc})
    have hAne (idx : Fin (k + 1)) : (A idx).Nonempty := by
      refine Fin.lastCases (motive := fun idx ↦ (A idx).Nonempty) ?_ (fun j ↦ ?_) idx
      · dsimp only [A]
        rw [Fin.lastCases_last]
        exact ⟨Fin.last (n + k), Finset.mem_insert_self _ _⟩
      · dsimp only [A]
        rw [Fin.lastCases_castSucc]
        exact ⟨(Fin.natAdd n j).castSucc, Finset.mem_singleton_self _⟩
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro idx₁ idx₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr₁ hr₂
      revert hne hr₁ hr₂
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) idx₁ <;>
        refine Fin.lastCases ?_ (fun j₂ ↦ ?_) idx₂
      · intro hne _ _
        exact hne rfl
      · intro _ hr₁ hr₂
        simp only [A, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hr₁ hr₂
        rw [hr₂] at hr₁
        rcases hr₁ with hlast | ⟨i, hi⟩
        · exact Fin.castSucc_ne_last _ hlast
        · have hval := congrArg Fin.val hi
          simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
      · intro _ hr₁ hr₂
        simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr₁ hr₂
        rw [hr₁] at hr₂
        rcases hr₂ with hlast | ⟨i, hi⟩
        · exact Fin.castSucc_ne_last _ hlast
        · have hval := congrArg Fin.val hi
          simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
      · intro hne hr₁ hr₂
        simp only [A, Fin.lastCases_castSucc, Finset.mem_singleton] at hr₁ hr₂
        have hval := congrArg Fin.val (hr₁.symm.trans hr₂)
        simp only [Fin.val_castSucc, Fin.val_natAdd] at hval
        exact hne (congrArg Fin.castSucc (Fin.ext (by omega)))
    have hcov (r : Fin (n + k + 1)) : ∃ idx : Fin (k + 1), r ∈ A idx := by
      refine Fin.lastCases ⟨Fin.last k, by simp [A]⟩ (fun r' ↦ ?_) r
      refine Fin.addCases (fun i ↦ ⟨Fin.last k, ?_⟩) (fun j ↦ ⟨j.castSucc, ?_⟩) r'
      · simp [A]
      · simp [A]
    have hnotMem : Fin.last (n + k) ∉
        Finset.univ.image (fun i : Fin n ↦ (Fin.castAdd k i).castSucc) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact Fin.castSucc_ne_last _ hi
    have hinj : Function.Injective (fun i : Fin n ↦ (Fin.castAdd k i).castSucc) := by
      intro a b hab
      have hval := congrArg Fin.val hab
      simp only [Fin.val_castSucc, Fin.val_castAdd] at hval
      exact Fin.ext hval
    have hblock_lift (z : Fin (n + k) → ℝ) :
        blockSum A (liftSimplexCoord (n + k) z) = liftSimplexCoord k (π z) := by
      ext idx
      refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · simp only [blockSum_apply, A, Fin.lastCases_last, liftSimplexCoord_last]
        rw [Finset.sum_insert hnotMem, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        simp only [liftSimplexCoord_last, liftSimplexCoord_castSucc]
        rw [Fin.sum_univ_add]
        simp only [π]
        ring
      · rw [blockSum_apply]
        dsimp only [A]
        rw [Fin.lastCases_castSucc, Finset.sum_singleton, liftSimplexCoord_castSucc,
          liftSimplexCoord_castSucc]
    have hparam_sum :
        (fun idx : Fin (k + 1) ↦ ∑ r ∈ A idx, appendParam (n + k) (tailParam α (n + k)) αInf r) =
          appendParam k (tailParam (fun r ↦ α (n + r)) k) ((∑ i ∈ range n, α i) + αInf) := by
      funext idx
      refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · simp only [A, Fin.lastCases_last, appendParam_last]
        rw [Finset.sum_insert hnotMem, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        simp only [appendParam_last, appendParam_castSucc]
        have hpref : (∑ i : Fin n, tailParam α (n + k) (Fin.castAdd k i)) =
            ∑ i ∈ range n, α i := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ α i)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : (Fin.castAdd k i).1 + 1 < n + k := by
            simp only [Fin.val_castAdd]
            omega
          exact tailParam_of_lt hlt
        rw [hpref, add_comm]
      · simp only [A, Fin.lastCases_castSucc, Finset.sum_singleton, appendParam_castSucc]
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [tailParam_cast (add_assoc n k' 1).symm]
          have hna : Fin.cast (add_assoc n k' 1).symm (Fin.natAdd n (Fin.last k')) =
              Fin.last (n + k') := Fin.ext rfl
          rw [hna, tailParam_last, tailParam_last]
          exact tsum_congr fun r ↦ congrArg α (add_assoc n k' r)
        · have h1 : (Fin.natAdd n j'.castSucc).1 + 1 < n + (k' + 1) := by
            simp only [Fin.val_natAdd, Fin.val_castSucc]
            omega
          have h2 : j'.castSucc.1 + 1 < k' + 1 := Nat.succ_lt_succ j'.isLt
          rw [tailParam_of_lt h1, tailParam_of_lt h2]
          simp
    have hblock_comp : dropLastCoord k ∘ blockSum A ∘ liftSimplexCoord (n + k) = π := by
      funext z
      rw [Function.comp_apply, Function.comp_apply, hblock_lift z, dropLastCoord_liftSimplexCoord]
    have hdir := dirichletPartitionProperty A hAne hdisj hcov
      (appendParam_pos (tailParam_pos hα hsum (n + k)) hαInf)
    rw [hparam_sum, ← map_liftSimplexCoord_finiteDirichletMeasure
      (tailParam (fun r ↦ α (n + r)) k) ((∑ i ∈ range n, α i) + αInf)] at hdir
    have hdrop := congrArg (Measure.map (dropLastCoord k)) hdir
    rw [← map_liftSimplexCoord_finiteDirichletMeasure (tailParam α (n + k)) αInf,
      Measure.map_map (measurable_blockSum A) (measurable_liftSimplexCoord (n + k)),
      Measure.map_map (measurable_dropLastCoord k)
        ((measurable_blockSum A).comp (measurable_liftSimplexCoord (n + k))),
      hblock_comp,
      Measure.map_map (measurable_dropLastCoord k) (measurable_liftSimplexCoord k),
      show (dropLastCoord k ∘ liftSimplexCoord k) = id from
        funext (dropLastCoord_liftSimplexCoord k),
      Measure.map_id] at hdrop
    exact hT.trans hdrop

/-- Pushing `mu2Inf` forward along `InfiniteSimplex.lumpTail k` recovers the zero-padded
finite-dimensional residual measure `mu2Fin`. -/
theorem map_lumpTail_mu2Inf {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n k : ℕ) :
    (mu2Inf α αInf hα hsum hαInf n).map (InfiniteSimplex.lumpTail k) =
      (mu2Fin α αInf n k).map (InfiniteSimplex.padZero k) := by
  rw [mu2Inf_def, map_lumpTail_infiniteDirichletMeasure, finiteSimplexDirichlet_def, mu2Fin_def,
    finiteDirichletMeasure_mu2FinParam hα hsum hαInf n k]

/-! ### Intertwining with `lumpTail` and exact measure disintegration -/

/-- For `0 < k` and `x ∈ finiteSimplex n`, lumping the tail of `T_map n x y` at `n + k` agrees
with zero-padding `TFin n k x` applied to the truncated `k`-lumping of `y`. -/
theorem T_map_lumpTail {n k : ℕ} (hk : 0 < k) {x : Fin n → ℝ} (hx : x ∈ finiteSimplex n)
    (y : InfiniteSimplex) :
    InfiniteSimplex.lumpTail (n + k) (T_map n x y) =
      InfiniteSimplex.padZero (n + k)
        (TFin n k x (InfiniteSimplex.truncCoord k (InfiniteSimplex.lumpTail k y))) := by
  obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one] at hk_eq
  subst hk_eq
  let yk := InfiniteSimplex.truncCoord (k' + 1) (InfiniteSimplex.lumpTail (k' + 1) y)
  have hyk_mem : yk ∈ finiteSimplex (k' + 1) :=
    InfiniteSimplex.truncCoord_mem_finiteSimplex (k' + 1) _
  have hT_mem : TFin n (k' + 1) x yk ∈ finiteSimplex (n + (k' + 1)) :=
    TFin_mem_finiteSimplex hx hyk_mem
  have hsum_y : 1 - ∑ j : Fin (k' + 1), yk j = y.oneSubNorm := by
    have hsum_lump : ∑ j : Fin (k' + 1), yk j =
        ∑' j : ℕ, (InfiniteSimplex.lumpTail (k' + 1) y).coord j := by
      have hfin : ∑ j : Fin (k' + 1), yk j =
          ∑ j ∈ range (k' + 1), (InfiniteSimplex.lumpTail (k' + 1) y).coord j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (InfiniteSimplex.lumpTail (k' + 1) y).coord j)]
        simp only [yk, InfiniteSimplex.truncCoord_apply]
      rw [hfin]
      refine (tsum_eq_sum fun j hj ↦ ?_).symm
      have hge : k' + 1 ≤ j := by simpa [Finset.mem_range] using hj
      rw [InfiniteSimplex.coord_lumpTail_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hsum_lump, ← InfiniteSimplex.oneSubNorm_def,
      InfiniteSimplex.oneSubNorm_lumpTail (k' + 1) y (Nat.succ_pos k')]
  refine InfiniteSimplex.ext_coord fun i ↦ ?_
  rw [InfiniteSimplex.coord_padZero_of_mem hT_mem i]
  conv_lhs => rw [show n + (k' + 1) = (n + k') + 1 by omega, InfiniteSimplex.coord_lumpTail_succ]
  rcases lt_or_ge i n with hin | hni
  · have hi1 : i < n + k' := by omega
    have hi2 : i < n + (k' + 1) := by omega
    rw [ite_eq_left hi1, dite_eq_left hi2, coord_T_map_of_mem hx y i, dite_eq_left hin]
    have hcast : (⟨i, hi2⟩ : Fin (n + (k' + 1))) = Fin.castAdd (k' + 1) ⟨i, hin⟩ :=
      Fin.ext rfl
    rw [hcast, TFin_castAdd, hsum_y]
  · rcases lt_trichotomy i (n + k') with hik | hieq | hki
    · have hi2 : i < n + (k' + 1) := by omega
      rw [ite_eq_left hik, dite_eq_left hi2, coord_T_map_of_mem hx y i,
        dite_eq_right (not_lt.2 hni)]
      have hcast : (⟨i, hi2⟩ : Fin (n + (k' + 1))) = Fin.natAdd n ⟨i - n, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [hcast, TFin_natAdd]
      simp [yk, InfiniteSimplex.coord_lumpTail_succ, show i - n < k' by omega]
    · subst hieq
      have hi2 : n + k' < n + (k' + 1) := by omega
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, dite_eq_left hi2]
      have hcast : (⟨n + k', hi2⟩ : Fin (n + (k' + 1))) = Fin.natAdd n (Fin.last k') :=
        Fin.ext rfl
      rw [hcast, TFin_natAdd]
      simp only [yk, InfiniteSimplex.truncCoord_apply, Fin.val_last,
        InfiniteSimplex.coord_lumpTail_succ, lt_irrefl, ↓reduceIte]
      refine tsum_congr fun r ↦ ?_
      have hnot : ¬ n + k' + r < n := by omega
      rw [coord_T_map_of_mem hx y (n + k' + r), dite_eq_right hnot,
        show n + k' + r - n = k' + r by omega]
    · have hnot1 : ¬ i < n + k' := not_lt.2 hki.le
      have hne : i ≠ n + k' := hki.ne'
      have hnot2 : ¬ i < n + (k' + 1) := not_lt.2 hki
      rw [ite_eq_right hnot1, ite_eq_right hne, dite_eq_right hnot2]

/-- Exact measure disintegration on `InfiniteSimplex`: pushing `mu1.prod mu2Inf` forward along
`T_map n` equals `infiniteDirichletMeasure`. -/
theorem map_T_map_prod_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (n : ℕ) :
    ((mu1 α αInf n).prod (mu2Inf α αInf hα hsum hαInf n)).map (fun p ↦ T_map n p.1 p.2) =
      infiniteDirichletMeasure α αInf hα hsum hαInf := by
  let μ₁ := mu1 α αInf n
  let μ₂ := mu2Inf α αInf hα hsum hαInf n
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_mu1 hα hαInf n
  have _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_mu2Inf α αInf hα hsum hαInf n
  have _ : IsProbabilityMeasure (infiniteDirichletMeasure α αInf hα hsum hαInf) :=
    isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
  let P : Measure InfiniteSimplex := (μ₁.prod μ₂).map (fun p ↦ T_map n p.1 p.2)
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_T_map n).aemeasurable).2 inferInstance
  refine eq_of_eventually_map_lumpTail_eq (N := n + 1) fun m hm ↦ ?_
  have hk : 0 < m - n := by omega
  have hmk : n + (m - n) = m := by omega
  rw [← hmk]
  set k := m - n
  have hlhs_ae : P.map (InfiniteSimplex.lumpTail (n + k)) =
      (μ₁.prod μ₂).map (fun p ↦ InfiniteSimplex.padZero (n + k)
        (TFin n k p.1 (InfiniteSimplex.truncCoord k (InfiniteSimplex.lumpTail k p.2)))) := by
    rw [show P = (μ₁.prod μ₂).map (fun p ↦ T_map n p.1 p.2) from rfl,
      Measure.map_map (InfiniteSimplex.measurable_lumpTail (n + k)) (measurable_T_map n)]
    refine Measure.map_congr ?_
    have hae1 : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ finiteSimplex n :=
      Measure.quasiMeasurePreserving_fst.ae (by
        change ∀ᵐ x ∂mu1 α αInf n, x ∈ finiteSimplex n
        rw [mu1_def]
        exact ae_mem_finiteSimplex _ _)
    filter_upwards [hae1] with p hp
    exact T_map_lumpTail hk hp p.2
  have hm2_lump : (μ₂.map (InfiniteSimplex.lumpTail k)).map (InfiniteSimplex.truncCoord k) =
      mu2Fin α αInf n k := by
    rw [map_lumpTail_mu2Inf hα hsum hαInf n k,
      Measure.map_map (InfiniteSimplex.measurable_truncCoord k)
        (InfiniteSimplex.measurable_padZero k)]
    conv_rhs => rw [← Measure.map_id (μ := mu2Fin α αInf n k)]
    refine Measure.map_congr ?_
    have hae2 : ∀ᵐ z ∂mu2Fin α αInf n k, z ∈ finiteSimplex k := by
      rw [mu2Fin_def]
      exact ae_mem_finiteSimplex _ _
    filter_upwards [hae2] with z hz
    exact InfiniteSimplex.truncCoord_padZero_of_mem hz
  have hcomp_prod :
      (fun p : (Fin n → ℝ) × InfiniteSimplex ↦
        InfiniteSimplex.padZero (n + k)
          (TFin n k p.1 (InfiniteSimplex.truncCoord k (InfiniteSimplex.lumpTail k p.2)))) =
        InfiniteSimplex.padZero (n + k) ∘
          (fun q : (Fin n → ℝ) × (Fin k → ℝ) ↦ TFin n k q.1 q.2) ∘
          Prod.map id (InfiniteSimplex.truncCoord k ∘ InfiniteSimplex.lumpTail k) := rfl
  have hm_prod_map : Measurable
      (Prod.map (id : (Fin n → ℝ) → (Fin n → ℝ))
        (InfiniteSimplex.truncCoord k ∘ InfiniteSimplex.lumpTail k)) :=
    measurable_id.prodMap
      ((InfiniteSimplex.measurable_truncCoord k).comp (InfiniteSimplex.measurable_lumpTail k))
  rw [hlhs_ae, hcomp_prod,
    ← Measure.map_map (InfiniteSimplex.measurable_padZero (n + k))
      ((measurable_TFin n k).comp hm_prod_map),
    ← Measure.map_map (measurable_TFin n k) hm_prod_map,
    ← Measure.map_prod_map _ _ measurable_id
      ((InfiniteSimplex.measurable_truncCoord k).comp (InfiniteSimplex.measurable_lumpTail k)),
    Measure.map_id,
    ← Measure.map_map (InfiniteSimplex.measurable_truncCoord k)
      (InfiniteSimplex.measurable_lumpTail k),
    hm2_lump, show μ₁ = mu1 α αInf n from rfl, mu1_def, mu2Fin_def,
    map_TFin_finiteDirichletMeasure hα hsum hαInf n k hk,
    map_lumpTail_infiniteDirichletMeasure hα hsum hαInf (n + k), finiteSimplexDirichlet_def]

/-! ### Proposition 2.1 (`\label{projection}`, `main.tex:143-145`) -/

/-- Disintegration identity for bounded continuous functions on `InfiniteSimplex` under
`infiniteDirichletMeasure`. -/
theorem proposition_2_1_projection_boundedContinuous {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (n : ℕ)
    (F : BoundedContinuousFunction InfiniteSimplex ℝ) :
    ∫ z, F z ∂infiniteDirichletMeasure α αInf hα hsum hαInf =
      ∫ x, (∫ y, F (T_map n x y) ∂mu2Inf α αInf hα hsum hαInf n) ∂mu1 α αInf n := by
  have _ : IsProbabilityMeasure (mu1 α αInf n) := isProbabilityMeasure_mu1 hα hαInf n
  have _ : IsProbabilityMeasure (mu2Inf α αInf hα hsum hαInf n) :=
    isProbabilityMeasure_mu2Inf α αInf hα hsum hαInf n
  have hint : Integrable (fun p : (Fin n → ℝ) × InfiniteSimplex ↦ F (T_map n p.1 p.2))
      ((mu1 α αInf n).prod (mu2Inf α αInf hα hsum hαInf n)) :=
    Integrable.of_bound
      (F.continuous.measurable.comp (measurable_T_map n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun p ↦ F.norm_coe_le_norm _)
  rw [← map_T_map_prod_infiniteDirichletMeasure hα hsum hαInf n,
    integral_map (measurable_T_map n).aemeasurable F.continuous.aestronglyMeasurable]
  exact integral_prod (fun p : (Fin n → ℝ) × InfiniteSimplex ↦ F (T_map n p.1 p.2)) hint

/-- Disintegration identity for `C^1` cylindrical functions on `InfiniteSimplex` under
`infiniteDirichletMeasure`. -/
theorem proposition_2_1_projection {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) (n : ℕ) {F : InfiniteSimplex → ℝ}
    (hF : IsCylindricalC 1 F) :
    ∫ z, F z ∂infiniteDirichletMeasure α αInf hα hsum hαInf =
      ∫ x, (∫ y, F (T_map n x y) ∂mu2Inf α αInf hα hsum hαInf n) ∂mu1 α αInf n := by
  simpa only [IsCylindricalC.toBCF_apply] using
    proposition_2_1_projection_boundedContinuous hα hsum hαInf n hF.toBCF

end Papers.arxiv_1810_09359
