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

public import Papers.arxiv_1810_09359.InfiniteDirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-Dimensional Weak Approximations of `μ^{(∞)}_{α, α_∞}`

This module formalizes the finite-dimensional zero-padded approximations
`μ^{(m)}_{α, α_∞}` (`main.tex:101-103`) on `InfiniteSimplex` and proves:

* `finiteSimplexDirichlet`: the embedded finite-dimensional Dirichlet measure
  `μ^{(m)}_{α, α_∞}` on `InfiniteSimplex`.
* `map_lumpTail_infiniteDirichletMeasure`: pushing `infiniteDirichletMeasure` forward along
  `InfiniteSimplex.lumpTail m` recovers `finiteSimplexDirichlet α αInf m`.
* `finiteSimplexDirichlet_tendsto`: weak convergence of `finiteSimplexDirichlet α αInf m` to
  `infiniteDirichletMeasure` (`main.tex:103`).
* `eq_of_eventually_map_lumpTail_eq`: uniqueness of probability measures on `InfiniteSimplex`
  with eventually matching `lumpTail` pushforwards.
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory ProbabilityTheory Set Finset

namespace Papers.arxiv_1810_09359

/-- Embedded `m`-dimensional Dirichlet distribution `μ^{(m)}_{α, α_∞}` on `InfiniteSimplex`
(`main.tex:102`). -/
def finiteSimplexDirichlet (α : ℕ → ℝ) (αInf : ℝ) (m : ℕ) : Measure InfiniteSimplex :=
  (finiteDirichletMeasure m (tailParam α m) αInf).map (InfiniteSimplex.padZero m)

theorem finiteSimplexDirichlet_def (α : ℕ → ℝ) (αInf : ℝ) (m : ℕ) :
    finiteSimplexDirichlet α αInf m =
      (finiteDirichletMeasure m (tailParam α m) αInf).map (InfiniteSimplex.padZero m) := by
  simp only [finiteSimplexDirichlet]

theorem isProbabilityMeasure_finiteSimplexDirichlet {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (m : ℕ) :
    IsProbabilityMeasure (finiteSimplexDirichlet α αInf m) := by
  have : IsProbabilityMeasure (finiteDirichletMeasure m (tailParam α m) αInf) :=
    isProbabilityMeasure_finiteDirichletMeasure (tailParam_pos hα hsum m) hαInf
  exact (Measure.isProbabilityMeasure_map_iff
    (InfiniteSimplex.measurable_padZero m).aemeasurable).2 inferInstance

private theorem sum_filter_le_fin_eq_sum_range (k n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (k + n + 1) ↦ k ≤ j.1), f j.1) =
      ∑ r ∈ range (n + 1), f (k + r) := by
  refine Finset.sum_bij (fun j _ ↦ j.1 - k) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.2 (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨⟨k + r, by omega⟩, ?_, by simp⟩
    simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact congrArg f (by omega)

/-- Pushing `infiniteDirichletMeasure` forward along `InfiniteSimplex.lumpTail m` recovers the
embedded finite-dimensional approximation `finiteSimplexDirichlet α αInf m`. -/
theorem map_lumpTail_infiniteDirichletMeasure {α : ℕ → ℝ} (hα : ∀ i, 0 < α i)
    (hsum : Summable α) {αInf : ℝ} (hαInf : 0 < αInf) (m : ℕ) :
    (infiniteDirichletMeasure α αInf hα hsum hαInf).map (InfiniteSimplex.lumpTail m) =
      finiteSimplexDirichlet α αInf m := by
  rcases m with _ | k
  · have hpad0 : InfiniteSimplex.padZero 0 = fun _ ↦ (0 : InfiniteSimplex) := by
      funext z
      refine InfiniteSimplex.ext_coord fun i ↦ ?_
      rw [InfiniteSimplex.coord_padZero_of_ge 0 z (Nat.zero_le i), InfiniteSimplex.coord_zero]
    have hlump0 : InfiniteSimplex.lumpTail 0 = fun _ ↦ (0 : InfiniteSimplex) := by
      funext x
      exact InfiniteSimplex.lumpTail_zero x
    have : IsProbabilityMeasure (finiteDirichletMeasure 0 (tailParam α 0) αInf) :=
      isProbabilityMeasure_finiteDirichletMeasure (tailParam_pos hα hsum 0) hαInf
    have : IsProbabilityMeasure (infiniteDirichletMeasure α αInf hα hsum hαInf) :=
      isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
    rw [finiteSimplexDirichlet_def, hlump0, hpad0, Measure.map_const, Measure.map_const]
    simp
  · let μ := infiniteDirichletMeasure α αInf hα hsum hαInf
    let ψTail : InfiniteSimplex → Fin (k + 1) → ℝ := fun x ↦
      Fin.lastCases (∑' r, x.coord (k + r)) (fun i : Fin k ↦ x.coord i.1)
    let ψCoord : InfiniteSimplex → Fin (k + 2) → ℝ := fun x ↦
      Fin.lastCases x.oneSubNorm (ψTail x)
    let ψ : InfiniteSimplex → EuclideanSpace ℝ (Fin (k + 2)) := fun x ↦
      (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (ψCoord x)
    let ψmTail : ℕ → InfiniteSimplex → Fin (k + 1) → ℝ := fun n x ↦
      Fin.lastCases (∑ r ∈ range (n + 1), x.coord (k + r)) (fun i : Fin k ↦ x.coord i.1)
    let ψmCoord : ℕ → InfiniteSimplex → Fin (k + 2) → ℝ := fun n x ↦
      Fin.lastCases (1 - ∑ j ∈ range (k + n + 1), x.coord j) (ψmTail n x)
    let ψm : ℕ → InfiniteSimplex → EuclideanSpace ℝ (Fin (k + 2)) := fun n x ↦
      (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (ψmCoord n x)
    let am : ℕ → Fin (k + 2) → ℝ := fun n ↦
      Fin.lastCases ((∑' r, α (k + n + 1 + r)) + αInf)
        (Fin.lastCases (∑ r ∈ range (n + 1), α (k + r)) (fun i : Fin k ↦ α i.1))
    let a : Fin (k + 2) → ℝ := appendParam (k + 1) (tailParam α (k + 1)) αInf
    have hψm_cont (n : ℕ) : Continuous (ψm n) := by
      refine (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp
        (continuous_pi fun idx ↦ ?_)
      refine Fin.lastCases (motive := fun idx ↦ Continuous fun x ↦ ψmCoord n x idx)
        ?_ (fun j ↦ ?_) idx
      · simp only [ψmCoord, Fin.lastCases_last]
        have hc (j : ℕ) : Continuous fun x : InfiniteSimplex ↦ x.coord j :=
          InfiniteSimplex.continuous_coord j
        exact continuous_const.sub (by fun_prop)
      · simp only [ψmCoord, Fin.lastCases_castSucc]
        refine Fin.lastCases (motive := fun j ↦ Continuous fun x ↦ ψmTail n x j)
          ?_ (fun i ↦ ?_) j
        · simp only [ψmTail, Fin.lastCases_last]
          have hc (r : ℕ) : Continuous fun x : InfiniteSimplex ↦ x.coord (k + r) :=
            InfiniteSimplex.continuous_coord (k + r)
          fun_prop
        · simp only [ψmTail, Fin.lastCases_castSucc]
          exact InfiniteSimplex.continuous_coord i.1
    have hψ_cont : Continuous ψ := by
      refine (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp
        (continuous_pi fun idx ↦ ?_)
      refine Fin.lastCases (motive := fun idx ↦ Continuous fun x ↦ ψCoord x idx)
        ?_ (fun j ↦ ?_) idx
      · simp only [ψCoord, Fin.lastCases_last]
        exact InfiniteSimplex.continuous_oneSubNorm
      · simp only [ψCoord, Fin.lastCases_castSucc]
        refine Fin.lastCases (motive := fun j ↦ Continuous fun x ↦ ψTail x j)
          ?_ (fun i ↦ ?_) j
        · simp only [ψTail, Fin.lastCases_last]
          have htail_eq : (fun x : InfiniteSimplex ↦ ∑' r, x.coord (k + r)) =
              fun x ↦ (∑' i, x.coord i) - ∑ i ∈ range k, x.coord i := by
            funext x
            have hadd := x.summable_coord.sum_add_tsum_nat_add k
            simp_rw [add_comm _ k] at hadd
            linarith
          rw [htail_eq]
          have hc (i : ℕ) : Continuous fun x : InfiniteSimplex ↦ x.coord i :=
            InfiniteSimplex.continuous_coord i
          exact InfiniteSimplex.continuous_tsum_coord.sub (by fun_prop)
        · simp only [ψTail, Fin.lastCases_castSucc]
          exact InfiniteSimplex.continuous_coord i.1
    have hψ_tend (x : InfiniteSimplex) : Tendsto (fun n ↦ ψm n x) atTop (𝓝 (ψ x)) := by
      refine ((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.2 fun idx ↦ ?_)
      refine Fin.lastCases
        (motive := fun idx ↦ Tendsto (fun n ↦ ψmCoord n x idx) atTop (𝓝 (ψCoord x idx)))
        ?_ (fun j ↦ ?_) idx
      · simp only [ψmCoord, ψCoord, Fin.lastCases_last]
        have hS : Tendsto (fun n ↦ ∑ j ∈ range (k + n + 1), x.coord j) atTop
            (𝓝 (∑' j, x.coord j)) := by
          have h1 := x.summable_coord.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (k + 1))
          refine h1.congr fun n ↦ ?_
          rw [Function.comp_apply, show n + (k + 1) = k + n + 1 by omega]
        simpa [InfiniteSimplex.oneSubNorm_def] using tendsto_const_nhds.sub hS
      · simp only [ψmCoord, ψCoord, Fin.lastCases_castSucc]
        refine Fin.lastCases
          (motive := fun j ↦ Tendsto (fun n ↦ ψmTail n x j) atTop (𝓝 (ψTail x j)))
          ?_ (fun i ↦ ?_) j
        · simp only [ψmTail, ψTail, Fin.lastCases_last]
          have htail : Summable fun r ↦ x.coord (k + r) :=
            x.summable_coord.comp_injective (add_right_injective k)
          exact htail.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        · simp only [ψmTail, ψTail, Fin.lastCases_castSucc]
          exact tendsto_const_nhds
    have ham_pos (n : ℕ) (idx : Fin (k + 2)) : 0 < am n idx := by
      refine Fin.lastCases (motive := fun idx ↦ 0 < am n idx) ?_
        (fun j ↦ Fin.lastCases (motive := fun j ↦ 0 < am n j.castSucc) ?_
          (fun i ↦ ?_) j) idx
      · simp only [am, Fin.lastCases_last]
        exact add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf
      · simp only [am, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact Finset.sum_pos (fun r _ ↦ hα (k + r)) ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
      · simp only [am, Fin.lastCases_castSucc]
        exact hα i.1
    have ha_pos (idx : Fin (k + 2)) : 0 < a idx :=
      appendParam_pos (tailParam_pos hα hsum (k + 1)) hαInf idx
    have ha_tend (idx : Fin (k + 2)) : Tendsto (fun n ↦ am n idx) atTop (𝓝 (a idx)) := by
      refine Fin.lastCases (motive := fun idx ↦ Tendsto (fun n ↦ am n idx) atTop (𝓝 (a idx))) ?_
        (fun j ↦ Fin.lastCases
          (motive := fun j ↦ Tendsto (fun n ↦ am n j.castSucc) atTop (𝓝 (a j.castSucc)))
          ?_ (fun i ↦ ?_) j) idx
      · have ht : Tendsto (fun n ↦ ∑' r, α (k + n + 1 + r)) atTop (𝓝 0) := by
          have h1 := (tendsto_tail_tsum_zero hsum).comp (tendsto_add_atTop_nat (k + 1))
          refine h1.congr fun n ↦ tsum_congr fun r ↦ ?_
          dsimp only
          exact congrArg α (by omega)
        simpa [am, a] using ht.add tendsto_const_nhds
      · have htail : Summable fun r ↦ α (k + r) :=
          hsum.comp_injective (add_right_injective k)
        simp only [am, a, Fin.lastCases_castSucc, Fin.lastCases_last, appendParam_castSucc,
          tailParam_last]
        exact htail.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      · have hlt : i.castSucc.1 + 1 < k + 1 := Nat.succ_lt_succ i.isLt
        simp only [am, a, Fin.lastCases_castSucc, appendParam_castSucc, tailParam_of_lt hlt]
        exact tendsto_const_nhds
    have hmarg (n : ℕ) : μ.map (ψm n) = TauCeti.Probability.dirichletMeasure (am n) := by
      let A : Fin (k + 2) → Finset (Fin (k + n + 2)) :=
        Fin.lastCases {Fin.last (k + n + 1)}
          (Fin.lastCases
            ((Finset.univ.filter (fun j : Fin (k + n + 1) ↦ k ≤ j.1)).image Fin.castSucc)
            (fun i : Fin k ↦ {(Fin.castLE (by omega : k ≤ k + n + 1) i).castSucc}))
      have hAne (idx : Fin (k + 2)) : (A idx).Nonempty := by
        refine Fin.lastCases (motive := fun idx ↦ (A idx).Nonempty) ?_
          (fun j ↦ Fin.lastCases (motive := fun j ↦ (A j.castSucc).Nonempty) ?_
            (fun i ↦ ?_) j) idx
        · exact ⟨Fin.last (k + n + 1), by simp [A]⟩
        · refine ⟨(⟨k, by omega⟩ : Fin (k + n + 1)).castSucc, ?_⟩
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨k, by omega⟩, le_rfl, rfl⟩
        · exact ⟨(Fin.castLE (by omega : k ≤ k + n + 1) i).castSucc, by simp [A]⟩
      have hdisj : Pairwise (Function.onFun Disjoint A) := by
        intro idx₁ idx₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro r hr₁ hr₂
        revert hne hr₁ hr₂
        refine Fin.lastCases ?_ (fun j₁ ↦ Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁) idx₁ <;>
          refine Fin.lastCases ?_ (fun j₂ ↦ Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂) idx₂
        · intro hne _ _
          exact hne rfl
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          rcases hr₂ with ⟨j, _, hj⟩
          exact Fin.castSucc_ne_last j (hj.trans hr₁)
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_singleton]
            at hr₁ hr₂
          exact Fin.castSucc_ne_last _ (hr₂.symm.trans hr₁)
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr₁ hr₂
          rcases hr₁ with ⟨j, _, hj⟩
          exact Fin.castSucc_ne_last j (hj.trans hr₂)
        · intro hne _ _
          exact hne rfl
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr₁ hr₂
          rcases hr₁ with ⟨j, hj, hjr⟩
          have hval : j.1 = i₂.1 := by
            have := congrArg Fin.val (hjr.trans hr₂)
            simpa using this
          omega
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_singleton]
            at hr₁ hr₂
          exact Fin.castSucc_ne_last _ (hr₁.symm.trans hr₂)
        · intro _ hr₁ hr₂
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          rcases hr₂ with ⟨j, hj, hjr⟩
          have hval : j.1 = i₁.1 := by
            have := congrArg Fin.val (hjr.trans hr₁)
            simpa using this
          omega
        · intro hne hr₁ hr₂
          simp only [A, Fin.lastCases_castSucc, Finset.mem_singleton] at hr₁ hr₂
          have hval : i₁ = i₂ := Fin.ext (by
            have := congrArg Fin.val (hr₁.symm.trans hr₂)
            simpa using this)
          subst hval
          exact hne rfl
      have hcov (r : Fin (k + n + 2)) : ∃ idx : Fin (k + 2), r ∈ A idx := by
        refine Fin.lastCases ⟨Fin.last (k + 1), by simp [A]⟩ (fun j ↦ ?_) r
        by_cases hj : j.1 < k
        · refine ⟨(⟨j.1, hj⟩ : Fin k).castSucc.castSucc, ?_⟩
          simp only [A, Fin.lastCases_castSucc, Finset.mem_singleton]
          exact Fin.ext rfl
        · refine ⟨(Fin.last k).castSucc, ?_⟩
          simp only [A, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, not_lt.1 hj, rfl⟩
      have hlift : (μ.map (InfiniteSimplex.truncCoord (k + n + 1))).map
          (liftSimplexCoord (k + n + 1)) =
          TauCeti.Probability.dirichletMeasure (appendParam (k + n + 1)
            (fun j : Fin (k + n + 1) ↦ α j.1) ((∑' r, α (k + n + 1 + r)) + αInf)) := by
        rw [map_truncCoord_infiniteDirichletMeasure hα hsum hαInf (k + n + 1),
          map_liftSimplexCoord_finiteDirichletMeasure]
      have hcomp : ψm n =
          blockSum A ∘ liftSimplexCoord (k + n + 1) ∘
            InfiniteSimplex.truncCoord (k + n + 1) := by
        funext x
        ext idx
        refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) idx
        · simp [ψm, ψmCoord, blockSum_apply, A, Fin.sum_univ_eq_sum_range]
        · simp only [ψm, ψmCoord, ψmTail, Function.comp_apply, blockSum_apply, A,
            PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
          simp_rw [liftSimplexCoord_castSucc, InfiniteSimplex.truncCoord_apply]
          exact (sum_filter_le_fin_eq_sum_range k n x.coord).symm
        · simp only [ψm, ψmCoord, ψmTail, Function.comp_apply, blockSum_apply, A,
            PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc,
            Finset.sum_singleton, liftSimplexCoord_castSucc, InfiniteSimplex.truncCoord_apply]
          rfl
      rw [hcomp, ← Measure.map_map (measurable_blockSum A)
          ((measurable_liftSimplexCoord (k + n + 1)).comp
            (InfiniteSimplex.measurable_truncCoord (k + n + 1))),
        ← Measure.map_map (measurable_liftSimplexCoord (k + n + 1))
          (InfiniteSimplex.measurable_truncCoord (k + n + 1)), hlift,
        dirichletPartitionProperty A hAne hdisj hcov
          (appendParam_pos (fun j ↦ hα j.1)
            (add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ (hα _).le) hαInf))]
      congr 1
      funext idx
      refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) idx
      · simp [A, am]
      · simp only [A, am, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
        simp_rw [appendParam_castSucc]
        exact sum_filter_le_fin_eq_sum_range k n α
      · simp only [A, am, Fin.lastCases_castSucc, Finset.sum_singleton, appendParam_castSucc]
        rfl
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
    have hψ : μ.map ψ =
        TauCeti.Probability.dirichletMeasure (appendParam (k + 1) (tailParam α (k + 1)) αInf) :=
      dirichlet_weak_limit_eq hψm_cont hψ_cont hψ_tend ham_pos ha_pos ha_tend hmarg
    have hlump_comp : InfiniteSimplex.lumpTail (k + 1) =
        InfiniteSimplex.padZero (k + 1) ∘ dropLastCoord (k + 1) ∘ ψ := by
      funext x
      let z : Fin (k + 1) → ℝ := dropLastCoord (k + 1) (ψ x)
      have hz_mem : z ∈ finiteSimplex (k + 1) := by
        rw [mem_finiteSimplex_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [z, dropLastCoord_apply, ψ, ψCoord, ψTail,
              PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
            exact tsum_nonneg fun _ ↦ x.coord_nonneg _
          · simp only [z, dropLastCoord_apply, ψ, ψCoord, ψTail,
              PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc]
            exact x.coord_nonneg _
        · rw [Fin.sum_univ_castSucc]
          have hpref : (∑ i : Fin k, z i.castSucc) = ∑ i ∈ range k, x.coord i := by
            rw [← Fin.sum_univ_eq_sum_range (fun i ↦ x.coord i)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [z, ψ, ψCoord, ψTail]
          have hlast : z (Fin.last k) = ∑' r, x.coord (k + r) := by
            simp [z, ψ, ψCoord, ψTail]
          rw [hpref, hlast]
          simp_rw [add_comm k]
          rw [x.summable_coord.sum_add_tsum_nat_add k]
          exact x.tsum_coord_le_one
      refine InfiniteSimplex.ext_coord fun i ↦ ?_
      rw [Function.comp_apply, Function.comp_apply,
        InfiniteSimplex.coord_padZero_of_mem hz_mem i, InfiniteSimplex.coord_lumpTail_succ]
      rcases lt_trichotomy i k with hik | hik_eq | hki
      · have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
        rw [dite_eq_left hik1, ite_eq_left hik]
        have hcast : (⟨i, hik1⟩ : Fin (k + 1)) = (⟨i, hik⟩ : Fin k).castSucc := rfl
        simp only [z, dropLastCoord_apply, ψ, ψCoord, ψTail,
          PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc]
        rw [hcast, Fin.lastCases_castSucc]
      · rw [hik_eq]
        have hk1 : k < k + 1 := Nat.lt_succ_self k
        rw [dite_eq_left hk1, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
        have hlast : (⟨k, hk1⟩ : Fin (k + 1)) = Fin.last k := rfl
        simp only [z, dropLastCoord_apply, ψ, ψCoord, ψTail,
          PiLp.continuousLinearEquiv_symm_apply, Fin.lastCases_castSucc]
        rw [hlast, Fin.lastCases_last]
      · have hnot1 : ¬ i < k + 1 := not_lt.2 hki
        have hnot2 : ¬ i < k := not_lt.2 (Nat.le_of_lt hki)
        have hne : i ≠ k := hki.ne'
        rw [dite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hne]
    rw [hlump_comp,
      ← Measure.map_map (InfiniteSimplex.measurable_padZero (k + 1))
        ((measurable_dropLastCoord (k + 1)).comp hψ_cont.measurable),
      ← Measure.map_map (measurable_dropLastCoord (k + 1)) hψ_cont.measurable,
      hψ, ← map_liftSimplexCoord_finiteDirichletMeasure (tailParam α (k + 1)) αInf,
      Measure.map_map (measurable_dropLastCoord (k + 1)) (measurable_liftSimplexCoord (k + 1)),
      show (dropLastCoord (k + 1) ∘ liftSimplexCoord (k + 1)) = id from
        funext (dropLastCoord_liftSimplexCoord (k + 1)),
      Measure.map_id, finiteSimplexDirichlet_def]

private theorem tendsto_map_lumpTail (μ : Measure InfiniteSimplex) [IsProbabilityMeasure μ] :
    Tendsto
      (fun m ↦ @Measure.toProbabilityMeasure InfiniteSimplex _
        (μ.map (InfiniteSimplex.lumpTail m))
        ((Measure.isProbabilityMeasure_map_iff
          (InfiniteSimplex.measurable_lumpTail m).aemeasurable).2 inferInstance))
      atTop (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hint_m (m : ℕ) :
      ∫ y, g y ∂(μ.map (InfiniteSimplex.lumpTail m)) =
        ∫ x, g (InfiniteSimplex.lumpTail m x) ∂μ :=
    integral_map (InfiniteSimplex.measurable_lumpTail m).aemeasurable
      g.continuous.aestronglyMeasurable
  simp_rw [Measure.coe_toProbabilityMeasure, hint_m]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
    (fun m ↦ (g.continuous.comp
      (InfiniteSimplex.continuous_lumpTail m)).measurable.aestronglyMeasurable)
    (integrable_const ‖g‖) (fun m ↦ ae_of_all _ fun x ↦ g.norm_coe_le_norm _)
    (ae_of_all _ fun x ↦
      g.continuous.continuousAt.tendsto.comp (InfiniteSimplex.tendsto_lumpTail x))

/-- Weak convergence of `finiteSimplexDirichlet α αInf m` to `infiniteDirichletMeasure`
(`main.tex:103`). -/
theorem finiteSimplexDirichlet_tendsto {α : ℕ → ℝ} (hα : ∀ i, 0 < α i) (hsum : Summable α)
    {αInf : ℝ} (hαInf : 0 < αInf) :
    Tendsto
      (fun m ↦ @Measure.toProbabilityMeasure InfiniteSimplex _
        (finiteSimplexDirichlet α αInf m)
        (isProbabilityMeasure_finiteSimplexDirichlet hα hsum hαInf m))
      atTop
      (𝓝 (@Measure.toProbabilityMeasure InfiniteSimplex _
        (infiniteDirichletMeasure α αInf hα hsum hαInf)
        (isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf))) := by
  let μ := infiniteDirichletMeasure α αInf hα hsum hαInf
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_infiniteDirichletMeasure α αInf hα hsum hαInf
  have hcongr :
      (fun m ↦ @Measure.toProbabilityMeasure InfiniteSimplex _
        (finiteSimplexDirichlet α αInf m)
        (isProbabilityMeasure_finiteSimplexDirichlet hα hsum hαInf m)) =
      fun m ↦ @Measure.toProbabilityMeasure InfiniteSimplex _
        (μ.map (InfiniteSimplex.lumpTail m))
        ((Measure.isProbabilityMeasure_map_iff
          (InfiniteSimplex.measurable_lumpTail m).aemeasurable).2 inferInstance) := by
    funext m
    exact Subtype.ext (map_lumpTail_infiniteDirichletMeasure hα hsum hαInf m).symm
  rw [hcongr]
  exact tendsto_map_lumpTail μ

/-- Two probability measures on `InfiniteSimplex` whose `lumpTail m` pushforwards agree for all
sufficiently large `m` are equal. -/
theorem eq_of_eventually_map_lumpTail_eq {P Q : Measure InfiniteSimplex}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {N : ℕ}
    (h : ∀ m ≥ N, P.map (InfiniteSimplex.lumpTail m) = Q.map (InfiniteSimplex.lumpTail m)) :
    P = Q := by
  let seqP : ℕ → ProbabilityMeasure InfiniteSimplex := fun m ↦
    @Measure.toProbabilityMeasure InfiniteSimplex _
      (P.map (InfiniteSimplex.lumpTail (m + N)))
      ((Measure.isProbabilityMeasure_map_iff
        (InfiniteSimplex.measurable_lumpTail (m + N)).aemeasurable).2 inferInstance)
  let seqQ : ℕ → ProbabilityMeasure InfiniteSimplex := fun m ↦
    @Measure.toProbabilityMeasure InfiniteSimplex _
      (Q.map (InfiniteSimplex.lumpTail (m + N)))
      ((Measure.isProbabilityMeasure_map_iff
        (InfiniteSimplex.measurable_lumpTail (m + N)).aemeasurable).2 inferInstance)
  have hP : Tendsto seqP atTop (𝓝 P.toProbabilityMeasure) :=
    (tendsto_map_lumpTail P).comp (tendsto_add_atTop_nat N)
  have hQ : Tendsto seqQ atTop (𝓝 Q.toProbabilityMeasure) :=
    (tendsto_map_lumpTail Q).comp (tendsto_add_atTop_nat N)
  have heq : seqP = seqQ :=
    funext fun m ↦ Subtype.ext (h (m + N) (Nat.le_add_left N m))
  rw [heq] at hP
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hP hQ)

end Papers.arxiv_1810_09359
