module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat,
   "A new construction of the degree of maximal monotone maps", arXiv:1805.07335 (v2),
   https://arxiv.org/abs/1805.07335. Dedicated to the public domain (2018) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_1805_07335.MaximalPerturbation

import PaperLib.Analysis.NormedSpace.DualityMap
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# De Figueiredo's Theorem for Maximal Monotone Operators

Section 3 of Mohammad Niksirat (`arXiv:1805.07335v2`, lines 488–528):
De Figueiredo's 1971 fixed-point / zero-inclusion theorem
(`exists_mem_closedBall_zero_mem_of_notMem_perturbDuality_sphere`), proved via the maximal monotone
topological degree and the affine duality homotopy $h(t, x) = (1 - t) T(x) + t \{J(x)\}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.07335v2`), Section 3:
- Theorem 3.1 (De Figueiredo, lines 488–528)
-/

public section

open Bornology Filter Function Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1805_07335

universe u

section DeFigueiredo

/-- **De Figueiredo's Theorem (1971)** (`main.tex` Theorem 3.1, lines 488–528):
if $X$ is a separable, reflexive, uniformly convex and uniformly smooth real Banach space,
$T : X \to 2^{X^*}$ is maximal monotone on $X$, and
$0 \notin (T + \lambda J)(S_r)$ for every $\lambda > 0$, then there exists
$u \in \overline{B}_r(0)$ such that $0 \in T(u)$ (without requiring `IsBoundedMap T`). -/
theorem exists_mem_closedBall_zero_mem_of_notMem_perturbDuality_sphere {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [NormedSpace.IsUniformlySmooth X] (F : BrowderTonFiltration X)
    {T : X → Set (StrongDual ℝ X)} (hT : IsMaximalMonotoneOnSpace T)
    {r : ℝ} (hr : 0 < r)
    (hno_sphere : ∀ lam : ℝ, 0 < lam →
      (0 : StrongDual ℝ X) ∉
        setImage (perturbDuality (ContinuousLinearMap.id ℝ X) T lam) (Metric.sphere (0 : X) r)) :
    ∃ u ∈ Metric.closedBall (0 : X) r, (0 : StrongDual ℝ X) ∈ T u := by
  by_contra! hall
  have hT_along : IsMaximalMonotoneAlong (ContinuousLinearMap.id ℝ X) T :=
    isMaximalMonotoneOnSpace_def T ▸ hT
  have hfr_eq : frontier (Metric.ball (0 : X) r) = Metric.sphere (0 : X) r :=
    frontier_ball (0 : X) hr.ne'
  have h0_not_cl_T : (0 : StrongDual ℝ X) ∉
      closure (setImage T (frontier (Metric.ball (0 : X) r))) := by
    rw [hfr_eq]
    intro hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    choose u hu_sph hu_mem using fun k ↦ mem_setImage_iff.mp (hseq_mem k)
    have hu_closed (k : ℕ) : u k ∈ Metric.closedBall (0 : X) r :=
      Metric.sphere_subset_closedBall (hu_sph k)
    have hu_bdd : Bornology.IsBounded (Set.range u) :=
      Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr hu_closed)
    obtain ⟨u₀, φ, hφ, hu_weak⟩ := exists_subseq_weak_uc hu_bdd
    have hu₀_mem : u₀ ∈ Metric.closedBall (0 : X) r :=
      weakLimit_mem_closedBall (fun k ↦ hu_closed (φ k)) hu_weak
    have h0_mem : (0 : StrongDual ℝ X) ∈ T u₀ := by
      have hT' := hT
      rw [isMaximalMonotoneOnSpace_def, isMaximalMonotoneAlong_def,
        isMaximalMonotoneGraphAlong_def] at hT'
      refine hT'.1.2 fun {x xstar} hxstar ↦ ?_
      have hseq_nonneg (k : ℕ) : 0 ≤ (xstar - seq (φ k)) (x - u (φ k)) := by
        simpa only [ContinuousLinearMap.id_apply] using hT'.1.1 hxstar (hu_mem (φ k))
      have hlim_pair : Tendsto (fun k ↦ (xstar - seq (φ k)) (x - u (φ k))) atTop
          (𝓝 ((xstar - 0) (x - u₀))) := by
        have hf_tend : Tendsto (fun k ↦ xstar - seq (φ k)) atTop (𝓝 (xstar - 0)) :=
          tendsto_const_nhds.sub (hseq_lim.comp hφ.tendsto_atTop)
        have hu_w : Tendsto (fun k ↦ toWeakSpace ℝ X (x - u (φ k))) atTop
            (𝓝 (toWeakSpace ℝ X (x - u₀))) := by
          rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
          intro g
          have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak g
          simpa only [map_sub] using tendsto_const_nhds.sub hev
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hδ2 : 0 < δ / 2 := by positivity
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hf_tend)
          (δ / (2 * (‖x‖ + r + 1))) (div_pos hδ (by positivity))
        have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_w (xstar - 0)
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp heval) (δ / 2) hδ2
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have hn1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
        have hn2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
        rw [dist_eq_norm] at hn1
        rw [Real.dist_eq] at hn2 ⊢
        have hbound : |((xstar - seq (φ k)) - (xstar - 0)) (x - u (φ k))| < δ / 2 := by
          have hx_norm : ‖x - u (φ k)‖ ≤ ‖x‖ + r + 1 := by
            have hu_n : ‖u (φ k)‖ = r := by
              simpa [mem_sphere_zero_iff_norm] using hu_sph (φ k)
            calc
              ‖x - u (φ k)‖ ≤ ‖x‖ + ‖u (φ k)‖ := norm_sub_le x _
              _ = ‖x‖ + r := by rw [hu_n]
              _ ≤ ‖x‖ + r + 1 := by linarith
          calc
            |((xstar - seq (φ k)) - (xstar - 0)) (x - u (φ k))| ≤
                ‖(xstar - seq (φ k)) - (xstar - 0)‖ * ‖x - u (φ k)‖ :=
              ((xstar - seq (φ k)) - (xstar - 0)).le_opNorm _
            _ ≤ ‖(xstar - seq (φ k)) - (xstar - 0)‖ * (‖x‖ + r + 1) :=
              mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
            _ < (δ / (2 * (‖x‖ + r + 1))) * (‖x‖ + r + 1) :=
              mul_lt_mul_of_pos_right hn1 (by positivity)
            _ = δ / 2 := by field_simp [(by positivity : ‖x‖ + r + 1 ≠ 0)]
        have hsplit : (xstar - seq (φ k)) (x - u (φ k)) - (xstar - 0) (x - u₀) =
            ((xstar - seq (φ k)) - (xstar - 0)) (x - u (φ k)) +
            ((xstar - 0) (x - u (φ k)) - (xstar - 0) (x - u₀)) := by
          simp only [sub_apply]; ring
        rw [hsplit]
        exact (abs_add_le _ _).trans_lt (by linarith [abs_lt.mp hn2])
      simpa only [ContinuousLinearMap.id_apply] using ge_of_tendsto' hlim_pair hseq_nonneg
    exact hall u₀ hu₀_mem h0_mem
  have hhom_gap : (0 : StrongDual ℝ X) ∉
      closure (setImage (fun p : Set.Icc (0 : ℝ) 1 × X ↦ affineDualityHomotopy T p.1.1 p.2)
        (Set.univ ×ˢ frontier (Metric.ball (0 : X) r))) := by
    rw [hfr_eq]
    intro hcl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    choose p hp_ex using fun k ↦ mem_setImage_iff.mp (hseq_mem k)
    have hp_mem : ∀ k, p k ∈ Set.univ ×ˢ Metric.sphere (0 : X) r := fun k ↦ (hp_ex k).1
    choose ustar hustar_and using fun k ↦ mem_affineDualityHomotopy_iff.mp (hp_ex k).2
    have hustar : ∀ k, ustar k ∈ T (p k).2 := fun k ↦ (hustar_and k).1
    have hseq_eq : ∀ k, seq k =
        (1 - (p k).1.1) • ustar k + (p k).1.1 • NormedSpace.dualityMap ℝ (p k).2 :=
      fun k ↦ (hustar_and k).2
    let t : ℕ → ℝ := fun k ↦ (p k).1.1
    have ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ (p k).1.2
    let u : ℕ → X := fun k ↦ (p k).2
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : X) r := fun k ↦ (hp_mem k).2
    have hu_closed (k : ℕ) : u k ∈ Metric.closedBall (0 : X) r :=
      Metric.sphere_subset_closedBall (hu_sph k)
    obtain ⟨t₀, ht₀, φ₁, hφ₁, ht_tend⟩ := isCompact_Icc.tendsto_subseq ht
    have hu_bdd : Bornology.IsBounded (Set.range fun k ↦ u (φ₁ k)) :=
      Metric.isBounded_closedBall.subset (Set.range_subset_iff.mpr fun k ↦ hu_closed (φ₁ k))
    obtain ⟨u₀, φ₂, hφ₂, hu_weak⟩ := exists_subseq_weak_uc hu_bdd
    set ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hψ : StrictMono ψ := hφ₁.comp hφ₂
    have ht_ψ : Tendsto (fun k ↦ t (ψ k)) atTop (𝓝 t₀) := ht_tend.comp hφ₂.tendsto_atTop
    have hu₀_mem : u₀ ∈ Metric.closedBall (0 : X) r :=
      weakLimit_mem_closedBall (fun k ↦ hu_closed (ψ k)) hu_weak
    by_cases ht₀0 : t₀ = 0
    · have h1t_lim : Tendsto (fun k ↦ 1 - t (ψ k)) atTop (𝓝 1) := by
        simpa [ht₀0] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub ht_ψ
      have hev_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) < 1 - t (ψ k) :=
        h1t_lim.eventually (Ioi_mem_nhds (by norm_num))
      have hustar_tend : Tendsto (fun k ↦ ustar (ψ k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hrem : Tendsto (fun k ↦ 2 * (‖seq (ψ k)‖ + t (ψ k) * r)) atTop (𝓝 0) := by
          have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (hseq_lim.comp hψ.tendsto_atTop)
          have h2 : Tendsto (fun k ↦ t (ψ k) * r) atTop (𝓝 0) := by
            simpa [ht₀0] using ht_ψ.mul_const r
          simpa using (h1.add h2).const_mul 2
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrem
        filter_upwards [hev_half] with k hk
        have hk_pos : 0 < 1 - t (ψ k) := by linarith
        have hu_n : ‖u (ψ k)‖ = r := by simpa [mem_sphere_zero_iff_norm] using hu_sph (ψ k)
        have h1 : (1 - t (ψ k)) • ustar (ψ k) =
            seq (ψ k) - t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k)) :=
          eq_sub_of_add_eq (hseq_eq (ψ k)).symm
        have h2 : (1 - t (ψ k)) * ‖ustar (ψ k)‖ ≤ ‖seq (ψ k)‖ + t (ψ k) * r := by
          calc
            (1 - t (ψ k)) * ‖ustar (ψ k)‖ = ‖(1 - t (ψ k)) • ustar (ψ k)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
            _ = ‖seq (ψ k) - t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k))‖ := by rw [h1]
            _ ≤ ‖seq (ψ k)‖ + ‖t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k))‖ := norm_sub_le _ _
            _ = ‖seq (ψ k)‖ + t (ψ k) * r := by
              rw [norm_smul, Real.norm_of_nonneg (ht (ψ k)).1, NormedSpace.norm_dualityMap, hu_n]
        nlinarith [norm_nonneg (ustar (ψ k))]
      have h0_T_cl : (0 : StrongDual ℝ X) ∈
          closure (setImage T (frontier (Metric.ball (0 : X) r))) := by
        rw [hfr_eq]
        exact mem_closure_of_tendsto hustar_tend
          (Eventually.of_forall fun k ↦ mem_setImage_iff.mpr ⟨u (ψ k), hu_sph (ψ k), hustar (ψ k)⟩)
      exact h0_not_cl_T h0_T_cl
    · by_cases ht₀1 : t₀ = 1
      · obtain ⟨u₀star, hu₀star⟩ := (isMaximalMonotoneOnSpace_iff.mp hT).2 0
        have h1t_lim : Tendsto (fun k ↦ 1 - t (ψ k)) atTop (𝓝 0) := by
          simpa [ht₀1] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub ht_ψ
        have hseq_eval : Tendsto (fun k ↦ seq (ψ k) (u (ψ k))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hrem : Tendsto (fun k ↦ ‖seq (ψ k)‖ * r) atTop (𝓝 0) := by
            simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
              (hseq_lim.comp hψ.tendsto_atTop)).mul_const r
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_
          rw [Real.norm_eq_abs]
          have hu_n : ‖u (ψ k)‖ = r := by simpa [mem_sphere_zero_iff_norm] using hu_sph (ψ k)
          exact ((seq (ψ k)).le_opNorm (u (ψ k))).trans_eq (by rw [hu_n])
        have hlow_lim : Tendsto (fun k ↦ -(1 - t (ψ k)) * (‖u₀star‖ * r) + t (ψ k) * r ^ 2)
            atTop (𝓝 (r ^ 2)) := by
          have h1 : Tendsto (fun k ↦ -(1 - t (ψ k)) * (‖u₀star‖ * r)) atTop (𝓝 0) := by
            simpa using h1t_lim.neg.mul_const (‖u₀star‖ * r)
          have h2 : Tendsto (fun k ↦ t (ψ k) * r ^ 2) atTop (𝓝 (r ^ 2)) := by
            simpa [ht₀1] using ht_ψ.mul_const (r ^ 2)
          simpa using h1.add h2
        have hle_k (k : ℕ) :
            -(1 - t (ψ k)) * (‖u₀star‖ * r) + t (ψ k) * r ^ 2 ≤ seq (ψ k) (u (ψ k)) := by
          have hu_n : ‖u (ψ k)‖ = r := by simpa [mem_sphere_zero_iff_norm] using hu_sph (ψ k)
          have hm0 : 0 ≤ (ustar (ψ k) - u₀star) (u (ψ k) - 0) :=
            hT_along.isMonotoneAlong (hustar (ψ k)) hu₀star
          simp only [sub_zero, sub_apply, sub_nonneg] at hm0
          have hu0_ge : -(‖u₀star‖ * r) ≤ ustar (ψ k) (u (ψ k)) := by
            have ha : |u₀star (u (ψ k))| ≤ ‖u₀star‖ * r := by
              calc
                |u₀star (u (ψ k))| ≤ ‖u₀star‖ * ‖u (ψ k)‖ := by
                  simpa only [Real.norm_eq_abs] using u₀star.le_opNorm (u (ψ k))
                _ = ‖u₀star‖ * r := by rw [hu_n]
            linarith [(abs_le.mp ha).1]
          have h1t_nn : 0 ≤ 1 - t (ψ k) := sub_nonneg.mpr (ht (ψ k)).2
          have hmul := mul_le_mul_of_nonneg_left hu0_ge h1t_nn
          have hseq_k : seq (ψ k) = (1 - t (ψ k)) • ustar (ψ k) +
              t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k)) := hseq_eq (ψ k)
          rw [hseq_k, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            NormedSpace.dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq, hu_n]
          linarith
        have hr2_le : r ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' hlow_lim hseq_eval hle_k
        nlinarith [sq_pos_of_pos hr]
      · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀0)
        have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr (lt_of_le_of_ne ht₀.2 ht₀1)
        let lam₀ : ℝ := t₀ / (1 - t₀)
        have hlam₀_pos : 0 < lam₀ := div_pos ht₀_pos h1t₀_pos
        have h1t_lim : Tendsto (fun k ↦ 1 - t (ψ k)) atTop (𝓝 (1 - t₀)) :=
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub ht_ψ
        have hev_1t : ∀ᶠ k in atTop, 0 < 1 - t (ψ k) :=
          h1t_lim.eventually (Ioi_mem_nhds h1t₀_pos)
        have hev_t : ∀ᶠ k in atTop, 0 < t (ψ k) :=
          ht_ψ.eventually (Ioi_mem_nhds ht₀_pos)
        have hJ0 : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ u₀ (u (ψ k) - u₀)) atTop (𝓝 0) := by
          have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
            (NormedSpace.dualityMap ℝ u₀)
          have h1 : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ u₀ (u (φ₁ (φ₂ k))) -
              NormedSpace.dualityMap ℝ u₀ u₀) atTop (𝓝 0) := by
            simpa only [sub_self] using hev.sub_const (NormedSpace.dualityMap ℝ u₀ u₀)
          simpa only [ψ, Function.comp_apply, map_sub] using h1
        have hJ_lim : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (u (ψ k)) (u (ψ k) - u₀))
            atTop (𝓝 0) := by
          obtain ⟨u₀star, hu₀star⟩ := (isMaximalMonotoneOnSpace_iff.mp hT).2 u₀
          have hu₀star_tend : Tendsto (fun k ↦ u₀star (u (ψ k) - u₀)) atTop (𝓝 0) := by
            have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak u₀star
            have h1 : Tendsto (fun k ↦ u₀star (u (φ₁ (φ₂ k))) - u₀star u₀) atTop (𝓝 0) := by
              simpa only [sub_self] using hev.sub_const (u₀star u₀)
            simpa only [ψ, Function.comp_apply, map_sub] using h1
          have hseq_eval : Tendsto (fun k ↦ seq (ψ k) (u (ψ k) - u₀)) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hrem : Tendsto (fun k ↦ ‖seq (ψ k)‖ * (2 * r)) atTop (𝓝 0) := by
              simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
                (hseq_lim.comp hψ.tendsto_atTop)).mul
                (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * r) atTop (𝓝 (2 * r)))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
              (fun _ ↦ norm_nonneg _) fun k ↦ ?_
            rw [Real.norm_eq_abs]
            have hu_n : ‖u (ψ k)‖ = r := by simpa [mem_sphere_zero_iff_norm] using hu_sph (ψ k)
            have hu₀_n : ‖u₀‖ ≤ r := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hu₀_mem
            calc
              |seq (ψ k) (u (ψ k) - u₀)| ≤ ‖seq (ψ k)‖ * ‖u (ψ k) - u₀‖ :=
                (seq (ψ k)).le_opNorm _
              _ ≤ ‖seq (ψ k)‖ * (2 * r) := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                calc
                  ‖u (ψ k) - u₀‖ ≤ ‖u (ψ k)‖ + ‖u₀‖ := norm_sub_le _ _
                  _ ≤ 2 * r := by linarith
          have hlim_sub : Tendsto (fun k ↦ (1 - t (ψ k)) * u₀star (u (ψ k) - u₀)) atTop (𝓝 0) := by
            simpa using h1t_lim.mul hu₀star_tend
          have hupper : Tendsto (fun k ↦ (t (ψ k))⁻¹ *
                (seq (ψ k) (u (ψ k) - u₀) - (1 - t (ψ k)) * u₀star (u (ψ k) - u₀)))
              atTop (𝓝 0) := by
            simpa using (ht_ψ.inv₀ ht₀_pos.ne').mul (hseq_eval.sub hlim_sub)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hJ0 hupper (Eventually.of_forall ?_) ?_
          · intro k
            have hmono_J : 0 ≤
                (NormedSpace.dualityMap ℝ (u (ψ k)) - NormedSpace.dualityMap ℝ u₀)
                  (u (ψ k) - u₀) := by
              rcases eq_or_ne (u (ψ k)) u₀ with hEq | hne
              · simp [hEq]
              · have hlt := NormedSpace.dualityMapP_strictMono (E := X)
                  (by norm_num : (1 : ℝ) < 2) hne
                rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two] at hlt
                exact hlt.le
            simpa only [sub_apply, sub_nonneg] using hmono_J
          · filter_upwards [hev_1t, hev_t] with k h1t_k ht_k
            have hT' := hT
            rw [isMaximalMonotoneOnSpace_def, isMaximalMonotoneAlong_def,
              isMaximalMonotoneGraphAlong_def] at hT'
            have hm_u : 0 ≤ (ustar (ψ k) - u₀star) (u (ψ k) - u₀) := by
              simpa only [ContinuousLinearMap.id_apply] using hT'.1.1 (hustar (ψ k)) hu₀star
            have hrel : t (ψ k) * NormedSpace.dualityMap ℝ (u (ψ k)) (u (ψ k) - u₀) =
                seq (ψ k) (u (ψ k) - u₀) - (1 - t (ψ k)) * u₀star (u (ψ k) - u₀) -
                (1 - t (ψ k)) * (ustar (ψ k) - u₀star) (u (ψ k) - u₀) := by
              rw [hseq_eq (ψ k)]
              simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
              ring
            have hle_t : t (ψ k) * NormedSpace.dualityMap ℝ (u (ψ k)) (u (ψ k) - u₀) ≤
                seq (ψ k) (u (ψ k) - u₀) - (1 - t (ψ k)) * u₀star (u (ψ k) - u₀) := by
              have hprod_nn : 0 ≤ (1 - t (ψ k)) * (ustar (ψ k) - u₀star) (u (ψ k) - u₀) :=
                mul_nonneg h1t_k.le hm_u
              linarith
            calc
              NormedSpace.dualityMap ℝ (u (ψ k)) (u (ψ k) - u₀) =
                  (t (ψ k))⁻¹ * (t (ψ k) * NormedSpace.dualityMap ℝ (u (ψ k)) (u (ψ k) - u₀)) := by
                field_simp [ht_k.ne']
              _ ≤ (t (ψ k))⁻¹ *
                    (seq (ψ k) (u (ψ k) - u₀) - (1 - t (ψ k)) * u₀star (u (ψ k) - u₀)) :=
                mul_le_mul_of_nonneg_left hle_t (inv_nonneg.mpr ht_k.le)
        have hJ_sub_lim : Tendsto (fun k ↦
            (NormedSpace.dualityMap ℝ (u (ψ k)) - NormedSpace.dualityMap ℝ u₀) (u (ψ k) - u₀))
            atTop (𝓝 0) := by
          simpa only [sub_apply, sub_self] using hJ_lim.sub hJ0
        have hu_norm_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 u₀) :=
          tendsto_norm_of_dualityMap_sub_tendsto_zero hu_weak hJ_sub_lim
        have hu₀_sph : u₀ ∈ Metric.sphere (0 : X) r :=
          Metric.isClosed_sphere.mem_of_tendsto hu_norm_lim
            (Eventually.of_forall fun k ↦ hu_sph (ψ k))
        have hJ_norm_lim : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (u (ψ k))) atTop
            (𝓝 (NormedSpace.dualityMap ℝ u₀)) :=
          (continuous_dualityMap.tendsto u₀).comp hu_norm_lim
        have hustar_wstar : Tendsto (fun k ↦ StrongDual.toWeakDual (ustar (ψ k))) atTop
            (𝓝 (StrongDual.toWeakDual (0 - lam₀ • NormedSpace.dualityMap ℝ u₀))) := by
          refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦ ?_
          have hseq_x : Tendsto (fun k ↦ seq (ψ k) x) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hrem : Tendsto (fun k ↦ ‖seq (ψ k)‖ * ‖x‖) atTop (𝓝 0) := by
              simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
                (hseq_lim.comp hψ.tendsto_atTop)).mul
                (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖x‖) atTop (𝓝 ‖x‖))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem
              (fun _ ↦ norm_nonneg _) fun k ↦ ?_
            rw [Real.norm_eq_abs]
            exact (seq (ψ k)).le_opNorm x
          have hJx : Tendsto (fun k ↦ NormedSpace.dualityMap ℝ (u (ψ k)) x) atTop
              (𝓝 (NormedSpace.dualityMap ℝ u₀ x)) :=
            ((isBoundedBilinearMap_apply.continuous.tendsto (NormedSpace.dualityMap ℝ u₀, x)).comp
              (hJ_norm_lim.prodMk_nhds tendsto_const_nhds))
          have hnum : Tendsto (fun k ↦
              (seq (ψ k) - t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k))) x) atTop
              (𝓝 ((0 - t₀ • NormedSpace.dualityMap ℝ u₀) x)) := by
            simpa only [sub_apply, zero_apply, smul_apply, smul_eq_mul] using
              hseq_x.sub (ht_ψ.mul hJx)
          have hdiv : Tendsto (fun k ↦ (1 - t (ψ k))⁻¹ *
                (seq (ψ k) - t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k))) x) atTop
              (𝓝 ((1 - t₀)⁻¹ * (0 - t₀ • NormedSpace.dualityMap ℝ u₀) x)) :=
            (h1t_lim.inv₀ h1t₀_pos.ne').mul hnum
          have hlim_eq : (1 - t₀)⁻¹ * (0 - t₀ • NormedSpace.dualityMap ℝ u₀) x =
              (0 - lam₀ • NormedSpace.dualityMap ℝ u₀) x := by
            dsimp [lam₀]
            simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul]
            ring
          rw [hlim_eq] at hdiv
          refine Tendsto.congr' ?_ hdiv
          filter_upwards [hev_1t] with k h1t_k
          have heq_u : (1 - t (ψ k))⁻¹ *
              (seq (ψ k) - t (ψ k) • NormedSpace.dualityMap ℝ (u (ψ k))) x = ustar (ψ k) x := by
            rw [hseq_eq (ψ k)]
            simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
            field_simp [h1t_k.ne']
            ring
          exact heq_u
        have hu₀_T : 0 - lam₀ • NormedSpace.dualityMap ℝ u₀ ∈ T u₀ :=
          mem_of_tendsto_norm_of_tendsto_weakDual hT_along hu_norm_lim
            (fun k ↦ hustar (ψ k)) hustar_wstar
        exact hno_sphere lam₀ hlam₀_pos
          (mem_setImage_iff.mpr ⟨u₀, hu₀_sph, by
            rw [mem_perturbDuality_iff, ContinuousLinearMap.id_apply]
            exact hu₀_T⟩)
  have hadm : IsAdmissibleMonotoneHomotopy (ContinuousLinearMap.id ℝ X)
      (affineDualityHomotopy T) (Metric.ball (0 : X) r) :=
    isAdmissibleMonotoneHomotopy_affineDuality hT hhom_gap
  have hdeg_eq := maximalMonotoneDegree_homotopy_invariant F (isBoundedBelowCLM_id X)
    Metric.isOpen_ball Metric.isBounded_ball hadm ⟨zero_le_one, le_rfl⟩
  rw [affineDualityHomotopy_zero,
    affineDualityHomotopy_one_of_nonempty (isMaximalMonotoneOnSpace_iff.mp hT).2,
    maximalMonotoneDegree_dualityMap F Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self hr)] at hdeg_eq
  have hdeg_ne : maximalMonotoneDegree F (ContinuousLinearMap.id ℝ X) T
      (Metric.ball (0 : X) r) ≠ 0 := by
    rw [← hdeg_eq]; exact one_ne_zero
  obtain ⟨u, hu_ball, hu_zero⟩ := exists_mem_zero_mem_of_maximalMonotoneDegree_ne_zero F
    (isBoundedBelowCLM_id X) hT_along (isLocallyBoundedMap_of_isMaximalMonotoneOnSpace hT)
    Metric.isOpen_ball Metric.isBounded_ball h0_not_cl_T hdeg_ne
  exact hall u (Metric.ball_subset_closedBall hu_ball) hu_zero

end DeFigueiredo

end Papers.arxiv_1805_07335
