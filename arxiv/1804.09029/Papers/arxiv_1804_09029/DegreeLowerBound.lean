module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Robert Johnson, Trevor Pinto, "The
   $Q_2$-Free Process in the Hypercube", arXiv:1804.09029v2, https://arxiv.org/abs/1804.09029,
   DOI: https://doi.org/10.37236/8864. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.FreeProcess.Coupling
public import Papers.arxiv_1804_09029.HypercubeSquares
public import Papers.arxiv_1804_09029.IntegralEstimates

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_1804_09029.EdgeLowerBound
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Vertex Degree Lower Bounds in the Hypercube $Q_2$-Free Process

Local vertex-degree analysis for the $(Q_d, Q_2)$-free random graph process from J. Robert Johnson
and Trevor Pinto, *The $Q_2$-free process in the hypercube* (`arXiv:1804.09029v2`):
1. **Incident-pair joint good-edge probability**: exact formula `hypercubeIncidentPairGoodProb d`
   for two distinct edges incident to `v : Fin d → Bool` being locally good under
   `(hypercubeGraph d).edgeArrivalMeasure`, and `d = 2` evaluations `p_2 = 3 / 4`, `r_2 = 1 / 2`.
2. **Vertex good-edge count `D_v`, exact moments, and variance asymptotics**:
   `Papers.arxiv_1804_09029.hypercubeVertexGoodCount`,
   `Papers.arxiv_1804_09029.ncard_neighborSet_eq_degree`, deterministic degree lower bounds on
   `injEdgeArrivalSet`, exact mean `d * p_d` and lower bounds, exact variance
   `d * p_d * (1 - p_d) + d * (d - 1) * (r_d - p_d ^ 2)`, exact `d = 2` variance evaluation `1 / 4`,
   uniform `O(d^{5/4})` variance bound, and `o(d^{4/3})` / `o(E(D_v)^2)`.
3. **High-probability degree lower bounds**: uniform single-vertex failure bound `O(d^{-1/12})` and
   high-probability `c * d^{2/3}` degree lower bounds (for `c < 3 / 4`, `c < e⁻¹`, and `∃ c > 0`,
   bridged to `SimpleGraph.degree` via `ncard_neighborSet_eq_degree`) for (a) any vertex sequence,
   (b) a jointly random pair `(G_M, v)` with `v` uniform in `Fin d → Bool`, and (c) `(1 - ε) 2^d`
   vertices simultaneously WHP.

## Main declarations

* `edgeArrivalMeasure_real_isLocalGoodEdge_incidentPair`, `hypercubeGoodEdgeProb_two`,
  `hypercubeIncidentPairGoodProb_two`, `ncard_neighborSet_eq_degree`, `hypercubeVertexGoodCount`,
  `hypercubeVertexGoodCount_def`, `hypercubeVertexGoodCount_eq_ncard`,
  `hypercubeVertexGoodCount_nonneg`, `hypercubeVertexGoodCount_le`,
  `measurable_hypercubeVertexGoodCount`, `memLp_hypercubeVertexGoodCount`,
  `integrable_hypercubeVertexGoodCount`, `hypercubeVertexGoodCount_le_ncard_freeProcessArrival`,
  `hypercubeVertexGoodCount_le_degree_freeProcessArrival`,
  `integral_hypercubeVertexGoodCount`,
  `three_fourths_mul_rpow_le_integral_hypercubeVertexGoodCount`,
  `rpow_mul_one_sub_one_div_pow_le_integral_hypercubeVertexGoodCount`,
  `variance_hypercubeVertexGoodCount`, `variance_hypercubeVertexGoodCount_two`,
  `variance_hypercubeVertexGoodCount_le`,
  `tendsto_variance_hypercubeVertexGoodCount_div_rpow_four_thirds`,
  `tendsto_variance_hypercubeVertexGoodCount_div_sq_integral`.
* `hypercubeFreeProcess_ncard_neighborSet_compl_le`,
  `tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_three_fourths`,
  `tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_inv_exp_one`,
  `exists_pos_tendsto_freeProcessLaw_ncard_neighborSet_ge`,
  `tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_three_fourths`,
  `tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_inv_exp_one`,
  `exists_pos_tendsto_freeProcessLaw_prod_ncard_neighborSet_ge`,
  `tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_three_fourths`,
  `tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_inv_exp_one`,
  `exists_pos_tendsto_freeProcessLaw_bad_ncard_neighborSet_le`,
  `tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_three_fourths`,
  `tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_inv_exp_one`,
  `exists_pos_tendsto_freeProcessLaw_most_ncard_neighborSet_ge`.

## Source correspondence

* `main.tex`:
  * Section 1 (line 49) & Section 4 (line 224), almost all vertices have degree at least `c d^{2/3}`
    WHP: `tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_three_fourths`,
    `tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_inv_exp_one`,
    `exists_pos_tendsto_freeProcessLaw_bad_ncard_neighborSet_le`,
    `tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_three_fourths`,
    `tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_inv_exp_one`,
    `exists_pos_tendsto_freeProcessLaw_most_ncard_neighborSet_ge`.
  * Section 2, Theorem 3 (lines 108–155):
    `edgeArrivalMeasure_real_isLocalGoodEdge_incidentPair`, `ncard_neighborSet_eq_degree`,
    `hypercubeVertexGoodCount`, `hypercubeVertexGoodCount_le_ncard_freeProcessArrival`,
    `hypercubeVertexGoodCount_le_degree_freeProcessArrival`, `integral_hypercubeVertexGoodCount`,
    `variance_hypercubeVertexGoodCount`, `variance_hypercubeVertexGoodCount_le`,
    `tendsto_variance_hypercubeVertexGoodCount_div_rpow_four_thirds`,
    `tendsto_variance_hypercubeVertexGoodCount_div_sq_integral`,
    `tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_three_fourths`,
    `tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_inv_exp_one`,
    `exists_pos_tendsto_freeProcessLaw_prod_ncard_neighborSet_ge`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1804_09029

open SimpleGraph

/-! ### 1. Incident-pair joint good-edge probability and `d = 2` benchmark values -/

private lemma ae_mem_Icc_prod_uniformMeasure_zero_one :
    ∀ᵐ p : ℝ × ℝ ∂((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have h1 : μ (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]; norm_num
  have hbox : (μ.prod μ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  exact ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hbox)

/-- Under `(hypercubeGraph d).edgeArrivalMeasure`, the joint probability that two distinct incident
edges `hypercubeIncidentEdge v i₁` and `hypercubeIncidentEdge v i₂` (`i₁ ≠ i₂`) are both locally
good for `hypercubeGraph 2` equals `hypercubeIncidentPairGoodProb d`. -/
theorem edgeArrivalMeasure_real_isLocalGoodEdge_incidentPair {d : ℕ} (v : Fin d → Bool)
    {i₁ i₂ : Fin d} (hik : i₁ ≠ i₂) :
    ((hypercubeGraph d).edgeArrivalMeasure).real
        {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
              ⟨hypercubeIncidentEdge v i₁, hypercubeIncidentEdge_mem_edgeSet v i₁⟩ ∧
            (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
              ⟨hypercubeIncidentEdge v i₂, hypercubeIncidentEdge_mem_edgeSet v i₂⟩} =
      hypercubeIncidentPairGoodProb d := by
  let b := hypercubeIncidentPairBlockMap v i₁ i₂
  let K := ↥((Finset.univ.erase i₁).erase i₂)
  have hcardK : Fintype.card K = d - 2 := by rw [Fintype.card_coe, card_erase_erase_univ_fin hik]
  have hb_inj := hypercubeIncidentPairBlockMap_injective v hik
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let ν₅ : Measure (Fin 5 → ℝ) := Measure.pi fun _ : Fin 5 ↦ μ
  let νK : Measure (K → Fin 5 → ℝ) := Measure.pi fun _ : K ↦ ν₅
  let g₁ : Fin 2 → (hypercubeGraph d).edgeSet := fun r ↦ if r = 0 then b (.inl 0) else b (.inl 1)
  let g₂ : Fin 2 → (hypercubeGraph d).edgeSet := fun r ↦ if r = 0 then b (.inl 2) else b (.inl 3)
  let g₃ : K × Fin 5 → (hypercubeGraph d).edgeSet := fun p ↦ b (.inr p)
  let ι : Fin 2 ⊕ (Fin 2 ⊕ (K × Fin 5)) → Fin 4 ⊕ (K × Fin 5)
    | .inl r => .inl (if r = 0 then 0 else 1)
    | .inr (.inl r) => .inl (if r = 0 then 2 else 3)
    | .inr (.inr p) => .inr p
  have hι : Function.Injective ι := by
    rintro (r₁ | (r₁ | p₁)) (r₂ | (r₂ | p₂)) h
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [ι] at h ⊢
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [ι] at h
    · simp [ι] at h
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [ι] at h
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [ι] at h ⊢
    · simp [ι] at h
    · simp [ι] at h
    · simp [ι] at h
    · simpa [ι] using h
  have hsum_eq : Sum.elim g₁ (Sum.elim g₂ g₃) = b ∘ ι := by
    ext s; rcases s with r | (r | p)
    · fin_cases r <;> rfl
    · fin_cases r <;> rfl
    · rfl
  have hsum_inj : Function.Injective (Sum.elim g₁ (Sum.elim g₂ g₃)) := hsum_eq ▸ hb_inj.comp hι
  have hsum₂_inj : Function.Injective (Sum.elim g₂ g₃) := hsum_inj.comp Sum.inr_injective
  let U : ((hypercubeGraph d).edgeSet → ℝ) → ℝ × ℝ := fun ω ↦ (ω (b (.inl 0)), ω (b (.inl 1)))
  let Z : ((hypercubeGraph d).edgeSet → ℝ) → ℝ × ℝ := fun ω ↦ (ω (b (.inl 2)), ω (b (.inl 3)))
  let W : ((hypercubeGraph d).edgeSet → ℝ) → (K × Fin 5 → ℝ) := fun ω p ↦ ω (b (.inr p))
  let Y : ((hypercubeGraph d).edgeSet → ℝ) → (K → Fin 5 → ℝ) :=
    MeasurableEquiv.curry K (Fin 5) ℝ ∘ W
  have hind_zy_raw : iIndepFun
      (Sum.elim (fun (r : Fin 2) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦ ω (g₂ r))
        (fun (p : K × Fin 5) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦ ω (g₃ p))) P := by
    convert (hypercubeGraph d).iIndepFun_eval_edgeArrivalMeasure.precomp hsum₂_inj using 1
    ext s ω; cases s <;> rfl
  have hindZY : IndepFun Z Y P :=
    (hind_zy_raw.indepFun_fun_sumElim (fun _ ↦ measurable_pi_apply _)
      (fun _ ↦ measurable_pi_apply _)).comp
      ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))
      (MeasurableEquiv.curry K (Fin 5) ℝ).measurable
  have hind_top_raw : iIndepFun
      (Sum.elim (fun (r : Fin 2) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦ ω (g₁ r))
        (fun (s : Fin 2 ⊕ (K × Fin 5)) (ω : (hypercubeGraph d).edgeSet → ℝ) ↦
          ω (Sum.elim g₂ g₃ s))) P := by
    convert (hypercubeGraph d).iIndepFun_eval_edgeArrivalMeasure.precomp hsum_inj using 1
    ext s ω; cases s <;> rfl
  let ψ : (Fin 2 ⊕ (K × Fin 5) → ℝ) → (ℝ × ℝ) × (K → Fin 5 → ℝ) := fun h ↦
    ((h (.inl 0), h (.inl 1)), MeasurableEquiv.curry K (Fin 5) ℝ (fun p ↦ h (.inr p)))
  have hψ_meas : Measurable ψ :=
    ((measurable_pi_apply (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (K × Fin 5))).prodMk
      (measurable_pi_apply (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (K × Fin 5)))).prodMk
      ((MeasurableEquiv.curry K (Fin 5) ℝ).measurable.comp
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Sum.inr p : Fin 2 ⊕ (K × Fin 5))))
  have hindUZY : IndepFun U (fun ω ↦ (Z ω, Y ω)) P :=
    (hind_top_raw.indepFun_fun_sumElim (fun _ ↦ measurable_pi_apply _)
      (fun _ ↦ measurable_pi_apply _)).comp
      ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))) hψ_meas
  have h01 : b (.inl 0) ≠ b (.inl 1) := fun h ↦ by have := hb_inj h; simp at this
  have h23 : b (.inl 2) ≠ b (.inl 3) := fun h ↦ by have := hb_inj h; simp at this
  have hmapU : P.map U = μ.prod μ := by
    dsimp [P, U]; rw [(hypercubeGraph d).edgeArrivalMeasure_def]
    exact Measure.infinitePi_map_eval_prod h01
  have hmapZ : P.map Z = μ.prod μ := by
    dsimp [P, Z]; rw [(hypercubeGraph d).edgeArrivalMeasure_def]
    exact Measure.infinitePi_map_eval_prod h23
  have hmapW : P.map W = Measure.infinitePi (fun _ : K × Fin 5 ↦ μ) := by
    dsimp [P, W]; rw [(hypercubeGraph d).edgeArrivalMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (hb_inj.comp Sum.inr_injective)
  have hmapY : P.map Y = νK := by
    calc P.map Y = (P.map W).map (MeasurableEquiv.curry K (Fin 5) ℝ) :=
          (Measure.map_map (MeasurableEquiv.curry K (Fin 5) ℝ).measurable (by fun_prop)).symm
      _ = Measure.infinitePi (fun _ : K ↦ Measure.infinitePi (fun _ : Fin 5 ↦ μ)) := by
          rw [hmapW]; exact Measure.infinitePi_map_curry (fun (_ : K) (_ : Fin 5) ↦ μ)
      _ = νK := by
          rw [Measure.infinitePi_eq_pi]; congr 1; funext _; exact Measure.infinitePi_eq_pi _
  have hmapZY : P.map (fun ω ↦ (Z ω, Y ω)) = (μ.prod μ).prod νK := by
    rw [hindZY.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hmapZ, hmapY]
  let Φ : ((hypercubeGraph d).edgeSet → ℝ) → (ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ)) :=
    fun ω ↦ (U ω, (Z ω, Y ω))
  have hmeasΦ : Measurable Φ := by fun_prop
  have hmapΦ : P.map Φ = (μ.prod μ).prod ((μ.prod μ).prod νK) := by
    rw [hindUZY.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hmapU, hmapZY]
  let S : Set ((ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ))) :=
    {q | max q.1.1 q.1.2 < max q.2.1.1 q.2.1.2} ∩
      ⋂ k : K, {q | q.1.1 < max (q.2.2 k 0) (max (q.2.2 k 1) (q.2.2 k 2))} ∩
        {q | q.1.2 < max (q.2.2 k 0) (max (q.2.2 k 3) (q.2.2 k 4))}
  have hS_meas : MeasurableSet S := by
    have hm11 : Measurable fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ)) ↦ q.1.1 :=
      measurable_fst.comp measurable_fst
    have hm12 : Measurable fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ)) ↦ q.1.2 :=
      measurable_snd.comp measurable_fst
    refine (measurableSet_lt (hm11.max hm12)
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).max
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))).inter
      (MeasurableSet.iInter fun k ↦ ?_)
    have hm : ∀ r : Fin 5, Measurable fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ)) ↦ q.2.2 k r :=
      fun r ↦ (measurable_pi_apply r).comp ((measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd))
    exact (measurableSet_lt hm11 ((hm 0).max ((hm 1).max (hm 2)))).inter
      (measurableSet_lt hm12 ((hm 0).max ((hm 3).max (hm 4))))
  have hb0 : b (.inl 0) = ⟨hypercubeIncidentEdge v i₁, hypercubeIncidentEdge_mem_edgeSet v i₁⟩ :=
    Subtype.ext (val_hypercubeIncidentPairBlockMap_inl_zero v i₁ i₂)
  have hb1 : b (.inl 1) = ⟨hypercubeIncidentEdge v i₂, hypercubeIncidentEdge_mem_edgeSet v i₂⟩ :=
    Subtype.ext (val_hypercubeIncidentPairBlockMap_inl_one v i₁ i₂)
  have hpreS : Φ ⁻¹' S =
      {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
            ⟨hypercubeIncidentEdge v i₁, hypercubeIncidentEdge_mem_edgeSet v i₁⟩ ∧
          (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
            ⟨hypercubeIncidentEdge v i₂, hypercubeIncidentEdge_mem_edgeSet v i₂⟩} := by
    ext ω; simp only [Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      ← hb0, ← hb1, ← isHypercubeGoodEdge_iff_isLocalGoodEdge, b, Φ, U, Z, Y, W,
      Function.comp_apply, MeasurableEquiv.curry_apply, isHypercubeGoodEdge_incidentPair_iff v hik]
    rfl
  let oneAll : (ℝ × ℝ) × ((ℝ × ℝ) × (K → Fin 5 → ℝ)) → ℝ := 1
  let oneRest : (ℝ × ℝ) × (K → Fin 5 → ℝ) → ℝ := 1
  have hint_oneAll : Integrable (S.indicator oneAll) ((μ.prod μ).prod ((μ.prod μ).prod νK)) :=
    (integrable_const (1 : ℝ) :
      Integrable oneAll ((μ.prod μ).prod ((μ.prod μ).prod νK))).indicator hS_meas
  rw [← hpreS, measureReal_def, ← Measure.map_apply hmeasΦ hS_meas, hmapΦ, ← measureReal_def,
    ← integral_indicator_one hS_meas, integral_prod (S.indicator oneAll) hint_oneAll,
    ← integral_prod_hypercubeIncidentPairIntegrand d]
  refine integral_congr_ae (ae_mem_Icc_prod_uniformMeasure_zero_one.mono fun p hp ↦ ?_)
  have hslice_eq : (fun w : (ℝ × ℝ) × (K → Fin 5 → ℝ) ↦ S.indicator oneAll (p, w)) =
      (Prod.mk p ⁻¹' S).indicator oneRest := by
    ext w; by_cases h : (p, w) ∈ S <;> simp [oneAll, oneRest, h]
  have hpre_prod : Prod.mk p ⁻¹' S = {z : ℝ × ℝ | max p.1 p.2 < max z.1 z.2} ×ˢ
      Set.univ.pi (fun _ : K ↦ {u : Fin 5 → ℝ |
        p.1 < max (u 0) (max (u 1) (u 2)) ∧ p.2 < max (u 0) (max (u 3) (u 4))}) := by
    ext ⟨z, u⟩; simp [S]
  change (∫ w : (ℝ × ℝ) × (K → Fin 5 → ℝ), S.indicator oneAll (p, w) ∂((μ.prod μ).prod νK)) = _
  rw [hslice_eq, integral_indicator_one (hS_meas.preimage measurable_prodMk_left), hpre_prod,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    prod_uniformMeasure_zero_one_real_max_lt_max hp.1 hp.2, Measure.pi_pi, ENNReal.toReal_prod]
  dsimp [ν₅, μ]
  simp_rw [← measureReal_def, pi_uniformMeasure_zero_one_real_incident_pair_fin_five hp.1 hp.2,
    Finset.prod_const, Finset.card_univ, hcardK]
  rw [mul_comm, ← hypercubeIncidentPairIntegrand_def]

/-- Exact single-edge good probability `hypercubeGoodEdgeProb 2 = 3 / 4` on `Q_2`. -/
@[simp, grind =]
theorem hypercubeGoodEdgeProb_two : hypercubeGoodEdgeProb 2 = 3 / 4 := by
  rw [hypercubeGoodEdgeProb_def]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y - y ^ 4 / 4) ((1 - x ^ 3) ^ (2 - 1)) x := fun x _ ↦ by
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).div_const (4 : ℝ) using 1; ring
    exact ((hasDerivAt_id' x).sub h4).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x ^ 3) ^ (2 - 1)).intervalIntegrable 0 1)]
  norm_num

/-- Exact incident-pair joint good probability `hypercubeIncidentPairGoodProb 2 = 1 / 2`. -/
@[simp, grind =]
theorem hypercubeIncidentPairGoodProb_two : hypercubeIncidentPairGoodProb 2 = 1 / 2 := by
  rw [hypercubeIncidentPairGoodProb_eq_intervalIntegral]
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, hypercubeIncidentPairIntegrand 2 x y) = 2 / 3 - (2 / 3) * x ^ 3 :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hcont : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ 1 - max x y ^ 2) volume a b :=
        fun a b ↦ (by fun_prop : Continuous fun y : ℝ ↦ 1 - max x y ^ 2).intervalIntegrable a b
      have heq_int : (fun y : ℝ ↦ hypercubeIncidentPairIntegrand 2 x y) =
          fun y : ℝ ↦ 1 - max x y ^ 2 := by ext y; simp [hypercubeIncidentPairIntegrand_def]
      rw [heq_int, ← intervalIntegral.integral_add_adjacent_intervals (hcont 0 x) (hcont x 1)]
      have hleft : (∫ y in (0 : ℝ)..x, (1 - max x y ^ 2)) = x * (1 - x ^ 2) := by
        have hcongr : Set.EqOn (fun y : ℝ ↦ 1 - max x y ^ 2) (fun _ ↦ 1 - x ^ 2)
            (Set.uIcc 0 x) := fun y hy ↦ by
          rw [Set.uIcc_of_le hx.1] at hy; simp [max_eq_left hy.2]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hright : (∫ y in x..1, (1 - max x y ^ 2)) = (2 / 3) - (x - x ^ 3 / 3) := by
        have hcongr : Set.EqOn (fun y : ℝ ↦ 1 - max x y ^ 2) (fun y ↦ 1 - y ^ 2)
            (Set.uIcc x 1) := fun y hy ↦ by
          rw [Set.uIcc_of_le hx.2] at hy; simp [max_eq_right hy.1]
        have hderiv : ∀ y ∈ Set.uIcc x 1,
            HasDerivAt (fun z : ℝ ↦ z - z ^ 3 / 3) (1 - y ^ 2) y := fun y _ ↦ by
          have h3 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) (y ^ 2) y := by
            convert (hasDerivAt_pow 3 y).div_const (3 : ℝ) using 1; ring
          exact (hasDerivAt_id' y).sub h3
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun y : ℝ ↦ 1 - y ^ 2).intervalIntegrable x 1)]; ring
      rw [hleft, hright]; ring
  rw [intervalIntegral.integral_congr hinner]
  have hderiv_out : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ (2 / 3) * z - z ^ 4 / 6) (2 / 3 - (2 / 3) * x ^ 3) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (2 / 3 : ℝ) * z) (2 / 3) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 / 3 : ℝ)
    have h4 : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 6) ((2 / 3) * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).div_const (6 : ℝ) using 1; ring
    exact h1.sub h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_out
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 / 3 - (2 / 3) * x ^ 3).intervalIntegrable 0 1)]
  norm_num

/-! ### 2. Vertex good-edge count `hypercubeVertexGoodCount` and exact moment identities -/

/-- Decidability-free cardinality bridge identifying `(G.neighborSet v).ncard` with `G.degree v`
whenever `G.neighborSet v` carries a `Fintype` instance. -/
theorem ncard_neighborSet_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

/-- Number `D_v(ω)` of locally good edges among the `d` edges of `hypercubeGraph d` incident to
vertex `v : Fin d → Bool` under arrival vector `ω`. -/
noncomputable def hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool)
    (ω : (hypercubeGraph d).edgeSet → ℝ) : ℝ :=
  ∑ i : Fin d, {ω' | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω'
    ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩}.indicator
      (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω

/-- Explicit indicator-sum formula for `SimpleGraph.hypercubeVertexGoodCount`. -/
theorem hypercubeVertexGoodCount_def {d : ℕ} (v : Fin d → Bool)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeVertexGoodCount v ω =
      ∑ i : Fin d, {ω' | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω'
        ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩}.indicator
          (1 : ((hypercubeGraph d).edgeSet → ℝ) → ℝ) ω := rfl

private lemma sum_indicator_one_eq_ncard {α Ω : Type*} [Fintype α] (p : α → Ω → Prop) (ω : Ω) :
    (∑ a : α, {ω' : Ω | p a ω'}.indicator (1 : Ω → ℝ) ω) = ({a : α | p a ω}.ncard : ℝ) := by
  classical
  have hsum : (∑ a : α, {ω' : Ω | p a ω'}.indicator (1 : Ω → ℝ) ω) =
      ((Finset.univ.filter fun a ↦ p a ω).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a ω <;> simp [ha]
  have hset : ((Finset.univ.filter fun a ↦ p a ω : Finset α) : Set α) = {a : α | p a ω} := by
    ext a; simp
  rw [hsum, ← Set.ncard_coe_finset, hset]

/-- `hypercubeVertexGoodCount v ω` equals the cardinality of coordinate directions `i : Fin d`
whose incident edge `hypercubeIncidentEdge v i` is locally good under `ω`. -/
theorem hypercubeVertexGoodCount_eq_ncard {d : ℕ} (v : Fin d → Bool)
    (ω : (hypercubeGraph d).edgeSet → ℝ) :
    hypercubeVertexGoodCount v ω =
      ({i : Fin d | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
        ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩}.ncard : ℝ) := by
  rw [hypercubeVertexGoodCount_def, sum_indicator_one_eq_ncard]

/-- `hypercubeVertexGoodCount v ω` is nonnegative for every `v` and `ω`. -/
theorem hypercubeVertexGoodCount_nonneg {d : ℕ} (v : Fin d → Bool)
    (ω : (hypercubeGraph d).edgeSet → ℝ) : 0 ≤ hypercubeVertexGoodCount v ω := by
  rw [hypercubeVertexGoodCount_eq_ncard]; positivity

/-- `hypercubeVertexGoodCount v ω` is bounded above by `d`. -/
theorem hypercubeVertexGoodCount_le {d : ℕ} (v : Fin d → Bool)
    (ω : (hypercubeGraph d).edgeSet → ℝ) : hypercubeVertexGoodCount v ω ≤ d := by
  rw [hypercubeVertexGoodCount_eq_ncard]
  exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

/-- `hypercubeVertexGoodCount v` is Borel measurable on `(hypercubeGraph d).edgeSet → ℝ`. -/
@[fun_prop]
theorem measurable_hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool) :
    Measurable (hypercubeVertexGoodCount v) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator
    ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2)
      ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩)

/-- `hypercubeVertexGoodCount v` belongs to `L²((hypercubeGraph d).edgeArrivalMeasure)`. -/
theorem memLp_hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool) :
    MemLp (hypercubeVertexGoodCount v) 2 (hypercubeGraph d).edgeArrivalMeasure :=
  memLp_finsetSum Finset.univ fun i _ ↦ (memLp_const (1 : ℝ)).indicator
    ((hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2)
      ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩).nullMeasurableSet

/-- `hypercubeVertexGoodCount v` is integrable under `(hypercubeGraph d).edgeArrivalMeasure`. -/
theorem integrable_hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool) :
    Integrable (hypercubeVertexGoodCount v) (hypercubeGraph d).edgeArrivalMeasure :=
  (memLp_hypercubeVertexGoodCount v).integrable one_le_two

/-- Deterministic vertex-degree lower bound on injective arrival vectors: every locally good edge
incident to `v` is accepted in `(hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω`. -/
theorem hypercubeVertexGoodCount_le_ncard_freeProcessArrival {d : ℕ} (v : Fin d → Bool)
    {ω : (hypercubeGraph d).edgeSet → ℝ} (hω : Function.Injective ω) :
    hypercubeVertexGoodCount v ω ≤
      ((((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω).neighborSet v).ncard : ℝ) := by
  rw [hypercubeVertexGoodCount_eq_ncard]; refine Nat.cast_le.mpr ?_
  rw [← Set.ncard_image_of_injective _ (hypercubeFlip_injective v)]
  refine Set.ncard_le_ncard (fun _ ⟨i, hi, hEq⟩ ↦ ?_) (Set.toFinite _)
  subst hEq; rw [mem_neighborSet, ← mem_edgeSet, ← hypercubeIncidentEdge_def]
  exact mem_edgeSet_freeProcessArrival_of_isLocalGoodEdge (free_hypercubeGraph_two_bot d) hω hi

/-- Exact expectation `E[D_v] = d * hypercubeGoodEdgeProb d` under `edgeArrivalMeasure`. -/
theorem integral_hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool) :
    ∫ ω, hypercubeVertexGoodCount v ω ∂(hypercubeGraph d).edgeArrivalMeasure =
      (d : ℝ) * hypercubeGoodEdgeProb d := by
  simp_rw [hypercubeVertexGoodCount_def]
  rw [ProbabilityTheory.integral_sum_indicator_one _ Finset.univ _
    (fun i _ ↦ (hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2)
      ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩)]
  simp_rw [edgeArrivalMeasure_real_isLocalGoodEdge_hypercube]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma nat_mul_rpow_neg_one_third {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) = (d : ℝ) ^ ((2 : ℝ) / 3) := by
  calc (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)
      = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    _ = (d : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) :=
        (Real.rpow_add (by positivity : (0 : ℝ) < d) _ _).symm
    _ = (d : ℝ) ^ ((2 : ℝ) / 3) := by norm_num

/-- Non-asymptotic Bernoulli lower bound `(3 / 4) * d ^ (2 / 3) ≤ E[D_v]` for `1 ≤ d`. -/
theorem three_fourths_mul_rpow_le_integral_hypercubeVertexGoodCount {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → Bool) :
    (3 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3) ≤
      ∫ ω, hypercubeVertexGoodCount v ω ∂(hypercubeGraph d).edgeArrivalMeasure := by
  rw [integral_hypercubeVertexGoodCount]
  have hmul := mul_le_mul_of_nonneg_left (three_fourths_mul_rpow_le_hypercubeGoodEdgeProb hd)
    (by positivity : (0 : ℝ) ≤ d)
  linarith [show (d : ℝ) * ((3 / 4) * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
    (3 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3) by rw [← nat_mul_rpow_neg_one_third hd]; ring]

/-- Rectangle lower bound `d ^ (2 / 3) * (1 - 1 / d) ^ (d - 1) ≤ E[D_v]` for `1 ≤ d`. -/
theorem rpow_mul_one_sub_one_div_pow_le_integral_hypercubeVertexGoodCount {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → Bool) :
    (d : ℝ) ^ ((2 : ℝ) / 3) * (1 - 1 / (d : ℝ)) ^ (d - 1) ≤
      ∫ ω, hypercubeVertexGoodCount v ω ∂(hypercubeGraph d).edgeArrivalMeasure := by
  rw [integral_hypercubeVertexGoodCount]
  have hmul := mul_le_mul_of_nonneg_left (rpow_mul_one_sub_one_div_pow_le_hypercubeGoodEdgeProb hd)
    (by positivity : (0 : ℝ) ≤ d)
  linarith [show (d : ℝ) * ((d : ℝ) ^ (-(1 : ℝ) / 3) * (1 - 1 / (d : ℝ)) ^ (d - 1)) =
    (d : ℝ) ^ ((2 : ℝ) / 3) * (1 - 1 / (d : ℝ)) ^ (d - 1) by
      rw [← mul_assoc, nat_mul_rpow_neg_one_third hd]]

/-- Exact variance identity `Var(D_v) = d * p_d * (1 - p_d) + d * (d - 1) * (r_d - p_d ^ 2)`. -/
theorem variance_hypercubeVertexGoodCount {d : ℕ} (v : Fin d → Bool) :
    Var[hypercubeVertexGoodCount v; (hypercubeGraph d).edgeArrivalMeasure] =
      (d : ℝ) * hypercubeGoodEdgeProb d * (1 - hypercubeGoodEdgeProb d) +
        (d : ℝ) * ((d : ℝ) - 1) *
          (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) := by
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let A : Fin d → Set ((hypercubeGraph d).edgeSet → ℝ) := fun i ↦
    {ω | (hypercubeGraph d).IsLocalGoodEdge (hypercubeGraph 2) ω
      ⟨hypercubeIncidentEdge v i, hypercubeIncidentEdge_mem_edgeSet v i⟩}
  have hA_meas : ∀ i ∈ (Finset.univ : Finset (Fin d)), MeasurableSet (A i) := fun i _ ↦
    (hypercubeGraph d).measurableSet_setOf_isLocalGoodEdge (hypercubeGraph 2) _
  have hPA : ∀ i : Fin d, P.real (A i) = hypercubeGoodEdgeProb d := fun _ ↦
    edgeArrivalMeasure_real_isLocalGoodEdge_hypercube d _
  have hPA_inter : ∀ {i j : Fin d}, i ≠ j → P.real (A i ∩ A j) = hypercubeIncidentPairGoodProb d :=
    fun hij ↦ edgeArrivalMeasure_real_isLocalGoodEdge_incidentPair v hij
  unfold hypercubeVertexGoodCount
  rw [ProbabilityTheory.variance_sum_indicator_one_eq (P := P) Finset.univ hA_meas]
  have hdiag : (∑ i ∈ (Finset.univ : Finset (Fin d)), P.real (A i) * (1 - P.real (A i))) =
      (d : ℝ) * hypercubeGoodEdgeProb d * (1 - hypercubeGoodEdgeProb d) := by
    simp_rw [hPA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hoff : (by classical exact ∑ i ∈ (Finset.univ : Finset (Fin d)),
      ∑ j ∈ (Finset.univ : Finset (Fin d)) with j ≠ i,
        (P.real (A i ∩ A j) - P.real (A i) * P.real (A j))) =
      (d : ℝ) * ((d : ℝ) - 1) *
        (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) := by
    classical
    have hrow : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (∑ j ∈ (Finset.univ : Finset (Fin d)) with j ≠ i,
          (P.real (A i ∩ A j) - P.real (A i) * P.real (A j))) =
          ((d : ℝ) - 1) * (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) :=
      fun i _ ↦ by
        have hd1 : 1 ≤ d := by have := i.isLt; omega
        have hcongr : (∑ j ∈ (Finset.univ : Finset (Fin d)) with j ≠ i,
            (P.real (A i ∩ A j) - P.real (A i) * P.real (A j))) =
            ∑ _j ∈ Finset.univ.erase i,
              (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) := by
          rw [← Finset.filter_ne']; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hPA_inter (Finset.mem_filter.mp hj).2.symm, hPA, hPA, sq]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [hdiag]; congr 1; convert hoff

/-- Exact variance `Var(D_v) = 1 / 4` at `d = 2` for every vertex `v : Fin 2 → Bool`. -/
theorem variance_hypercubeVertexGoodCount_two (v : Fin 2 → Bool) :
    Var[hypercubeVertexGoodCount v; (hypercubeGraph 2).edgeArrivalMeasure] = 1 / 4 := by
  rw [variance_hypercubeVertexGoodCount, hypercubeGoodEdgeProb_two,
    hypercubeIncidentPairGoodProb_two]; norm_num

/-- Uniform quantitative variance bound `Var(D_v) ≤ 102 * d ^ (5 / 4)` for all `d` and `v`. -/
theorem variance_hypercubeVertexGoodCount_le {d : ℕ} (v : Fin d → Bool) :
    Var[hypercubeVertexGoodCount v; (hypercubeGraph d).edgeArrivalMeasure] ≤
      102 * (d : ℝ) ^ ((5 : ℝ) / 4) := by
  rcases d with _ | _ | n
  · rw [variance_hypercubeVertexGoodCount]; norm_num
  · rw [variance_hypercubeVertexGoodCount]; norm_num [hypercubeGoodEdgeProb_one]
  · set d := n + 2
    have hd2 : 2 ≤ d := by omega
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [variance_hypercubeVertexGoodCount]
    have hp0 : 0 ≤ hypercubeGoodEdgeProb d := hypercubeGoodEdgeProb_nonneg d
    have hterm1 : (d : ℝ) * hypercubeGoodEdgeProb d * (1 - hypercubeGoodEdgeProb d) ≤
        3 * (d : ℝ) ^ ((5 : ℝ) / 4) := by
      have h1 : (d : ℝ) * hypercubeGoodEdgeProb d * (1 - hypercubeGoodEdgeProb d) ≤
          (d : ℝ) * hypercubeGoodEdgeProb d :=
        mul_le_of_le_one_right (by positivity) (sub_le_self 1 hp0)
      have hm := mul_le_mul_of_nonneg_left (hypercubeGoodEdgeProb_le_three_mul_rpow hd1)
        (by positivity : (0 : ℝ) ≤ d)
      have h3 : (d : ℝ) ^ ((2 : ℝ) / 3) ≤ (d : ℝ) ^ ((5 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
      linarith [show (d : ℝ) * (3 * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
        3 * ((d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 3)) by ring, nat_mul_rpow_neg_one_third hd1]
    have hterm2 : (d : ℝ) * ((d : ℝ) - 1) *
        (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2) ≤
        99 * (d : ℝ) ^ ((5 : ℝ) / 4) := by
      have hcov := (le_abs_self _).trans (abs_hypercubeIncidentPairGoodProb_sub_sq_le hd2)
      have hdd : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hdd0 : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd1])
      calc (d : ℝ) * ((d : ℝ) - 1) *
            (hypercubeIncidentPairGoodProb d - hypercubeGoodEdgeProb d ^ 2)
          ≤ (d : ℝ) ^ 2 * (99 * (d : ℝ) ^ (-(3 : ℝ) / 4)) :=
            (mul_le_mul_of_nonneg_left hcov hdd0).trans
              (mul_le_mul_of_nonneg_right hdd (by positivity))
        _ = 99 * ((d : ℝ) ^ ((2 : ℕ) : ℝ) * (d : ℝ) ^ (-(3 : ℝ) / 4)) := by
            rw [Real.rpow_natCast]; ring
        _ = 99 * (d : ℝ) ^ (((2 : ℕ) : ℝ) + (-(3 : ℝ) / 4)) := by rw [← Real.rpow_add hd_pos]
        _ = 99 * (d : ℝ) ^ ((5 : ℝ) / 4) := by norm_num
    linarith

private lemma tendsto_const_mul_rpow_neg_one_twelfth (C : ℝ) :
    Tendsto (fun d : ℕ ↦ C * (d : ℝ) ^ (-(1 : ℝ) / 12)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 12)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
  simpa using hrpow.const_mul C

private lemma rpow_five_fourths_div_four_thirds {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ ((5 : ℝ) / 4) / (d : ℝ) ^ ((4 : ℝ) / 3) = (d : ℝ) ^ (-(1 : ℝ) / 12) := by
  rw [← Real.rpow_sub (by positivity : (0 : ℝ) < d)]; norm_num

/-- Asymptotic variance estimate `Var(D_{v_d}) = o(d ^ (4 / 3))` along any `v`. -/
theorem tendsto_variance_hypercubeVertexGoodCount_div_rpow_four_thirds
    (v : ∀ d : ℕ, Fin d → Bool) :
    Tendsto (fun d : ℕ ↦
      Var[hypercubeVertexGoodCount (v d); (hypercubeGraph d).edgeArrivalMeasure] /
        (d : ℝ) ^ ((4 : ℝ) / 3)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (variance_nonneg _ _) (by positivity)) ?_
    (tendsto_const_mul_rpow_neg_one_twelfth 102)
  filter_upwards [eventually_ge_atTop 1] with d hd
  calc Var[hypercubeVertexGoodCount (v d); (hypercubeGraph d).edgeArrivalMeasure] /
        (d : ℝ) ^ ((4 : ℝ) / 3)
      ≤ (102 * (d : ℝ) ^ ((5 : ℝ) / 4)) / (d : ℝ) ^ ((4 : ℝ) / 3) :=
        div_le_div_of_nonneg_right (variance_hypercubeVertexGoodCount_le (v d)) (by positivity)
    _ = 102 * (d : ℝ) ^ (-(1 : ℝ) / 12) := by
        rw [mul_div_assoc, rpow_five_fourths_div_four_thirds hd]

/-- Relative variance decay `Var(D_{v_d}) / E(D_{v_d}) ^ 2 → 0` as `d → ∞` along any `v`. -/
theorem tendsto_variance_hypercubeVertexGoodCount_div_sq_integral (v : ∀ d : ℕ, Fin d → Bool) :
    Tendsto (fun d : ℕ ↦
      Var[hypercubeVertexGoodCount (v d); (hypercubeGraph d).edgeArrivalMeasure] /
        (∫ ω, hypercubeVertexGoodCount (v d) ω
          ∂(hypercubeGraph d).edgeArrivalMeasure) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    (tendsto_const_mul_rpow_neg_one_twelfth (102 * (16 / 9)))
  filter_upwards [eventually_ge_atTop 1] with d hd
  let m := ∫ ω, hypercubeVertexGoodCount (v d) ω ∂(hypercubeGraph d).edgeArrivalMeasure
  have hm_low := three_fourths_mul_rpow_le_integral_hypercubeVertexGoodCount hd (v d)
  have hsq_rpow : ((d : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (d : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ d)]; norm_num
  have hm_sq : (9 / 16) * (d : ℝ) ^ ((4 : ℝ) / 3) ≤ m ^ 2 := by
    calc (9 / 16 : ℝ) * (d : ℝ) ^ ((4 : ℝ) / 3)
        = ((3 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by rw [← hsq_rpow]; ring
      _ ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hm_low 2
  have hd43_ne : (d : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
  calc Var[hypercubeVertexGoodCount (v d); (hypercubeGraph d).edgeArrivalMeasure] / m ^ 2
      ≤ (102 * (d : ℝ) ^ ((5 : ℝ) / 4)) / ((9 / 16) * (d : ℝ) ^ ((4 : ℝ) / 3)) :=
        div_le_div₀ (by positivity) (variance_hypercubeVertexGoodCount_le (v d)) (by positivity)
          hm_sq
    _ = (102 * (16 / 9)) * ((d : ℝ) ^ ((5 : ℝ) / 4) / (d : ℝ) ^ ((4 : ℝ) / 3)) := by
        field_simp [hd43_ne]
    _ = (102 * (16 / 9)) * (d : ℝ) ^ (-(1 : ℝ) / 12) := by
        rw [rpow_five_fourths_div_four_thirds hd]

/-! ### 3. High-probability degree lower bounds (`neighborSet.ncard` form) -/

private lemma inv_exp_one_lt_three_fourths : (Real.exp 1)⁻¹ < 3 / 4 :=
  inv_exp_one_lt_three_eighths.trans (by norm_num)

private lemma one_third_lt_inv_exp_one : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  have hexp : (Real.exp (-1 / 6)) ^ 6 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg]
  linarith [show (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 by norm_num, hexp ▸ h6]

private lemma tendsto_probReal_one_of_compl_le {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {A : ∀ d, Set (Ω d)} (hA : ∀ᶠ d in atTop, MeasurableSet (A d))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hle : ∀ᶠ d in atTop, (P d).real (A d)ᶜ ≤ u d) :
    Tendsto (fun d ↦ (P d).real (A d)) atTop (𝓝 1) := by
  have hcompl := squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle hu
  have heq : (fun d ↦ (P d).real (A d)) =ᶠ[atTop] fun d ↦ 1 - (P d).real (A d)ᶜ := by
    filter_upwards [hA] with d hm; linarith [probReal_compl_eq_one_sub (μ := P d) hm]
  exact ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl :
    Tendsto (fun d ↦ 1 - (P d).real (A d)ᶜ) atTop (𝓝 1))).congr' heq.symm

/-- **Uniform single-vertex degree failure bound**: for `c < 3 / 4`, `1 ≤ d`, and `v`, the
`freeProcessLaw` probability that `(G.neighborSet v).ncard < c * d ^ (2 / 3)` is at most
`(102 / (3 / 4 - c) ^ 2) * d ^ (-1 / 12)`. -/
theorem hypercubeFreeProcess_ncard_neighborSet_compl_le {c : ℝ} (hc : c < 3 / 4) {d : ℕ}
    (hd : 1 ≤ d) (v : Fin d → Bool) :
    ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G : SimpleGraph (Fin d → Bool) |
          c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}ᶜ ≤
      (102 / (3 / 4 - c) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 12) := by
  let P := (hypercubeGraph d).edgeArrivalMeasure
  let μ := (hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)
  let B : Set (SimpleGraph (Fin d → Bool)) :=
    {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}
  let Egood : Set ((hypercubeGraph d).edgeSet → ℝ) :=
    {ω | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ hypercubeVertexGoodCount v ω}
  have hEgood_meas : MeasurableSet Egood :=
    measurableSet_le measurable_const (measurable_hypercubeVertexGoodCount v)
  have hpull : μ.real B = P.real ((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ⁻¹' B) :=
    by
      dsimp [μ, P]
      rw [← (hypercubeGraph d).map_freeProcessArrival_edgeArrivalMeasure (hypercubeGraph 2),
        measureReal_def, Measure.map_apply
          ((hypercubeGraph d).measurable_freeProcessArrival (hypercubeGraph 2))
          (Set.toFinite B).measurableSet, ← measureReal_def]
  have hae_inj : (Egood ∩ (hypercubeGraph d).injEdgeArrivalSet : Set _) =ᵐ[P] Egood := by
    have hnull : P (hypercubeGraph d).injEdgeArrivalSetᶜ = 0 :=
      (prob_compl_eq_zero_iff (hypercubeGraph d).measurableSet_injEdgeArrivalSet).mpr
        (hypercubeGraph d).edgeArrivalMeasure_injEdgeArrivalSet
    filter_upwards [ae_iff.mpr hnull] with ω hω; exact ⟨And.left, fun hg ↦ ⟨hg, hω⟩⟩
  have hsub : Egood ∩ (hypercubeGraph d).injEdgeArrivalSet ⊆
      (hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ⁻¹' B := fun _ ⟨hg, hinj⟩ ↦
    hg.trans <| hypercubeVertexGoodCount_le_ncard_freeProcessArrival v
      (mem_injEdgeArrivalSet.mp hinj)
  have hcompl_le : μ.real Bᶜ ≤ P.real Egoodᶜ := by
    have hle : P.real Egood ≤ μ.real B := by
      rw [hpull, ← measureReal_congr hae_inj]; exact measureReal_mono hsub (measure_ne_top P _)
    rw [probReal_compl_eq_one_sub (Set.toFinite B).measurableSet,
      probReal_compl_eq_one_sub hEgood_meas]; linarith
  let η : ℝ := 3 / 4 - c
  have hη : 0 < η := sub_pos.mpr hc
  let δ : ℝ := η * (d : ℝ) ^ ((2 : ℝ) / 3)
  have hδ : 0 < δ := by positivity
  let m := ∫ ω, hypercubeVertexGoodCount v ω ∂P
  have hm_low := three_fourths_mul_rpow_le_integral_hypercubeVertexGoodCount hd v
  have hsub_dev : Egoodᶜ ⊆ {ω | δ ≤ |hypercubeVertexGoodCount v ω - m|} := fun ω hω ↦ by
    simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hsum : c * (d : ℝ) ^ ((2 : ℝ) / 3) + δ = (3 / 4) * (d : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [δ, η]; ring
    exact (by linarith : δ ≤ -(hypercubeVertexGoodCount v ω - m)).trans (neg_le_abs _)
  have hsq_rpow : ((d : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (d : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ d)]; norm_num
  have hd43_ne : (d : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
  calc μ.real Bᶜ ≤ P.real Egoodᶜ := hcompl_le
    _ ≤ P.real {ω | δ ≤ |hypercubeVertexGoodCount v ω - m|} :=
        measureReal_mono hsub_dev (measure_ne_top P _)
    _ ≤ Var[hypercubeVertexGoodCount v; P] / δ ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg δ))
          (meas_ge_le_variance_div_sq (memLp_hypercubeVertexGoodCount v) hδ)
    _ ≤ (102 * (d : ℝ) ^ ((5 : ℝ) / 4)) / (η ^ 2 * (d : ℝ) ^ ((4 : ℝ) / 3)) := by
        rw [show δ ^ 2 = η ^ 2 * ((d : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 by dsimp [δ]; ring, hsq_rpow]
        exact div_le_div_of_nonneg_right (variance_hypercubeVertexGoodCount_le v) (by positivity)
    _ = (102 / η ^ 2) * ((d : ℝ) ^ ((5 : ℝ) / 4) / (d : ℝ) ^ ((4 : ℝ) / 3)) := by
        field_simp [hη.ne', hd43_ne]
    _ = (102 / η ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 12) := by
        rw [rpow_five_fourths_div_four_thirds hd]

/-- **Deterministic-sequence degree lower bound (`c < 3 / 4`, `neighborSet.ncard` form)**. -/
theorem tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_three_fourths {c : ℝ} (hc : c < 3 / 4)
    (v : ∀ d : ℕ, Fin d → Bool) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G : SimpleGraph (Fin d → Bool) |
        c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet (v d)).ncard : ℝ)}) atTop (𝓝 1) := by
  refine tendsto_probReal_one_of_compl_le
    (Eventually.of_forall fun _ ↦ (Set.toFinite _).measurableSet)
    (tendsto_const_mul_rpow_neg_one_twelfth (102 / (3 / 4 - c) ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact hypercubeFreeProcess_ncard_neighborSet_compl_le hc hd (v d)

/-- **Deterministic-sequence degree lower bound (`c < e⁻¹`, `neighborSet.ncard` form)**. -/
theorem tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) (v : ∀ d : ℕ, Fin d → Bool) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet (v d)).ncard : ℝ)}) atTop (𝓝 1) :=
  tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_three_fourths
    (hc.trans inv_exp_one_lt_three_fourths) v

/-- **Existential deterministic-sequence degree lower bound (`neighborSet.ncard` form)**. -/
theorem exists_pos_tendsto_freeProcessLaw_ncard_neighborSet_ge :
    ∃ c > (0 : ℝ), ∀ v : ∀ d : ℕ, Fin d → Bool,
      Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet (v d)).ncard : ℝ)}) atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num,
    tendsto_freeProcessLaw_ncard_neighborSet_ge_of_lt_inv_exp_one one_third_lt_inv_exp_one⟩

/-- **Random-vertex degree lower bound (`c < 3 / 4`, `neighborSet.ncard` form)**: under the product
of `freeProcessLaw` and `uniformOn Set.univ`, `(G.neighborSet v).ncard ≥ c * d ^ (2 / 3)` WHP. -/
theorem tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_three_fourths {c : ℝ}
    (hc : c < 3 / 4) :
    Tendsto (fun d : ℕ ↦ (((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).prod
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → Bool)))).real
        {p | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p.1.neighborSet p.2).ncard : ℝ)}) atTop (𝓝 1) := by
  refine tendsto_probReal_one_of_compl_le
    (Eventually.of_forall fun _ ↦ (Set.toFinite _).measurableSet)
    (tendsto_const_mul_rpow_neg_one_twelfth (102 / (3 / 4 - c) ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  let μ := (hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → Bool))
  let E : Set (SimpleGraph (Fin d → Bool) × (Fin d → Bool)) :=
    {p | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p.1.neighborSet p.2).ncard : ℝ)}
  let u : ℝ := (102 / (3 / 4 - c) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 12)
  let oneProd : SimpleGraph (Fin d → Bool) × (Fin d → Bool) → ℝ := 1
  have hEc_meas : MeasurableSet Eᶜ := (Set.toFinite Eᶜ).measurableSet
  change (μ.prod ν).real Eᶜ ≤ u
  rw [← integral_indicator_one hEc_meas,
    integral_prod_symm (Eᶜ.indicator oneProd) (integrable_const (1 : ℝ) |>.indicator hEc_meas)]
  have hslice_le : ∀ v : Fin d → Bool,
      (∫ G : SimpleGraph (Fin d → Bool), Eᶜ.indicator oneProd (G, v) ∂μ) ≤ u := fun v ↦ by
    let Bv : Set (SimpleGraph (Fin d → Bool)) :=
      {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}
    have hind_eq : (fun G : SimpleGraph (Fin d → Bool) ↦ Eᶜ.indicator oneProd (G, v)) =
        Bvᶜ.indicator (1 : SimpleGraph (Fin d → Bool) → ℝ) := by
      ext G; by_cases hG : c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ) <;>
        simp [oneProd, E, Bv, hG]
    rw [hind_eq, integral_indicator_one (Set.toFinite Bvᶜ).measurableSet]
    exact hypercubeFreeProcess_ncard_neighborSet_compl_le hc hd v
  calc (∫ v : Fin d → Bool, ∫ G : SimpleGraph (Fin d → Bool), Eᶜ.indicator oneProd (G, v) ∂μ ∂ν)
      ≤ ∫ _v : Fin d → Bool, u ∂ν :=
        integral_mono Integrable.of_finite (integrable_const u) hslice_le
    _ = u := by simp [probReal_univ]

/-- **Random-vertex degree lower bound (`c < e⁻¹`, `neighborSet.ncard` form)**. -/
theorem tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) :
    Tendsto (fun d : ℕ ↦ (((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).prod
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → Bool)))).real
        {p | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p.1.neighborSet p.2).ncard : ℝ)}) atTop (𝓝 1) :=
  tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_three_fourths
    (hc.trans inv_exp_one_lt_three_fourths)

/-- **Main random-vertex degree lower bound (`neighborSet.ncard` form)**. -/
theorem exists_pos_tendsto_freeProcessLaw_prod_ncard_neighborSet_ge :
    ∃ c > (0 : ℝ), Tendsto (fun d : ℕ ↦
      (((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → Bool)))).real
          {p | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((p.1.neighborSet p.2).ncard : ℝ)}) atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num,
    tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_inv_exp_one one_third_lt_inv_exp_one⟩

/-- **Exceptional low-degree vertex bound (`c < 3 / 4`, `neighborSet.ncard` form)**: WHP at most
`ε * 2 ^ d` vertices satisfy `(G.neighborSet v).ncard < c * d ^ (2 / 3)`. -/
theorem tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_three_fourths {c : ℝ}
    (hc : c < 3 / 4) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G | ({v | ((G.neighborSet v).ncard : ℝ) < c * (d : ℝ) ^ ((2 : ℝ) / 3)}.ncard : ℝ) ≤
        ε * (2 : ℝ) ^ d}) atTop (𝓝 1) := by
  refine tendsto_probReal_one_of_compl_le
    (Eventually.of_forall fun _ ↦ (Set.toFinite _).measurableSet)
    (tendsto_const_mul_rpow_neg_one_twelfth ((102 / (3 / 4 - c) ^ 2) / ε)) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  let μ := (hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)
  let Bv : (Fin d → Bool) → Set (SimpleGraph (Fin d → Bool)) := fun v ↦
    {G | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}
  let Nbad : SimpleGraph (Fin d → Bool) → ℝ := fun G ↦
    ({v : Fin d → Bool | ((G.neighborSet v).ncard : ℝ) < c * (d : ℝ) ^ ((2 : ℝ) / 3)}.ncard : ℝ)
  have hNbad_sum : ∀ G, Nbad G =
      ∑ v : Fin d → Bool, (Bv v)ᶜ.indicator (1 : SimpleGraph (Fin d → Bool) → ℝ) G := fun G ↦ by
    rw [sum_indicator_one_eq_ncard]; refine congrArg Nat.cast (congrArg Set.ncard ?_)
    ext v; simp [Bv, not_le]
  let u : ℝ := (102 / (3 / 4 - c) ^ 2) * (d : ℝ) ^ (-(1 : ℝ) / 12)
  have hmean_le : ∫ G, Nbad G ∂μ ≤ (2 : ℝ) ^ d * u := by
    simp_rw [hNbad_sum]
    rw [ProbabilityTheory.integral_sum_indicator_one μ Finset.univ _
      (fun v _ ↦ (Set.toFinite (Bv v)ᶜ).measurableSet)]
    calc (∑ v : Fin d → Bool, μ.real (Bv v)ᶜ)
        ≤ ∑ _v : Fin d → Bool, u :=
          Finset.sum_le_sum fun v _ ↦ hypercubeFreeProcess_ncard_neighborSet_compl_le hc hd v
      _ = (2 : ℝ) ^ d * u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  let Efail : Set (SimpleGraph (Fin d → Bool)) := {G | Nbad G ≤ ε * (2 : ℝ) ^ d}ᶜ
  have hEfail_meas : MeasurableSet Efail := (Set.toFinite Efail).measurableSet
  have hmarkov : (ε * (2 : ℝ) ^ d) * μ.real Efail ≤ ∫ G, Nbad G ∂μ := by
    have hpt : ∀ G, Efail.indicator (fun _ ↦ ε * (2 : ℝ) ^ d) G ≤ Nbad G := fun G ↦ by
      by_cases hG : G ∈ Efail
      · simp only [Set.indicator_of_mem hG]; exact le_of_not_ge hG
      · simp only [Set.indicator_of_notMem hG]; positivity
    have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
    rwa [integral_indicator_const _ hEfail_meas, smul_eq_mul, mul_comm] at hint
  have hprod_pos : 0 < ε * (2 : ℝ) ^ d := mul_pos hε (by positivity)
  change μ.real Efail ≤ ((102 / (3 / 4 - c) ^ 2) / ε) * (d : ℝ) ^ (-(1 : ℝ) / 12)
  refine le_of_mul_le_mul_left ?_ hprod_pos
  calc (ε * (2 : ℝ) ^ d) * μ.real Efail ≤ (2 : ℝ) ^ d * u := hmarkov.trans hmean_le
    _ = (ε * (2 : ℝ) ^ d) * (((102 / (3 / 4 - c) ^ 2) / ε) * (d : ℝ) ^ (-(1 : ℝ) / 12)) := by
        dsimp [u]; field_simp [hε.ne']

/-- **Exceptional low-degree vertex bound (`c < e⁻¹`, `neighborSet.ncard` form)**. -/
theorem tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G | ({v | ((G.neighborSet v).ncard : ℝ) < c * (d : ℝ) ^ ((2 : ℝ) / 3)}.ncard : ℝ) ≤
        ε * (2 : ℝ) ^ d}) atTop (𝓝 1) :=
  tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_three_fourths
    (hc.trans inv_exp_one_lt_three_fourths) hε

/-- **Existential exceptional low-degree vertex bound (`neighborSet.ncard` form)**. -/
theorem exists_pos_tendsto_freeProcessLaw_bad_ncard_neighborSet_le :
    ∃ c > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G | ({v | ((G.neighborSet v).ncard : ℝ) < c * (d : ℝ) ^ ((2 : ℝ) / 3)}.ncard : ℝ) ≤
          ε * (2 : ℝ) ^ d}) atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num, fun hε ↦
    tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_inv_exp_one one_third_lt_inv_exp_one hε⟩

private lemma most_vertices_ge_iff_bad_le {d : ℕ} (p : (Fin d → Bool) → Prop) (ε : ℝ) :
    (1 - ε) * (2 : ℝ) ^ d ≤ ({v : Fin d → Bool | p v}.ncard : ℝ) ↔
      ({v : Fin d → Bool | ¬ p v}.ncard : ℝ) ≤ ε * (2 : ℝ) ^ d := by
  have hsum_nat : {v : Fin d → Bool | p v}.ncard + {v : Fin d → Bool | ¬ p v}.ncard = 2 ^ d := by
    have hc : {v : Fin d → Bool | ¬ p v} = {v : Fin d → Bool | p v}ᶜ := rfl
    rw [hc, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hsum : ({v : Fin d → Bool | p v}.ncard : ℝ) + ({v : Fin d → Bool | ¬ p v}.ncard : ℝ) =
      (2 : ℝ) ^ d := by exact_mod_cast hsum_nat
  constructor <;> intro h <;> linarith

/-- **Almost-all-vertices degree lower bound (`c < 3 / 4`, `neighborSet.ncard` form)**: WHP at
least `(1 - ε) * 2 ^ d` vertices satisfy `(G.neighborSet v).ncard ≥ c * d ^ (2 / 3)`. -/
theorem tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_three_fourths {c : ℝ}
    (hc : c < 3 / 4) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G | (1 - ε) * (2 : ℝ) ^ d ≤
        ({v | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}.ncard : ℝ)})
      atTop (𝓝 1) := by
  have heq : ∀ d : ℕ,
      {G : SimpleGraph (Fin d → Bool) | (1 - ε) * (2 : ℝ) ^ d ≤
        ({v | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}.ncard : ℝ)} =
      {G : SimpleGraph (Fin d → Bool) |
        ({v | ((G.neighborSet v).ncard : ℝ) < c * (d : ℝ) ^ ((2 : ℝ) / 3)}.ncard : ℝ) ≤
          ε * (2 : ℝ) ^ d} := fun d ↦ by
    ext G; simp only [Set.mem_ofPred_eq, most_vertices_ge_iff_bad_le, not_le]
  simp_rw [heq]; exact tendsto_freeProcessLaw_bad_ncard_neighborSet_le_of_lt_three_fourths hc hε

/-- **Almost-all-vertices degree lower bound (`c < e⁻¹`, `neighborSet.ncard` form)**. -/
theorem tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_inv_exp_one {c : ℝ}
    (hc : c < (Real.exp 1)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
      {G | (1 - ε) * (2 : ℝ) ^ d ≤
        ({v | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}.ncard : ℝ)})
      atTop (𝓝 1) :=
  tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_three_fourths
    (hc.trans inv_exp_one_lt_three_fourths) hε

/-- **Main almost-all-vertices degree lower bound (`neighborSet.ncard` form)**. -/
theorem exists_pos_tendsto_freeProcessLaw_most_ncard_neighborSet_ge :
    ∃ c > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun d : ℕ ↦ ((hypercubeGraph d).freeProcessLaw (hypercubeGraph 2)).real
        {G | (1 - ε) * (2 : ℝ) ^ d ≤
          ({v | c * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ ((G.neighborSet v).ncard : ℝ)}.ncard : ℝ)})
        atTop (𝓝 1) :=
  ⟨1 / 3, by norm_num, fun hε ↦
    tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_inv_exp_one one_third_lt_inv_exp_one hε⟩

/-- Deterministic vertex-degree lower bound in `SimpleGraph.degree` form on injective arrivals. -/
theorem hypercubeVertexGoodCount_le_degree_freeProcessArrival {d : ℕ} (v : Fin d → Bool)
    {ω : (hypercubeGraph d).edgeSet → ℝ}
    [Fintype (((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω).neighborSet v)]
    (hω : Function.Injective ω) :
    hypercubeVertexGoodCount v ω ≤
      (((hypercubeGraph d).freeProcessArrival (hypercubeGraph 2) ω).degree v : ℝ) := by
  rw [← ncard_neighborSet_eq_degree]
  exact hypercubeVertexGoodCount_le_ncard_freeProcessArrival v hω

end Papers.arxiv_1804_09029
