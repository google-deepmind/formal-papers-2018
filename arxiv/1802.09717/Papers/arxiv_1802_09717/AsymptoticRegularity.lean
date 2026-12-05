module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Aqeel Ahmad Khan and Hafiza Arham
   Maqbool, "A multi-step approximant for fixed point problem and convex optimization problem in
   Hadamard spaces", arXiv:1802.09717 (v1), https://arxiv.org/abs/1802.09717. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1802_09717.Defs

/-!
# Multi-Step Quasi-Féjer Bounds and Asymptotic Regularity (`arXiv:1802.09717v1`, Lemma 3.1)

This module establishes the multi-step perturbed quasi-Féjer distance recurrence and all three
parts of Lemma 3.1 from Section 3 of `arXiv:1802.09717v1` (Muhammad Aqeel Ahmad Khan and Hafiza
Arham Maqbool, *"A multi-step approximant for fixed point problem and convex optimization problem in
Hadamard spaces"*) under standard Lean axioms:

- **Perturbed quasi-Féjer bounds, distance convergence, and proximal regularity
  (Lemma 3.1(i)–(ii))** at full total asymptotically quasi-nonexpansive generality
  (`Papers.arxiv_1802_09717.exists_summable_dist_multiStepProxSeq_succ_le`,
  `Papers.arxiv_1802_09717.lemma_3_1_dist_limit_exists`,
  `Papers.arxiv_1802_09717.lemma_3_1_dist_prox_tendsto_zero`).
- **Operator asymptotic regularity (Lemma 3.1(iii))** in both its repaired total asymptotically
  nonexpansive form (`Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity`) and its
  uniform-Lipschitz quasi-nonexpansive form
  (`Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity_of_lipschitz`).

## Main declarations

- `Papers.arxiv_1802_09717.exists_summable_dist_multiStepProxSeq_succ_le`: uniform summable
  perturbed quasi-Féjer recurrence for `(multiStepProxSeq C f T α k x₁)`.
- `Papers.arxiv_1802_09717.lemma_3_1_dist_limit_exists`,
  `Papers.arxiv_1802_09717.isBounded_range_multiStepProxSeq`: Lemma 3.1(i) and trajectory
  boundedness.
- `Papers.arxiv_1802_09717.lemma_3_1_dist_prox_tendsto_zero`: Lemma 3.1(ii) proximal displacement
  convergence `dist (x_n) (z_n) → 0`.
- `Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity`,
  `Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity_of_lipschitz`: Lemma 3.1(iii)
  asymptotic regularity `dist (T_i x_n) (x_n) → 0`.

## Source correspondence

In `arXiv:1802.09717v1`, Section 3 (Main results):
- Lemma 3.1(i)–(ii): `Papers.arxiv_1802_09717.exists_summable_dist_multiStepProxSeq_succ_le`,
  `Papers.arxiv_1802_09717.lemma_3_1_dist_limit_exists`,
  `Papers.arxiv_1802_09717.isBounded_range_multiStepProxSeq`,
  `Papers.arxiv_1802_09717.lemma_3_1_dist_prox_tendsto_zero`.
- Lemma 3.1(iii): `Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity`,
  `Papers.arxiv_1802_09717.lemma_3_1_asymptotic_regularity_of_lipschitz`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Entry 3): while Lemma 3.1(i)–(ii) hold under
`IsTotalAsymptoticallyQuasiNonexpansiveOn`, Lemma 3.1(iii) bounds distances between two non-fixed
iterates `T_i^[n+1] x_n` and `T_i^[n+1] y_{in}` and therefore requires either two-point
`IsTotalAsymptoticallyNonexpansiveOn` (`lemma_3_1_asymptotic_regularity`) or uniformly
`L`-Lipschitz iterates (`lemma_3_1_asymptotic_regularity_of_lipschitz`, matching equations
`(3.24)`–`(3.25)`).
-/

public section
noncomputable section

open Bornology Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_1802_09717

open Metric

/-! ### 1. Multi-Step Perturbed Quasi-Féjer Bounds and Lemma 3.1(i)–(ii) -/

section FejerHelpers

/-- Composition of two nonnegative summable affine recurrence bounds `(1 + b₁) * ((1 + b₂) * d + c₂)
+ c₁ = (1 + b') * d + c'` preserves nonnegativity and summability. -/
private lemma exists_summable_comp_affine {b₁ c₁ b₂ c₂ : ℕ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hc₁ : ∀ n, 0 ≤ c₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (hc₂ : ∀ n, 0 ≤ c₂ n)
    (hb₁_sum : Summable b₁) (hc₁_sum : Summable c₁) (hb₂_sum : Summable b₂)
    (hc₂_sum : Summable c₂) :
    ∃ b' c' : ℕ → ℝ, (∀ n, 0 ≤ b' n) ∧ (∀ n, 0 ≤ c' n) ∧ Summable b' ∧ Summable c' ∧
      ∀ n (d : ℝ), (1 + b₁ n) * ((1 + b₂ n) * d + c₂ n) + c₁ n = (1 + b' n) * d + c' n := by
  let b' : ℕ → ℝ := fun n ↦ b₁ n + b₂ n + b₁ n * b₂ n
  let c' : ℕ → ℝ := fun n ↦ (1 + b₁ n) * c₂ n + c₁ n
  have hb₁_le (n : ℕ) : b₁ n ≤ ∑' k, b₁ k := hb₁_sum.le_tsum n fun k _ ↦ hb₁ k
  have hprod_b : Summable (fun n ↦ b₁ n * b₂ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hb₁ n) (hb₂ n))
      (fun n ↦ mul_le_mul_of_nonneg_right (hb₁_le n) (hb₂ n)) (hb₂_sum.mul_left (∑' k, b₁ k))
  have hprod_c : Summable (fun n ↦ (1 + b₁ n) * c₂ n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by linarith [hb₁ n]) (hc₂ n))
      (fun n ↦ mul_le_mul_of_nonneg_right (by linarith [hb₁_le n]) (hc₂ n))
      (hc₂_sum.mul_left (1 + ∑' k, b₁ k))
  refine ⟨b', c',
    fun n ↦ add_nonneg (add_nonneg (hb₁ n) (hb₂ n)) (mul_nonneg (hb₁ n) (hb₂ n)),
    fun n ↦ add_nonneg (mul_nonneg (by linarith [hb₁ n]) (hc₂ n)) (hc₁ n),
    (hb₁_sum.add hb₂_sum).add hprod_b, hprod_c.add hc₁_sum,
    fun n d ↦ by dsimp only [b', c']; ring⟩

/-- Sandwich convergence for real sequences linked by `u n ≤ (1 + β₁ n) * v n + γ₁ n` and
`v n ≤ (1 + β₂ n) * w n + γ₂ n` with vanishing perturbations. -/
private lemma tendsto_of_sandwich_one_add {u v w β₁ γ₁ β₂ γ₂ : ℕ → ℝ} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 r)) (hw : Tendsto w atTop (𝓝 r))
    (hβ₁ : Tendsto β₁ atTop (𝓝 0)) (hγ₁ : Tendsto γ₁ atTop (𝓝 0))
    (hβ₂ : Tendsto β₂ atTop (𝓝 0)) (hγ₂ : Tendsto γ₂ atTop (𝓝 0))
    (hβ₁_nn : ∀ n, 0 ≤ β₁ n)
    (huv : ∀ n, u n ≤ (1 + β₁ n) * v n + γ₁ n)
    (hvw : ∀ n, v n ≤ (1 + β₂ n) * w n + γ₂ n) :
    Tendsto v atTop (𝓝 r) := by
  have hlow_lim : Tendsto (fun n ↦ (u n - γ₁ n) / (1 + β₁ n)) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) + β₁ n) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hβ₁
    have hdiv : Tendsto (fun n ↦ (u n - γ₁ n) / ((1 : ℝ) + β₁ n)) atTop
        (𝓝 ((r - 0) / (1 + 0))) := (hu.sub hγ₁).div h1 (by norm_num)
    simpa only [sub_zero, add_zero, div_one] using hdiv
  have hhigh_lim : Tendsto (fun n ↦ (1 + β₂ n) * w n + γ₂ n) atTop (𝓝 r) := by
    have h2 : Tendsto (fun n ↦ ((1 : ℝ) + β₂ n) * w n + γ₂ n) atTop (𝓝 (((1 + 0) * r) + 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add hβ₂).mul hw).add hγ₂
    simpa only [add_zero, one_mul] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim (fun n ↦ ?_) hvw
  have hpos : 0 < 1 + β₁ n := by linarith [hβ₁_nn n]
  rw [div_le_iff₀ hpos]
  linarith [huv n]

/-- Uniform summable affine distance bounds between any two ordered stages `j ≤ l` of
`multiStepChain` toward any common fixed point `p ∈ C` of `T`. -/
private lemma exists_summable_dist_multiStepChain_le {X : Type*} [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hCconv : IsGeodesicallyConvex C) {m : ℕ}
    {T : Fin m → X → X} (hMaps : ∀ i, Set.MapsTo (T i) C C) {lam mu : Fin m → ℕ → ℝ}
    {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i)) {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) (j l : Fin (m + 1)) (hjl : j ≤ l) :
    ∃ β γ : ℕ → ℝ, (∀ n, 0 ≤ β n) ∧ (∀ n, 0 ≤ γ n) ∧ Summable β ∧ Summable γ ∧
      ∀ (n : ℕ) ⦃z p : X⦄, z ∈ C → p ∈ C → (∀ i, Function.IsFixedPt (T i) p) →
        dist (multiStepChain T (α n) (n + 1) z j) p ≤
          (1 + β n) * dist (multiStepChain T (α n) (n + 1) z l) p + γ n := by
  have hstep (i : Fin m) :
      ∃ b c : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ (∀ n, 0 ≤ c n) ∧ Summable b ∧ Summable c ∧
        ∀ (n : ℕ) ⦃z p : X⦄, z ∈ C → p ∈ C → (∀ r, Function.IsFixedPt (T r) p) →
          dist (multiStepChain T (α n) (n + 1) z i.castSucc) p ≤
            (1 + b n) * dist (multiStepChain T (α n) (n + 1) z i.succ) p + c n := by
    obtain ⟨_, hlam_nn, hmu_nn, _, _, hξm, _, hξ0, hdist⟩ :=
      isTotalAsymptoticallyQuasiNonexpansiveOn_iff.1 (hT i)
    obtain ⟨hξM_nn, hξ_aff⟩ := (hC2 i).apply_le_add_mul hξm hξ0
    obtain ⟨_, hMs_pos, _⟩ := hasLinearGrowthFrom_iff.1 (hC2 i)
    refine ⟨fun n ↦ lam i n * M_star i, fun n ↦ lam i n * ξ i (M i) + mu i n,
      fun n ↦ mul_nonneg (hlam_nn n) hMs_pos.le,
      fun n ↦ add_nonneg (mul_nonneg (hlam_nn n) hξM_nn) (hmu_nn n),
      (hC1_lam i).mul_right _, ((hC1_lam i).mul_right _).add (hC1_mu i),
      fun n z p hzC hpC hfix ↦ ?_⟩
    set y := multiStepChain T (α n) (n + 1) z i.succ
    have hyC : y ∈ C := multiStepChain_mem hCconv hMaps (hα n) (n + 1) hzC i.succ
    have hp_fix : p ∈ fixedPointsOn C (T i) := mem_fixedPointsOn_iff.2 ⟨hpC, hfix i⟩
    rw [multiStepChain_castSucc]
    have hgeo := (TauCeti.isGeodesicSegment_catZeroGeodesic y ((T i)^[n + 1] y)).dist_le_add
      (TauCeti.isGeodesicSegment_const p) (hα n)
    have hTi := hdist hyC hp_fix n
    have haff := hξ_aff (dist_nonneg (x := y) (y := p))
    have h1 : lam i n * ξ i (dist y p) ≤ lam i n * (ξ i (M i) + M_star i * dist y p) :=
      mul_le_mul_of_nonneg_left haff (hlam_nn n)
    have hpert_nn : 0 ≤ lam i n * (ξ i (M i) + M_star i * dist y p) + mu i n :=
      add_nonneg (mul_nonneg (hlam_nn n) (add_nonneg hξM_nn (mul_nonneg hMs_pos.le dist_nonneg)))
        (hmu_nn n)
    have hα_le : α n * (lam i n * (ξ i (M i) + M_star i * dist y p) + mu i n) ≤
        lam i n * (ξ i (M i) + M_star i * dist y p) + mu i n :=
      mul_le_of_le_one_left hpert_nn (hα n).2
    dsimp only
    nlinarith [(hα n).1, (hα n).2]
  obtain ⟨k_diff, hk_eq⟩ : ∃ d : ℕ, l.val = j.val + d := Nat.exists_eq_add_of_le hjl
  induction k_diff generalizing j l with
  | zero =>
    have hjl_eq : j = l := Fin.ext (by omega)
    subst hjl_eq
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, summable_zero, summable_zero,
      fun _ _ _ _ _ _ ↦ by simp⟩
  | succ d ih =>
    have hj_lt : j.val < m := by omega
    let i₀ : Fin m := ⟨j.val, hj_lt⟩
    have hj_cast : i₀.castSucc = j := Fin.ext rfl
    have hsucc_le : i₀.succ ≤ l := Fin.le_def.2 (by dsimp [i₀]; omega)
    have hsucc_eq : l.val = i₀.succ.val + d := by dsimp [i₀]; omega
    obtain ⟨b₁, c₁, hb₁, hc₁, hb₁s, hc₁s, h1⟩ := hstep i₀
    obtain ⟨b₂, c₂, hb₂, hc₂, hb₂s, hc₂s, h2⟩ := ih i₀.succ l hsucc_le hsucc_eq
    obtain ⟨b', c', hb', hc', hb's, hc's, hcomp⟩ :=
      exists_summable_comp_affine hb₁ hc₁ hb₂ hc₂ hb₁s hc₁s hb₂s hc₂s
    refine ⟨b', c', hb', hc', hb's, hc's, fun n z p hzC hpC hfix ↦ ?_⟩
    rw [← hj_cast]
    calc dist (multiStepChain T (α n) (n + 1) z i₀.castSucc) p
        ≤ (1 + b₁ n) * dist (multiStepChain T (α n) (n + 1) z i₀.succ) p + c₁ n :=
          h1 n hzC hpC hfix
      _ ≤ (1 + b₁ n) *
            ((1 + b₂ n) * dist (multiStepChain T (α n) (n + 1) z l) p + c₂ n) + c₁ n :=
          add_le_add_left (mul_le_mul_of_nonneg_left (h2 n hzC hpC hfix) (by linarith [hb₁ n])) _
      _ = (1 + b' n) * dist (multiStepChain T (α n) (n + 1) z l) p + c' n :=
          hcomp n _

end FejerHelpers

section Lemma31Quasi
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
  {C : Set X} {f : X → EReal} {m : ℕ} {T : Fin m → X → X}

/-- **Uniform perturbed quasi-Féjer bound for `(3.1)`.** Under total asymptotically
quasi-nonexpansive operators satisfying `(C1)` and `(C2)`, there exist nonnegative summable
sequences `β, γ : ℕ → ℝ` independent of `p ∈ commonSolutionSet C f T` bounding both
`dist (x (n + 1)) p` in terms of `dist z_n p` and `dist (x (n + 1)) p` in terms of
`dist (x n) p`. -/
theorem exists_summable_dist_multiStepProxSeq_succ_le
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    ∃ β γ : ℕ → ℝ, (∀ n, 0 ≤ β n) ∧ (∀ n, 0 ≤ γ n) ∧ Summable β ∧ Summable γ ∧
      ∀ p ∈ commonSolutionSet C f T, ∀ n : ℕ,
        dist (multiStepProxSeq C f T α k x₁ (n + 1)) p ≤
          (1 + β n) * dist (multiStepProxZ C f k n (multiStepProxSeq C f T α k x₁ n)) p + γ n ∧
        dist (multiStepProxSeq C f T α k x₁ (n + 1)) p ≤
          (1 + β n) * dist (multiStepProxSeq C f T α k x₁ n) p + γ n := by
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have hα01 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
  obtain ⟨β, γ, hβ_nn, hγ_nn, hβ_sum, hγ_sum, hchain⟩ :=
    exists_summable_dist_multiStepChain_le hCconv hMaps hT hC1_lam hC1_mu hC2 hα01 0
      (Fin.last m) (Fin.zero_le _)
  refine ⟨β, γ, hβ_nn, hγ_nn, hβ_sum, hγ_sum, fun p hp n ↦ ?_⟩
  obtain ⟨hpC, hp_fix, hp_min⟩ := mem_commonSolutionSet_iff.1 hp
  set xn := multiStepProxSeq C f T α k x₁ n
  set zn := Metric.hadamardResolventOn C f (k n) xn
  have hznC : zn ∈ C :=
    Metric.hadamardResolventOn_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc (hk n) xn
  have hp_res : Metric.hadamardResolventOn C f (k n) p = p :=
    (Metric.isFixedPt_hadamardResolventOn_iff hCcl hCconv hf_prop hdom hf_conv hf_lsc
      (hk n)).2 hp_min
  have hzn_le : dist zn p ≤ dist xn p := by
    dsimp only [zn]
    nth_rw 1 [← hp_res]
    exact Metric.dist_hadamardResolventOn_le hCcl hCconv hf_prop hdom hf_conv hf_lsc (k n) xn p
  rw [multiStepProxZ_apply]
  have h1 : dist (multiStepProxSeq C f T α k x₁ (n + 1)) p ≤ (1 + β n) * dist zn p + γ n := by
    rw [multiStepProxSeq_succ, multiStepProxStep_def, multiStepStage_def, multiStepProxZ_apply]
    simpa only [multiStepChain_last] using hchain n hznC hpC hp_fix
  exact ⟨h1, h1.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hzn_le (by linarith [hβ_nn n])) _)⟩

/-- **Lemma 3.1(i)** of `arXiv:1802.09717v1`: for every common solution
`p ∈ commonSolutionSet C f T`, `lim_{n → ∞} dist (x_n, p)` exists in `[0, ∞)`. -/
theorem lemma_3_1_dist_limit_exists
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    ∀ p ∈ commonSolutionSet C f T,
      ∃ r ≥ 0, Tendsto (fun n ↦ dist (multiStepProxSeq C f T α k x₁ n) p) atTop (𝓝 r) := by
  obtain ⟨β, γ, hβ_nn, hγ_nn, hβ_sum, hγ_sum, hrec⟩ :=
    exists_summable_dist_multiStepProxSeq_succ_le hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF
  intro p hp
  exact Filter.exists_tendsto_of_le_one_add_mul_add (fun _ ↦ dist_nonneg) hβ_nn hγ_nn hβ_sum hγ_sum
    fun n ↦ (hrec p hp n).2

/-- Boundedness of the multi-step proximal-fixed-point sequence `(x_n)` under the hypotheses of
Lemma 3.1(i). -/
theorem isBounded_range_multiStepProxSeq
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    Bornology.IsBounded (Set.range (multiStepProxSeq C f T α k x₁)) := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨r, _, hr⟩ :=
    lemma_3_1_dist_limit_exists hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT hC1_lam hC1_mu hC2
      ha hb hα hk x₁ ⟨p, hp⟩ p hp
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hr).subset_closedBall 0
  refine (isBounded_closedBall (x := p) (r := R)).subset ?_
  rintro _ ⟨n, rfl⟩
  have hn := mem_closedBall_zero_iff.1 (hR (mem_range_self n))
  rw [Real.norm_of_nonneg dist_nonneg] at hn
  exact mem_closedBall.2 hn

/-- **Lemma 3.1(ii)** of `arXiv:1802.09717v1`: `lim_{n → ∞} dist (x_n, z_n) = 0`, where
`z_n = multiStepProxZ C f k n x_n`. -/
theorem lemma_3_1_dist_prox_tendsto_zero
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) (x₁ : X)
    (hF : (commonSolutionSet C f T).Nonempty) :
    Tendsto
      (fun n ↦ dist (multiStepProxSeq C f T α k x₁ n)
        (multiStepProxZ C f k n (multiStepProxSeq C f T α k x₁ n)))
      atTop (𝓝 0) := by
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  obtain ⟨β, γ, hβ_nn, _, hβ_sum, hγ_sum, hrec⟩ :=
    exists_summable_dist_multiStepProxSeq_succ_le hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF
  obtain ⟨p, hp⟩ := hF
  obtain ⟨r, _, hxn_lim⟩ :=
    lemma_3_1_dist_limit_exists hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT hC1_lam hC1_mu hC2
      ha hb hα hk x₁ ⟨p, hp⟩ p hp
  obtain ⟨_, _, hp_min⟩ := mem_commonSolutionSet_iff.1 hp
  set x_seq := multiStepProxSeq C f T α k x₁
  set z_seq := fun n ↦ Metric.hadamardResolventOn C f (k n) (x_seq n)
  have hp_res (n : ℕ) : Metric.hadamardResolventOn C f (k n) p = p :=
    (Metric.isFixedPt_hadamardResolventOn_iff hCcl hCconv hf_prop hdom hf_conv hf_lsc
      (hk n)).2 hp_min
  have hzn_le (n : ℕ) : dist (z_seq n) p ≤ (1 + 0) * dist (x_seq n) p + 0 := by
    rw [add_zero, add_zero, one_mul]
    dsimp only [z_seq]
    nth_rw 1 [← hp_res n]
    exact Metric.dist_hadamardResolventOn_le hCcl hCconv hf_prop hdom hf_conv hf_lsc (k n)
      (x_seq n) p
  have hzn_lim : Tendsto (fun n ↦ dist (z_seq n) p) atTop (𝓝 r) :=
    tendsto_of_sandwich_one_add ((tendsto_add_atTop_iff_nat 1).2 hxn_lim) hxn_lim
      hβ_sum.tendsto_atTop_zero hγ_sum.tendsto_atTop_zero tendsto_const_nhds tendsto_const_nhds
      hβ_nn (fun n ↦ by simpa only [multiStepProxZ_apply] using (hrec p hp n).1) hzn_le
  have hsq_lim : Tendsto (fun n ↦ dist (x_seq n) p ^ 2 - dist (z_seq n) p ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (hxn_lim.pow 2).sub (hzn_lim.pow 2)
  have hsq_zero : Tendsto (fun n ↦ dist (x_seq n) (z_seq n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [dist_comm (x_seq n) (z_seq n)]
    exact Metric.dist_hadamardResolventOn_sq_le_sub hCcl hCconv hf_prop hdom hf_conv hf_lsc
      (k n) (x_seq n) hp_min
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ by
    dsimp only [Function.comp_apply, z_seq]
    rw [multiStepProxZ_apply]
    exact Real.sqrt_sq dist_nonneg

end Lemma31Quasi

/-! ### 2. Operator Asymptotic Regularity: Lemma 3.1(iii) -/

section Lemma31Regularity
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
  {C : Set X} {f : X → EReal} {m : ℕ} {T : Fin m → X → X}

/-- Core asymptotic regularity engine along `(3.1)` under any two-point iterate continuity law
sending vanishing displacements in `C` to vanishing `(T i)^[n + 1]` displacements. -/
private lemma tendsto_dist_apply_self_of_iterate_zero
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    (hTwoPt : ∀ (i : Fin m) {u v : ℕ → X}, (∀ n, u n ∈ C) → (∀ n, v n ∈ C) →
      Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist ((T i)^[n + 1] (u n)) ((T i)^[n + 1] (v n))) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) {x₁ : X} (hx₁ : x₁ ∈ C)
    (hF : (commonSolutionSet C f T).Nonempty) :
    ∀ i : Fin m,
      Tendsto (fun n ↦ dist (T i (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n)) atTop (𝓝 0) := by
  have hdom := exists_mem_ne_top_of_commonSolutionSet hF
  have hα01 : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨ha.le.trans (hα n).1, (hα n).2.trans hb.le⟩
  set x_seq := multiStepProxSeq C f T α k x₁
  set z_seq := fun n ↦ Metric.hadamardResolventOn C f (k n) (x_seq n)
  have hxC (n : ℕ) : x_seq n ∈ C :=
    multiStepProxSeq_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps hα01 hk hx₁ n
  have hzC (n : ℕ) : z_seq n ∈ C :=
    Metric.hadamardResolventOn_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc (hk n) (x_seq n)
  have hstageC (n : ℕ) (j : Fin (m + 1)) : multiStepStage C f T α k n (x_seq n) j ∈ C :=
    multiStepStage_mem hCcl hCconv hf_prop hdom hf_conv hf_lsc hMaps (hα01 n) (hk n) (x_seq n) j
  obtain ⟨p, hp⟩ := hF
  obtain ⟨hpC, hp_fix, _⟩ := mem_commonSolutionSet_iff.1 hp
  obtain ⟨r, hr_nn, hxn_lim⟩ :=
    lemma_3_1_dist_limit_exists hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT hC1_lam hC1_mu hC2
      ha hb hα hk x₁ ⟨p, hp⟩ p hp
  have hxz_zero : Tendsto (fun n ↦ dist (x_seq n) (z_seq n)) atTop (𝓝 0) := by
    have h0 := lemma_3_1_dist_prox_tendsto_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ ⟨p, hp⟩
    exact h0.congr fun n ↦ by rw [multiStepProxZ_apply]
  have hzn_lim : Tendsto (fun n ↦ dist (z_seq n) p) atTop (𝓝 r) := by
    have hlow : Tendsto (fun n ↦ dist (x_seq n) p - dist (x_seq n) (z_seq n)) atTop (𝓝 r) := by
      simpa only [sub_zero] using hxn_lim.sub hxz_zero
    have hhigh : Tendsto (fun n ↦ dist (x_seq n) p + dist (x_seq n) (z_seq n)) atTop (𝓝 r) := by
      simpa only [add_zero] using hxn_lim.add hxz_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n ↦ ?_) (fun n ↦ ?_)
    · linarith [dist_triangle (x_seq n) (z_seq n) p]
    · have ht := dist_triangle (z_seq n) (x_seq n) p
      rw [dist_comm (z_seq n) (x_seq n)] at ht
      linarith
  have hstage_lim (j : Fin (m + 1)) :
      Tendsto (fun n ↦ dist (multiStepStage C f T α k n (x_seq n) j) p) atTop (𝓝 r) := by
    obtain ⟨β₁, γ₁, hβ₁_nn, _, hβ₁_s, hγ₁_s, hpre⟩ :=
      exists_summable_dist_multiStepChain_le hCconv hMaps hT hC1_lam hC1_mu hC2 hα01 0 j
        (Fin.zero_le j)
    obtain ⟨β₂, γ₂, _, _, hβ₂_s, hγ₂_s, hsuf⟩ :=
      exists_summable_dist_multiStepChain_le hCconv hMaps hT hC1_lam hC1_mu hC2 hα01 j
        (Fin.last m) (Fin.le_last j)
    refine tendsto_of_sandwich_one_add ((tendsto_add_atTop_iff_nat 1).2 hxn_lim) hzn_lim
      hβ₁_s.tendsto_atTop_zero hγ₁_s.tendsto_atTop_zero hβ₂_s.tendsto_atTop_zero
      hγ₂_s.tendsto_atTop_zero hβ₁_nn (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [multiStepProxSeq_succ, multiStepProxStep_def, multiStepStage_def, multiStepStage_def,
        multiStepProxZ_apply]
      exact hpre n (hzC n) hpC hp_fix
    · rw [multiStepStage_def, multiStepProxZ_apply]
      simpa only [multiStepChain_last] using hsuf n (hzC n) hpC hp_fix
  have huv_zero (i : Fin m) :
      Tendsto (fun n ↦ dist (multiStepStage C f T α k n (x_seq n) i.succ)
        ((T i)^[n + 1] (multiStepStage C f T α k n (x_seq n) i.succ))) atTop (𝓝 0) := by
    set u := fun n ↦ multiStepStage C f T α k n (x_seq n) i.succ
    set v := fun n ↦ (T i)^[n + 1] (u n)
    have hu_ev : ∀ ε > 0, ∀ᶠ n in atTop, dist (u n) p ≤ r + ε := fun ε hε ↦
      ((hstage_lim i.succ).eventually (Iio_mem_nhds (lt_add_of_pos_right r hε))).mono
        fun _ h ↦ h.le
    obtain ⟨_, hlam_nn, _, hlam0, hmu0, hξm, _, hξ0, hdist⟩ :=
      isTotalAsymptoticallyQuasiNonexpansiveOn_iff.1 (hT i)
    obtain ⟨_, hξ_aff⟩ := (hC2 i).apply_le_add_mul hξm hξ0
    have hv_up_lim : Tendsto
        (fun n ↦ (1 + lam i n * M_star i) * dist (u n) p + lam i n * ξ i (M i) + mu i n)
        atTop (𝓝 r) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlam0.mul_const (M_star i))).mul
        (hstage_lim i.succ)).add (hlam0.mul_const (ξ i (M i))) |>.add hmu0
      simpa using h1
    have hv_ev : ∀ ε > 0, ∀ᶠ n in atTop, dist (v n) p ≤ r + ε := fun ε hε ↦ by
      refine (hv_up_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right r hε))).mono fun n hn ↦ ?_
      have hp_fix_i : p ∈ fixedPointsOn C (T i) := mem_fixedPointsOn_iff.2 ⟨hpC, hp_fix i⟩
      have hTi := hdist (hstageC n i.succ) hp_fix_i n
      have h1 : lam i n * ξ i (dist (u n) p) ≤
          lam i n * (ξ i (M i) + M_star i * dist (u n) p) :=
        mul_le_mul_of_nonneg_left (hξ_aff dist_nonneg) (hlam_nn n)
      linarith
    have hcombo_lim : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (u n) (v n) (α n)) p)
        atTop (𝓝 r) := by
      simpa only [multiStepStage_castSucc] using hstage_lim i.castSucc
    exact ConicalBicombing.isUCW_ofCATZeroSpace.tendsto_dist_zero_of_eventually_dist_le ha hb hα
      hr_nn hu_ev hv_ev hcombo_lim
  have hstep_adj (i : Fin m) :
      Tendsto (fun n ↦ dist (multiStepStage C f T α k n (x_seq n) i.castSucc)
        (multiStepStage C f T α k n (x_seq n) i.succ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (huv_zero i)
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rw [multiStepStage_castSucc, dist_comm,
      (TauCeti.isGeodesicSegment_catZeroGeodesic _ _).dist_source_apply (hα01 n)]
    exact mul_le_of_le_one_left dist_nonneg (hα01 n).2
  have hstage_to_z (j : Fin (m + 1)) :
      Tendsto (fun n ↦ dist (multiStepStage C f T α k n (x_seq n) j) (z_seq n)) atTop (𝓝 0) := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m = j.val + d := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.isLt)
    induction d generalizing j with
    | zero =>
      have hj_last : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      subst hj_last
      have hlast_eq (n : ℕ) : dist (multiStepStage C f T α k n (x_seq n) (Fin.last m))
          (z_seq n) = 0 := by
        rw [multiStepStage_last, dist_self]
      simpa only [hlast_eq] using tendsto_const_nhds
    | succ d ih =>
      have hj_lt : j.val < m := by omega
      let i₀ : Fin m := ⟨j.val, hj_lt⟩
      have hj_cast : i₀.castSucc = j := Fin.ext rfl
      have hsucc_eq : m = i₀.succ.val + d := by dsimp [i₀]; omega
      have hih := ih i₀.succ hsucc_eq
      have hadj := hstep_adj i₀
      rw [hj_cast] at hadj
      have hsum : Tendsto (fun n ↦ dist (multiStepStage C f T α k n (x_seq n) j)
          (multiStepStage C f T α k n (x_seq n) i₀.succ) +
            dist (multiStepStage C f T α k n (x_seq n) i₀.succ) (z_seq n)) atTop (𝓝 0) := by
        simpa using hadj.add hih
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ dist_nonneg) fun _ ↦ dist_triangle _ _ _
  have hstage_to_x (j : Fin (m + 1)) :
      Tendsto (fun n ↦ dist (x_seq n) (multiStepStage C f T α k n (x_seq n) j)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ dist (x_seq n) (z_seq n) +
        dist (multiStepStage C f T α k n (x_seq n) j) (z_seq n)) atTop (𝓝 0) := by
      simpa using hxz_zero.add (hstage_to_z j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have ht := dist_triangle (x_seq n) (z_seq n) (multiStepStage C f T α k n (x_seq n) j)
    rw [dist_comm (z_seq n)] at ht
    exact ht
  have hx_succ_zero : Tendsto (fun n ↦ dist (x_seq (n + 1)) (x_seq n)) atTop (𝓝 0) :=
    (hstage_to_x 0).congr fun n ↦ by
      change dist (x_seq n) (multiStepStage C f T α k n (x_seq n) 0) =
        dist (multiStepProxSeq C f T α k x₁ (n + 1)) (x_seq n)
      rw [multiStepProxSeq_succ, multiStepProxStep_def, dist_comm]
  intro i
  have hTn_x : Tendsto (fun n ↦ dist ((T i)^[n + 1] (x_seq n)) (x_seq n)) atTop (𝓝 0) := by
    set u := fun n ↦ multiStepStage C f T α k n (x_seq n) i.succ
    have h1 := hTwoPt i hxC (fun n ↦ hstageC n i.succ) (hstage_to_x i.succ)
    have h2 := huv_zero i
    have h3 := hstage_to_x i.succ
    have hsum : Tendsto (fun n ↦ dist ((T i)^[n + 1] (x_seq n)) ((T i)^[n + 1] (u n)) +
        dist (u n) ((T i)^[n + 1] (u n)) + dist (x_seq n) (u n)) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have ht1 := dist_triangle4 ((T i)^[n + 1] (x_seq n)) ((T i)^[n + 1] (u n)) (u n) (x_seq n)
    rw [dist_comm ((T i)^[n + 1] (u n)) (u n), dist_comm (u n) (x_seq n)] at ht1
    exact ht1
  have hTl_succ :
      Tendsto (fun l ↦ dist ((T i)^[l + 1] (x_seq (l + 1))) (x_seq (l + 1))) atTop (𝓝 0) := by
    have h1 := hTwoPt i (fun l ↦ hxC (l + 1)) hxC hx_succ_zero
    have hsum : Tendsto (fun l ↦ dist ((T i)^[l + 1] (x_seq (l + 1))) ((T i)^[l + 1] (x_seq l)) +
        dist ((T i)^[l + 1] (x_seq l)) (x_seq l) + dist (x_seq (l + 1)) (x_seq l)) atTop (𝓝 0) := by
      simpa using (h1.add hTn_x).add hx_succ_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun l ↦ ?_
    have ht := dist_triangle4 ((T i)^[l + 1] (x_seq (l + 1))) ((T i)^[l + 1] (x_seq l))
      (x_seq l) (x_seq (l + 1))
    rw [dist_comm (x_seq l) (x_seq (l + 1))] at ht
    exact ht
  have hunif_step :
      Tendsto (fun l ↦ dist ((T i)^[l + 2] (x_seq (l + 1))) (T i (x_seq (l + 1))))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (hT_unif i) ε hε
    refine (hTl_succ.eventually (Iio_mem_nhds hδ)).mono fun l hl ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
      show (T i)^[l + 2] (x_seq (l + 1)) = T i ((T i)^[l + 1] (x_seq (l + 1))) from
        Function.iterate_succ_apply' (T i) (l + 1) (x_seq (l + 1))]
    exact huc _ ((hMaps i).iterate (l + 1) (hxC (l + 1))) _ (hxC (l + 1)) hl
  have hTn_shift :
      Tendsto (fun l ↦ dist ((T i)^[l + 2] (x_seq (l + 1))) (x_seq (l + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hTn_x
  have hsucc_disp :
      Tendsto (fun l ↦ dist (T i (x_seq (l + 1))) (x_seq (l + 1))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun l ↦ dist ((T i)^[l + 2] (x_seq (l + 1))) (T i (x_seq (l + 1))) +
        dist ((T i)^[l + 2] (x_seq (l + 1))) (x_seq (l + 1))) atTop (𝓝 0) := by
      simpa using hunif_step.add hTn_shift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun l ↦ ?_
    have ht := dist_triangle (T i (x_seq (l + 1))) ((T i)^[l + 2] (x_seq (l + 1))) (x_seq (l + 1))
    rw [dist_comm (T i (x_seq (l + 1))) ((T i)^[l + 2] (x_seq (l + 1)))] at ht
    exact ht
  exact (tendsto_add_atTop_iff_nat 1).1 hsucc_disp

/-- **Lemma 3.1** of `arXiv:1802.09717v1` (repaired total asymptotically nonexpansive form): for a
finite family of uniformly continuous total asymptotically nonexpansive self-mappings satisfying
`(C1)` and `(C2)` with `(commonSolutionSet C f T).Nonempty`, `(i)` `lim_n d(x_n, p)` exists for
every `p ∈ commonSolutionSet C f T`, `(ii)` `lim_n d(x_n, z_n) = 0`, and `(iii)`
`lim_n d(T_i x_n, x_n) = 0` for each `i`. -/
theorem lemma_3_1_asymptotic_regularity
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) {x₁ : X} (hx₁ : x₁ ∈ C)
    (hF : (commonSolutionSet C f T).Nonempty) :
    (∀ p ∈ commonSolutionSet C f T,
      ∃ r ≥ 0, Tendsto (fun n ↦ dist (multiStepProxSeq C f T α k x₁ n) p) atTop (𝓝 r)) ∧
    Tendsto
      (fun n ↦ dist (multiStepProxSeq C f T α k x₁ n)
        (multiStepProxZ C f k n (multiStepProxSeq C f T α k x₁ n)))
      atTop (𝓝 0) ∧
    (∀ i : Fin m,
      Tendsto (fun n ↦ dist (T i (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n)) atTop (𝓝 0)) := by
  have hT_quasi : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) := by
    obtain ⟨p, hp⟩ := hF
    obtain ⟨hpC, hp_fix, _⟩ := mem_commonSolutionSet_iff.1 hp
    exact fun i ↦ (hT i).isTotalAsymptoticallyQuasiNonexpansiveOn
      ⟨p, mem_fixedPointsOn_iff.2 ⟨hpC, hp_fix i⟩⟩
  have hTwoPt : ∀ (i : Fin m) {u v : ℕ → X}, (∀ n, u n ∈ C) → (∀ n, v n ∈ C) →
      Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist ((T i)^[n + 1] (u n)) ((T i)^[n + 1] (v n))) atTop (𝓝 0) := by
    intro i u v huC hvC huv
    obtain ⟨hlam_nn, _, hlam0, hmu0, hξm, _, hξ0, hdist⟩ :=
      isTotalAsymptoticallyNonexpansiveOn_iff.1 (hT i)
    obtain ⟨_, hξ_aff⟩ := (hC2 i).apply_le_add_mul hξm hξ0
    have hup : Tendsto
        (fun n ↦ (1 + lam i n * M_star i) * dist (u n) (v n) + lam i n * ξ i (M i) + mu i n)
        atTop (𝓝 0) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add (hlam0.mul_const (M_star i))).mul
        huv).add (hlam0.mul_const (ξ i (M i))) |>.add hmu0
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have hTi := hdist (huC n) (hvC n) n
    have h1 : lam i n * ξ i (dist (u n) (v n)) ≤
        lam i n * (ξ i (M i) + M_star i * dist (u n) (v n)) :=
      mul_le_mul_of_nonneg_left (hξ_aff dist_nonneg) (hlam_nn n)
    linarith
  exact ⟨lemma_3_1_dist_limit_exists hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_quasi
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF,
    lemma_3_1_dist_prox_tendsto_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_quasi
      hC1_lam hC1_mu hC2 ha hb hα hk x₁ hF,
    tendsto_dist_apply_self_of_iterate_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif
      hT_quasi hC1_lam hC1_mu hC2 hTwoPt ha hb hα hk hx₁ hF⟩

/-- **Lemma 3.1(iii) under uniform Lipschitz iterates** (corresponding to lines 641 and 655 of
`arXiv:1802.09717v1`): for total asymptotically quasi-nonexpansive self-mappings whose iterates
are uniformly `L`-Lipschitz on `C`, `lim_n d(T_i x_n, x_n) = 0` for each `i`. -/
theorem lemma_3_1_asymptotic_regularity_of_lipschitz
    (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf_prop : TauCeti.IsProper f) (hf_conv : TauCeti.GeodesicallyConvex 0 f)
    (hf_lsc : LowerSemicontinuous f) (hMaps : ∀ i, Set.MapsTo (T i) C C)
    (hT_unif : ∀ i, UniformContinuousOn (T i) C)
    {lam mu : Fin m → ℕ → ℝ} {ξ : Fin m → ℝ → ℝ} {M M_star : Fin m → ℝ}
    (hT : ∀ i, IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i))
    (hLip : ∃ L : ℝ≥0, ∀ i n, LipschitzOnWith L ((T i)^[n + 1]) C)
    (hC1_lam : ∀ i, Summable (lam i)) (hC1_mu : ∀ i, Summable (mu i))
    (hC2 : ∀ i, HasLinearGrowthFrom (M i) (M_star i) (ξ i))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) {α k : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc a b) (hk : ∀ n, 0 < k n) {x₁ : X} (hx₁ : x₁ ∈ C)
    (hF : (commonSolutionSet C f T).Nonempty) :
    ∀ i : Fin m,
      Tendsto (fun n ↦ dist (T i (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hLip
  refine tendsto_dist_apply_self_of_iterate_zero hCcl hCconv hf_prop hf_conv hf_lsc hMaps hT_unif
    hT hC1_lam hC1_mu hC2 (fun i u v huC hvC huv ↦ ?_) ha hb hα hk hx₁ hF
  have hup : Tendsto (fun n ↦ (L : ℝ) * dist (u n) (v n)) atTop (𝓝 0) := by
    simpa using huv.const_mul (L : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ ↦ dist_nonneg) fun n ↦ (hL i n).dist_le_mul (u n) (huC n) (v n) (hvC n)

end Lemma31Regularity

end Papers.arxiv_1802_09717
