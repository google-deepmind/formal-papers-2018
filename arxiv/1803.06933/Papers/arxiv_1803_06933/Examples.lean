module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Miculescu, Silviu Urziceanu, "The
   canonical projection associated to certain possibly infinite generalized iterated function
   system as a fixed point", arXiv:1803.06933v1, https://arxiv.org/abs/1803.06933. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_06933.MainResults

/-!
# Concrete Binary GIFS Example, Nonlinear Witnesses, and Hyperspace Separation

This module formalizes Section 5 of `arXiv:1803.06933v1` (the countable binary GIFS on $[0, 1]$
with constitutive maps $f_n(x, y) = \frac{1}{2^{n+2}}(x + y) + \frac{1}{2^{n+1}}$), establishes
non-degenerate joint hypothesis non-vacuity witnesses on nonlinear binary ($m = 2$) GIFSs over
$\mathbb{R}$ across Regimes (i), (iii), and Proposition 3.8, constructs a non-compact complete
ultrametric example illustrating why Definition 1.4's $\mathcal{K}(X)$ convention for finite $I$ is
essential (Propositions 4.2 and 4.3 hold unconditionally in $\mathcal{K}(X)$, whereas the
closed-bounded hyperspace $\mathcal{B}(X)$ can admit an extra non-compact fixed point), and
exhibits an incomplete-space witness on $(0, 1]$ illustrating the necessity of completeness of
$(X, d)$ in Theorem 4.1.

## Main declarations

- `exampleMap`, `exampleGIFS`: the binary GIFS $\mathcal{F} = (([0, 1], d), (f_n)_{n \in
  \mathbb{N}})$ of Section 5.
- `dist_exampleGIFS_lt_of_dist_lt`, `isUniformlyMeirKeeler_exampleGIFS`: proof of Section 5(i)
  using the paper's explicit witnesses $\lambda_\varepsilon = \varepsilon / 9$ and
  $\delta_\varepsilon = \varepsilon / 3$.
- `opH_exampleGIFS_apply`: explicit formula for $H_{\mathcal{F}}(g_1, g_2)(\alpha)$
  (Section 5(ii)).
- `attractor_exampleGIFS_eq_univ`, `closure_range_fixedPointOpH_exampleGIFS_eq_univ`,
  `fixedPointOpH_exampleGIFS_eq_canonicalProj`: proof that $A_{\mathcal{F}} = [0, 1]$
  (Section 5(iii)) and instantiation of Section 4's main theorems on `exampleGIFS`.
- `isRightContComparisonFunction_ratComparison`, `nonlinearRatGIFS`, `finiteNonlinearGIFS`:
  non-degenerate nonlinear binary ($m = 2$) GIFS witnesses on $\mathbb{R}$ instantiating Regime (i)
  (with $\sup_n \mathrm{lip}(f_n) = 1$, separating $\varphi$-contractions from Banach contractions),
  Proposition 3.8 (`IsMultiStepContractive`), and unconditional Regime (iii) on non-compact
  $\mathbb{R}$.
- `NonCompactUltrametric`, `not_compactSpace_nonCompactUltrametric`, `ultrametricShiftGIFS`,
  `isMultiStepMeirKeeler_ultrametricShiftGIFS`, `diagFractalOp_ultrametricSingletonCB_and_univCB`,
  `closureRange_fixedPointOpH_ultrametricShiftGIFS_eq_singleton`,
  `fixedPointOpH_ultrametricShiftGIFS_eq_compactCanonicalProj`: separation on $X =
  \mathrm{Option}\,(\mathbb{N} \oplus \mathbb{N})$ with $I = \mathrm{Unit}$ and $m = 1$ in
  regime (iii), verifying that $\overline{\pi_0(\Omega)} = \{\mathrm{none}\}$ equals the unique
  compact attractor in $\mathcal{K}(X)$ and $\pi_0 = \pi$, while $\mathrm{Set.univ}$ is a second
  non-compact fixed point of $\mathcal{F}_{\mathcal{F}}$ in $\mathcal{B}(X)$.
- `incompleteBinaryGIFS`, `lipschitzWith_incompleteBinaryGIFS`,
  `not_exists_fixedPoint_opH_incompleteBinaryGIFS`: witness on the incomplete metric space
  $(0, 1]$ showing that $f(x, y) = (x + y) / 4$ is $(1 / 2)$-Lipschitz yet $H_{\mathcal{F}}$ has no
  fixed point in $\mathcal{C}$, demonstrating why `[CompleteSpace X]` is necessary in Theorem 4.1.

## Source correspondence

- `arXiv:1803.06933v1`, Section 5:
  - Example (i): `dist_exampleGIFS_lt_of_dist_lt`, `isUniformlyMeirKeeler_exampleGIFS`.
  - Example (ii): `opH_exampleGIFS_apply`.
  - Example (iii): `attractor_exampleGIFS_eq_univ`,
    `closure_range_fixedPointOpH_exampleGIFS_eq_univ`,
    `fixedPointOpH_exampleGIFS_eq_canonicalProj`.
- `arXiv:1803.06933v1`, Section 2.D (Definition 1.4, `main.tex:303-307`) & Section 4
  (Propositions 4.2–4.3, `main.tex:1098`, $\mathcal{K}(X)$ vs. $\mathcal{B}(X)$ in regime (iii)):
  `NonCompactUltrametric`, `not_compactSpace_nonCompactUltrametric`, `ultrametricShiftGIFS`,
  `isMultiStepMeirKeeler_ultrametricShiftGIFS`, `diagFractalOp_ultrametricSingletonCB_and_univCB`,
  `closureRange_fixedPointOpH_ultrametricShiftGIFS_eq_singleton`,
  `fixedPointOpH_ultrametricShiftGIFS_eq_compactCanonicalProj`.
- `arXiv:1803.06933v1`, Section 4 (Theorem 4.1, `main.tex:1015-1044`, completeness necessity):
  `incompleteBinaryGIFS`, `lipschitzWith_incompleteBinaryGIFS`,
  `not_exists_fixedPoint_opH_incompleteBinaryGIFS`.
-/

public section

namespace Papers.arxiv_1803_06933

open Set Filter TopologicalSpace Metric ENNReal
open scoped Topology NNReal BoundedContinuousFunction

section ConcreteExample

/-- Constitutive binary maps $f_n : [0, 1]^2 \to [0, 1]$ of Section 5:
$f_n(x, y) = \frac{1}{2^{n+2}}(x + y) + \frac{1}{2^{n+1}}$. -/
@[expose]
noncomputable def exampleMap (n : ℕ) (x : Fin 2 → Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 / (2 : ℝ) ^ (n + 2)) * ((x 0 : ℝ) + (x 1 : ℝ)) + 1 / (2 : ℝ) ^ (n + 1), by
    have h0 : 0 ≤ (x 0 : ℝ) := (x 0).2.1
    have h1 : (x 0 : ℝ) ≤ 1 := (x 0).2.2
    have h2 : 0 ≤ (x 1 : ℝ) := (x 1).2.1
    have h3 : (x 1 : ℝ) ≤ 1 := (x 1).2.2
    have _ : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hp0 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
    have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    refine ⟨by positivity, ?_⟩
    calc (1 / (2 : ℝ) ^ (n + 2)) * ((x 0 : ℝ) + (x 1 : ℝ)) + 1 / (2 : ℝ) ^ (n + 1)
        ≤ (1 / (2 : ℝ) ^ (n + 2)) * 2 + 1 / (2 : ℝ) ^ (n + 1) := by
          gcongr
          linarith
      _ = 1 / (2 : ℝ) ^ n := by
          rw [hpow2, hpow1]
          field_simp
          ring
      _ ≤ 1 := div_le_one_of_le₀ h1le hp0.le⟩

lemma isBounded_univ_unitIcc :
    Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
  refine (Metric.isBounded_iff_subset_closedBall (⟨0, ⟨le_rfl, zero_le_one⟩⟩ :
    Set.Icc (0 : ℝ) 1)).mpr ⟨1, fun x _ ↦ ?_⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
  exact x.2.2

/-- **Section 5**: the binary GIFS $\mathcal{F} = (([0, 1], d), (f_n)_{n \in \mathbb{N}})$ of
order $2$ on $[0, 1]$. -/
@[expose] noncomputable def exampleGIFS : GIFS ℕ (Set.Icc (0 : ℝ) 1) 2 where
  map := exampleMap
  continuous_map n := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  isBounded_iUnion_image _ _ :=
    isBounded_univ_unitIcc.subset (subset_univ _)

/-- **Section 5 (i, explicit $\delta_\varepsilon, \lambda_\varepsilon$ bound)**: for every
$\varepsilon > 0$, $n \in \mathbb{N}$, and $u, v \in [0, 1]^2$ with
$d_{\max}(u, v) < \varepsilon + \varepsilon / 3$, we have
$|f_n(u) - f_n(v)| < \varepsilon - \varepsilon / 9$. -/
theorem dist_exampleGIFS_lt_of_dist_lt {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (u v : Fin 2 → Set.Icc (0 : ℝ) 1) (huv : dist u v < ε + ε / 3) :
    dist (exampleGIFS.map n u) (exampleGIFS.map n v) < ε - ε / 9 := by
  have hd0 : dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
  have hd1 : dist (u 1) (v 1) ≤ dist u v := dist_le_pi_dist u v 1
  have habs0 : |(u 0 : ℝ) - (v 0 : ℝ)| ≤ dist u v := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd0
  have habs1 : |(u 1 : ℝ) - (v 1 : ℝ)| ≤ dist u v := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd1
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv_le : 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hpow_ge
  have hdiff : dist (exampleGIFS.map n u) (exampleGIFS.map n v) ≤
      (1 / 4 : ℝ) * (|(u 0 : ℝ) - (v 0 : ℝ)| + |(u 1 : ℝ) - (v 1 : ℝ)|) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlin : ((exampleGIFS.map n u : Set.Icc (0 : ℝ) 1) : ℝ) -
        ((exampleGIFS.map n v : Set.Icc (0 : ℝ) 1) : ℝ) =
        (1 / (2 : ℝ) ^ (n + 2)) * (((u 0 : ℝ) - (v 0 : ℝ)) + ((u 1 : ℝ) - (v 1 : ℝ))) := by
      simp only [exampleGIFS, exampleMap]
      ring
    rw [hlin, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
  linarith

/-- **Section 5 (i)**: $(f_n)_{n \in \mathbb{N}}$ is uniformly Meir–Keeler with the paper's
explicit witnesses $\lambda_\varepsilon = \varepsilon / 9$ and
$\delta_\varepsilon = \varepsilon / 3$. -/
theorem isUniformlyMeirKeeler_exampleGIFS : IsUniformlyMeirKeeler exampleGIFS.map := fun ε hε ↦
  ⟨ε / 3, by linarith, ε / 9, by linarith,
    fun n u v huv ↦ dist_exampleGIFS_lt_of_dist_lt hε n u v huv⟩

/-- **Section 5 (ii)**: explicit action of $H_{\mathcal{F}}(g_1, g_2)(\alpha)$. -/
theorem opH_exampleGIFS_apply {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (g : Fin 2 → (WeightedCodeSpace ℕ 2 C →ᵇ Set.Icc (0 : ℝ) 1))
    (α : WeightedCodeSpace ℕ 2 C) :
    ((exampleGIFS.opH g α : Set.Icc (0 : ℝ) 1) : ℝ) =
      (1 / (2 : ℝ) ^ (α.rootSymbol + 2)) *
        (((g 0 (α.child 0) : Set.Icc (0 : ℝ) 1) : ℝ) +
          ((g 1 (α.child 1) : Set.Icc (0 : ℝ) 1) : ℝ)) +
        1 / (2 : ℝ) ^ (α.rootSymbol + 1) := rfl

/-- **Section 5 (iii)**: the attractor of `exampleGIFS` is the entire unit interval $[0, 1]$. -/
theorem attractor_exampleGIFS_eq_univ :
    (exampleGIFS.attractor isUniformlyMeirKeeler_exampleGIFS : Set (Set.Icc (0 : ℝ) 1)) =
      Set.univ := by
  let univCB : ClosedBoundeds (Set.Icc (0 : ℝ) 1) :=
    ⟨Set.univ, isClosedBounded_iff.mpr ⟨Set.univ_nonempty, isClosed_univ, isBounded_univ_unitIcc⟩⟩
  suffices hfix : exampleGIFS.diagFractalOp univCB = univCB by
    exact congrArg SetLike.coe (exampleGIFS.eq_attractor_of_fixed
      isUniformlyMeirKeeler_exampleGIFS hfix).symm
  ext x
  change x ∈ (exampleGIFS.diagFractalOp univCB : Set (Set.Icc (0 : ℝ) 1)) ↔
    x ∈ (univCB : Set (Set.Icc (0 : ℝ) 1))
  rw [exampleGIFS.coe_diagFractalOp]
  simp only [univCB, ClosedBoundeds.coe_mk, mem_univ, iff_true]
  have hioc_sub : {y : Set.Icc (0 : ℝ) 1 | 0 < (y : ℝ)} ⊆
      Dynamics.diagUnionMap exampleGIFS.map Set.univ := by
    intro y hy
    have hy_pos : 0 < (y : ℝ) := hy
    have hy_le : (y : ℝ) ≤ 1 := y.2.2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hy_pos (by norm_num : (1 / 2 : ℝ) < 1)
    let P : ℕ → Prop := fun k ↦ (1 / 2 : ℝ) ^ k < (y : ℝ)
    have hP : ∃ k, P k := ⟨n, hn⟩
    let m₀ : ℕ := @Nat.find P (Classical.decPred P) hP
    have hm₀_lt : (1 / 2 : ℝ) ^ m₀ < (y : ℝ) := @Nat.find_spec P (Classical.decPred P) hP
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm₀_lt
      linarith
    obtain ⟨k, hk_succ⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
    rw [hk_succ] at hm₀_lt
    have hk_le : (y : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
      by_contra hgt
      push Not at hgt
      have hk_lt_m₀ : k < m₀ := by
        rw [hk_succ]
        exact Nat.lt_succ_self k
      exact @Nat.find_min P (Classical.decPred P) hP k hk_lt_m₀ hgt
    have hpow_k : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
    have hpow_k1 : (1 / 2 : ℝ) ^ (k + 1) = 1 / (2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow, one_div]
    rw [hpow_k] at hk_le
    rw [hpow_k1] at hm₀_lt
    let t : ℝ := (2 : ℝ) ^ (k + 1) * (y : ℝ) - 1
    have ht0 : 0 ≤ t := by
      dsimp only [t]
      have h1 : 1 ≤ (2 : ℝ) ^ (k + 1) * (y : ℝ) := by
        have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have := (div_le_iff₀ hp).mp hm₀_lt.le
        linarith
      linarith
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have := (le_div_iff₀ hp).mp hk_le
      nlinarith
    let pt : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht0, ht1⟩⟩
    refine (Dynamics.mem_diagUnionMap_iff exampleGIFS.map Set.univ y).mpr
      ⟨k, fun _ ↦ pt, fun _ ↦ mem_univ _, ?_⟩
    ext
    simp only [exampleGIFS, exampleMap, pt, t]
    have hpow3 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    have hp1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    rw [hpow3]
    field_simp
    ring
  have hdens : closure {y : Set.Icc (0 : ℝ) 1 | 0 < (y : ℝ)} = Set.univ := by
    rw [eq_univ_iff_forall]
    intro y
    rcases eq_or_lt_of_le y.2.1 with hy0 | hypos
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (ε / 2) 1
      have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
      have hr_le1 : r ≤ 1 := min_le_right _ _
      refine ⟨⟨r, ⟨hr_pos.le, hr_le1⟩⟩, hr_pos, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, ← hy0, zero_sub, abs_neg, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure hypos
  exact closure_mono hioc_sub (hdens ▸ mem_univ x)

private instance instCompleteSpaceUnitIcc : CompleteSpace (Set.Icc (0 : ℝ) 1) :=
  isClosed_Icc.completeSpace_coe

private instance instNonemptyUnitIcc : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

/-- **Section 5 & Proposition 4.2**: for `exampleGIFS`, the closure of the image of the unique
fixed point $\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$ is the entire unit interval $[0, 1]$. -/
theorem closure_range_fixedPointOpH_exampleGIFS_eq_univ {C : ℝ} [Fact (0 < C ∧ C < 1)] :
    closure (Set.range (exampleGIFS.fixedPointOpH
      (exampleGIFS.isMultiStepMeirKeeler_opH_of_uniform (C := C)
        isUniformlyMeirKeeler_exampleGIFS))) = Set.univ :=
  (exampleGIFS.closure_range_fixedPointOpH_eq_attractor_of_uniformMeirKeeler (C := C)
    isUniformlyMeirKeeler_exampleGIFS).trans attractor_exampleGIFS_eq_univ

/-- **Section 5 & Proposition 4.3**: for `exampleGIFS`, the fixed point $\pi_0 \in \mathcal{C}$ of
$H_{\mathcal{F}}$ equals the canonical projection $\pi : \Omega \to [0, 1]$. -/
theorem fixedPointOpH_exampleGIFS_eq_canonicalProj {C : ℝ} [Fact (0 < C ∧ C < 1)] :
    (exampleGIFS.fixedPointOpH (exampleGIFS.isMultiStepMeirKeeler_opH_of_uniform (C := C)
      isUniformlyMeirKeeler_exampleGIFS) :
        WeightedCodeSpace ℕ 2 C → Set.Icc (0 : ℝ) 1) =
      exampleGIFS.canonicalProj isUniformlyMeirKeeler_exampleGIFS :=
  exampleGIFS.fixedPointOpH_eq_canonicalProj_of_uniformMeirKeeler (C := C)
    isUniformlyMeirKeeler_exampleGIFS

end ConcreteExample

section JointNonVacuityWitnesses

/-- Nonlinear witness for Definition 1.7: the rational comparison function
$\varphi(t) = t / (t + 1)$ (`ratComparison`) is a right-continuous comparison function. -/
theorem isRightContComparisonFunction_ratComparison :
    IsRightContComparisonFunction ratComparison := by
  refine ⟨isComparisonFunction_ratComparison.mapsTo, isComparisonFunction_ratComparison.monotoneOn,
    fun t ht ↦ ?_, fun t ht ↦ isComparisonFunction_ratComparison.apply_lt_self ht⟩
  have hcont : ContinuousAt ratComparison t :=
    continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)
  exact hcont.continuousWithinAt

private lemma absDivMultiStepMap_mem_Icc (u : Fin 2 → ℝ) :
    absDivMultiStepMap u ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : ∀ z : ℝ, absDivMap z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    have hden : 0 < |z| + 1 := by positivity
    refine ⟨div_nonneg (abs_nonneg z) hden.le, ?_⟩
    rw [absDivMap_apply, div_le_one hden]
    linarith [abs_nonneg z]
  exact ⟨le_max_of_le_left (hmem (u 0)).1, max_le (hmem (u 0)).2 (hmem (u 1)).2⟩

/-- Countably infinite ($I = \mathbb{N}$), order-$2$ ($m = 2$) nonlinear GIFS on the non-compact
complete space $\mathbb{R}$ with $f_n(u_0, u_1) = 2^{-n} \max\bigl(\frac{|u_0|}{|u_0|+1},
\frac{|u_1|}{|u_1|+1}\bigr)$. -/
@[expose] noncomputable def nonlinearRatGIFS : GIFS ℕ ℝ 2 where
  map n u := (1 / (2 : ℝ) ^ n) * absDivMultiStepMap u
  continuous_map n :=
    continuous_const.mul isMultiStepPhiContraction_absDivMultiStepMap.continuous
  isBounded_iUnion_image _ _ := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, u, _, rfl⟩
    have hu := absDivMultiStepMap_mem_Icc u
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
    have hinv_le : 1 / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
    exact ⟨mul_nonneg hinv_nonneg hu.1,
      (mul_le_mul hinv_le hu.2 hu.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Joint non-vacuity witness for Regime (i): every map of `nonlinearRatGIFS` is a multi-step
`ratComparison`-contraction on $\mathbb{R}$. -/
theorem isMultiStepPhiContraction_nonlinearRatGIFS (n : ℕ) :
    IsMultiStepPhiContraction ratComparison (nonlinearRatGIFS.map n) := by
  refine ⟨isComparisonFunction_ratComparison, fun x y ↦ ?_⟩
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
  have hinv_le : 1 / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
  have hdist : dist (nonlinearRatGIFS.map n x) (nonlinearRatGIFS.map n y) =
      (1 / (2 : ℝ) ^ n) * dist (absDivMultiStepMap x) (absDivMultiStepMap y) := by
    dsimp only [nonlinearRatGIFS]
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hinv_nonneg]
  rw [hdist]
  calc (1 / (2 : ℝ) ^ n) * dist (absDivMultiStepMap x) (absDivMultiStepMap y)
      ≤ 1 * dist (absDivMultiStepMap x) (absDivMultiStepMap y) :=
        mul_le_mul_of_nonneg_right hinv_le dist_nonneg
    _ = dist (absDivMultiStepMap x) (absDivMultiStepMap y) := one_mul _
    _ ≤ ratComparison (dist x y) := isMultiStepPhiContraction_absDivMultiStepMap.dist_le x y

/-- Genuine nonlinearity separation witness: `nonlinearRatGIFS` satisfies Regime (i) via
`ratComparison` while strictly failing $\sup_{n \in \mathbb{N}} \mathrm{lip}(f_n) < 1$. -/
theorem not_eLipschitzConst_lt_one_nonlinearRatGIFS :
    ¬ ((⨆ n : ℕ, Metric.eLipschitzConst (nonlinearRatGIFS.map n)) < 1) := by
  intro hlt
  have h0_lt : Metric.eLipschitzConst (nonlinearRatGIFS.map 0) < 1 :=
    (le_iSup (fun n : ℕ ↦ Metric.eLipschitzConst (nonlinearRatGIFS.map n)) 0).trans_lt hlt
  have h0_eq : nonlinearRatGIFS.map 0 = absDivMultiStepMap := by
    ext u
    simp [nonlinearRatGIFS]
  rw [h0_eq] at h0_lt
  have hne : Metric.eLipschitzConst absDivMultiStepMap ≠ ⊤ :=
    (h0_lt.trans ENNReal.one_lt_top).ne
  let q : ℝ≥0 := (Metric.eLipschitzConst absDivMultiStepMap).toNNReal
  have hq_lt : q < 1 := (ENNReal.toNNReal_lt_toNNReal hne ENNReal.one_ne_top).mpr h0_lt
  have hq_lip : LipschitzWith q absDivMultiStepMap := by
    refine Metric.eLipschitzConst_le_coe_iff.mp ?_
    rw [ENNReal.coe_toNNReal hne]
  exact not_exists_lt_one_lipschitzWith_absDivMultiStepMap ⟨q, hq_lt, hq_lip⟩

/-- Finite ($I = \mathrm{Fin}\,2$, $|I| = 2$), order-$2$ ($m = 2$) nonlinear GIFS on the
non-compact complete metric space $\mathbb{R}$ wrapping `Dynamics.nonlinearBinaryGIFS`. -/
@[expose] noncomputable def finiteNonlinearGIFS : GIFS (Fin 2) ℝ 2 where
  map := Dynamics.nonlinearBinaryGIFS
  continuous_map := Dynamics.isUniformMultiPhiContraction_nonlinearBinaryGIFS.continuous
  isBounded_iUnion_image _ _ := by
    refine (Metric.isBounded_Icc (0 : ℝ) 2).subset ?_
    rintro _ ⟨_, ⟨i, rfl⟩, u, _, rfl⟩
    have hu := absDivMultiStepMap_mem_Icc u
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) / 2 := by positivity
    have hi_le : (i : ℝ) / 2 ≤ 1 := by
      have hilt : (i : ℕ) < 2 := i.isLt
      have hile : (i : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hilt
      linarith
    simp only [Dynamics.nonlinearBinaryGIFS_apply]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Every constitutive map of `finiteNonlinearGIFS` is multi-step Meir–Keeler. -/
theorem isMultiStepMeirKeeler_finiteNonlinearGIFS (i : Fin 2) :
    IsMultiStepMeirKeeler (finiteNonlinearGIFS.map i) := by
  have hUMK := isUniformlyMeirKeeler_of_isRightContComparisonFunction
    isRightContComparisonFunction_ratComparison fun j ↦
      Dynamics.isUniformMultiPhiContraction_nonlinearBinaryGIFS.isMultiStepPhiContraction j
  exact hUMK.isMultiStepMeirKeeler i

/-- Every constitutive map of `finiteNonlinearGIFS` is multi-step contractive (Definition 1.10). -/
theorem isMultiStepContractive_finiteNonlinearGIFS (i : Fin 2) :
    IsMultiStepContractive (finiteNonlinearGIFS.map i) :=
  (isMultiStepMeirKeeler_finiteNonlinearGIFS i).isMultiStepContractive

/-- Joint non-vacuity witness for Proposition 3.8 on a non-degenerate ($|I| = 2$, $m = 2$)
nonlinear GIFS: `finiteNonlinearGIFS.opH` is multi-step contractive. -/
theorem isMultiStepContractive_opH_finiteNonlinearGIFS {C : ℝ} [Fact (0 < C ∧ C < 1)] :
    IsMultiStepContractive (finiteNonlinearGIFS.opH (C := C)) :=
  finiteNonlinearGIFS.isMultiStepContractive_opH isMultiStepContractive_finiteNonlinearGIFS

/-- Joint non-vacuity witness for unconditional Regime (iii) on a non-compact complete space
($\mathbb{R}$, $|I| = 2$, $m = 2$): $\overline{\pi_0(\Omega)}$ equals the unique compact attractor
in $\mathcal{K}(\mathbb{R})$ while $\mathbb{R}$ is not compact. -/
theorem closure_range_fixedPointOpH_finiteNonlinearGIFS_eq_compactAttractor {C : ℝ}
    [Fact (0 < C ∧ C < 1)] :
    ¬ CompactSpace ℝ ∧
      closure (Set.range (finiteNonlinearGIFS.fixedPointOpH
        (finiteNonlinearGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
          isMultiStepMeirKeeler_finiteNonlinearGIFS))) =
        (finiteNonlinearGIFS.compactAttractor
          isMultiStepMeirKeeler_finiteNonlinearGIFS : Set ℝ) := by
  refine ⟨?_,
    finiteNonlinearGIFS.closure_range_fixedPointOpH_eq_compactAttractor_of_finite (C := C)
      isMultiStepMeirKeeler_finiteNonlinearGIFS⟩
  intro hcomp
  exact Metric.not_isClosedBounded_univ_real
    ⟨⟨0, mem_univ 0⟩, isClosed_univ, (@isCompact_univ ℝ _ hcomp).isBounded⟩

end JointNonVacuityWitnesses

section NonCompactHyperspaceSeparation

/-- Complete, bounded, non-compact ultrametric space $X = \mathrm{Option}\,(\mathbb{N} \oplus
\mathbb{N})$ separating uniqueness in $\mathcal{K}(X)$ from non-uniqueness in $\mathcal{B}(X)$ for
finite Meir–Keeler GIFSs (Definition 1.4, `main.tex:303-307`). -/
abbrev NonCompactUltrametric := Option (ℕ ⊕ ℕ)

/-- Weight function $w : \mathrm{NonCompactUltrametric} \to [0, 1)$ vanishing only at `none`,
taking $w(\mathrm{inl}\,n) = \frac{1}{n + 3}$ and $w(\mathrm{inr}\,n) = 1 - \frac{1}{n + 2}$. -/
@[expose] noncomputable def ultrametricWeight : NonCompactUltrametric → ℝ
  | none => 0
  | some (Sum.inl n) => 1 / ((n : ℝ) + 3)
  | some (Sum.inr n) => 1 - 1 / ((n : ℝ) + 2)

/-- Shift bijection $f_0 : \mathrm{NonCompactUltrametric} \to \mathrm{NonCompactUltrametric}$
fixing `none` and strictly decreasing $w$ at every non-`none` point:
`inl n ↦ inl (n + 1)`, `inr 0 ↦ inl 0`, `inr (n + 1) ↦ inr n`. -/
@[expose] def ultrametricShift : NonCompactUltrametric → NonCompactUltrametric
  | none => none
  | some (Sum.inl n) => some (Sum.inl (n + 1))
  | some (Sum.inr 0) => some (Sum.inl 0)
  | some (Sum.inr (n + 1)) => some (Sum.inr n)

lemma ultrametricShift_bijective : Function.Bijective ultrametricShift := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => rfl
      | some sy =>
        cases sy with
        | inl _ => simp [ultrametricShift] at h
        | inr m =>
          cases m with
          | zero => simp [ultrametricShift] at h
          | succ _ => simp [ultrametricShift] at h
    | some sx =>
      cases sx with
      | inl n =>
        cases y with
        | none => simp [ultrametricShift] at h
        | some sy =>
          cases sy with
          | inl k =>
            simp only [ultrametricShift, Option.some.injEq, Sum.inl.injEq] at h
            rw [Nat.add_right_cancel h]
          | inr m =>
            cases m with
            | zero => simp [ultrametricShift] at h
            | succ _ => simp [ultrametricShift] at h
      | inr n =>
        cases n with
        | zero =>
          cases y with
          | none => simp [ultrametricShift] at h
          | some sy =>
            cases sy with
            | inl k => simp [ultrametricShift] at h
            | inr m => cases m with
              | zero => rfl
              | succ m => simp [ultrametricShift] at h
        | succ n =>
          cases y with
          | none => simp [ultrametricShift] at h
          | some sy =>
            cases sy with
            | inl k => simp [ultrametricShift] at h
            | inr m => cases m with
              | zero => simp [ultrametricShift] at h
              | succ m =>
                simp only [ultrametricShift, Option.some.injEq, Sum.inr.injEq] at h
                rw [h]
  · cases y with
    | none => exact ⟨none, rfl⟩
    | some sy =>
      cases sy with
      | inl k =>
        cases k with
        | zero => exact ⟨some (Sum.inr 0), rfl⟩
        | succ k => exact ⟨some (Sum.inl k), rfl⟩
      | inr m => exact ⟨some (Sum.inr (m + 1)), rfl⟩

lemma ultrametricWeight_nonneg (x : NonCompactUltrametric) : 0 ≤ ultrametricWeight x := by
  cases x with
  | none => exact le_rfl
  | some s =>
    cases s with
    | inl n =>
      dsimp [ultrametricWeight]
      positivity
    | inr n =>
      dsimp [ultrametricWeight]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith

lemma ultrametricWeight_pos_of_ne_none {x : NonCompactUltrametric} (hx : x ≠ none) :
    0 < ultrametricWeight x := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some s =>
    cases s with
    | inl n =>
      dsimp [ultrametricWeight]
      positivity
    | inr n =>
      dsimp [ultrametricWeight]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith

lemma ultrametricWeight_lt_one (x : NonCompactUltrametric) : ultrametricWeight x < 1 := by
  cases x with
  | none => norm_num [ultrametricWeight]
  | some s =>
    cases s with
    | inl n =>
      dsimp [ultrametricWeight]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    | inr n =>
      dsimp [ultrametricWeight]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith

lemma ultrametricWeight_eq_zero_iff {x : NonCompactUltrametric} :
    ultrametricWeight x = 0 ↔ x = none :=
  ⟨fun h ↦ by_contra fun hne ↦ (ultrametricWeight_pos_of_ne_none hne).ne' h,
   fun h ↦ by simp [h, ultrametricWeight]⟩

lemma ultrametricWeight_shift_lt {x : NonCompactUltrametric} (hx : x ≠ none) :
    ultrametricWeight (ultrametricShift x) < ultrametricWeight x := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some s =>
    cases s with
    | inl n =>
      dsimp [ultrametricShift, ultrametricWeight]
      push_cast
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    | inr n =>
      cases n with
      | zero =>
        dsimp [ultrametricShift, ultrametricWeight]
        norm_num
      | succ n =>
        dsimp [ultrametricShift, ultrametricWeight]
        push_cast
        have hlt : 1 / ((n : ℝ) + 1 + 2) < 1 / ((n : ℝ) + 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith

/-- Ultrametric distance on `NonCompactUltrametric`: $d(x, y) = \max(w(x), w(y))$ for $x \ne y$. -/
@[expose] noncomputable def ultrametricDist (x y : NonCompactUltrametric) : ℝ :=
  if x = y then 0 else max (ultrametricWeight x) (ultrametricWeight y)

/-- Complete metric space structure on `NonCompactUltrametric`. -/
@[expose, instance_reducible]
noncomputable def instMetricSpaceNonCompactUltrametric : MetricSpace NonCompactUltrametric where
  dist := ultrametricDist
  dist_self x := by simp [ultrametricDist]
  dist_comm x y := by
    unfold ultrametricDist
    by_cases h : x = y
    · simp [h]
    · have h' : y ≠ x := Ne.symm h
      simp [h, h', max_comm]
  dist_triangle x y z := by
    unfold ultrametricDist
    by_cases hxz : x = z
    · simp only [hxz, ↓reduceIte]
      have h1 : 0 ≤ (if z = y then 0 else max (ultrametricWeight z) (ultrametricWeight y)) := by
        split_ifs
        · exact le_rfl
        · exact le_max_of_le_left (ultrametricWeight_nonneg z)
      have h2 : 0 ≤ (if y = z then 0 else max (ultrametricWeight y) (ultrametricWeight z)) := by
        split_ifs
        · exact le_rfl
        · exact le_max_of_le_right (ultrametricWeight_nonneg z)
      linarith
    · by_cases hxy : x = y
      · subst hxy
        simp [hxz]
      · by_cases hyz : y = z
        · subst hyz
          simp [hxz]
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          have h1 : ultrametricWeight x ≤ max (ultrametricWeight x) (ultrametricWeight y) :=
            le_max_left _ _
          have h2 : ultrametricWeight z ≤ max (ultrametricWeight y) (ultrametricWeight z) :=
            le_max_right _ _
          have h3 : 0 ≤ max (ultrametricWeight x) (ultrametricWeight y) :=
            le_max_of_le_left (ultrametricWeight_nonneg x)
          have h4 : 0 ≤ max (ultrametricWeight y) (ultrametricWeight z) :=
            le_max_of_le_right (ultrametricWeight_nonneg z)
          exact max_le (h1.trans (le_add_of_nonneg_right h4))
            (h2.trans (le_add_of_nonneg_left h3))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    unfold ultrametricDist at h
    rw [ite_eq_right (fun heq ↦ False.elim (hne heq))] at h
    have hwx : ultrametricWeight x = 0 :=
      le_antisymm ((le_max_left _ _).trans h.le) (ultrametricWeight_nonneg x)
    have hwy : ultrametricWeight y = 0 :=
      le_antisymm ((le_max_right _ _).trans h.le) (ultrametricWeight_nonneg y)
    exact hne
      ((ultrametricWeight_eq_zero_iff.mp hwx).trans (ultrametricWeight_eq_zero_iff.mp hwy).symm)

attribute [local instance] instMetricSpaceNonCompactUltrametric

private lemma abs_ultrametricWeight_sub_le_dist (x y : NonCompactUltrametric) :
    |ultrametricWeight x - ultrametricWeight y| ≤ dist x y := by
  by_cases hxy : x = y
  · simp [hxy]
  · change |ultrametricWeight x - ultrametricWeight y| ≤ ultrametricDist x y
    rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hxy heq)), abs_sub_le_iff]
    have hx0 := ultrametricWeight_nonneg x
    have hy0 := ultrametricWeight_nonneg y
    refine ⟨?_, ?_⟩
    · exact (sub_le_self _ hy0).trans (le_max_left _ _)
    · exact (sub_le_self _ hx0).trans (le_max_right _ _)

lemma instCompleteSpaceNonCompactUltrametric : CompleteSpace NonCompactUltrametric := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hw_cauchy : CauchySeq (fun n ↦ ultrametricWeight (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact (abs_ultrametricWeight_sub_le_dist (u m) (u n)).trans_lt (hN m hm n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun n ↦ ultrametricWeight_nonneg (u n)
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · refine ⟨none, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    by_cases hun : u n = none
    · simp [hun, hε]
    · change ultrametricDist (u n) none < ε
      rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hun heq)), ultrametricWeight,
        max_eq_left (ultrametricWeight_nonneg _)]
      have hdist := hN n hn
      rw [← hL0, Real.dist_eq, sub_zero, abs_of_nonneg (ultrametricWeight_nonneg _)] at hdist
      exact hdist
  · obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (L / 2) (half_pos hLpos)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (L / 2) (half_pos hLpos)
    let N : ℕ := max N₁ N₂
    have hconst : ∀ n ≥ N, u n = u N := by
      intro n hn
      by_contra hne
      have hd_lt : dist (u n) (u N) < L / 2 :=
        hN₂ n ((le_max_right N₁ N₂).trans hn) N (le_max_right N₁ N₂)
      have hd_eq : dist (u n) (u N) = max (ultrametricWeight (u n)) (ultrametricWeight (u N)) :=
        ite_eq_right (fun heq ↦ False.elim (hne heq))
      have hwN : L / 2 < ultrametricWeight (u N) := by
        have h1 := hN₁ N (le_max_left N₁ N₂)
        rw [Real.dist_eq, abs_sub_lt_iff] at h1
        linarith
      rw [hd_eq] at hd_lt
      linarith [le_max_right (ultrametricWeight (u n)) (ultrametricWeight (u N))]
    refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    rw [hconst n hn, dist_self]
    exact hε

attribute [local instance] instCompleteSpaceNonCompactUltrametric

/-- Finite unary GIFS on `NonCompactUltrametric` with $I = \mathrm{Unit}$ and $m = 1$. -/
@[expose] noncomputable def ultrametricShiftGIFS : GIFS Unit NonCompactUltrametric 1 where
  map _ x := ultrametricShift (x 0)
  continuous_map _ := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    cases h0 : x 0 with
    | none =>
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      have hd0 : dist (y 0) none < ε := by
        have := (dist_le_pi_dist y x 0).trans_lt hy
        rwa [h0] at this
      by_cases hy0 : y 0 = none
      · simp [hy0, ultrametricShift, hε]
      · have heq : dist (y 0) none = ultrametricWeight (y 0) := by
          change ultrametricDist (y 0) none = _
          rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hy0 heq)), ultrametricWeight,
            max_eq_left (ultrametricWeight_nonneg _)]
        have hshift_ne : ultrametricShift (y 0) ≠ none := fun h ↦
          hy0 (ultrametricShift_bijective.1 (h.trans rfl))
        have hshift_eq : dist (ultrametricShift (y 0)) none =
            ultrametricWeight (ultrametricShift (y 0)) := by
          change ultrametricDist (ultrametricShift (y 0)) none = _
          rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hshift_ne heq)),
            ultrametricWeight, max_eq_left (ultrametricWeight_nonneg _)]
        change dist (ultrametricShift (y 0)) none < ε
        rw [hshift_eq]
        exact (ultrametricWeight_shift_lt hy0).trans (heq ▸ hd0)
    | some s =>
      have hw_pos : 0 < ultrametricWeight (some s) :=
        ultrametricWeight_pos_of_ne_none (Option.some_ne_none s)
      refine ⟨ultrametricWeight (some s), hw_pos, fun y hy ↦ ?_⟩
      have hd0 : dist (y 0) (some s) < ultrametricWeight (some s) := by
        have := (dist_le_pi_dist y x 0).trans_lt hy
        rwa [h0] at this
      have hy_eq : y 0 = some s := by
        by_contra hne
        have heq : dist (y 0) (some s) =
            max (ultrametricWeight (y 0)) (ultrametricWeight (some s)) :=
          ite_eq_right (fun heq ↦ False.elim (hne heq))
        linarith [le_max_right (ultrametricWeight (y 0)) (ultrametricWeight (some s))]
      rw [hy_eq, dist_self]
      exact hε
  isBounded_iUnion_image _ _ := by
    refine (Metric.isBounded_closedBall (x := (none : NonCompactUltrametric)) (r := 1)).subset
      fun z _ ↦ ?_
    rw [Metric.mem_closedBall]
    by_cases hz : z = none
    · simp [hz]
    · change ultrametricDist z none ≤ 1
      rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hz heq)), ultrametricWeight,
        max_eq_left (ultrametricWeight_nonneg z)]
      exact (ultrametricWeight_lt_one z).le

private lemma ultrametric_inl_bound {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : ε ≤ ultrametricWeight (some (Sum.inl n))) : n ≤ ⌈1 / ε⌉₊ := by
  dsimp [ultrametricWeight] at hn
  have h1 : ε * ((n : ℝ) + 3) ≤ 1 := (le_div_iff₀ (by positivity)).mp hn
  have h2 : (n : ℝ) + 3 ≤ 1 / ε := by
    rw [le_div_iff₀' hε]
    exact h1
  have h3 : (n : ℝ) ≤ 1 / ε := by linarith
  exact Nat.cast_le.mp (h3.trans (Nat.le_ceil (1 / ε)))

private lemma ultrametric_inr_bound {ε : ℝ} (hε1 : ε < 1) {n : ℕ}
    (hn : ultrametricWeight (some (Sum.inr n)) < (1 + ε) / 2) : n ≤ ⌈2 / (1 - ε)⌉₊ := by
  dsimp [ultrametricWeight] at hn
  have h1 : (1 - ε) / 2 < 1 / ((n : ℝ) + 2) := by linarith
  have h2 : ((1 - ε) / 2) * ((n : ℝ) + 2) < 1 := (lt_div_iff₀ (by positivity)).mp h1
  have h3 : (n : ℝ) + 2 < 2 / (1 - ε) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h4 : (n : ℝ) ≤ 2 / (1 - ε) := by linarith
  exact Nat.cast_le.mp (h4.trans (Nat.le_ceil (2 / (1 - ε))))

/-- The constitutive map of `ultrametricShiftGIFS` is multi-step Meir–Keeler, so
`ultrametricShiftGIFS` satisfies all hypotheses of Theorem 4.1(iii). -/
theorem isMultiStepMeirKeeler_ultrametricShiftGIFS :
    ∀ i : Unit, IsMultiStepMeirKeeler (ultrametricShiftGIFS.map i) := by
  rintro ⟨⟩ ε hε
  rcases le_or_gt 1 ε with hge1 | hlt1
  · refine ⟨1, zero_lt_one, fun x y _ ↦ ?_⟩
    dsimp only [ultrametricShiftGIFS]
    by_cases hxy : ultrametricShift (x 0) = ultrametricShift (y 0)
    · rw [hxy, dist_self]
      exact hε
    · change ultrametricDist (ultrametricShift (x 0)) (ultrametricShift (y 0)) < ε
      rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hxy heq))]
      exact (max_lt (ultrametricWeight_lt_one _) (ultrametricWeight_lt_one _)).trans_le hge1
  · let N₁ : ℕ := ⌈1 / ε⌉₊
    let N₂ : ℕ := ⌈2 / (1 - ε)⌉₊
    let cand : Finset NonCompactUltrametric :=
      (Finset.range (N₁ + 1)).image (fun n ↦ some (Sum.inl n)) ∪
      (Finset.range (N₂ + 1)).image (fun n ↦ some (Sum.inr n))
    let S : Finset NonCompactUltrametric :=
      cand.filter fun z ↦ ε ≤ ultrametricWeight z ∧ z ≠ none
    let drop : NonCompactUltrametric → ℝ :=
      fun z ↦ ultrametricWeight z - ultrametricWeight (ultrametricShift z)
    have hdrop_pos : ∀ z ∈ S, 0 < drop z := fun z hz ↦
      sub_pos.mpr (ultrametricWeight_shift_lt (Finset.mem_filter.mp hz).2.2)
    let δ₀ : ℝ := if hS : S.Nonempty then S.inf' hS drop else (1 - ε) / 2
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr hdrop_pos
      · linarith
    let δ : ℝ := min δ₀ ((1 - ε) / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
    refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
    dsimp only [ultrametricShiftGIFS]
    have hd0 : dist (x 0) (y 0) < ε + δ := (dist_le_pi_dist x y 0).trans_lt hxy
    by_cases hshift_eq : ultrametricShift (x 0) = ultrametricShift (y 0)
    · rw [hshift_eq, dist_self]
      exact hε
    · have hxy0 : x 0 ≠ y 0 := fun h ↦ hshift_eq (congrArg ultrametricShift h)
      have hmax_lt : max (ultrametricWeight (x 0)) (ultrametricWeight (y 0)) < ε + δ := by
        change ultrametricDist (x 0) (y 0) < ε + δ at hd0
        rwa [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hxy0 heq))] at hd0
      have hw_bound : ∀ z : NonCompactUltrametric,
          ultrametricWeight z < ε + δ → ultrametricWeight (ultrametricShift z) < ε := by
        intro z hz
        cases z with
        | none => simpa [ultrametricShift, ultrametricWeight] using hε
        | some s =>
          by_cases hw_lt : ultrametricWeight (some s) < ε
          · exact (ultrametricWeight_shift_lt (Option.some_ne_none s)).trans hw_lt
          · push Not at hw_lt
            have hz_lt_half : ultrametricWeight (some s) < (1 + ε) / 2 := by
              have hle : δ ≤ (1 - ε) / 2 := min_le_right _ _
              linarith
            have hz_cand : some s ∈ cand := by
              cases s with
              | inl n =>
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨n, Finset.mem_range.mpr
                    (Nat.lt_succ_of_le (ultrametric_inl_bound hε hw_lt)), rfl⟩)
              | inr n =>
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨n, Finset.mem_range.mpr
                    (Nat.lt_succ_of_le (ultrametric_inr_bound hlt1 hz_lt_half)), rfl⟩)
            have hzS : some s ∈ S :=
              Finset.mem_filter.mpr ⟨hz_cand, hw_lt, Option.some_ne_none s⟩
            have hS_ne : S.Nonempty := ⟨some s, hzS⟩
            have hδ₀_eq : δ₀ = S.inf' hS_ne drop := by
              dsimp only [δ₀]
              split_ifs
              rfl
            have hδ_le : δ ≤ drop (some s) :=
              (min_le_left _ _).trans (hδ₀_eq ▸ Finset.inf'_le drop hzS)
            dsimp only [drop] at hδ_le
            linarith
      change ultrametricDist (ultrametricShift (x 0)) (ultrametricShift (y 0)) < ε
      rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hshift_eq heq))]
      exact max_lt (hw_bound (x 0) (lt_of_le_of_lt (le_max_left _ _) hmax_lt))
        (hw_bound (y 0) (lt_of_le_of_lt (le_max_right _ _) hmax_lt))

/-- Singleton `{none}` as an element of `ClosedBoundeds NonCompactUltrametric`. -/
@[expose] noncomputable def ultrametricSingletonCB : ClosedBoundeds NonCompactUltrametric where
  carrier := {none}
  isClosedBounded' := isClosedBounded_iff.mpr
    ⟨singleton_nonempty none, isClosed_singleton, Bornology.isBounded_singleton⟩

/-- The entire space `Set.univ` as an element of `ClosedBoundeds NonCompactUltrametric`. -/
@[expose] noncomputable def ultrametricUnivCB : ClosedBoundeds NonCompactUltrametric where
  carrier := Set.univ
  isClosedBounded' := isClosedBounded_iff.mpr
    ⟨⟨none, mem_univ none⟩, isClosed_univ, by
      refine (Metric.isBounded_closedBall
        (x := (none : NonCompactUltrametric)) (r := 1)).subset fun z _ ↦ ?_
      rw [Metric.mem_closedBall]
      by_cases hz : z = none
      · simp [hz]
      · change ultrametricDist z none ≤ 1
        rw [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hz heq)), ultrametricWeight,
          max_eq_left (ultrametricWeight_nonneg z)]
        exact (ultrametricWeight_lt_one z).le⟩

/-- Separation between $\mathcal{K}(X)$ and $\mathcal{B}(X)$ in regime (iii): while
`ultrametricShiftGIFS` admits a unique compact attractor `{none}` in $\mathcal{K}(X)$ satisfying
Propositions 4.2 and 4.3, its closed-bounded fractal operator `diagFractalOp` on $\mathcal{B}(X)$
possesses two distinct fixed points (`{none}` and the non-compact whole space `Set.univ`),
illustrating why Definition 1.4's $\mathcal{K}(X)$ convention for finite $I$ is essential. -/
theorem diagFractalOp_ultrametricSingletonCB_and_univCB :
    ultrametricShiftGIFS.diagFractalOp ultrametricSingletonCB = ultrametricSingletonCB ∧
      ultrametricShiftGIFS.diagFractalOp ultrametricUnivCB = ultrametricUnivCB ∧
      ultrametricSingletonCB ≠ ultrametricUnivCB := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    change z ∈ (ultrametricShiftGIFS.diagFractalOp ultrametricSingletonCB :
        Set NonCompactUltrametric) ↔
      z ∈ (ultrametricSingletonCB : Set NonCompactUltrametric)
    rw [ultrametricShiftGIFS.coe_diagFractalOp]
    have hunion : Dynamics.diagUnionMap ultrametricShiftGIFS.map
        (ultrametricSingletonCB : Set NonCompactUltrametric) = {none} := by
      ext y
      simp only [Dynamics.mem_diagUnionMap_iff, ultrametricSingletonCB, ClosedBoundeds.coe_mk,
        mem_singleton_iff]
      constructor
      · rintro ⟨_, x, hx, rfl⟩
        dsimp only [ultrametricShiftGIFS]
        rw [hx 0]
        rfl
      · rintro rfl
        exact ⟨(), fun _ ↦ none, fun _ ↦ rfl, rfl⟩
    rw [hunion, isClosed_singleton.closure_eq]
    rfl
  · ext z
    change z ∈ (ultrametricShiftGIFS.diagFractalOp ultrametricUnivCB :
        Set NonCompactUltrametric) ↔
      z ∈ (ultrametricUnivCB : Set NonCompactUltrametric)
    rw [ultrametricShiftGIFS.coe_diagFractalOp]
    have hunion : Dynamics.diagUnionMap ultrametricShiftGIFS.map
        (ultrametricUnivCB : Set NonCompactUltrametric) = Set.univ := by
      ext y
      simp only [Dynamics.mem_diagUnionMap_iff, ultrametricUnivCB, ClosedBoundeds.coe_mk,
        mem_univ, iff_true]
      obtain ⟨w, rfl⟩ := ultrametricShift_bijective.2 y
      exact ⟨(), fun _ ↦ w, fun _ ↦ trivial, rfl⟩
    rw [hunion, closure_univ]
    rfl
  · intro h
    have hmem : (some (Sum.inl 0) : NonCompactUltrametric) ∈
        (ultrametricSingletonCB : Set NonCompactUltrametric) := by
      rw [h]
      exact mem_univ _
    simp [ultrametricSingletonCB] at hmem

/-- `NonCompactUltrametric` is a complete, bounded, non-compact metric space (the infinite sequence
`n ↦ some (Sum.inr n)` is closed and discrete with pairwise distances $\ge 1 / 2$). -/
theorem not_compactSpace_nonCompactUltrametric : ¬ CompactSpace NonCompactUltrametric := by
  intro hcomp
  let U : ℕ → Set NonCompactUltrametric := fun n ↦
    if n = 0 then {x | x ≠ none → ∀ k, x ≠ some (Sum.inr k)}
    else {some (Sum.inr (n - 1))}
  have hopen_inr : ∀ k : ℕ, IsOpen ({some (Sum.inr k)} : Set NonCompactUltrametric) := fun k ↦ by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff]
    by_contra hne
    have hlt : max (ultrametricWeight y) (ultrametricWeight (some (Sum.inr k))) < 1 / 2 := by
      change ultrametricDist y (some (Sum.inr k)) < 1 / 2 at hy
      rwa [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hne heq))] at hy
    have hge : 1 / 2 ≤ ultrametricWeight (some (Sum.inr k)) := by
      dsimp [ultrametricWeight]
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    linarith [le_max_right (ultrametricWeight y) (ultrametricWeight (some (Sum.inr k)))]
  have hopen_U0 : IsOpen (U 0) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    cases x with
    | none =>
      refine ⟨1 / 2, by norm_num, fun y hy hne k hyk ↦ ?_⟩
      subst hyk
      have hlt : ultrametricWeight (some (Sum.inr k)) < 1 / 2 := by
        change ultrametricDist (some (Sum.inr k)) none < 1 / 2 at hy
        rwa [ultrametricDist, ite_eq_right (fun heq ↦ Option.some_ne_none _ heq),
          ultrametricWeight, max_eq_left (ultrametricWeight_nonneg _)] at hy
      have hge : 1 / 2 ≤ ultrametricWeight (some (Sum.inr k)) := by
        dsimp [ultrametricWeight]
        have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      linarith
    | some s =>
      cases s with
      | inl m =>
        have hw : 0 < ultrametricWeight (some (Sum.inl m)) :=
          ultrametricWeight_pos_of_ne_none (Option.some_ne_none _)
        refine ⟨ultrametricWeight (some (Sum.inl m)), hw, fun y hy ↦ ?_⟩
        have hy_eq : y = some (Sum.inl m) := by
          by_contra hne
          have hlt : max (ultrametricWeight y) (ultrametricWeight (some (Sum.inl m))) <
              ultrametricWeight (some (Sum.inl m)) := by
            change ultrametricDist y (some (Sum.inl m)) < _ at hy
            rwa [ultrametricDist, ite_eq_right (fun heq ↦ False.elim (hne heq))] at hy
          linarith [le_max_right (ultrametricWeight y) (ultrametricWeight (some (Sum.inl m)))]
        rw [hy_eq]
        exact hx
      | inr k => exact False.elim (hx (Option.some_ne_none _) k rfl)
  have hopen_U : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    cases n with
    | zero => exact hopen_U0
    | succ k => simpa [U] using hopen_inr k
  have hcover : (Set.univ : Set NonCompactUltrametric) ⊆ ⋃ n : ℕ, U n := by
    intro x _
    cases x with
    | none => exact mem_iUnion.mpr ⟨0, fun hne ↦ False.elim (hne rfl)⟩
    | some s =>
      cases s with
      | inl m =>
        refine mem_iUnion.mpr ⟨0, fun _ k hk ↦ ?_⟩
        simp at hk
      | inr k =>
        refine mem_iUnion.mpr ⟨k + 1, ?_⟩
        simp [U]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen_U hcover
  let K : ℕ := t.sup id
  have hmem : some (Sum.inr K) ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  obtain ⟨n, hnt, hn_mem⟩ := mem_iUnion₂.mp hmem
  cases n with
  | zero => exact hn_mem (Option.some_ne_none _) K rfl
  | succ m =>
    have hm_eq : K = m := by
      change some (Sum.inr K) ∈ ({some (Sum.inr m)} : Set NonCompactUltrametric) at hn_mem
      simpa using hn_mem
    have hle : m + 1 ≤ K := Finset.le_sup (f := id) hnt
    omega

/-- For `ultrametricShiftGIFS`, Proposition 4.2 holds in $\mathcal{K}(X)$: the unique fixed point
$\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$ has $\overline{\pi_0(\Omega)} = \{\mathrm{none}\}$
(`ultrametricSingletonCB`), coinciding with the unique compact attractor in
$\mathcal{K}(\mathrm{NonCompactUltrametric})$, whereas `ultrametricUnivCB` ($\mathrm{Set.univ}$) is
a second non-compact fixed point of $\mathcal{F}_{\mathcal{F}}$ in
$\mathcal{B}(\mathrm{NonCompactUltrametric})$ strictly unequal to $\overline{\pi_0(\Omega)}$. -/
theorem closureRange_fixedPointOpH_ultrametricShiftGIFS_eq_singleton {C : ℝ}
    [Fact (0 < C ∧ C < 1)] :
    ultrametricShiftGIFS.closureRangeClosedBounded
        (ultrametricShiftGIFS.fixedPointOpH
          (ultrametricShiftGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
            isMultiStepMeirKeeler_ultrametricShiftGIFS)) =
      ultrametricSingletonCB ∧
    (ultrametricShiftGIFS.compactAttractor
        isMultiStepMeirKeeler_ultrametricShiftGIFS).toClosedBoundeds =
      ultrametricSingletonCB ∧
    ultrametricShiftGIFS.diagFractalOp ultrametricUnivCB = ultrametricUnivCB ∧
    ultrametricShiftGIFS.closureRangeClosedBounded
        (ultrametricShiftGIFS.fixedPointOpH
          (ultrametricShiftGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
            isMultiStepMeirKeeler_ultrametricShiftGIFS)) ≠
      ultrametricUnivCB := by
  let cNone : WeightedCodeSpace Unit 1 C →ᵇ NonCompactUltrametric :=
    BoundedContinuousFunction.const _ none
  have hcNone_fix : ultrametricShiftGIFS.opH (fun _ ↦ cNone) = cNone := by
    ext α
    rfl
  have hπ₀_eq : cNone = ultrametricShiftGIFS.fixedPointOpH
      (ultrametricShiftGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
        isMultiStepMeirKeeler_ultrametricShiftGIFS) :=
    ultrametricShiftGIFS.eq_fixedPointOpH_of_fixed _ hcNone_fix
  have hclos_sing : ultrametricShiftGIFS.closureRangeClosedBounded
      (ultrametricShiftGIFS.fixedPointOpH
        (ultrametricShiftGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
          isMultiStepMeirKeeler_ultrametricShiftGIFS)) = ultrametricSingletonCB := by
    rw [← hπ₀_eq]
    ext z
    change z ∈ closure (Set.range cNone) ↔ z ∈ ({none} : Set NonCompactUltrametric)
    have hrange : Set.range cNone = {none} := by
      ext y
      simp only [mem_range, cNone, BoundedContinuousFunction.const_apply, mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨WeightedCodeSpace.const 1 C (), hy.symm⟩⟩
    rw [hrange, isClosed_singleton.closure_eq]
  have hcomp_sing :
      (ultrametricShiftGIFS.compactAttractor
        isMultiStepMeirKeeler_ultrametricShiftGIFS).toClosedBoundeds =
        ultrametricSingletonCB := by
    refine ClosedBoundeds.ext ?_
    change (ultrametricShiftGIFS.compactAttractor isMultiStepMeirKeeler_ultrametricShiftGIFS :
        Set NonCompactUltrametric) =
      (ultrametricSingletonCB : Set NonCompactUltrametric)
    rw [← ultrametricShiftGIFS.closure_range_fixedPointOpH_eq_compactAttractor_of_finite (C := C)
      isMultiStepMeirKeeler_ultrametricShiftGIFS]
    exact congrArg
      (SetLike.coe : ClosedBoundeds NonCompactUltrametric → Set NonCompactUltrametric) hclos_sing
  exact ⟨hclos_sing, hcomp_sing, diagFractalOp_ultrametricSingletonCB_and_univCB.2.1,
    hclos_sing ▸ diagFractalOp_ultrametricSingletonCB_and_univCB.2.2⟩

/-- For `ultrametricShiftGIFS`, Proposition 4.3 holds unconditionally on the non-compact space
`NonCompactUltrametric`: the fixed point $\pi_0 \in \mathcal{C}$ of $H_{\mathcal{F}}$ equals the
canonical projection `compactCanonicalProj` associated with the unique compact attractor in
$\mathcal{K}(\mathrm{NonCompactUltrametric})$. -/
theorem fixedPointOpH_ultrametricShiftGIFS_eq_compactCanonicalProj {C : ℝ}
    [Fact (0 < C ∧ C < 1)] :
    (ultrametricShiftGIFS.fixedPointOpH
        (ultrametricShiftGIFS.isMultiStepMeirKeeler_opH_of_finite (C := C)
          isMultiStepMeirKeeler_ultrametricShiftGIFS) :
        WeightedCodeSpace Unit 1 C → NonCompactUltrametric) =
      ultrametricShiftGIFS.compactCanonicalProj isMultiStepMeirKeeler_ultrametricShiftGIFS :=
  ultrametricShiftGIFS.fixedPointOpH_eq_compactCanonicalProj_of_finite (C := C)
    isMultiStepMeirKeeler_ultrametricShiftGIFS

end NonCompactHyperspaceSeparation

section CompletenessNecessity

/-- Binary contractive GIFS on the incomplete metric space $X = (0, 1]$ with $I = \mathrm{Unit}$,
$m = 2$, and constitutive map $f(x, y) = (x + y) / 4$, illustrating why completeness of $(X, d)$
is necessary in Theorem 4.1 (`arXiv:1803.06933v1`, Section 4, `main.tex:1015-1044`). -/
@[expose] noncomputable def incompleteBinaryGIFS : GIFS Unit (Set.Ioc (0 : ℝ) 1) 2 where
  map _ u := ⟨((u 0 : ℝ) + (u 1 : ℝ)) / 4, by
    have h0 : 0 < (u 0 : ℝ) := (u 0).2.1
    have h1 : 0 < (u 1 : ℝ) := (u 1).2.1
    have h0' : (u 0 : ℝ) ≤ 1 := (u 0).2.2
    have h1' : (u 1 : ℝ) ≤ 1 := (u 1).2.2
    exact ⟨by linarith, by linarith⟩⟩
  continuous_map _ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  isBounded_iUnion_image _ _ := Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have ha1 := a.2.1
    have ha2 := a.2.2
    have hb1 := b.2.1
    have hb2 := b.2.2
    exact ⟨by linarith, by linarith⟩⟩

/-- The single constitutive map $f(x, y) = (x + y) / 4$ of `incompleteBinaryGIFS` is
$(1 / 2)$-Lipschitz on $(0, 1]^2$, so `incompleteBinaryGIFS` satisfies all three contraction
regimes (i)–(iii) of Theorem 4.1. -/
theorem lipschitzWith_incompleteBinaryGIFS (i : Unit) :
    LipschitzWith (1 / 2 : ℝ≥0) (incompleteBinaryGIFS.map i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  have h0 : |(x 0 : ℝ) - (y 0 : ℝ)| ≤ dist x y := by
    simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist x y 0
  have h1 : |(x 1 : ℝ) - (y 1 : ℝ)| ≤ dist x y := by
    simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist x y 1
  have hrew : ((x 0 : ℝ) + (x 1 : ℝ)) / 4 - ((y 0 : ℝ) + (y 1 : ℝ)) / 4 =
      (((x 0 : ℝ) - (y 0 : ℝ)) + ((x 1 : ℝ) - (y 1 : ℝ))) / 4 := by ring
  change |((x 0 : ℝ) + (x 1 : ℝ)) / 4 - ((y 0 : ℝ) + (y 1 : ℝ)) / 4| ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist x y
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have htri := abs_add_le ((x 0 : ℝ) - (y 0 : ℝ)) ((x 1 : ℝ) - (y 1 : ℝ))
  norm_num
  linarith

/-- Necessity of completeness of $(X, d)$ in Theorem 4.1: although `incompleteBinaryGIFS` is
$(1 / 2)$-Lipschitz on $X = (0, 1]$, its operator $H_{\mathcal{F}}$ admits no fixed point in
$\mathcal{C} = \Omega \toᵇ (0, 1]$ for any weight $C \in (0, 1)$. -/
theorem not_exists_fixedPoint_opH_incompleteBinaryGIFS {C : ℝ} [Fact (0 < C ∧ C < 1)] :
    ¬ ∃ π₀ : WeightedCodeSpace Unit 2 C →ᵇ Set.Ioc (0 : ℝ) 1,
      incompleteBinaryGIFS.opH (fun _ ↦ π₀) = π₀ := by
  rintro ⟨π₀, hπ₀⟩
  let α : WeightedCodeSpace Unit 2 C := WeightedCodeSpace.const 2 C ()
  have hfix := congrArg (fun g : WeightedCodeSpace Unit 2 C →ᵇ Set.Ioc (0 : ℝ) 1 ↦
    (g α : ℝ)) hπ₀
  simp only [GIFS.opH_apply, incompleteBinaryGIFS, α, WeightedCodeSpace.child_const] at hfix
  have hpos : (0 : ℝ) < (π₀ (WeightedCodeSpace.const 2 C ()) : ℝ) :=
    (π₀ (WeightedCodeSpace.const 2 C ())).2.1
  linarith

end CompletenessNecessity

end Papers.arxiv_1803_06933
