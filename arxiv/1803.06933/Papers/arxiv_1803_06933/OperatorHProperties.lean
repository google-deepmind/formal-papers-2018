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

public import PaperLib.Dynamics.IteratedFunctionSystem.Infinite
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_1803_06933.GIFSAndOperatorH

/-!
# Contraction and Regularity Properties of the Operator $H_{\mathcal{F}}$

This module formalizes Section 3 of `arXiv:1803.06933v1` (Propositions 3.1 through 3.8),
establishing sufficient conditions on the constitutive family $(f_i)_{i \in I}$ of a generalized
possibly infinite iterated function system $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
under which the function-space operator $H_{\mathcal{F}} : \mathcal{C}^m \to \mathcal{C}$ on
$\mathcal{C} = \Omega \toᵇ X$ is uniformly continuous, Lipschitz / contractive with factor $< 1$, a
multi-step $\varphi$-contraction, multi-step Meir–Keeler, or multi-step contractive.

## Main declarations

- `GIFS.uniformContinuous_opH`, `GIFS.continuous_opH`: Proposition 3.1 (uniform equicontinuity of
  $(f_i)_{i \in I}$ implies uniform continuity and continuity of $H_{\mathcal{F}}$).
- `GIFS.eLipschitzConst_opH_le`, `GIFS.lipschitzWith_opH`, `GIFS.lipschitzWith_lt_one_opH`,
  `GIFS.contractingWith_presicDiag_opH`: Proposition 3.2
  ($\mathrm{lip}(H_{\mathcal{F}}) \le \sup_{i \in I} \mathrm{lip}(f_i)$, and
  $\sup_{i \in I} \mathrm{lip}(f_i) < 1$ implies $H_{\mathcal{F}}$ is a contraction).
- `GIFS.isMultiStepPhiContraction_opH`, `GIFS.isMultiStepPhiContraction_opH_of_rightCont`:
  Proposition 3.3 (uniform $\varphi$-contractivity of $(f_i)_{i \in I}$ implies $H_{\mathcal{F}}$
  is a $\varphi$-contraction).
- `GIFS.isMultiStepMeirKeeler_opH_of_uniform`: Proposition 3.4 (uniform Meir–Keeler family
  $(f_i)_{i \in I}$ implies $H_{\mathcal{F}}$ is multi-step Meir–Keeler).
- `GIFS.isMultiStepMeirKeeler_opH_of_finite`: Proposition 3.5 (finite $I$ with each $f_i$
  Meir–Keeler implies $H_{\mathcal{F}}$ is multi-step Meir–Keeler).
- `GIFS.isMultiStepMeirKeeler_opH_of_comparison`,
  `GIFS.isMultiStepMeirKeeler_opH_of_rightCont`: Proposition 3.6 (uniform $\varphi$-contractivity
  for a right-continuous comparison function $\varphi$ implies $H_{\mathcal{F}}$ is Meir–Keeler).
- `GIFS.isMultiStepMeirKeeler_opH_of_eLipschitzConst_lt_one`: Proposition 3.7
  ($\sup_{i \in I} \mathrm{lip}(f_i) < 1$ implies $H_{\mathcal{F}}$ is multi-step Meir–Keeler).
- `GIFS.isMultiStepContractive_opH`: Proposition 3.8 (finite $I$ with each $f_i$ contractive
  implies $H_{\mathcal{F}}$ is multi-step contractive).

## Source correspondence

- `arXiv:1803.06933v1`, Section 3:
  - Proposition 3.1: `GIFS.uniformContinuous_opH`, `GIFS.continuous_opH`.
  - Proposition 3.2: `GIFS.eLipschitzConst_opH_le`, `GIFS.lipschitzWith_opH`,
    `GIFS.lipschitzWith_lt_one_opH`, `GIFS.contractingWith_presicDiag_opH`.
  - Proposition 3.3: `GIFS.isMultiStepPhiContraction_opH`,
    `GIFS.isMultiStepPhiContraction_opH_of_rightCont`.
  - Proposition 3.4: `GIFS.isMultiStepMeirKeeler_opH_of_uniform`.
  - Proposition 3.5: `GIFS.isMultiStepMeirKeeler_opH_of_finite`.
  - Proposition 3.6: `GIFS.isMultiStepMeirKeeler_opH_of_comparison`,
    `GIFS.isMultiStepMeirKeeler_opH_of_rightCont`.
  - Proposition 3.7: `GIFS.isMultiStepMeirKeeler_opH_of_eLipschitzConst_lt_one`.
  - Proposition 3.8: `GIFS.isMultiStepContractive_opH`.
-/

public section

namespace Papers.arxiv_1803_06933

open Set Filter TopologicalSpace Metric ENNReal
open scoped Topology NNReal BoundedContinuousFunction

section OperatorHProperties

variable {I X : Type*} [MetricSpace X] {m : ℕ}

private lemma dist_evalChild_le {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (g h : Fin m → (WeightedCodeSpace I m C →ᵇ X)) (α : WeightedCodeSpace I m C) :
    dist (fun r : Fin m ↦ g r (α.child r)) (fun r : Fin m ↦ h r (α.child r)) ≤ dist g h := by
  rw [dist_pi_le_iff dist_nonneg]
  intro r
  exact (BoundedContinuousFunction.dist_coe_le_dist (α.child r)).trans (dist_le_pi_dist g h r)

/-- **Proposition 3.1 (Uniform continuity)**: for every GIFS
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$ whose constitutive family
$(f_i)_{i \in I}$ is uniformly equicontinuous, the operator $H_{\mathcal{F}}$ is uniformly
continuous. -/
theorem GIFS.uniformContinuous_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUE : UniformEquicontinuous F.map) :
    UniformContinuous (F.opH (C := C)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ :=
    Metric.mem_uniformity_dist.mp (hUE _ (Metric.dist_mem_uniformity (half_pos hε)))
  refine ⟨δ, hδ, fun g h hgh ↦ ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun α ↦ ?_)
    (half_lt_self hε)
  rw [F.opH_apply, F.opH_apply]
  exact (hmap ((dist_evalChild_le g h α).trans_lt hgh) α.rootSymbol).le

/-- **Proposition 3.1**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
whose constitutive family $(f_i)_{i \in I}$ is uniformly equicontinuous, the operator
$H_{\mathcal{F}}$ is continuous. -/
theorem GIFS.continuous_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hUE : UniformEquicontinuous F.map) :
    Continuous (F.opH (C := C)) :=
  (F.uniformContinuous_opH hUE).continuous

/-- **Proposition 3.2 (Lipschitz bound)**: for every GIFS
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$,
$\mathrm{lip}(H_{\mathcal{F}}) \le \sup_{i \in I} \mathrm{lip}(f_i)$. -/
theorem GIFS.eLipschitzConst_opH_le {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m) :
    Metric.eLipschitzConst (F.opH (C := C)) ≤ ⨆ i : I, Metric.eLipschitzConst (F.map i) := by
  let L : ℝ≥0∞ := ⨆ i : I, Metric.eLipschitzConst (F.map i)
  change Metric.eLipschitzConst (F.opH (C := C)) ≤ L
  rcases eq_top_or_lt_top L with htop | hlt
  · rw [htop]
    exact le_top
  · have hL_ne : L ≠ ⊤ := hlt.ne
    rw [← ENNReal.coe_toNNReal hL_ne, Metric.eLipschitzConst_le_coe_iff]
    intro g h
    rw [edist_dist (F.opH g) (F.opH h), edist_dist g h, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul L.toNNReal.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (BoundedContinuousFunction.dist_le
      (mul_nonneg L.toNNReal.coe_nonneg dist_nonneg)).mpr fun α ↦ ?_
    have hLip_i : LipschitzWith L.toNNReal (F.map α.rootSymbol) := by
      refine Metric.eLipschitzConst_le_coe_iff.mp ?_
      rw [ENNReal.coe_toNNReal hL_ne]
      exact le_iSup (fun i : I ↦ Metric.eLipschitzConst (F.map i)) α.rootSymbol
    rw [F.opH_apply, F.opH_apply]
    exact (hLip_i.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_evalChild_le g h α) L.toNNReal.coe_nonneg)

/-- **Proposition 3.2 (`LipschitzWith` form)**: if $\sup_{i \in I} \mathrm{lip}(f_i) \le K$, then
$H_{\mathcal{F}}$ is $K$-Lipschitz. -/
theorem GIFS.lipschitzWith_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m) {K : ℝ≥0}
    (hK : (⨆ i : I, Metric.eLipschitzConst (F.map i)) ≤ K) :
    LipschitzWith K (F.opH (C := C)) :=
  Metric.eLipschitzConst_le_coe_iff.mp (F.eLipschitzConst_opH_le.trans hK)

/-- **Proposition 3.2 (Multi-step contraction case)**: if $\sup_{i \in I} \mathrm{lip}(f_i) < 1$,
then $H_{\mathcal{F}}$ is Lipschitz with constant $K < 1$. -/
theorem GIFS.lipschitzWith_lt_one_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    (hlt : (⨆ i : I, Metric.eLipschitzConst (F.map i)) < 1) :
    ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K (F.opH (C := C)) := by
  let L : ℝ≥0∞ := ⨆ i : I, Metric.eLipschitzConst (F.map i)
  have hL_ne : L ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  refine ⟨L.toNNReal, (ENNReal.toNNReal_lt_toNNReal hL_ne ENNReal.one_ne_top).mpr hlt,
    F.lipschitzWith_opH ?_⟩
  change L ≤ (L.toNNReal : ℝ≥0∞)
  rw [ENNReal.coe_toNNReal hL_ne]

/-- **Proposition 3.2 (Diagonal contraction)**: if $\sup_{i \in I} \mathrm{lip}(f_i) < 1$ and
$m \ge 1$, the diagonal operator $f \mapsto H_{\mathcal{F}}(f, \dots, f)$ is a Banach
contraction (`ContractingWith`). -/
theorem GIFS.contractingWith_presicDiag_opH [NeZero m] {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hlt : (⨆ i : I, Metric.eLipschitzConst (F.map i)) < 1) :
    ∃ K : ℝ≥0, ContractingWith K (presicDiag (F.opH (C := C))) := by
  obtain ⟨K, hK1, hLip⟩ := F.lipschitzWith_lt_one_opH (C := C) hlt
  refine ⟨K, hK1, fun f g ↦ ?_⟩
  have hconst : dist (fun _ : Fin m ↦ f) (fun _ : Fin m ↦ g) = dist f g := by
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl) ?_
    exact dist_le_pi_dist (fun _ : Fin m ↦ f) (fun _ : Fin m ↦ g) 0
  refine (hLip (fun _ ↦ f) (fun _ ↦ g)).trans_eq ?_
  rw [edist_dist, edist_dist, hconst]

/-- **Proposition 3.3**: for every comparison function $\varphi$ and every GIFS
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$ such that every $f_i$ is a
$\varphi$-contraction, the operator $H_{\mathcal{F}}$ is a $\varphi$-contraction. -/
theorem GIFS.isMultiStepPhiContraction_opH {C : ℝ} [Fact (0 < C ∧ C < 1)] (F : GIFS I X m)
    {φ : ℝ → ℝ} (hφ_comp : IsComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    IsMultiStepPhiContraction φ (F.opH (C := C)) := by
  refine isMultiStepPhiContraction_iff.mpr ⟨hφ_comp, fun g h ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (hφ_comp.1 dist_nonneg)).mpr fun α ↦ ?_
  rw [F.opH_apply, F.opH_apply]
  exact ((hφ α.rootSymbol).2 _ _).trans
    (hφ_comp.2.1 dist_nonneg dist_nonneg (dist_evalChild_le g h α))

/-- **Proposition 3.3 (Right-continuous comparison function form)**: specialization of
`isMultiStepPhiContraction_opH` directly to Definition 1.7 comparison functions. -/
theorem GIFS.isMultiStepPhiContraction_opH_of_rightCont {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ (i : I) (x y : Fin m → X), dist (F.map i x) (F.map i y) ≤ φ (dist x y)) :
    IsMultiStepPhiContraction φ (F.opH (C := C)) :=
  F.isMultiStepPhiContraction_opH hφ_rc.isComparisonFunction
    (fun i ↦ hφ_rc.isMultiStepPhiContraction (hφ i))

/-- **Proposition 3.4**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
whose constitutive family $(f_i)_{i \in I}$ is uniformly Meir–Keeler, the operator
$H_{\mathcal{F}}$ is multi-step Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_opH_of_uniform {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hUMK : IsUniformlyMeirKeeler F.map) :
    IsMultiStepMeirKeeler (F.opH (C := C)) := by
  intro ε hε
  obtain ⟨δ, hδ, l, hl, hMK⟩ := hUMK ε hε
  refine ⟨δ, hδ, fun g h hgh ↦ ?_⟩
  rcases isEmpty_or_nonempty (WeightedCodeSpace I m C) with hemp | ⟨⟨α₀⟩⟩
  · have heq : g = h := funext fun r ↦ BoundedContinuousFunction.ext fun α ↦ (hemp.false α).elim
    simpa [heq] using hε
  · have h0_le : 0 ≤ ε - l := by
      have h0 : dist (fun r : Fin m ↦ g r (α₀.child r)) (fun r : Fin m ↦ g r (α₀.child r)) <
          ε + δ := by
        simpa using add_pos hε hδ
      have h1 := hMK α₀.rootSymbol _ _ h0
      have h2 : 0 ≤ dist (F.map α₀.rootSymbol (fun r ↦ g r (α₀.child r)))
          (F.map α₀.rootSymbol (fun r ↦ g r (α₀.child r))) := dist_nonneg
      linarith
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le h0_le).mpr fun α ↦ ?_) (by linarith)
    rw [F.opH_apply, F.opH_apply]
    exact (hMK α.rootSymbol _ _ ((dist_evalChild_le g h α).trans_lt hgh)).le

/-- **Proposition 3.5**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
such that $I$ is finite and every $f_i$ is multi-step Meir–Keeler, the operator $H_{\mathcal{F}}$
is multi-step Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_opH_of_finite [Finite I] {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hMK : ∀ i : I, IsMultiStepMeirKeeler (F.map i)) :
    IsMultiStepMeirKeeler (F.opH (C := C)) := by
  cases nonempty_fintype I
  intro ε hε
  rcases isEmpty_or_nonempty I with hempI | hneI
  · refine ⟨1, zero_lt_one, fun g h _ ↦ ?_⟩
    have hempΩ : IsEmpty (WeightedCodeSpace I m C) :=
      ⟨fun α ↦ hempI.false α.rootSymbol⟩
    have heq : g = h := funext fun r ↦ BoundedContinuousFunction.ext fun α ↦ (hempΩ.false α).elim
    simpa [heq] using hε
  · choose δ hδ_pos hδ_spec using fun i : I ↦ hMK i ε hε
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    refine ⟨δ₀, hδ₀_pos, fun g h hgh ↦ ?_⟩
    rcases isEmpty_or_nonempty (WeightedCodeSpace I m C) with hempΩ | hneΩ
    · have heq : g = h := funext fun r ↦ BoundedContinuousFunction.ext fun α ↦ (hempΩ.false α).elim
      simpa [heq] using hε
    · have : CompactSpace (WeightedCodeSpace I m C) := WeightedCodeSpace.compactSpace_of_finite
      have hcont : Continuous (fun α : WeightedCodeSpace I m C ↦ dist (F.opH g α) (F.opH h α)) :=
        ((F.opH g).continuous.dist (F.opH h).continuous)
      obtain ⟨α₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
      have hle_α₀ : dist (F.opH g) (F.opH h) ≤ dist (F.opH g α₀) (F.opH h α₀) :=
        (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun α ↦ hmax (mem_univ α)
      refine hle_α₀.trans_lt ?_
      rw [F.opH_apply, F.opH_apply]
      have hδ_le : δ₀ ≤ δ α₀.rootSymbol := Finset.inf'_le δ (Finset.mem_univ α₀.rootSymbol)
      exact hδ_spec α₀.rootSymbol _ _
        ((dist_evalChild_le g h α₀).trans_lt (hgh.trans_le (add_le_add_right hδ_le ε)))

/-- **Proposition 3.6**: for every right-continuous comparison function $\varphi$ and every GIFS
$\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$ such that every $f_i$ is a
$\varphi$-contraction, the operator $H_{\mathcal{F}}$ is multi-step Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_opH_of_comparison {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ i : I, IsMultiStepPhiContraction φ (F.map i)) :
    IsMultiStepMeirKeeler (F.opH (C := C)) :=
  F.isMultiStepMeirKeeler_opH_of_uniform
    (isUniformlyMeirKeeler_of_isRightContComparisonFunction hφ_rc hφ)

/-- **Proposition 3.6 (Direct Definition 1.8 form)**: if $\varphi$ is a right-continuous comparison
function and $d(f_i(x), f_i(y)) \le \varphi(d_{\max}(x, y))$ for all $i \in I$ and $x, y \in X^m$,
then $H_{\mathcal{F}}$ is multi-step Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_opH_of_rightCont {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) {φ : ℝ → ℝ} (hφ_rc : IsRightContComparisonFunction φ)
    (hφ : ∀ (i : I) (x y : Fin m → X), dist (F.map i x) (F.map i y) ≤ φ (dist x y)) :
    IsMultiStepMeirKeeler (F.opH (C := C)) :=
  F.isMultiStepMeirKeeler_opH_of_comparison hφ_rc
    (fun i ↦ hφ_rc.isMultiStepPhiContraction (hφ i))

/-- **Proposition 3.7**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
such that $\sup_{i \in I} \mathrm{lip}(f_i) < 1$, the operator $H_{\mathcal{F}}$ is multi-step
Meir–Keeler. -/
theorem GIFS.isMultiStepMeirKeeler_opH_of_eLipschitzConst_lt_one {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hlt : (⨆ i : I, Metric.eLipschitzConst (F.map i)) < 1) :
    IsMultiStepMeirKeeler (F.opH (C := C)) := by
  set L : ℝ≥0∞ := ⨆ i : I, Metric.eLipschitzConst (F.map i)
  have hL_top : L ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  let c : ℝ := L.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c < 1 := (ENNReal.toReal_lt_toReal hL_top ENNReal.one_ne_top).mpr hlt
  have hφ_rc : IsRightContComparisonFunction (fun t ↦ c * t) :=
    isRightContComparisonFunction_const_mul hc0 hc1
  refine F.isMultiStepMeirKeeler_opH_of_comparison hφ_rc fun i ↦ ?_
  refine isMultiStepPhiContraction_iff.mpr ⟨hφ_rc.isComparisonFunction, fun x y ↦ ?_⟩
  have hLip_i : LipschitzWith L.toNNReal (F.map i) := by
    refine Metric.eLipschitzConst_le_coe_iff.mp ?_
    rw [ENNReal.coe_toNNReal hL_top]
    exact le_iSup (fun j : I ↦ Metric.eLipschitzConst (F.map j)) i
  exact hLip_i.dist_le_mul x y

/-- **Proposition 3.8**: for every GIFS $\mathcal{F} = ((X, d), (f_i)_{i \in I})$ of order $m$
such that $I$ is finite and every $f_i$ is contractive, the operator $H_{\mathcal{F}}$ is
multi-step contractive. -/
theorem GIFS.isMultiStepContractive_opH [Finite I] {C : ℝ} [Fact (0 < C ∧ C < 1)]
    (F : GIFS I X m) (hcontr : ∀ i : I, IsMultiStepContractive (F.map i)) :
    IsMultiStepContractive (F.opH (C := C)) := by
  intro g h hgh
  have hgh_pos : 0 < dist g h := dist_pos.mpr hgh
  rcases isEmpty_or_nonempty (WeightedCodeSpace I m C) with hempΩ | hneΩ
  · exfalso
    exact hgh (funext fun r ↦ BoundedContinuousFunction.ext fun α ↦ (hempΩ.false α).elim)
  · have : CompactSpace (WeightedCodeSpace I m C) := WeightedCodeSpace.compactSpace_of_finite
    have hcont : Continuous (fun α : WeightedCodeSpace I m C ↦ dist (F.opH g α) (F.opH h α)) :=
      ((F.opH g).continuous.dist (F.opH h).continuous)
    obtain ⟨β, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    have hle_β : dist (F.opH g) (F.opH h) ≤ dist (F.opH g β) (F.opH h β) :=
      (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun α ↦ hmax (mem_univ α)
    refine hle_β.trans_lt ?_
    rw [F.opH_apply, F.opH_apply]
    set x : Fin m → X := fun r ↦ g r (β.child r)
    set y : Fin m → X := fun r ↦ h r (β.child r)
    rcases eq_or_ne x y with hxy | hxy
    · rw [hxy, dist_self]
      exact hgh_pos
    · exact (hcontr β.rootSymbol hxy).trans_le (dist_evalChild_le g h β)

end OperatorHProperties

end Papers.arxiv_1803_06933
