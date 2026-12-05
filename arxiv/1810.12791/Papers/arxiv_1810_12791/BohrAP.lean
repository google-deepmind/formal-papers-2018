module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.BohrCompatibleAP

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L^p$-Almost-Periodicity Relative to Regular Bohr Sets

Formalizes Section 6 (Lemma 6.8 `\label{lemma:LpReg}`) and Section 4, Theorem 4.7
(`\label{thm:LpBohr}`) of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for Roth's
theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Regular Bohr $\ell^p$ truncation (`normEllP_le_narrow_add_infty`)**: for a regular Bohr set $B$
  of rank $d$, $\delta \in [0, 1]$, and $\tau \le \delta^p / (12 \max(1, d))$,
  $\|F\|_{\ell^p(B)} \le \|F\|_{\ell^p(B_{1-\tau})} + \delta \|F\|_{\ell^\infty(B)} |B|^{1/p}$
  for any $F : G \to E$.
- **Relative Bohr $L^p$-almost-periodicity (`almostPeriodicity_bohr` and
  `almostPeriodicity_bohr_avg`)**: deduces $L^{2m}(B)$-almost-periodicity of $\mu_A * 1_L$ on a
  regular sub-Bohr set $T \le B_\tau$ both pointwise for $t \in T$ and averaged against $\mu_T$.

## Main declarations

- `Papers.arxiv_1810_12791.normEllP_le_narrow_add_infty`
- `Papers.arxiv_1810_12791.almostPeriodicity_bohr`
- `Papers.arxiv_1810_12791.almostPeriodicity_bohr_avg`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 6, Lemma 6.8 (`\label{lemma:LpReg}`, lines 649–657): `normEllP_le_narrow_add_infty`.
- Section 4, Theorem 4.7 (`\label{thm:LpBohr}`, lines 337–344 and 661–665):
  `almostPeriodicity_bohr`, `almostPeriodicity_bohr_avg`.

## Formalization notes

- In Theorem 4.7 (`\label{thm:LpBohr}`, line 338), the source inherits Lemma 6.6's radius bound
  without noting the standing chordal radius cap $\rho \le 2$ (from Lemma 4.2) and writes $d^2$
  instead of $\max(1, d)^2$. Here we state the radius lower bound with $\min(\tau \rho, 2)$ and
  $\max(1, d)^2 d'$, which agrees with $\tau \rho \delta \eta^{1/2} / (d^2 d')$ whenever
  $\tau \rho \le 2$ and $d \ge 1$.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Regular Bohr $\ell^p$ Truncation and Relative Bohr Almost-Periodicity -/

section BohrAlmostPeriodicity

/-- **Lemma 6.8 (`\label{lemma:LpReg}`)**: for a regular Bohr set $B$ of rank $d$,
$\delta \in [0, 1]$, $p \ge 1$, $0 \le \tau \le \delta^p / (12 \max(1, d))$, and any
normed-group valued function $F : G \to E$ (such as $F : G \to \mathbb{C}$ or
$F : G \to \mathbb{R}$),
$\|F\|_{\ell^p(B)} \le \|F\|_{\ell^p(B_{1-\tau})} +
\delta \|F\|_{\ell^\infty(B)} |B|^{1/p}$. -/
theorem normEllP_le_narrow_add_infty {G E : Type*} [AddCommGroup G] [Fintype G]
    [NormedAddCommGroup E] {B : BohrSet G} (hB : B.IsRegular) {δ τ p : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hp : 1 ≤ p) (hτ0 : 0 ≤ τ)
    (hτ_le : τ ≤ δ ^ p / (12 * max 1 (B.rk : ℝ))) (F : G → E) :
    normEllP F B.toFinset p ≤
      normEllP F (B.narrow (1 - τ)).toFinset p +
        δ * (B.toFinset.sup fun x : G ↦ (⟨‖F x‖, norm_nonneg _⟩ : NNReal) : NNReal) *
          (#B.toFinset : ℝ) ^ p⁻¹ := by
  classical
  let supB : ℝ :=
    ((B.toFinset.sup fun x : G ↦ (⟨‖F x‖, norm_nonneg _⟩ : NNReal) : NNReal) : ℝ)
  have hsupB_nn : 0 ≤ supB := NNReal.coe_nonneg _
  have happly_le_supB : ∀ x ∈ B.toFinset, ‖F x‖ ≤ supB := fun x hx ↦
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun y : G ↦ (⟨‖F y‖, norm_nonneg _⟩ : NNReal)) hx)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_ge1 : (1 : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_left 1 _
  have h12dτ_dp : τ * (12 * max 1 (B.rk : ℝ)) ≤ δ ^ p :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * max 1 (B.rk : ℝ))).mp hτ_le
  have hδp_le1 : δ ^ p ≤ 1 := Real.rpow_le_one hδ0 hδ1 hp0.le
  have h12dτ : 12 * (B.rk : ℝ) * τ ≤ 1 := by
    have h2 : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
    have h12rk_le : 12 * (B.rk : ℝ) * τ ≤ τ * (12 * max 1 (B.rk : ℝ)) := by
      rw [mul_comm τ]; gcongr
    exact h12rk_le.trans (h12dτ_dp.trans hδp_le1)
  have hτ_le1 : τ ≤ 1 := by
    have h1 : τ ≤ τ * (12 * max 1 (B.rk : ℝ)) := by
      have h12d_ge : 1 ≤ 12 * max 1 (B.rk : ℝ) := by linarith
      exact le_mul_of_one_le_right hτ0 h12d_ge
    exact h1.trans (h12dτ_dp.trans hδp_le1)
  have hsub : (B.narrow (1 - τ)).toFinset ⊆ B.toFinset :=
    BohrSet.toFinset_mono (B.narrow_le_self (by linarith))
  have hsplit : ∑ x ∈ B.toFinset, ‖F x‖ ^ p =
      (∑ x ∈ (B.narrow (1 - τ)).toFinset, ‖F x‖ ^ p) +
        ∑ x ∈ B.toFinset \ (B.narrow (1 - τ)).toFinset, ‖F x‖ ^ p :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hsdiff_card : (#(B.toFinset \ (B.narrow (1 - τ)).toFinset) : ℝ) ≤
      δ ^ p * (#B.toFinset : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hreg := hB.card_narrow_one_sub_ge hτ0 h12dτ
    have h2 : (B.rk : ℝ) ≤ max 1 (B.rk : ℝ) := le_max_right 1 _
    have h12rk : 12 * (B.rk : ℝ) * τ ≤ δ ^ p := by
      calc 12 * (B.rk : ℝ) * τ ≤ τ * (12 * max 1 (B.rk : ℝ)) := by rw [mul_comm τ]; gcongr
        _ ≤ δ ^ p := h12dτ_dp
    have hmul : 12 * (B.rk : ℝ) * τ * (#B.toFinset : ℝ) ≤ δ ^ p * (#B.toFinset : ℝ) :=
      mul_le_mul_of_nonneg_right h12rk (Nat.cast_nonneg _)
    linarith
  have hrem_le : ∑ x ∈ B.toFinset \ (B.narrow (1 - τ)).toFinset, ‖F x‖ ^ p ≤
      (δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p := by
    have hcard_mul : ∑ x ∈ B.toFinset \ (B.narrow (1 - τ)).toFinset, ‖F x‖ ^ p ≤
        (#(B.toFinset \ (B.narrow (1 - τ)).toFinset) : ℝ) * supB ^ p := by
      calc ∑ x ∈ B.toFinset \ (B.narrow (1 - τ)).toFinset, ‖F x‖ ^ p
          ≤ ∑ _x ∈ B.toFinset \ (B.narrow (1 - τ)).toFinset, supB ^ p :=
            Finset.sum_le_sum fun x hx ↦
              Real.rpow_le_rpow (norm_nonneg _)
                (happly_le_supB x (Finset.sdiff_subset hx)) hp0.le
        _ = (#(B.toFinset \ (B.narrow (1 - τ)).toFinset) : ℝ) * supB ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hrhs_eq : (δ ^ p * (#B.toFinset : ℝ)) * supB ^ p =
        (δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p := by
      have hB_nn : (0 : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_nonneg _
      rw [Real.mul_rpow (mul_nonneg hδ0 hsupB_nn) (Real.rpow_nonneg hB_nn _),
        Real.mul_rpow hδ0 hsupB_nn, ← Real.rpow_mul hB_nn, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      ring
    exact hcard_mul.trans ((mul_le_mul_of_nonneg_right hsdiff_card
      (Real.rpow_nonneg hsupB_nn _)).trans_eq hrhs_eq)
  have hpow_le : normEllP F B.toFinset p ^ p ≤
      normEllP F (B.narrow (1 - τ)).toFinset p ^ p +
        (δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p := by
    rw [normEllP_rpow F B.toFinset hp0, normEllP_rpow F (B.narrow (1 - τ)).toFinset hp0, hsplit]
    exact add_le_add le_rfl hrem_le
  have hB_rpow_nn : 0 ≤ (#B.toFinset : ℝ) ^ p⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hδF_nn : 0 ≤ δ * supB * (#B.toFinset : ℝ) ^ p⁻¹ :=
    mul_nonneg (mul_nonneg hδ0 hsupB_nn) hB_rpow_nn
  have hp_inv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hp_inv_le1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hrpow : normEllP F B.toFinset p ≤
      (normEllP F (B.narrow (1 - τ)).toFinset p ^ p +
        (δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p) ^ p⁻¹ := by
    have hnorm_nn := normEllP_nonneg F B.toFinset p
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnorm_nn p) hpow_le hp_inv_nn
    rwa [← Real.rpow_mul hnorm_nn, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hr
  have hrpow_eq1 : (normEllP F (B.narrow (1 - τ)).toFinset p ^ p) ^ p⁻¹ =
      normEllP F (B.narrow (1 - τ)).toFinset p := by
    rw [← Real.rpow_mul (normEllP_nonneg _ _ _), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  have hrpow_eq2 : ((δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p) ^ p⁻¹ =
      δ * supB * (#B.toFinset : ℝ) ^ p⁻¹ := by
    rw [← Real.rpow_mul hδF_nn, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  have hrpow_sum_le : (normEllP F (B.narrow (1 - τ)).toFinset p ^ p +
        (δ * supB * (#B.toFinset : ℝ) ^ p⁻¹) ^ p) ^ p⁻¹ ≤
      normEllP F (B.narrow (1 - τ)).toFinset p + δ * supB * (#B.toFinset : ℝ) ^ p⁻¹ := by
    have h1 := Real.rpow_add_le_add_rpow
      (Real.rpow_nonneg (normEllP_nonneg F (B.narrow (1 - τ)).toFinset p) p)
      (Real.rpow_nonneg hδF_nn p) hp_inv_nn hp_inv_le1
    rwa [hrpow_eq1, hrpow_eq2] at h1
  exact hrpow.trans hrpow_sum_le

private noncomputable def finsetCardMeasure {G : Type*} [MeasurableSpace G]
    (S : Finset G) : Measure G :=
  Measure.sum fun x : S ↦ Measure.dirac x.1

private instance isFiniteMeasure_finsetCardMeasure {G : Type*} [MeasurableSpace G]
    (S : Finset G) : IsFiniteMeasure (finsetCardMeasure S) := by
  dsimp [finsetCardMeasure]
  infer_instance

private lemma finsetCardMeasure_singleton {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] (S : Finset G) (x : G) :
    (finsetCardMeasure S {x}).toReal = indFn S x := by
  classical
  dsimp [finsetCardMeasure]
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  by_cases hx : x ∈ S
  · rw [indFn_of_mem hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro y _ hne
      have hxy : y.1 ∉ ({x} : Set G) := fun h ↦ hne (Subtype.ext h)
      rw [Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem hxy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [indFn_of_notMem hx, Finset.sum_eq_zero]
    · simp
    · intro y _
      have hxy : y.1 ∉ ({x} : Set G) := fun h ↦ hx (h ▸ y.2)
      rw [Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem hxy]

private lemma finsetCardMeasure_univ {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (S : Finset G) :
    (finsetCardMeasure S Set.univ).toReal = (#S : ℝ) := by
  have _ : Fintype G := Fintype.ofFinite G
  have hsum : finsetCardMeasure S Set.univ = ∑ x : G, finsetCardMeasure S {x} := by
    rw [← Finset.coe_univ, ← sum_measure_singleton (s := (Finset.univ : Finset G))]
  rw [hsum, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ {x})]
  simp_rw [finsetCardMeasure_singleton, sum_indFn]

private lemma normMeasLP_finsetCardMeasure_eq_normEllP {G : Type*} [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (f : G → ℝ) (S : Finset G) (p : ℝ) :
    normMeasLP f (finsetCardMeasure S) p = normEllP f S p := by
  classical
  simp only [normMeasLP_def, finsetCardMeasure_singleton, normEllP_def]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [indFn_of_mem hx]
  · intro x _ hx; simp [indFn_of_notMem hx]

private lemma addPowFinset_narrow_subset {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ r : ℕ, addPowFinset (B.narrow τ).toFinset r ⊆ (B.narrow ((r : ℝ) * τ)).toFinset
  | 0 => by
    intro x hx
    rw [addPowFinset_zero, Finset.mem_singleton] at hx
    subst hx
    exact (B.narrow _).zero_mem_toFinset
  | r + 1 => by
    classical
    intro x hx
    rw [addPowFinset_succ, Finset.mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have hmem := B.add_narrow_toFinset_subset (mul_nonneg (Nat.cast_nonneg r) hτ) hτ
      (Finset.add_mem_add (addPowFinset_narrow_subset B hτ r hu) hv)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmem

private lemma bohr_narrow_isSetInvariantPair {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (B : BohrSet G) {τ : ℝ} (hτ : 0 ≤ τ)
    {r : ℕ} (hrτ : (r : ℝ) * τ ≤ 1) :
    IsAddSetInvariantPair (addPowFinset (B.narrow τ).toFinset r : Set G)
      (finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset)
      (finsetCardMeasure B.toFinset) := by
  classical
  intro t ht X hX
  have ht' : t ∈ (B.narrow ((r : ℝ) * τ)).toFinset :=
    addPowFinset_narrow_subset B hτ r (Finset.mem_coe.mp ht)
  have hsum : ∀ (μ : Measure G) (S : Set G),
      μ S = ∑ x : G, if x ∈ S then μ {x} else 0 := by
    intro μ S
    let s : Finset G := Finset.univ.filter (· ∈ S)
    have hS_eq : S = (s : Set G) := by ext x; simp [s]
    conv_lhs => rw [hS_eq]
    rw [← sum_measure_singleton (s := s) (μ := μ), Finset.sum_filter]
  rw [addTranslateMeasure_def, Measure.comap_apply (fun x ↦ t + x) (add_right_injective t)
    (fun _ _ ↦ (Set.toFinite _).measurableSet) _ hX, hsum _ ((fun x ↦ t + x) '' X), hsum _ X]
  have hshift_sum : ∑ x : G, (if x ∈ (fun y ↦ t + y) '' X then
        finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset {x} else 0) =
      ∑ x : G, (if x ∈ X then
        finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset {t + x} else 0) := by
    refine (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun x ↦ ?_).symm
    change (if x ∈ X then
        finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset {t + x} else 0) =
      (if t + x ∈ (fun y ↦ t + y) '' X then
        finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset {t + x} else 0)
    rw [(add_right_injective t).mem_set_image]
  rw [hshift_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ X
  · simp only [hx, ↓reduceIte]
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      finsetCardMeasure_singleton, finsetCardMeasure_singleton]
    by_cases htx : t + x ∈ (B.narrow (1 - (r : ℝ) * τ)).toFinset
    · have hxB : x ∈ B.toFinset := by
        have hneg_t : -t ∈ (B.narrow ((r : ℝ) * τ)).toFinset := by
          rw [← (B.narrow ((r : ℝ) * τ)).neg_toFinset]
          exact Finset.mem_neg.mpr ⟨t, ht', rfl⟩
        have hadd := B.add_narrow_toFinset_subset (by positivity : 0 ≤ (r : ℝ) * τ)
          (sub_nonneg.mpr hrτ) (Finset.add_mem_add hneg_t htx)
        have heq : -t + (t + x) = x := by abel
        have hrad : (r : ℝ) * τ + (1 - (r : ℝ) * τ) = 1 := by ring
        rw [heq, hrad, B.narrow_one] at hadd; exact hadd
      simp [indFn_of_mem htx, indFn_of_mem hxB]
    · simp [indFn_of_notMem htx, indFn_nonneg]
  · simp [hx]

private lemma almostPeriodicity_bohr_ptwise_step {G : Type*} [AddCommGroup G] [Fintype G]
    (A L : Finset G) (B : BohrSet G) (hB : B.IsRegular) (ε δ u : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2) (hu0 : 0 ≤ u)
    {m : ℕ} (hm : 1 ≤ m) (hu_le : u ≤ (δ / 2) ^ (2 * m) / (12 * max 1 (B.rk : ℝ)))
    (t : G)
    (hap_t : normEllP (fun x ↦ addConv (normMeasFn A) (indFn L) (x + t) -
        addConv (normMeasFn A) (indFn L) x) (B.narrow (1 - u)).toFinset (2 * (m : ℝ)) ≤
      ε * normEllP (fun x ↦ addConv (normMeasFn A) (indFn L) x *
          (1 - addConv (normMeasFn A) (indFn L) x)) B.toFinset (m : ℝ) ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normEllP (fun x ↦ addConv (normMeasFn A) (indFn L) x *
          (1 - addConv (normMeasFn A) (indFn L) x)) B.toFinset 1 ^ (1 / (2 * (m : ℝ))) +
        (δ / 2) * (#(B.narrow (1 - u)).toFinset : ℝ) ^ (1 / (2 * (m : ℝ)))) :
    let g : G → ℝ := addConv (normMeasFn A) (indFn L)
    let f : G → ℝ := fun x ↦ g x * (1 - g x)
    normLP (fun x ↦ g (x + t) - g x) B.toFinset (2 * m) ≤
      ε * normLP f B.toFinset m ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ := by
  classical
  dsimp only
  let g : G → ℝ := addConv (normMeasFn A) (indFn L)
  let f : G → ℝ := fun x ↦ g x * (1 - g x)
  let F : G → ℝ := fun x ↦ g (x + t) - g x
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have hF_sup : finSupNorm F ≤ 1 := by
    refine finSupNorm_le F zero_le_one fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hg0_1 : 0 ≤ g x := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg L) x
    have hg1_1 : g x ≤ 1 := addConv_normMeasFn_le_one A L x
    have hg0_2 : 0 ≤ g (x + t) := addConv_nonneg (normMeasFn_nonneg A) (indFn_nonneg L) (x + t)
    have hg1_2 : g (x + t) ≤ 1 := addConv_normMeasFn_le_one A L (x + t)
    exact ⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩
  have hu_rpow : u ≤ (δ / 2) ^ (2 * (m : ℝ)) / (12 * max 1 (B.rk : ℝ)) := by
    have heq : (δ / 2) ^ (2 * (m : ℝ)) = (δ / 2) ^ (2 * m) := by
      rw [← Real.rpow_natCast (δ / 2) (2 * m)]
      congr 1; push_cast; rfl
    rwa [heq]
  have hreg_trunc := normEllP_le_narrow_add_infty hB (by positivity : (0 : ℝ) ≤ δ / 2)
    (by linarith : δ / 2 ≤ 1) h2m1 hu0 hu_rpow F
  have hν_card_le : (#(B.narrow (1 - u)).toFinset : ℝ) ≤ (#B.toFinset : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card
      (BohrSet.toFinset_mono (B' := B.narrow (1 - u)) (B := B) (B.narrow_le_self (by linarith))))
  have hν_rpow_le : (#(B.narrow (1 - u)).toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) ≤
      (#B.toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hν_card_le (by positivity)
  have hF_supB :
      ((B.toFinset.sup fun x : G ↦ (⟨‖F x‖, norm_nonneg _⟩ : NNReal) : NNReal) : ℝ) ≤
        finSupNorm F := by
    rw [← NNReal.coe_mk (finSupNorm F) (finSupNorm_nonneg F), NNReal.coe_le_coe]
    exact Finset.sup_le fun x _ ↦ NNReal.coe_le_coe.mp (norm_apply_le_finSupNorm F x)
  have h1 : (δ / 2) *
        (B.toFinset.sup fun x : G ↦ (⟨‖F x‖, norm_nonneg _⟩ : NNReal) : NNReal) *
        (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ ≤
      (δ / 2) * (#B.toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) := by
    rw [one_div]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hF_supB.trans hF_sup))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 : (δ / 2) * (#(B.narrow (1 - u)).toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) ≤
      (δ / 2) * (#B.toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left hν_rpow_le (by positivity)
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  have hcomb : normEllP F B.toFinset (2 * (m : ℝ)) ≤
      (ε * normEllP f B.toFinset (m : ℝ) ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normEllP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) +
        (δ / 2) * (#B.toFinset : ℝ) ^ (1 / (2 * (m : ℝ)))) +
      (δ / 2) * (#B.toFinset : ℝ) ^ (1 / (2 * (m : ℝ))) :=
    hreg_trunc.trans (add_le_add (hap_t.trans (add_le_add le_rfl h2)) h1)
  have hB_rpow_pos : (0 : ℝ) < (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ :=
    Real.rpow_pos_of_pos hBpos _
  have h_ell_lp : normEllP F B.toFinset (2 * (m : ℝ)) =
      normLP F B.toFinset (2 * m) * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ := by
    rw [← h2m_cast, normEllP_eq_normLP_mul_card_rpow F B.toFinset (by positivity)]
  have hf_m_eq : normEllP f B.toFinset (m : ℝ) ^ (1 / 2 : ℝ) =
      normLP f B.toFinset (m : ℝ) ^ (1 / 2 : ℝ) * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ := by
    rw [normEllP_eq_normLP_mul_card_rpow f B.toFinset (by positivity : (0 : ℝ) < (m : ℝ)),
      Real.mul_rpow (normLP_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2; ring
  have hf_1_eq : normEllP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) =
      normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ := by
    rw [normEllP_eq_normLP_mul_card_rpow f B.toFinset zero_lt_one,
      Real.mul_rpow (normLP_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2; ring
  rw [h_ell_lp, hf_m_eq, hf_1_eq] at hcomb
  simp only [one_div] at hcomb
  have hfact : ε * (normLP f B.toFinset (m : ℝ) ^ (2 : ℝ)⁻¹ * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹) +
      ε ^ (2 - (m : ℝ)⁻¹) *
        (normLP f B.toFinset 1 ^ (2 * (m : ℝ))⁻¹ * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹) +
      δ / 2 * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ +
      δ / 2 * (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ =
      (ε * normLP f B.toFinset (m : ℝ) ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ) *
        (#B.toFinset : ℝ) ^ (2 * (m : ℝ))⁻¹ := by
    simp only [one_div]; ring
  rw [hfact] at hcomb
  exact le_of_mul_le_mul_right hcomb hB_rpow_pos

/-- **Theorem 4.7 (`\label{thm:LpBohr}`)**: $L^{2m}$-almost-periodicity relative to a regular Bohr
set. Let $m \ge 1$, $\varepsilon, \delta \in (0, 1)$, let $A, L$ be nonempty subsets of a finite
abelian group $G$ with $\eta = |A|/|L| \le 1$, let $B$ be a regular Bohr set of rank $d$ and
radius $\rho > 0$, and let $S \subseteq B_\tau$ be nonempty with $|A + S| \le K |A|$, where
$B_\tau$ is regular and $0 < \tau \le c_\tau \delta^{2m} / (\max(1, d) \log(2 / (\delta \eta)))$.
Then there is a regular sub-Bohr set $T \le B_\tau$ of rank $\le d + d'$ and radius
$\ge c_r \min(\tau \rho, 2) \delta \eta^{1/2} / (\max(1, d)^2 d')$, where
$d' \le C_d \bigl(m \varepsilon^{-2} \log^2(2 / (\delta \eta)) \log(2 K) +
\log(2 / \mu_{B_\tau}(S))\bigr)$, such that for every $t \in T$,
$\|\mu_A * 1_L(\cdot + t) - \mu_A * 1_L\|_{L^{2m}(B)} \le
\varepsilon \|f\|_{L^m(B)}^{1/2} + \varepsilon^{2 - 1/m} \|f\|_{L^1(B)}^{1/(2m)} + \delta$
with $f = (\mu_A * 1_L)(1 - \mu_A * 1_L)$. -/
theorem almostPeriodicity_bohr :
    ∃ c_τ > (0 : ℝ), ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G]
        {A L S : Finset G} (hA : A.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
        (hη1 : (#A : ℝ) / (#L : ℝ) ≤ 1)
        {B : BohrSet G}, B.IsRegular → 0 < B.radius →
        ∀ {ε δ τ : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 → 0 < τ →
        (B.narrow τ).IsRegular → S ⊆ (B.narrow τ).toFinset →
        ∀ {m : ℕ}, 1 ≤ m →
        let η : ℝ := (#A : ℝ) / (#L : ℝ)
        τ ≤ c_τ * (δ / 2) ^ (2 * m) / (max 1 (B.rk : ℝ) * Real.log (2 / (δ * η))) →
        ∀ {K : ℝ}, (by classical exact (#(A + S) : ℝ) ≤ K * (#A : ℝ)) →
        let d' : ℝ := C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
          Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)))
        let g : G → ℝ := addConv (normMeasFn A) (indFn L)
        let f : G → ℝ := fun x ↦ g x * (1 - g x)
        ∃ T : BohrSet G,
          T ≤ B.narrow τ ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B.rk : ℝ) + d' ∧
          c_r * min (τ * B.radius) 2 * δ * Real.sqrt η /
            ((max 1 (B.rk : ℝ)) ^ 2 * d') ≤ T.radius ∧
          ∀ t ∈ T.toFinset,
            normLP (fun x ↦ g (x + t) - g x) B.toFinset (2 * m) ≤
              ε * normLP f B.toFinset m ^ (1 / 2 : ℝ) +
                ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ := by
  obtain ⟨C₀, hC₀, C_d, hC_d, c_r, hc_r, hbc⟩ := almostPeriodicity_bohrCompatible
  let R₀ : ℕ := max 1 ⌈C₀⌉₊
  refine ⟨1 / (48 * (R₀ : ℝ)), by positivity,
    4 * C_d, by positivity, c_r / 2, by positivity, ?_⟩
  intro G _ _ A L S hA hL hS hη1 B hB hρ ε δ τ hε hδ hτ hBτ hSB m hm η hτ_le K hK d' g f
  classical
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hLpos : (0 : ℝ) < (#L : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hηpos : 0 < η := div_pos hApos hLpos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have hδ2_mem : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hδη_le1 : δ * η ≤ 1 := by nlinarith
  have hlog_δη : 1 / 2 ≤ Real.log (2 / (δ * η)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by linarith)))
  have hlog_δ2η : Real.log (2 / ((δ / 2) * η)) ≤ 2 * Real.log (2 / (δ * η)) := by
    have heq : 2 / ((δ / 2) * η) = 2 * (2 / (δ * η)) := by field_simp
    rw [heq, Real.log_mul two_ne_zero (by positivity)]
    have hlog2 : Real.log 2 ≤ Real.log (2 / (δ * η)) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by linarith))
    linarith
  have hlog_δ2η_ge : 1 / 2 ≤ Real.log (2 / ((δ / 2) * η)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by nlinarith)))
  let r : ℕ := R₀ * max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊
  have hr_ge : C₀ * Real.log (2 / ((δ / 2) * η)) ≤ (r : ℝ) := by
    have hR₀ : C₀ ≤ (R₀ : ℝ) :=
      (Nat.le_ceil C₀).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hlog_le : Real.log (2 / ((δ / 2) * η)) ≤
        ((max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hr_cast : (r : ℝ) = (R₀ : ℝ) * ((max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℕ) : ℝ) := by
      simp [r]
    rw [hr_cast]
    exact mul_le_mul hR₀ hlog_le (by positivity) (by positivity)
  have hr_le_prod : (r : ℝ) ≤ 4 * (R₀ : ℝ) * Real.log (2 / (δ * η)) := by
    have hlog_pos : 0 < Real.log (2 / ((δ / 2) * η)) := by linarith
    have hceil_lt : (⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℝ) < Real.log (2 / ((δ / 2) * η)) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    have hmax_le : ((max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℕ) : ℝ) ≤
        2 * Real.log (2 / ((δ / 2) * η)) := by
      have hmax_eq : ((max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℕ) : ℝ) =
          max (1 : ℝ) (⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℝ) := by push_cast; rfl
      rw [hmax_eq, max_le_iff]
      refine ⟨by linarith [hlog_δ2η_ge], ?_⟩
      by_cases h1 : Real.log (2 / ((δ / 2) * η)) ≤ 1
      · have hceil1 : ⌈Real.log (2 / ((δ / 2) * η))⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h1)
        have hceil1_r : (⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hceil1
        linarith [hlog_δ2η_ge]
      · push Not at h1
        linarith [hceil_lt]
    have hr_cast : (r : ℝ) = (R₀ : ℝ) * ((max 1 ⌈Real.log (2 / ((δ / 2) * η))⌉₊ : ℕ) : ℝ) := by
      simp [r]
    rw [hr_cast]
    nlinarith [show (0 : ℝ) < (R₀ : ℝ) by positivity]
  have hτ_r_bound : (r : ℝ) * τ ≤ (δ / 2) ^ (2 * m) / (12 * max 1 (B.rk : ℝ)) := by
    have hτ_num : τ * (max 1 (B.rk : ℝ) * Real.log (2 / (δ * η))) ≤
        (1 / (48 * (R₀ : ℝ))) * (δ / 2) ^ (2 * m) :=
      (le_div_iff₀ (by positivity)).mp hτ_le
    have hr_pos : 0 < Real.log (2 / (δ * η)) := by linarith
    have hR₀_pos : (R₀ : ℝ) ≠ 0 := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc (r : ℝ) * τ * (12 * max 1 (B.rk : ℝ))
        ≤ (4 * (R₀ : ℝ) * Real.log (2 / (δ * η))) * τ * (12 * max 1 (B.rk : ℝ)) := by
          gcongr
      _ = 48 * (R₀ : ℝ) * (τ * (max 1 (B.rk : ℝ) * Real.log (2 / (δ * η)))) := by ring
      _ ≤ 48 * (R₀ : ℝ) * ((1 / (48 * (R₀ : ℝ))) * (δ / 2) ^ (2 * m)) := by gcongr
      _ = (δ / 2) ^ (2 * m) := by field_simp [hR₀_pos]
  have hrτ_le1 : (r : ℝ) * τ ≤ 1 := by
    have h1 : (δ / 2) ^ (2 * m) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : (1 : ℝ) ≤ 12 * max 1 (B.rk : ℝ) := by
      have := le_max_left (1 : ℝ) (B.rk : ℝ); linarith
    exact hτ_r_bound.trans ((div_le_one (by positivity)).mpr (by linarith))
  let ν := finsetCardMeasure (B.narrow (1 - (r : ℝ) * τ)).toFinset
  let μ := finsetCardMeasure B.toFinset
  have hinv := bohr_narrow_isSetInvariantPair B hτ.le hrτ_le1
  have hBτ_rad : 0 < (B.narrow τ).radius := by
    rw [B.narrow_radius_of_nonneg hτ.le]; positivity
  obtain ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_ap⟩ := hbc hA hL hS hη1 hBτ hBτ_rad
    hSB hm ⟨hε0, hε1⟩ hδ2_mem hr_ge hinv hK
  have hK1 : 1 ≤ K := by
    obtain ⟨s, hs⟩ := hS
    have hsub : A.image (· + s) ⊆ A + S := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact Finset.add_mem_add ha hs
    have hle : (#A : ℝ) ≤ K * (#A : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_image_of_injective A (add_left_injective s)) ▸
        Finset.card_le_card hsub)).trans hK
    nlinarith
  have hSB_card : (#S : ℝ) ≤ (#(B.narrow τ).toFinset : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hSB)
  have hlog_BS_pos : 0 < Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)) :=
    Real.log_pos ((one_lt_div hSpos).mpr (by linarith))
  have hlog_2K : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hd'_inner_le : C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / ((δ / 2) * η)) ^ 2 *
        Real.log (2 * K) + Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ))) ≤ d' := by
    have hsq : Real.log (2 / ((δ / 2) * η)) ^ 2 ≤ 4 * Real.log (2 / (δ * η)) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 / ((δ / 2) * η)) := by linarith [hlog_δ2η_ge]
      calc Real.log (2 / ((δ / 2) * η)) ^ 2
          ≤ (2 * Real.log (2 / (δ * η))) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_δ2η 2
        _ = 4 * Real.log (2 / (δ * η)) ^ 2 := by ring
    dsimp [d']
    have hterm1 : (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / ((δ / 2) * η)) ^ 2 * Real.log (2 * K) ≤
        4 * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K)) := by
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlog_2K
      linarith
    have h1 : (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / ((δ / 2) * η)) ^ 2 * Real.log (2 * K) +
          Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)) ≤
        4 * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
          Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ))) := by
      linarith [hlog_BS_pos]
    calc C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / ((δ / 2) * η)) ^ 2 * Real.log (2 * K) +
            Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)))
        ≤ C_d * (4 * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
            Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 hC_d.le
      _ = 4 * C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
            Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ))) := by ring
  refine ⟨T, hT_le, hT_reg, hT_rad, ?_, ?_, ?_⟩
  · rw [BohrSet.narrow_rk] at hT_rk; linarith
  · rw [BohrSet.narrow_rk, B.narrow_radius_of_nonneg hτ.le] at hT_rad_ge
    have hd'_pos : 0 < d' := by dsimp [d']; positivity
    have hinner_pos : 0 < C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / ((δ / 2) * η)) ^ 2 *
        Real.log (2 * K) + Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ))) := by
      positivity
    refine le_trans ?_ hT_rad_ge
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    have hnum_nn : 0 ≤ c_r / 2 * min (τ * B.radius) 2 * δ * Real.sqrt η := by
      have hmin : 0 ≤ min (τ * B.radius) 2 := le_min (by positivity) zero_le_two
      positivity
    have hden_le : (max 1 (B.rk : ℝ)) ^ 2 * (C_d * ((m : ℝ) * ε⁻¹ ^ 2 *
        Real.log (2 / ((δ / 2) * η)) ^ 2 * Real.log (2 * K) +
        Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)))) ≤
        (max 1 (B.rk : ℝ)) ^ 2 * d' := by gcongr
    have hnum_eq : c_r * min (τ * B.radius) 2 * (δ / 2) * Real.sqrt η =
        c_r / 2 * min (τ * B.radius) 2 * δ * Real.sqrt η := by ring
    rw [hnum_eq]
    exact mul_le_mul_of_nonneg_left hden_le hnum_nn
  · intro t ht
    have hap_t := hT_ap t ht
    rw [normMeasLP_finsetCardMeasure_eq_normEllP, normMeasLP_finsetCardMeasure_eq_normEllP,
      normMeasLP_finsetCardMeasure_eq_normEllP, finsetCardMeasure_univ] at hap_t
    have hnorm_cast : normLP (fun x ↦ g (x + t) - g x) B.toFinset (2 * m) =
        normLP (fun x ↦ g (x + t) - g x) B.toFinset (2 * m) := rfl
    exact almostPeriodicity_bohr_ptwise_step A L B hB ε δ ((r : ℝ) * τ) hδ0.le
      (hδ1.le.trans (by norm_num)) (by positivity) hm hτ_r_bound t hap_t

/-- Averaged version of **Theorem 4.7** (`\label{thm:LpBohr}`, "In particular" display, line 343):
under the hypotheses of `almostPeriodicity_bohr`, the regular sub-Bohr set $T \le B_\tau$ satisfies
$\|\mu_A * 1_L * \mu_T - \mu_A * 1_L\|_{L^{2m}(B)} \le
\varepsilon \|f\|_{L^m(B)}^{1/2} + \varepsilon^{2 - 1/m} \|f\|_{L^1(B)}^{1/(2m)} + \delta$. -/
theorem almostPeriodicity_bohr_avg :
    ∃ c_τ > (0 : ℝ), ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G]
        {A L S : Finset G} (hA : A.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
        (hη1 : (#A : ℝ) / (#L : ℝ) ≤ 1)
        {B : BohrSet G}, B.IsRegular → 0 < B.radius →
        ∀ {ε δ τ : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 → 0 < τ →
        (B.narrow τ).IsRegular → S ⊆ (B.narrow τ).toFinset →
        ∀ {m : ℕ}, 1 ≤ m →
        let η : ℝ := (#A : ℝ) / (#L : ℝ)
        τ ≤ c_τ * (δ / 2) ^ (2 * m) / (max 1 (B.rk : ℝ) * Real.log (2 / (δ * η))) →
        ∀ {K : ℝ}, (by classical exact (#(A + S) : ℝ) ≤ K * (#A : ℝ)) →
        let d' : ℝ := C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
          Real.log (2 * (#(B.narrow τ).toFinset : ℝ) / (#S : ℝ)))
        let g : G → ℝ := addConv (normMeasFn A) (indFn L)
        let f : G → ℝ := fun x ↦ g x * (1 - g x)
        ∃ T : BohrSet G,
          T ≤ B.narrow τ ∧ T.IsRegular ∧ 0 < T.radius ∧
          (T.rk : ℝ) ≤ (B.rk : ℝ) + d' ∧
          c_r * min (τ * B.radius) 2 * δ * Real.sqrt η /
            ((max 1 (B.rk : ℝ)) ^ 2 * d') ≤ T.radius ∧
          normLP (addConv g (normMeasFn T.toFinset) - g) B.toFinset (2 * m) ≤
            ε * normLP f B.toFinset m ^ (1 / 2 : ℝ) +
              ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ := by
  obtain ⟨c_τ, hc_τ, C_d, hC_d, c_r, hc_r, hpt⟩ := almostPeriodicity_bohr
  refine ⟨c_τ, hc_τ, C_d, hC_d, c_r, hc_r, ?_⟩
  intro G _ _ A L S hA hL hS hη1 B hB hρ ε δ τ hε hδ hτ hBτ hSB m hm η hτ_le K hK d' g f
  classical
  obtain ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, hT_pt⟩ :=
    hpt hA hL hS hη1 hB hρ hε hδ hτ hBτ hSB hm hτ_le hK
  refine ⟨T, hT_le, hT_reg, hT_rad, hT_rk, hT_rad_ge, ?_⟩
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
    linarith
  have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (#T.toFinset : ℝ) := Nat.cast_pos.mpr T.card_toFinset_pos
  have hdiff_eq : addConv g (normMeasFn T.toFinset) - g =
      ∑ t ∈ T.toFinset, fun x : G ↦ (#T.toFinset : ℝ)⁻¹ * (g (x + t) - g x) := by
    ext x
    simp only [Pi.sub_apply, Finset.sum_apply, addConv_def, normMeasFn_def, div_eq_inv_mul]
    have hshift : ∑ y : G, g y * ((#T.toFinset : ℝ)⁻¹ * indFn T.toFinset (x - y)) =
        ∑ t ∈ T.toFinset, (#T.toFinset : ℝ)⁻¹ * g (x + t) := by
      have heq : ∑ y : G, g y * ((#T.toFinset : ℝ)⁻¹ * indFn T.toFinset (x - y)) =
          ∑ t ∈ T.toFinset, (#T.toFinset : ℝ)⁻¹ * g (x - t) := by
        calc ∑ y : G, g y * ((#T.toFinset : ℝ)⁻¹ * indFn T.toFinset (x - y))
            = ∑ t : G, g (x - t) * ((#T.toFinset : ℝ)⁻¹ * indFn T.toFinset t) := by
              refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
              simp only [Equiv.subLeft_apply, sub_sub_cancel]
          _ = ∑ t ∈ T.toFinset, (#T.toFinset : ℝ)⁻¹ * g (x - t) := by
              rw [← Finset.sum_subset (Finset.subset_univ T.toFinset)]
              · refine Finset.sum_congr rfl fun t ht ↦ ?_
                simp only [indFn_of_mem ht]; ring
              · intro t _ ht; simp [indFn_of_notMem ht]
      rw [heq]
      refine Finset.sum_bij (fun t _ ↦ -t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ neg_injective h)
        (fun t ht ↦ ⟨-t, ?_, neg_neg t⟩) (fun t _ ↦ by rw [sub_eq_add_neg])
      · rw [← T.neg_toFinset]; exact Finset.mem_neg.mpr ⟨t, ht, rfl⟩
      · rw [← T.neg_toFinset]; exact Finset.mem_neg.mpr ⟨t, ht, rfl⟩
    have hg_avg : g x = ∑ _t ∈ T.toFinset, (#T.toFinset : ℝ)⁻¹ * g x := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]
    conv_lhs => rw [hshift, hg_avg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have htri : ∀ (s : Finset G) (F : G → G → ℝ),
      normLP (∑ t ∈ s, F t) B.toFinset (2 * m) ≤ ∑ t ∈ s, normLP (F t) B.toFinset (2 * m) := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, normLP_def, Pi.zero_apply, norm_zero,
        Real.zero_rpow h2m0.ne', Finset.expect_const_zero]
      rw [Real.zero_rpow (inv_ne_zero h2m0.ne')]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (normLP_add_le _ _ B.toFinset h2m1).trans (add_le_add le_rfl ih)
  have hscale : ∀ (c : ℝ) (hc : 0 ≤ c) (u : G → ℝ),
      normLP (fun x ↦ c * u x) B.toFinset (2 * m) = c * normLP u B.toFinset (2 * m) := by
    intro c hc u
    simp only [normLP_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      Real.mul_rpow hc (abs_nonneg _), ← Finset.mul_expect,
      Real.mul_rpow (Real.rpow_nonneg hc _)
        (Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hc, mul_inv_cancel₀ h2m0.ne', Real.rpow_one]
  rw [hdiff_eq]
  refine (htri T.toFinset _).trans ?_
  calc ∑ t ∈ T.toFinset,
          normLP (fun x ↦ (#T.toFinset : ℝ)⁻¹ * (g (x + t) - g x)) B.toFinset (2 * m)
      ≤ ∑ _t ∈ T.toFinset, (#T.toFinset : ℝ)⁻¹ *
          (ε * normLP f B.toFinset m ^ (1 / 2 : ℝ) +
            ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [hscale _ (by positivity)]
        exact mul_le_mul_of_nonneg_left (hT_pt t ht) (by positivity)
    _ = ε * normLP f B.toFinset m ^ (1 / 2 : ℝ) +
          ε ^ (2 - 1 / (m : ℝ)) * normLP f B.toFinset 1 ^ (1 / (2 * (m : ℝ))) + δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]

end BohrAlmostPeriodicity

end Papers.arxiv_1810_12791
