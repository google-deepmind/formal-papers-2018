module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parinaz Farajiparvar, Ahmad Beirami,
   Matthew Nokleby, "Information Bottleneck Methods for Distributed Learning", arXiv:1810.11499
   (v1), https://arxiv.org/abs/1810.11499. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11499.BatchDiscreteIB

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Histogram Cardinality, Carathéodory Sufficiency, and Sample-Size Monotonicity

Formalization of empirical histogram cardinality bounds, Carathéodory feature-alphabet reduction,
counterexample to `min{|Θ|, k^{|X|-1}}`, and sample-size monotonicity (`problem_setting.tex`,
`results_batch.tex`, Section III.A) of Farajiparvar, Beirami, and Nokleby, *Information Bottleneck
Methods for Distributed Learning* (`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Histogram cardinality bounds and counterexample**: `card_sym_eq_choose_hist`, `card_sym_bool`,
  `card_sym_le_pow_succ`, `exists_counterexample_card_sym_gt_pow`.
- **Carathéodory cardinality sufficiency**: `exists_histogram_encoder_card_sym_ibLagrangian_le`,
  `exists_histogram_encoder_card_sym_succ_rate_distortion`,
  `exists_direct_encoder_card_param_succ_rate_distortion`,
  `exists_counterexample_card_two_insufficient_for_min_distortion`.
- **Sample-size monotonicity**: `sampleCondEntropy_succ_le`, `batchDistortionRate_succ_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

section PrivateHelpers

variable {A B : Type*}

private def condPMFSndBD (q : PMF (A × B)) (fallback : PMF A) (b : B) : PMF A := by
  classical
  exact if hb : q.map Prod.snd b = 0 then fallback else (q.fiberCond Prod.snd b hb).map Prod.fst

private lemma condPMFSndBD_apply (q : PMF (A × B)) (fallback : PMF A) (b : B) (a : A) :
    condPMFSndBD q fallback b a =
      if q.map Prod.snd b = 0 then fallback a else q (a, b) / q.map Prod.snd b := by
  classical
  dsimp only [condPMFSndBD]; split_ifs with hb
  · rfl
  · rw [PMF.map_apply, tsum_eq_single (a, b)]
    · simp [PMF.fiberCond_apply, div_eq_mul_inv]
    · rintro ⟨a', b'⟩ hne; by_cases ha : a = a'
      · subst ha; simp [PMF.fiberCond_apply, show b' ≠ b from fun h ↦ hne (Prod.ext rfl h)]
      · simp [ha]

private lemma toReal_joint_eq_mul_condPMFSndBD (q : PMF (A × B)) (fallback : PMF A) (a : A)
    (b : B) :
    (q (a, b)).toReal = (q.map Prod.snd b).toReal * (condPMFSndBD q fallback b a).toReal := by
  classical
  by_cases hb : q.map Prod.snd b = 0
  · have hle : q (a, b) ≤ q.map Prod.snd b := by
      rw [PMF.map_apply]
      exact le_trans (by simp) (le_tsum (fun z : A × B ↦ if b = z.2 then q z else 0) (a, b))
    rw [le_antisymm (hle.trans hb.le) zero_le, hb, ENNReal.toReal_zero, zero_mul]
  · rw [condPMFSndBD_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hb h), ENNReal.toReal_div,
      mul_div_cancel₀ _ (ENNReal.toReal_pos hb ((q.map Prod.snd).apply_ne_top b)).ne']

private lemma channelMutualInfoNat_eq_input_sub_condPMFSndBD {U V : Type*} [Fintype U] [Fintype V]
    (p : PMF U) (W : DiscreteChannel U V) :
    channelMutualInfoNat p W = pmfShannonEntropyReal p -
      ∑ v : V, (channelOutputPMF p W v).toReal *
        pmfShannonEntropyReal (condPMFSndBD (channelJointPMF p W) p v) := by
  rw [channelMutualInfoNat_eq_input_sub_posterior]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : channelOutputPMF p W v = 0
  · simp [hv]
  · simp only [hv, ↓reduceDIte]; congr 2; dsimp only [condPMFSndBD]
    split_ifs with hb
    · exact False.elim (hv (by rwa [← map_snd_channelJointPMF]))
    · rfl

end PrivateHelpers

section CardinalityAndMonotonicity

variable {Θ X T : Type*}

/-- Exact empirical histogram cardinality (`Sym.card_sym_eq_choose`):
`|Sym X k| = Nat.choose (|X| + k - 1) k`. -/
theorem card_sym_eq_choose_hist [Fintype X] (k : ℕ) [Fintype (Sym X k)] :
    Fintype.card (Sym X k) = (Fintype.card X + k - 1).choose k :=
  Sym.card_sym_eq_choose k

/-- Exact Bernoulli histogram cardinality (`results_batch.tex:51`): `|Sym Bool k| = k + 1`. -/
theorem card_sym_bool (k : ℕ) : Fintype.card (Sym Bool k) = k + 1 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_bool]
  rw [show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]

/-- Sharp polynomial upper bound on histogram cardinality: for nonempty finite `X`,
`|Sym X k| ≤ (k + 1) ^ (|X| - 1)`. -/
theorem card_sym_le_pow_succ [Fintype X] [Nonempty X] (k : ℕ) [Fintype (Sym X k)] :
    Fintype.card (Sym X k) ≤ (k + 1) ^ (Fintype.card X - 1) := by
  rw [Sym.card_sym_eq_choose]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := X))
  rw [hm, show m + 1 - 1 = m by omega, show m + 1 + k - 1 = k + m by omega, Nat.choose_symm_add]
  clear hm; induction m with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * (k + (n + 1)).choose (n + 1) = (k + n + 1) * (k + n).choose n := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_comm] using
        (Nat.add_one_mul_choose_eq (k + n) n).symm
    exact Nat.le_of_mul_le_mul_left (calc
      (n + 1) * (k + (n + 1)).choose (n + 1) = (k + n + 1) * (k + n).choose n := hmul
      _ ≤ ((n + 1) * (k + 1)) * (k + 1) ^ n := Nat.mul_le_mul (by nlinarith) ih
      _ = (n + 1) * (k + 1) ^ (n + 1) := by rw [pow_succ', mul_assoc]) (Nat.succ_pos n)

/-- **Counterexample to the Unshifted Polynomial Bound (`results_batch.tex:41`)**: for `X = Bool`
and every `k : ℕ`, `k ^ (|X| - 1) = k < k + 1 = |Sym Bool k|`. -/
theorem exists_counterexample_card_sym_gt_pow (k : ℕ) :
    k ^ (Fintype.card Bool - 1) < Fintype.card (Sym Bool k) := by
  rw [card_sym_bool, Fintype.card_bool]; simp

/-- Basic-feasible-solution support reduction: given a finite nonnegative combination
`∑ i, w i • v i` in a finite-dimensional real vector space `V` lying on an affine hyperplane
`ℓ (v i) = 1` and a linear cost `c`, there exists `w' ≥ 0` supported on at most `finrank ℝ V`
indices preserving `∑ i, w' i • v i = ∑ i, w i • v i` with `∑ i, w' i * c i ≤ ∑ i, w i * c i`. -/
private lemma exists_basic_feasible_reduction {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → V)
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, ℓ (v i) = 1) (c : ι → ℝ) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧
      (Finset.univ.filter fun i ↦ w' i ≠ 0).card ≤ Module.finrank ℝ V ∧
      (∑ i, w' i • v i = ∑ i, w i • v i) ∧ (∑ i, w' i * c i ≤ ∑ i, w i * c i) := by
  classical
  suffices hstep : ∀ n : ℕ, ∀ w₀ : ι → ℝ, (∀ i, 0 ≤ w₀ i) →
      (Finset.univ.filter fun i ↦ w₀ i ≠ 0).card ≤ n →
      ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧
        (Finset.univ.filter fun i ↦ w' i ≠ 0).card ≤ Module.finrank ℝ V ∧
        (∑ i, w' i • v i = ∑ i, w₀ i • v i) ∧ (∑ i, w' i * c i ≤ ∑ i, w₀ i * c i) from
    hstep (Finset.univ.filter fun i ↦ w i ≠ 0).card w hw le_rfl
  intro n; induction n with
  | zero => intro w₀ hw₀ h0; exact ⟨w₀, hw₀, h0.trans (Nat.zero_le _), rfl, le_rfl⟩
  | succ n ih =>
    intro w₀ hw₀ hcard₀
    let S := Finset.univ.filter fun i : ι ↦ w₀ i ≠ 0
    by_cases hle : S.card ≤ Module.finrank ℝ V
    · exact ⟨w₀, hw₀, hle, rfl, le_rfl⟩
    · have hgt : Module.finrank ℝ V < Fintype.card S := by rw [Fintype.card_coe]; omega
      obtain ⟨g₀, hg₀_sum, ⟨i₀, hi₀_ne⟩⟩ := Fintype.not_linearIndependent_iff.mp
        (fun hli ↦ not_lt_of_ge hli.fintype_card_le_finrank hgt)
      let g : ι → ℝ := fun i ↦ if hi : i ∈ S then g₀ ⟨i, hi⟩ else 0
      have hg_out : ∀ i ∉ S, g i = 0 := fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hi h)
      have hg_v : ∑ i, g i • v i = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
            by rw [hg_out i hi, zero_smul], ← Finset.sum_coe_sort S fun i ↦ g i • v i]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hg₀_sum
        dsimp only [g]; split_ifs with hi <;> [rfl; exact False.elim (hi i.2)]
      have hg_sum0 : ∑ i, g i = 0 := by
        have h := congr_arg ℓ hg_v; rw [map_zero, map_sum] at h; simpa [map_smul, hℓ] using h
      let sgn : ℝ := if 0 ≤ ∑ i, g i * c i then 1 else -1
      let d : ι → ℝ := fun i ↦ sgn * g i
      have hd_out : ∀ i ∉ S, d i = 0 := fun i hi ↦ by simp [d, hg_out i hi]
      have hd_v : ∑ i, d i • v i = 0 := by simp [d, mul_smul, ← Finset.smul_sum, hg_v]
      have hd_c : 0 ≤ ∑ i, d i * c i := by
        simp_rw [d, mul_assoc, ← Finset.mul_sum, sgn]; split_ifs with hc <;> linarith
      have hd_ne : d i₀.1 ≠ 0 := mul_ne_zero (by dsimp only [sgn]; split_ifs <;> norm_num)
        (by simpa [g, i₀.2] using hi₀_ne)
      have hd_pos : ∃ i ∈ S, 0 < d i := by
        by_contra hall; push Not at hall
        have hle0 : ∀ i, d i ≤ 0 := fun i ↦ if hi : i ∈ S then hall i hi else (hd_out i hi).le
        have hneg : ∑ i, (-d i) = 0 := by
          simp [Finset.sum_neg_distrib, d, ← Finset.mul_sum, hg_sum0]
        exact hd_ne (by linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          by linarith [hle0 i]).mp hneg i₀.1 (Finset.mem_univ _)])
      let P := S.filter fun i ↦ 0 < d i
      obtain ⟨j, hjP, hj_min⟩ := P.exists_min_image (fun i ↦ w₀ i / d i)
        (let ⟨i, hi, hdi⟩ := hd_pos; ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩)
      obtain ⟨hjS, hdj⟩ := Finset.mem_filter.mp hjP
      have hα_pos : 0 < w₀ j / d j :=
        div_pos (lt_of_le_of_ne (hw₀ j) (Ne.symm (Finset.mem_filter.mp hjS).2)) hdj
      let w₁ : ι → ℝ := fun i ↦ w₀ i - (w₀ j / d j) * d i
      have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i ↦ by
        dsimp only [w₁]; by_cases hiP : i ∈ P
        · linarith [(le_div_iff₀ (Finset.mem_filter.mp hiP).2).mp (hj_min i hiP)]
        · have hdi : d i ≤ 0 := if hiS : i ∈ S then
            not_lt.mp fun h ↦ hiP (Finset.mem_filter.mpr ⟨hiS, h⟩) else (hd_out i hiS).le
          linarith [hw₀ i, mul_nonpos_of_nonneg_of_nonpos hα_pos.le hdi]
      have hsub : (Finset.univ.filter fun i ↦ w₁ i ≠ 0) ⊆ S.erase j := fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        refine Finset.mem_erase.mpr ⟨fun hij ↦ hi.2 (by
          subst hij; simp [w₁, div_mul_cancel₀ _ hdj.ne']), ?_⟩
        by_contra hiS; have hw0i : w₀ i = 0 := by simpa [S] using hiS
        exact hi.2 (by simp [w₁, hw0i, hd_out i hiS])
      have hS_card : S.card ≤ n + 1 := hcard₀
      have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem hjS).le
      obtain ⟨w', hw'_nn, hw'_card, hw'_v, hw'_c⟩ := ih w₁ hw₁_nn (by omega)
      refine ⟨w', hw'_nn, hw'_card, ?_, ?_⟩
      · rw [hw'_v]; simp_rw [w₁, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
          hd_v, smul_zero, sub_zero]
      · refine hw'_c.trans ?_; simp_rw [w₁, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum]; linarith [mul_nonneg hα_pos.le hd_c]

/-- Reconstruct a discrete channel `W' : DiscreteChannel U T'` from nonnegative weights
`w' : ι → ℝ` supported on `≤ |T'|` indices and posteriors `post : ι → PMF U` with barycenter
`p : PMF U`. -/
private lemma channel_of_barycenter_weights {U ι T' : Type*} [Fintype U] [Fintype ι] [Fintype T']
    (p : PMF U) (post : ι → PMF U) (w' : ι → ℝ) (hw' : ∀ i, 0 ≤ w' i)
    (hsupp_card : (Finset.univ.filter fun i ↦ w' i ≠ 0).card ≤ Fintype.card T')
    (hbary : ∀ u : U, ∑ i : ι, w' i * (post i u).toReal = (p u).toReal) :
    ∃ W' : DiscreteChannel U T',
      channelMutualInfoNat p W' =
        pmfShannonEntropyReal p - ∑ i : ι, w' i * pmfShannonEntropyReal (post i) ∧
      ∀ φ : PMF U → ℝ,
        (∑ t' : T', (channelOutputPMF p W' t').toReal *
          φ (condPMFSndBD (channelJointPMF p W') p t')) =
        ∑ i : ι, w' i * φ (post i) := by
  classical
  let S := Finset.univ.filter fun i : ι ↦ w' i ≠ 0
  have hsum_w' : ∑ i : ι, w' i = 1 := by
    have h1 := Finset.sum_congr rfl fun u (_ : u ∈ (Finset.univ : Finset U)) ↦ hbary u
    rw [p.sum_toReal_eq_one, Finset.sum_comm] at h1
    simpa only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one] using h1
  have hS_ne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hzero : ∑ i : ι, w' i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_contra hne
      exact Finset.notMem_empty i (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    linarith
  obtain ⟨t₀⟩ :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (Finset.card_pos.mpr hS_ne) hsupp_card)
  let eS : S ↪ T' := ((Fintype.equivFin S).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Fintype.card_coe] using hsupp_card))).trans
    (Fintype.equivFin T').symm.toEmbedding
  let W' : DiscreteChannel U T' := fun u ↦
    if hu : p u = 0 then PMF.pure t₀
    else PMF.ofFintype (fun t' : T' ↦ ENNReal.ofReal
      (if ht' : ∃ i : S, eS i = t' then
        w' ht'.choose.1 * (post ht'.choose.1 u).toReal / (p u).toReal else 0)) (by
      have hp_pos : 0 < (p u).toReal := ENNReal.toReal_pos hu (p.apply_ne_top u)
      rw [← ENNReal.ofReal_sum_of_nonneg fun t' _ ↦ by
        split_ifs <;>
          [exact div_nonneg (mul_nonneg (hw' _) ENNReal.toReal_nonneg) hp_pos.le; rfl]]
      have hnum : (∑ t' : T', if ht' : ∃ i : S, eS i = t' then
          w' ht'.choose.1 * (post ht'.choose.1 u).toReal / (p u).toReal else 0) = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image eS)) fun t' _ ht' ↦ by
            simp [show ¬∃ i : S, eS i = t' by simpa using ht'],
          Finset.sum_image fun _ _ _ _ h ↦ eS.injective h]
        have h1 : ∑ i : S, (if ht' : ∃ j : S, eS j = eS i then
            w' ht'.choose.1 * (post ht'.choose.1 u).toReal / (p u).toReal else 0) =
            ∑ i : S, w' i.1 * (post i.1 u).toReal / (p u).toReal :=
          Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with ht' <;>
              [rw [eS.injective ht'.choose_spec]; exact False.elim (ht' ⟨i, rfl⟩)]
        rw [h1, ← Finset.sum_div, Finset.sum_coe_sort S fun i ↦ w' i * (post i u).toReal,
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
            rw [show w' i = 0 by simpa [S] using hi, zero_mul], hbary u, div_self hp_pos.ne']
      rw [hnum, ENNReal.ofReal_one])
  have hjoint : ∀ u : U, ∀ t' : T', (channelJointPMF p W' (u, t')).toReal =
      if ht' : ∃ i : S, eS i = t' then
        w' ht'.choose.1 * (post ht'.choose.1 u).toReal else 0 := fun u t' ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul]; by_cases hu : p u = 0
    · rw [hu, ENNReal.toReal_zero, zero_mul]; symm; split_ifs with ht'
      · have h0 := hbary u; rw [hu, ENNReal.toReal_zero] at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (hw' i) ENNReal.toReal_nonneg).mp h0 ht'.choose.1 (Finset.mem_univ _)
      · rfl
    · have hp_pos := ENNReal.toReal_pos hu (p.apply_ne_top u)
      conv_lhs => simp only [W', hu, ↓reduceDIte, PMF.ofFintype_apply]
      split_ifs with ht'
      · rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hw' _) ENNReal.toReal_nonneg)
          hp_pos.le), mul_div_cancel₀ _ hp_pos.ne']
      · simp
  have hout : ∀ t' : T', (channelOutputPMF p W' t').toReal =
      if ht' : ∃ i : S, eS i = t' then w' ht'.choose.1 else 0 := fun t' ↦ by
    rw [← map_snd_channelJointPMF p W', PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum fun u _ ↦ (channelJointPMF p W').apply_ne_top (u, t')]
    simp_rw [hjoint]; split_ifs <;> [rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]; simp]
  have hpost_eq : ∀ i : S, condPMFSndBD (channelJointPMF p W') p (eS i) = post i.1 := fun i ↦ by
    ext u; refine (ENNReal.toReal_eq_toReal_iff' ((condPMFSndBD _ p (eS i)).apply_ne_top u)
      ((post i.1).apply_ne_top u)).mp ?_
    have hj := toReal_joint_eq_mul_condPMFSndBD (channelJointPMF p W') p u (eS i)
    rw [map_snd_channelJointPMF, hjoint, hout] at hj
    split_ifs at hj with ht'
    · rw [eS.injective ht'.choose_spec] at hj
      exact mul_left_cancel₀ (Finset.mem_filter.mp i.2).2 hj.symm
    · exact False.elim (ht' ⟨i, rfl⟩)
  have havg : ∀ φ : PMF U → ℝ, (∑ t' : T', (channelOutputPMF p W' t').toReal *
      φ (condPMFSndBD (channelJointPMF p W') p t')) = ∑ i : ι, w' i * φ (post i) := fun φ ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image eS)) fun t' _ ht' ↦ by
        rw [hout, dite_eq_right_iff.mpr fun h ↦ False.elim (ht' (by simpa using h)), zero_mul],
      Finset.sum_image fun _ _ _ _ h ↦ eS.injective h]
    have h1 : ∑ i : S, (channelOutputPMF p W' (eS i)).toReal *
        φ (condPMFSndBD (channelJointPMF p W') p (eS i)) = ∑ i : S, w' i.1 * φ (post i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hout, hpost_eq i]
        split_ifs with ht' <;>
          [rw [eS.injective ht'.choose_spec]; exact False.elim (ht' ⟨i, rfl⟩)]
    rw [h1, Finset.sum_coe_sort S fun i ↦ w' i * φ (post i),
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
        rw [show w' i = 0 by simpa [S] using hi, zero_mul]]
  exact ⟨W', by rw [channelMutualInfoNat_eq_input_sub_condPMFSndBD, havg], havg⟩

private lemma condEntropy_eq_posterior_push_avg {U V : Type*} [Fintype U] [Fintype X] [Fintype V]
    (p : PMF U) (pred : DiscreteChannel U X) (W : DiscreteChannel U V)
    (joint : PMF (X × V)) (fallback : PMF X)
    (hjoint : ∀ x v, (joint (x, v)).toReal =
      ∑ u : U, (p u).toReal * (W u v).toReal * (pred u x).toReal)
    (hmarg : joint.map Prod.snd = channelOutputPMF p W) :
    (∑ v : V, (channelOutputPMF p W v).toReal *
        pmfShannonEntropyReal (condPMFSndBD joint fallback v)) =
      ∑ v : V, (channelOutputPMF p W v).toReal * pmfShannonEntropyReal
        (channelOutputPMF (condPMFSndBD (channelJointPMF p W) p v) pred) := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : channelOutputPMF p W v = 0
  · simp [hv]
  · congr 2; ext x
    have hv_ne := (ENNReal.toReal_pos hv ((channelOutputPMF p W).apply_ne_top v)).ne'
    refine (ENNReal.toReal_eq_toReal_iff' ((condPMFSndBD joint fallback v).apply_ne_top x)
      ((channelOutputPMF _ pred).apply_ne_top x)).mp (mul_left_cancel₀ hv_ne ?_)
    have h1 := toReal_joint_eq_mul_condPMFSndBD joint fallback x v
    rw [hmarg] at h1
    rw [← h1, hjoint x v, toReal_channelOutputPMF_apply (condPMFSndBD (channelJointPMF p W) p v)
      pred x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h2 := toReal_joint_eq_mul_condPMFSndBD (channelJointPMF p W) p u v
    rw [channelJointPMF_apply, ENNReal.toReal_mul, map_snd_channelJointPMF] at h2
    rw [← mul_assoc, ← h2]

private lemma histogramFeatureCondEntropy_eq_posterior_push [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (q : DiscreteChannel (Sym X k) T) :
    histogramFeatureCondEntropy prior likelihood k q =
      ∑ t : T, (channelOutputPMF (histogramMarginalPMF prior likelihood k) q t).toReal *
        pmfShannonEntropyReal (channelOutputPMF
          (condPMFSndBD (channelJointPMF (histogramMarginalPMF prior likelihood k) q)
            (histogramMarginalPMF prior likelihood k) t)
          (histogramPredictivePMF prior likelihood k)) := by
  classical
  have hcond : ∀ t, histogramFeaturePredictivePMF prior likelihood k q t =
      condPMFSndBD (histogramTestFeatureJointPMF prior likelihood k q)
        (testMarginalPMF prior likelihood) t := fun t ↦ by
    ext x; rw [histogramFeaturePredictivePMF_apply, condPMFSndBD_apply,
      map_snd_histogramTestFeatureJointPMF, histogramFeatureMarginalPMF_def]
  rw [histogramFeatureCondEntropy_def]; simp_rw [histogramFeatureMarginalPMF_def, hcond]
  exact condEntropy_eq_posterior_push_avg (histogramMarginalPMF prior likelihood k)
    (histogramPredictivePMF prior likelihood k) q
    (histogramTestFeatureJointPMF prior likelihood k q) (testMarginalPMF prior likelihood)
    (fun x t ↦ by
      rw [histogramTestFeatureJointPMF_apply, ENNReal.toReal_sum fun h _ ↦
        ENNReal.mul_ne_top ((histogramTestJointPMF prior likelihood k).apply_ne_top (h, x))
          ((q h).apply_ne_top t)]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [ENNReal.toReal_mul, toReal_histogramTestJointPMF_eq_mul_predictive]; ring)
    ((map_snd_histogramTestFeatureJointPMF prior likelihood k q).trans
      (histogramFeatureMarginalPMF_def _ _ _ _))

private lemma directFeatureCondEntropy_eq_posterior_push [Finite Θ] [Fintype X] [Fintype T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (W : DiscreteChannel Θ T) :
    directFeatureCondEntropy prior likelihood W =
      ∑ t : T, (channelOutputPMF prior W t).toReal *
        pmfShannonEntropyReal (channelOutputPMF
          (condPMFSndBD (channelJointPMF prior W) prior t) likelihood) := by
  classical
  let _ : Fintype Θ := Fintype.ofFinite Θ
  rw [directFeatureCondEntropy_def]
  have hmarg : (directTestFeatureJointPMF prior likelihood W).map Prod.snd =
      channelOutputPMF prior W := by
    conv_rhs =>
      rw [channelOutputPMF_def, ← map_fst_channelJointPMF prior likelihood, PMF.bind_map]
    rw [directTestFeatureJointPMF_def, PMF.map_bind]
    congr 1; funext z
    rw [PMF.map_comp, show Prod.snd ∘ Prod.mk z.2 = (id : T → T) from rfl, PMF.map_id,
      Function.comp_apply]
  have hjoint : ∀ x t, (directTestFeatureJointPMF prior likelihood W (x, t)).toReal =
      ∑ θ : Θ, (prior θ).toReal * (W θ t).toReal * (likelihood θ x).toReal := fun x t ↦ by
    have hj : directTestFeatureJointPMF prior likelihood W (x, t) =
        ∑ θ : Θ, channelJointPMF prior likelihood (θ, x) * W θ t := by
      rw [directTestFeatureJointPMF_def, PMF.bind_apply, tsum_prod', tsum_fintype]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single t] <;> [simp; (intro t' ht'; simp [ht'.symm])]
      · intro x' hx'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx'.symm], mul_zero]
    rw [hj, ENNReal.toReal_sum fun θ _ ↦
      ENNReal.mul_ne_top ((channelJointPMF prior likelihood).apply_ne_top (θ, x))
        ((W θ).apply_ne_top t)]
    exact Finset.sum_congr rfl fun θ _ ↦ by
      rw [ENNReal.toReal_mul, channelJointPMF_apply, ENNReal.toReal_mul]; ring
  have hcond : ∀ t, directFeaturePredictivePMF prior likelihood W t =
      condPMFSndBD (directTestFeatureJointPMF prior likelihood W)
        (testMarginalPMF prior likelihood) t := fun t ↦ by
    ext x; rw [directFeaturePredictivePMF_apply, condPMFSndBD_apply, hmarg,
      directFeatureMarginalPMF_def]
  simp_rw [hcond, directFeatureMarginalPMF_def]
  exact condEntropy_eq_posterior_push_avg prior likelihood W
    (directTestFeatureJointPMF prior likelihood W) (testMarginalPMF prior likelihood) hjoint hmarg

private lemma barycenter_of_condPMFSndBD {U T : Type*} [Fintype T]
    (p : PMF U) (W : DiscreteChannel U T) {w' : T → ℝ}
    (hv : (∑ t : T, w' t • fun u ↦ (condPMFSndBD (channelJointPMF p W) p t u).toReal) =
      ∑ t : T, (channelOutputPMF p W t).toReal •
        fun u ↦ (condPMFSndBD (channelJointPMF p W) p t u).toReal) (u : U) :
    ∑ t : T, w' t * (condPMFSndBD (channelJointPMF p W) p t u).toReal = (p u).toReal := by
  have he := congr_fun hv u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  conv_rhs =>
    rw [← map_fst_channelJointPMF p W, PMF.map_fst_apply_fintype,
      ENNReal.toReal_sum fun t _ ↦ (channelJointPMF p W).apply_ne_top (u, t)]
  rw [he]; exact Finset.sum_congr rfl fun t _ ↦ by
    have hj := toReal_joint_eq_mul_condPMFSndBD (channelJointPMF p W) p u t
    rw [map_snd_channelJointPMF] at hj; exact hj.symm

/-- **Carathéodory Cardinality Sufficiency for the IB Lagrangian (`results_batch.tex:41, 51`)**:
for any finite alphabet `T`, any `β : ℝ`, and any encoder
`encoder : DiscreteChannel (Fin k → X) T`, whenever `Fintype.card (Sym X k) ≤ Fintype.card T'`,
there exists a histogram encoder `q' : DiscreteChannel (Sym X k) T'` achieving
`histogramIBLagrangian prior likelihood k β q' ≤ batchIBLagrangian prior likelihood k β encoder`.
In particular, for a Bernoulli source (`X = Bool`), `|T'| = k + 1` always suffices. -/
theorem exists_histogram_encoder_card_sym_ibLagrangian_le [Fintype X] [Fintype T] {T' : Type*}
    [Fintype T'] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ) [Fintype (Sym X k)]
    (β : ℝ) (encoder : DiscreteChannel (Fin k → X) T)
    (hcard : Fintype.card (Sym X k) ≤ Fintype.card T') :
    ∃ q' : DiscreteChannel (Sym X k) T',
      histogramIBLagrangian prior likelihood k β q' ≤
        batchIBLagrangian prior likelihood k β encoder := by
  let q₀ := projectToHistogramEncoder prior likelihood k encoder
  have hproj : histogramIBLagrangian prior likelihood k β q₀ ≤
      batchIBLagrangian prior likelihood k β encoder := by
    rw [histogramIBLagrangian_def, batchIBLagrangian_def, testFeatureMutualInfo_def,
      featureCondEntropy_projectToHistogramEncoder]
    linarith [channelMutualInfoNat_projectToHistogramEncoder_le prior likelihood k encoder]
  let pH := histogramMarginalPMF prior likelihood k
  let post : T → PMF (Sym X k) := fun t ↦ condPMFSndBD (channelJointPMF pH q₀) pH t
  let w : T → ℝ := fun t ↦ (channelOutputPMF pH q₀ t).toReal
  let v : T → (Sym X k → ℝ) := fun t h ↦ (post t h).toReal
  let ℓ : (Sym X k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ h : Sym X k, f h
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun r f ↦ by simp [Finset.mul_sum] }
  let φ : PMF (Sym X k) → ℝ := fun u ↦
    pmfShannonEntropyReal (channelOutputPMF u (histogramPredictivePMF prior likelihood k))
  let c : T → ℝ := fun t ↦ β * φ (post t) - pmfShannonEntropyReal (post t)
  obtain ⟨w', hw'_nn, hw'_card, hw'_v, hw'_c⟩ :=
    exists_basic_feasible_reduction (w := w) (fun _ ↦ ENNReal.toReal_nonneg) v ℓ
      (fun t ↦ (post t).sum_toReal_eq_one) c
  have hfin : Module.finrank ℝ (Sym X k → ℝ) = Fintype.card (Sym X k) := Module.finrank_pi ℝ
  obtain ⟨q', hmi', havg'⟩ := channel_of_barycenter_weights pH post w' hw'_nn
    (hw'_card.trans (hfin.trans_le hcard)) (barycenter_of_condPMFSndBD pH q₀ hw'_v)
  refine ⟨q', ?_⟩
  have hsum : ∀ u : T → ℝ, ∑ t : T, u t * c t =
      β * (∑ t : T, u t * φ (post t)) -
        ∑ t : T, u t * pmfShannonEntropyReal (post t) := fun u ↦ by
    simp only [c, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hlag_q' : histogramIBLagrangian prior likelihood k β q' =
      pmfShannonEntropyReal pH - β * testEntropy prior likelihood + ∑ t : T, w' t * c t := by
    rw [histogramIBLagrangian_def, hmi', histogramFeatureCondEntropy_eq_posterior_push]
    dsimp only [pH] at havg'; rw [havg' φ, hsum]; ring
  have hlag_q₀ : histogramIBLagrangian prior likelihood k β q₀ =
      pmfShannonEntropyReal pH - β * testEntropy prior likelihood + ∑ t : T, w t * c t := by
    rw [histogramIBLagrangian_def, channelMutualInfoNat_eq_input_sub_condPMFSndBD,
      histogramFeatureCondEntropy_eq_posterior_push, hsum]; dsimp only [w, post, pH, φ]; ring
  linarith

/-- Shared support-reduction core for `(I(U; T), H(X | T))` with alphabet size `|U| + 1`. -/
private lemma channel_support_reduction_pair {U T' : Type*} [Fintype U] [Fintype X] [Fintype T]
    [Fintype T'] (p : PMF U) (pred : DiscreteChannel U X) (W : DiscreteChannel U T)
    (hcard : Fintype.card U + 1 ≤ Fintype.card T') :
    ∃ W' : DiscreteChannel U T',
      (∑ t' : T', (channelOutputPMF p W' t').toReal * pmfShannonEntropyReal
        (channelOutputPMF (condPMFSndBD (channelJointPMF p W') p t') pred)) =
      (∑ t : T, (channelOutputPMF p W t).toReal * pmfShannonEntropyReal
        (channelOutputPMF (condPMFSndBD (channelJointPMF p W) p t) pred)) ∧
      channelMutualInfoNat p W' ≤ channelMutualInfoNat p W := by
  let post : T → PMF U := fun t ↦ condPMFSndBD (channelJointPMF p W) p t
  let w : T → ℝ := fun t ↦ (channelOutputPMF p W t).toReal
  let φ : PMF U → ℝ := fun u ↦ pmfShannonEntropyReal (channelOutputPMF u pred)
  let v : T → (U → ℝ) × ℝ := fun t ↦ (fun u ↦ (post t u).toReal, φ (post t))
  let ℓ : ((U → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ u : U, z.1 u
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun r z ↦ by simp [Finset.mul_sum] }
  let c : T → ℝ := fun t ↦ -pmfShannonEntropyReal (post t)
  obtain ⟨w', hw'_nn, hw'_card, hw'_v, hw'_c⟩ :=
    exists_basic_feasible_reduction (w := w) (fun _ ↦ ENNReal.toReal_nonneg) v ℓ
      (fun t ↦ (post t).sum_toReal_eq_one) c
  have hfin : Module.finrank ℝ ((U → ℝ) × ℝ) = Fintype.card U + 1 := by
    rw [Module.finrank_prod, Module.finrank_pi ℝ, CommSemiring.finrank_self ℝ]
  have hbary_v : (∑ t : T, w' t • fun u ↦ (post t u).toReal) =
      ∑ t : T, w t • fun u ↦ (post t u).toReal := by
    simpa only [Prod.fst_sum, Prod.smul_fst, v] using congr_arg Prod.fst hw'_v
  have hdist : ∑ t : T, w' t * φ (post t) = ∑ t : T, w t * φ (post t) := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, v] using congr_arg Prod.snd hw'_v
  obtain ⟨W', hmi', havg'⟩ := channel_of_barycenter_weights p post w' hw'_nn
    (hw'_card.trans (hfin.trans_le hcard)) (barycenter_of_condPMFSndBD p W hbary_v)
  refine ⟨W', (havg' φ).trans hdist, ?_⟩
  rw [hmi', channelMutualInfoNat_eq_input_sub_condPMFSndBD]
  simp only [c, mul_neg, Finset.sum_neg_distrib] at hw'_c; linarith

/-- **Carathéodory Cardinality Sufficiency for `batchRateDistortion`**: whenever
`Fintype.card (Sym X k) + 1 ≤ Fintype.card T'`, any rate-distortion pair `(I(X^k; T), H(X | T))`
achieved by an encoder into any finite alphabet `T` is matched or improved in rate at the same
distortion by a histogram encoder into `T'`. -/
theorem exists_histogram_encoder_card_sym_succ_rate_distortion [Fintype X] [Fintype T]
    {T' : Type*} [Fintype T'] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    [Fintype (Sym X k)] (encoder : DiscreteChannel (Fin k → X) T)
    (hcard : Fintype.card (Sym X k) + 1 ≤ Fintype.card T') :
    ∃ q' : DiscreteChannel (Sym X k) T',
      histogramFeatureCondEntropy prior likelihood k q' ≤
        featureCondEntropy prior likelihood k encoder ∧
      channelMutualInfoNat (histogramMarginalPMF prior likelihood k) q' ≤
        channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
  let q₀ := projectToHistogramEncoder prior likelihood k encoder
  obtain ⟨q', hd', hmi'⟩ := channel_support_reduction_pair
    (histogramMarginalPMF prior likelihood k) (histogramPredictivePMF prior likelihood k) q₀ hcard
  refine ⟨q', ?_, hmi'.trans (channelMutualInfoNat_projectToHistogramEncoder_le prior likelihood k
    encoder)⟩
  rw [histogramFeatureCondEntropy_eq_posterior_push, hd',
    ← histogramFeatureCondEntropy_eq_posterior_push,
    featureCondEntropy_projectToHistogramEncoder]

/-- **Carathéodory Cardinality Sufficiency for the Direct-Parameter Model**: along `X - Θ - T`,
whenever `Fintype.card Θ + 1 ≤ Fintype.card T'`, any encoder into any finite alphabet `T` can be
replaced by a direct encoder into `T'` with the same or lower `H(X | T)` and `I(Θ; T)`. -/
theorem exists_direct_encoder_card_param_succ_rate_distortion [Fintype Θ] [Fintype X] [Fintype T]
    {T' : Type*} [Fintype T'] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (directEncoder : DiscreteChannel Θ T) (hcard : Fintype.card Θ + 1 ≤ Fintype.card T') :
    ∃ directEncoder' : DiscreteChannel Θ T',
      directFeatureCondEntropy prior likelihood directEncoder' ≤
        directFeatureCondEntropy prior likelihood directEncoder ∧
      channelMutualInfoNat prior directEncoder' ≤
        channelMutualInfoNat prior directEncoder := by
  obtain ⟨W', hd', hmi'⟩ := channel_support_reduction_pair prior likelihood directEncoder hcard
  refine ⟨W', ?_, hmi'⟩
  rw [directFeatureCondEntropy_eq_posterior_push, hd',
    ← directFeatureCondEntropy_eq_posterior_push]

private lemma support_samplePredictive_subset_featurePredictive [Finite X] [Finite T]
    (prior : PMF Θ) (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (enc : DiscreteChannel (Fin k → X) T) {xs : Fin k → X} {t : T}
    (hxs : sampleMarginalPMF prior likelihood k xs ≠ 0) (hxt : enc xs t ≠ 0) {x : X}
    (hfx : (featurePredictivePMF prior likelihood k enc t x).toReal = 0) :
    (samplePredictivePMF prior likelihood k xs x).toReal = 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype T := Fintype.ofFinite T
  have hm_ne : featureMarginalPMF prior likelihood k enc t ≠ 0 := fun h0 ↦ by
    rw [featureMarginalPMF_apply] at h0
    exact mul_ne_zero hxs hxt (Finset.sum_eq_zero_iff.mp h0 xs (Finset.mem_univ xs))
  have hj_eq : (testFeatureJointPMF prior likelihood k enc (x, t)).toReal = 0 := by
    rw [toReal_testFeatureJointPMF_eq_mul_predictive, hfx, mul_zero]
  rw [testFeatureJointPMF_apply, ENNReal.toReal_sum fun xs' _ ↦
    ENNReal.mul_ne_top ((sampleTestJointPMF prior likelihood k).apply_ne_top (xs', x))
      ((enc xs').apply_ne_top t)] at hj_eq
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hj_eq xs
    (Finset.mem_univ xs)
  rw [ENNReal.toReal_mul, toReal_sampleTestJointPMF_eq_mul_predictive] at hterm
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right
    (ENNReal.toReal_pos hxt ((enc xs).apply_ne_top t)).ne')).resolve_left
    (ENNReal.toReal_pos hxs ((sampleMarginalPMF prior likelihood k).apply_ne_top xs)).ne'

/-- **Counterexample to the `min{|Θ|, k^{|X|-1}}` Cardinality Claim (`results_batch.tex:41`)**:
for `Θ = X = Bool` (`|Θ| = 2`), `k = 2` (`k^{|X|-1} = 2`), uniform prior, and Bernoulli
likelihoods `1/4, 3/4`, NO encoder into a `2`-element alphabet `Fin 2` can achieve the achievable
minimum distortion `D = H(X | X^2)`: `H(X | X^2) < H(X | T)` strictly for every
`encoder : DiscreteChannel (Fin 2 → Bool) (Fin 2)`, whereas `|T| = |Sym Bool 2| = 3` achieves
it. -/
theorem exists_counterexample_card_two_insufficient_for_min_distortion :
    ∃ (prior : PMF Bool) (likelihood : DiscreteChannel Bool Bool),
      (∃ enc₃ : DiscreteChannel (Fin 2 → Bool) (Fin 3),
        featureCondEntropy prior likelihood 2 enc₃ = sampleCondEntropy prior likelihood 2) ∧
      ∀ enc₂ : DiscreteChannel (Fin 2 → Bool) (Fin 2),
        sampleCondEntropy prior likelihood 2 < featureCondEntropy prior likelihood 2 enc₂ := by
  let prior : PMF Bool := PMF.uniformFintype Bool
  let likelihood : DiscreteChannel Bool Bool := fun θ ↦
    PMF.ofFintype (fun x ↦ ((if θ = x then (3 / 4 : ℝ≥0) else 1 / 4 : ℝ≥0) : ℝ≥0∞))
      (by cases θ <;> (rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_num))
  have hmarg : ∀ xs : Fin 2 → Bool, (sampleMarginalPMF prior likelihood 2 xs).toReal =
      if xs 0 = xs 1 then 5 / 16 else 3 / 16 := fun xs ↦ by
    rw [sampleMarginalPMF_def, toReal_channelOutputPMF_apply, Fintype.sum_bool]
    simp only [prior, PMF.uniformFintype_apply, Fintype.card_bool, iidSampleChannel_apply,
      Fin.prod_univ_two, likelihood, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rcases Bool.eq_false_or_eq_true (xs 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (xs 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  have hmarg_ne : ∀ xs : Fin 2 → Bool, sampleMarginalPMF prior likelihood 2 xs ≠ 0 :=
    fun xs h0 ↦ by
      have h := hmarg xs; rw [h0, ENNReal.toReal_zero] at h; split_ifs at h <;> norm_num at h
  have hpred : ∀ xs : Fin 2 → Bool, (samplePredictivePMF prior likelihood 2 xs true).toReal =
      if xs 0 = false ∧ xs 1 = false then 3 / 10
      else if xs 0 = true ∧ xs 1 = true then 7 / 10 else 1 / 2 := fun xs ↦ by
    rw [samplePredictivePMF_apply_of_ne_zero (hmarg_ne xs), ENNReal.toReal_div, hmarg,
      sampleTestJointPMF_apply, ENNReal.toReal_sum fun θ _ ↦ ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (prior.apply_ne_top θ)
          ((iidSampleChannel likelihood 2 θ).apply_ne_top xs)) ((likelihood θ).apply_ne_top true),
      Fintype.sum_bool]
    simp only [prior, PMF.uniformFintype_apply, Fintype.card_bool, iidSampleChannel_apply,
      Fin.prod_univ_two, likelihood, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rcases Bool.eq_false_or_eq_true (xs 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (xs 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  refine ⟨prior, likelihood, ?_, fun enc₂ ↦ ?_⟩
  · let e : Sym Bool 2 ≃ Fin 3 :=
      (Fintype.equivFin (Sym Bool 2)).trans (finCongr (card_sym_bool 2))
    let q₃ : DiscreteChannel (Sym Bool 2) (Fin 3) := fun h ↦ PMF.pure (e h)
    refine ⟨liftHistogramEncoder q₃, ?_⟩
    rw [featureCondEntropy_liftHistogramEncoder, ← histogramCondEntropy_eq_sampleCondEntropy,
      histogramFeatureCondEntropy_def, histogramCondEntropy_def, ← e.sum_comp]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hm : histogramFeatureMarginalPMF prior likelihood 2 q₃ (e h) =
        histogramMarginalPMF prior likelihood 2 h := by
      simp [histogramFeatureMarginalPMF_def, channelOutputPMF_apply_fintype, q₃,
        e.injective.eq_iff]
    rw [hm]; by_cases hh : histogramMarginalPMF prior likelihood 2 h = 0
    · simp [hh]
    · congr 2; ext x
      simp [histogramFeaturePredictivePMF_apply, histogramPredictivePMF_apply, hm, hh,
        histogramTestFeatureJointPMF_apply, q₃, e.injective.eq_iff]
  · by_contra hle; push Not at hle
    have hge := (batch_distortion_range_chain prior likelihood 2 enc₂).2.1
    have heq : featureCondEntropy prior likelihood 2 enc₂ -
        sampleCondEntropy prior likelihood 2 = 0 := le_antisymm (by linarith) (by linarith)
    rw [featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv] at heq
    have hterm_nn : ∀ (xs : Fin 2 → Bool) (t : Fin 2),
        0 ≤ (sampleMarginalPMF prior likelihood 2 xs).toReal * (enc₂ xs t).toReal *
          discreteKLDiv (fun x ↦ (samplePredictivePMF prior likelihood 2 xs x).toReal)
            (fun x ↦ (featurePredictivePMF prior likelihood 2 enc₂ t x).toReal) := fun xs t ↦ by
      by_cases hxt : enc₂ xs t = 0
      · simp [hxt]
      · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (discreteKLDiv_pmf_nonneg_bd _ _ fun x hfx ↦
            support_samplePredictive_subset_featurePredictive prior likelihood 2 enc₂
              (hmarg_ne xs) hxt hfx)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun xs _ ↦
      Finset.sum_nonneg fun t _ ↦ hterm_nn xs t).mp heq
    have hpred_eq : ∀ xs t, enc₂ xs t ≠ 0 →
        samplePredictivePMF prior likelihood 2 xs =
          featurePredictivePMF prior likelihood 2 enc₂ t := fun xs t hxt ↦
      (discreteKLDiv_pmf_eq_zero_iff_bd _ _ fun x hfx ↦
        support_samplePredictive_subset_featurePredictive prior likelihood 2 enc₂
          (hmarg_ne xs) hxt hfx).mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun t' _ ↦ hterm_nn xs t').mp (hall xs (Finset.mem_univ xs)) t
        (Finset.mem_univ t))).resolve_left (mul_ne_zero (ENNReal.toReal_pos (hmarg_ne xs)
          ((sampleMarginalPMF prior likelihood 2).apply_ne_top xs)).ne'
          (ENNReal.toReal_pos hxt ((enc₂ xs).apply_ne_top t)).ne'))
    obtain ⟨t₀, ht₀⟩ := (enc₂ ![false, false]).support_nonempty
    obtain ⟨t₁, ht₁⟩ := (enc₂ ![false, true]).support_nonempty
    obtain ⟨t₂, ht₂⟩ := (enc₂ ![true, true]).support_nonempty
    have hp : ∀ xs t, t ∈ (enc₂ xs).support →
        (samplePredictivePMF prior likelihood 2 xs true).toReal =
          (featurePredictivePMF prior likelihood 2 enc₂ t true).toReal := fun xs t ht ↦
      congr_arg (fun p : PMF Bool ↦ (p true).toReal)
        (hpred_eq xs t ((PMF.mem_support_iff _ _).mp ht))
    have h0 := hp ![false, false] t₀ ht₀; rw [hpred] at h0
    have h1 := hp ![false, true] t₁ ht₁; rw [hpred] at h1
    have h2 := hp ![true, true] t₂ ht₂; rw [hpred] at h2
    norm_num at h0 h1 h2; fin_cases t₀ <;> fin_cases t₁ <;> fin_cases t₂ <;> linarith

private lemma map_init_iidSampleChannel [Finite X] (likelihood : DiscreteChannel Θ X) (k : ℕ)
    (θ : Θ) : (iidSampleChannel likelihood (k + 1) θ).map Fin.init =
      iidSampleChannel likelihood k θ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let e : (Fin k → X) × X ≃ (Fin (k + 1) → X) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun xs ↦ (Fin.init xs, xs (Fin.last k)),
      fun p ↦ Prod.ext (by simp) (by simp), fun xs ↦ Fin.snoc_init_self xs⟩
  ext ys; rw [PMF.map_apply, tsum_fintype, ← e.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single ys]
  · simp_rw [show ∀ x : X, Fin.init (e (ys, x)) = ys from fun _ ↦ by simp [e, Fin.init_snoc]]
    simp only [↓reduceIte, iidSampleChannel_apply, Fin.prod_univ_castSucc, e, Equiv.coe_fn_mk,
      Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
    have ht := (likelihood θ).tsum_coe; rw [tsum_fintype] at ht; rw [ht, mul_one]
  · intro ys' _ hne; refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h
    · exfalso; simp only [e, Equiv.coe_fn_mk, Fin.init_snoc] at h; exact hne h.symm
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ ys))

private lemma map_init_sampleMarginalPMF [Finite X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (sampleMarginalPMF prior likelihood (k + 1)).map Fin.init =
      sampleMarginalPMF prior likelihood k := by
  rw [sampleMarginalPMF_def, sampleMarginalPMF_def, channelOutputPMF_def, channelOutputPMF_def,
    PMF.map_bind]
  congr 1; funext θ; exact map_init_iidSampleChannel likelihood k θ

private lemma map_init_sampleTestJointPMF [Finite X] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) :
    (sampleTestJointPMF prior likelihood (k + 1)).map (fun z ↦ (Fin.init z.1, z.2)) =
      sampleTestJointPMF prior likelihood k := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [sampleTestJointPMF_def, sampleTestJointPMF_def, PMF.map_bind]
  congr 1; funext θ; ext ⟨ys, x⟩
  have h1 : ((channelJointPMF (iidSampleChannel likelihood (k + 1) θ) (fun _ ↦ likelihood θ)).map
      fun z ↦ (Fin.init z.1, z.2)) (ys, x) =
      ((iidSampleChannel likelihood (k + 1) θ).map Fin.init ys) * likelihood θ x := by
    rw [PMF.map_apply, tsum_prod', tsum_fintype, PMF.map_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    by_cases hy : ys = Fin.init xs <;> simp [hy, channelJointPMF_apply, tsum_fintype]
  rw [h1, map_init_iidSampleChannel, channelJointPMF_apply]

/-- **Sample-Size Monotonicity of Conditional Entropy (`problem_setting.tex:35`,
`results_batch.tex:51`)**: observing an additional i.i.d. sample can only decrease or preserve the
conditional entropy of a fresh test point, `H(X | X^{k+1}) ≤ H(X | X^k)`. -/
theorem sampleCondEntropy_succ_le [Fintype X] (prior : PMF Θ) (likelihood : DiscreteChannel Θ X)
    (k : ℕ) :
    sampleCondEntropy prior likelihood (k + 1) ≤ sampleCondEntropy prior likelihood k := by
  classical
  let enc : DiscreteChannel (Fin (k + 1) → X) (Fin k → X) := fun xs ↦ PMF.pure (Fin.init xs)
  have hjoint : testFeatureJointPMF prior likelihood (k + 1) enc =
      (sampleTestJointPMF prior likelihood k).map Prod.swap := by
    rw [testFeatureJointPMF_def, ← map_init_sampleTestJointPMF prior likelihood k, PMF.map_comp]
    ext ⟨x, ys⟩
    rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_single (Fin.init z.1)]
    · simp only [enc, PMF.pure_apply, ↓reduceIte, Function.comp_apply, Prod.swap_prod_mk,
        mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    · intro ys' hys'; simp [enc, PMF.pure_apply, hys']
  have hmarg : featureMarginalPMF prior likelihood (k + 1) enc =
      sampleMarginalPMF prior likelihood k := by
    rw [← map_snd_testFeatureJointPMF, hjoint, PMF.map_comp,
      show Prod.snd ∘ Prod.swap = (@Prod.fst (Fin k → X) X) from rfl, map_fst_sampleTestJointPMF]
  have hswap : ∀ x ys, ((sampleTestJointPMF prior likelihood k).map Prod.swap) (x, ys) =
      sampleTestJointPMF prior likelihood k (ys, x) := fun x ys ↦ by
    rw [PMF.map_apply, tsum_eq_single (ys, x)]
    · simp
    · rintro ⟨a, b⟩ hne; split_ifs with h
      · exact False.elim (hne (Prod.ext (congr_arg Prod.snd h).symm (congr_arg Prod.fst h).symm))
      · rfl
  have hfe : featureCondEntropy prior likelihood (k + 1) enc =
      sampleCondEntropy prior likelihood k := by
    rw [featureCondEntropy_def, sampleCondEntropy_def]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_; rw [hmarg]; congr 2; ext x
    rw [featurePredictivePMF_apply, samplePredictivePMF_apply, hmarg, hjoint, hswap]
  have hdiff := featureCondEntropy_sub_sampleCondEntropy_eq_sum_discreteKLDiv prior likelihood
    (k + 1) enc
  have hnn : 0 ≤ ∑ xs : Fin (k + 1) → X, ∑ t : Fin k → X,
      (sampleMarginalPMF prior likelihood (k + 1) xs).toReal * (enc xs t).toReal *
        discreteKLDiv (fun x ↦ (samplePredictivePMF prior likelihood (k + 1) xs x).toReal)
          (fun x ↦ (featurePredictivePMF prior likelihood (k + 1) enc t x).toReal) :=
    Finset.sum_nonneg fun xs _ ↦ Finset.sum_nonneg fun t _ ↦ by
      by_cases h0 : (sampleMarginalPMF prior likelihood (k + 1) xs).toReal * (enc xs t).toReal = 0
      · rw [h0, zero_mul]
      · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (discreteKLDiv_pmf_nonneg_bd _ _ fun x hfx ↦
            support_samplePredictive_subset_featurePredictive prior likelihood (k + 1) enc
              (fun h ↦ h0 (by simp [h])) (fun h ↦ h0 (by simp [h])) hfx)
  linarith

/-- **Sample-Size Monotonicity of the Batch Distortion-Rate Function (`problem_setting.tex:35`)**:
observing an extra i.i.d. sample can only improve or maintain `D_B^k(R)` on the feasible domain,
`D_B^{k+1}(R) ≤ D_B^k(R)`. -/
theorem batchDistortionRate_succ_le [Fintype X] [Fintype T] (prior : PMF Θ)
    (likelihood : DiscreteChannel Θ X) (k : ℕ) (R : ℝ)
    (hfeas : ∃ encoder : DiscreteChannel (Fin k → X) T,
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder ≤ R) :
    batchDistortionRate prior likelihood (k + 1) T R ≤
      batchDistortionRate prior likelihood k T R := by
  classical
  refine le_batchDistortionRate hfeas fun encoder hR ↦ ?_
  let enc' : DiscreteChannel (Fin (k + 1) → X) T := fun xs ↦ encoder (Fin.init xs)
  have hmarg : featureMarginalPMF prior likelihood (k + 1) enc' =
      featureMarginalPMF prior likelihood k encoder := by
    rw [featureMarginalPMF_def, featureMarginalPMF_def,
      ← map_init_sampleMarginalPMF prior likelihood k, channelOutputPMF_def, channelOutputPMF_def,
      PMF.bind_map]; rfl
  have hjoint : testFeatureJointPMF prior likelihood (k + 1) enc' =
      testFeatureJointPMF prior likelihood k encoder := by
    rw [testFeatureJointPMF_def, testFeatureJointPMF_def,
      ← map_init_sampleTestJointPMF prior likelihood k, PMF.bind_map]; rfl
  have hfe : featureCondEntropy prior likelihood (k + 1) enc' =
      featureCondEntropy prior likelihood k encoder := by
    rw [featureCondEntropy_def, featureCondEntropy_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hmarg]; congr 2; ext x
    rw [featurePredictivePMF_apply, featurePredictivePMF_apply, hmarg, hjoint]
  have hmi : channelMutualInfoNat (sampleMarginalPMF prior likelihood (k + 1)) enc' =
      channelMutualInfoNat (sampleMarginalPMF prior likelihood k) encoder := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, ← featureMarginalPMF_def, hmarg,
      featureMarginalPMF_def]
    congr 1; rw [sum_eq_sum_fiber_of_map Fin.init]; refine Finset.sum_congr rfl fun ys _ ↦ ?_
    have hfib : (sampleMarginalPMF prior likelihood k ys).toReal =
        ∑ xs ∈ Finset.univ.filter (fun xs : Fin (k + 1) → X ↦ Fin.init xs = ys),
          (sampleMarginalPMF prior likelihood (k + 1) xs).toReal := by
      rw [← map_init_sampleMarginalPMF prior likelihood k, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun xs _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ xs; simp],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun xs _ ↦ by by_cases h : ys = Fin.init xs <;> simp [h, eq_comm]
    rw [hfib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun xs hxs ↦ by simp [enc', (Finset.mem_filter.mp hxs).2]
  rw [← hfe]; exact batchDistortionRate_le_of_feasible (by rwa [hmi])

end CardinalityAndMonotonicity

end Papers.arxiv_1810_11499

end
