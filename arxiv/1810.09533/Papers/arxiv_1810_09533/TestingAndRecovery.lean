module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. J. K. Kleijn, J. van Waaij, "Asymptotic uncertainty quantification for communities in sparse
planted bi-section models", arXiv:1810.09533 (v3), https://arxiv.org/abs/1810.09533. Original paper
copyright (c) 2018 B. J. K. Kleijn, J. van Waaij, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1810_09533.Defs
public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Planted Bisection Model: Likelihood Ratios, Testing Power, and Posterior Recovery

Formalization of Sections 2.2–2.3, Section 3, and Appendix A (Lemma A.3) of Kleijn–van Waaij
(`arXiv:1810.09533v3`, `pbm-jspi2.tex`):
1. **Disagreement edge sets & likelihood ratio** (Eq. (10)): `pbmChangeToBetweenFinset` ($A_n$),
   `pbmChangeToWithinFinset` ($B_n$), and `pbmLikelihood_div_eq_zpow`.
2. **Hellinger testing-power bound** (Eq. (9), Lemma 2.5): `pbmHellingerGap` ($\mu_n$),
   `exists_pbm_pair_test_le`, and `integral_pbmPosterior_bisectionTail_le`.
3. **Appendix A & sharp exact recovery** (Lemma A.3; Theorem 3.1, Eqs. (12)–(13), Eq. (22);
   Corollary 3.2): `one_add_div_pow_le_exp`, `tendsto_integral_pbmPosterior_singleton`,
   `tendsto_pbmMeasure_posterior_singleton_gt`, `pbmMLE`, `recoversExactly_of_isMAP`, and
   `recoversExactly_pbmMLE`.
4. **Almost-exact posterior recovery** (Theorem 3.3, Eqs. (23)–(24); Example 3.4; Corollary 3.5,
   Eq. (25)): `tendsto_pbmMeasure_posterior_bisectionTail_ge`, `pbmHellingerGap_eq_sq_sqrt_sub_add`,
   `pbmHellingerGap_sub_sq_sqrt_isBigO`, `tendsto_pbmMeasure_posterior_bisectionTail_mul_ge`, and
   `exists_rate_tendsto_pbmMeasure_posterior_bisectionTail_ge`.
-/

@[expose] public section

namespace Papers.arxiv_1810_09533

open MeasureTheory Measure Filter Asymptotics ProbabilityTheory
open scoped ENNReal Finset NNReal SimpleGraph

/-! ### 1. Disagreement edge finsets and exact likelihood ratio -/

section LikelihoodRatio

private def sym2PairImage {α : Type*} [DecidableEq α] (U V : Finset α) : Finset (Sym2 α) :=
  (U ×ˢ V).image (fun p ↦ s(p.1, p.2))

private lemma mem_sym2PairImage_iff {α : Type*} [DecidableEq α] {U V : Finset α} {i j : α} :
    s(i, j) ∈ sym2PairImage U V ↔ (i ∈ U ∧ j ∈ V) ∨ (i ∈ V ∧ j ∈ U) := by
  simp only [sym2PairImage, Finset.mem_image, Finset.mem_product, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact ⟨i, j, ⟨hi, hj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, i, ⟨hj, hi⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma card_sym2PairImage {α : Type*} [DecidableEq α] {U V : Finset α}
    (hdisj : Disjoint U V) : (sym2PairImage U V).card = U.card * V.card := by
  rw [sym2PairImage, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h1.2 (Finset.disjoint_left.mp hdisj h2.1)

/-- Off-diagonal vertex pairs $A_n(\theta_0, \theta)$ that lie in the same community under
$\theta_0$ and in different communities under $\theta$. -/
def pbmChangeToBetweenFinset {n : ℕ} (θ₀ θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter
    (fun e ↦ Sym2.lift ⟨fun i j ↦ decide (θ₀.SameClass i j ∧ ¬ θ.SameClass i j), fun _ _ ↦ by
      simp only [BisectionClass.sameClass_comm]⟩ e = true)

/-- Definitional unfolding of `pbmChangeToBetweenFinset`. -/
theorem pbmChangeToBetweenFinset_def {n : ℕ} (θ₀ θ : BisectionClass n) :
    pbmChangeToBetweenFinset θ₀ θ = (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter
      (fun e ↦ Sym2.lift ⟨fun i j ↦ decide (θ₀.SameClass i j ∧ ¬ θ.SameClass i j), fun _ _ ↦ by
        simp only [BisectionClass.sameClass_comm]⟩ e = true) := rfl

/-- Membership characterization for `pbmChangeToBetweenFinset`. -/
@[simp, grind =]
theorem mem_pbmChangeToBetweenFinset_iff {n : ℕ} {θ₀ θ : BisectionClass n}
    {i j : Fin (2 * n)} :
    s(i, j) ∈ pbmChangeToBetweenFinset θ₀ θ ↔ i ≠ j ∧ θ₀.SameClass i j ∧ ¬ θ.SameClass i j := by
  simp [pbmChangeToBetweenFinset_def]

/-- Off-diagonal vertex pairs $B_n(\theta_0, \theta)$ that lie in different communities under
$\theta_0$ and in the same community under $\theta$. -/
def pbmChangeToWithinFinset {n : ℕ} (θ₀ θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter
    (fun e ↦ Sym2.lift ⟨fun i j ↦ decide (¬ θ₀.SameClass i j ∧ θ.SameClass i j), fun _ _ ↦ by
      simp only [BisectionClass.sameClass_comm]⟩ e = true)

/-- Definitional unfolding of `pbmChangeToWithinFinset`. -/
theorem pbmChangeToWithinFinset_def {n : ℕ} (θ₀ θ : BisectionClass n) :
    pbmChangeToWithinFinset θ₀ θ = (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter
      (fun e ↦ Sym2.lift ⟨fun i j ↦ decide (¬ θ₀.SameClass i j ∧ θ.SameClass i j), fun _ _ ↦ by
        simp only [BisectionClass.sameClass_comm]⟩ e = true) := rfl

/-- Membership characterization for `pbmChangeToWithinFinset`. -/
@[simp, grind =]
theorem mem_pbmChangeToWithinFinset_iff {n : ℕ} {θ₀ θ : BisectionClass n}
    {i j : Fin (2 * n)} :
    s(i, j) ∈ pbmChangeToWithinFinset θ₀ θ ↔ i ≠ j ∧ ¬ θ₀.SameClass i j ∧ θ.SameClass i j := by
  simp [pbmChangeToWithinFinset_def]

/-- `pbmChangeToBetweenFinset θ₀ θ` and `pbmChangeToWithinFinset θ₀ θ` are disjoint. -/
theorem disjoint_pbmChangeToBetweenFinset_pbmChangeToWithinFinset {n : ℕ}
    (θ₀ θ : BisectionClass n) :
    Disjoint (pbmChangeToBetweenFinset θ₀ θ) (pbmChangeToWithinFinset θ₀ θ) := by
  refine Finset.disjoint_left.mpr fun e hA hB ↦ ?_
  induction e using Sym2.ind with | _ i j =>
  exact (mem_pbmChangeToWithinFinset_iff.mp hB).2.1 (mem_pbmChangeToBetweenFinset_iff.mp hA).2.1

/-- When `bisectionDist θ₀ θ = k`, `pbmChangeToBetweenFinset θ₀ θ` has cardinality
`2 * k * (n - k)`. -/
theorem card_pbmChangeToBetweenFinset {n k : ℕ} {θ₀ θ : BisectionClass n}
    (hk : bisectionDist θ₀ θ = k) :
    (pbmChangeToBetweenFinset θ₀ θ).card = 2 * k * (n - k) := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  obtain ⟨θ', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ
  have hd : pairExchangeVecDist θ₀' θ' = k := hr.trans hk
  let z00 := θ₀'.classZeroFinset ∩ θ'.classZeroFinset
  let z01 := θ₀'.classZeroFinset \ θ'.classZeroFinset
  let z11 := θ₀'.classOneFinset ∩ θ'.classOneFinset
  let z10 := θ₀'.classOneFinset \ θ'.classOneFinset
  have hd0 : Disjoint z00 z01 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd1 : Disjoint z11 z10 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : pbmChangeToBetweenFinset (⟦θ₀'⟧ : BisectionClass n) ⟦θ'⟧ =
      sym2PairImage z00 z01 ∪ sym2PairImage z11 z10 := by
    ext e; induction e using Sym2.ind with | _ i j =>
    rw [mem_pbmChangeToBetweenFinset_iff, Finset.mem_union, mem_sym2PairImage_iff,
      mem_sym2PairImage_iff]
    simp only [BisectionClass.sameClass_mk, z00, z01, z11, z10, Finset.mem_inter,
      Finset.mem_sdiff, BalancedBisectionVec.mem_classZeroFinset_iff,
      BalancedBisectionVec.mem_classOneFinset_iff]
    refine ⟨fun ⟨_, h0, _h1⟩ ↦ ?_, fun h ↦ ?_⟩
    · cases h0i : θ₀' i <;> cases h0j : θ₀' j <;> cases h1i : θ' i <;> cases h1j : θ' j <;>
        simp_all
    · refine ⟨fun heq ↦ ?_, ?_⟩
      · subst heq; rcases h with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
          cases h0i : θ₀' i <;> cases h1i : θ' i <;> simp_all
      · rcases h with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
          cases h0i : θ₀' i <;> cases h0j : θ₀' j <;> cases h1i : θ' i <;> cases h1j : θ' j <;>
          simp_all
  have hdisjU : Disjoint (sym2PairImage z00 z01) (sym2PairImage z11 z10) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    induction e using Sym2.ind with | _ i j =>
    rw [mem_sym2PairImage_iff] at h1 h2
    have h0i : θ₀' i = false := by
      rcases h1 with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
        simp_all [z00, z01, BalancedBisectionVec.mem_classZeroFinset_iff]
    have h1i : θ₀' i = true := by
      rcases h2 with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
        simp_all [z11, z10, BalancedBisectionVec.mem_classOneFinset_iff]
    simp_all
  rw [hunion, Finset.card_union_of_disjoint hdisjU, card_sym2PairImage hd0,
    card_sym2PairImage hd1,
    show z00.card = n - k by rw [← hd]; exact card_inter_classZeroFinset _ _,
    show z01.card = k by rw [← hd, pairExchangeVecDist_def],
    show z11.card = n - k by rw [← hd]; exact card_inter_classOneFinset _ _,
    show z10.card = k by rw [← hd]; exact card_sdiff_classOneFinset _ _]; ring

/-- When `bisectionDist θ₀ θ = k`, `pbmChangeToWithinFinset θ₀ θ` has cardinality
`2 * k * (n - k)`. -/
theorem card_pbmChangeToWithinFinset {n k : ℕ} {θ₀ θ : BisectionClass n}
    (hk : bisectionDist θ₀ θ = k) :
    (pbmChangeToWithinFinset θ₀ θ).card = 2 * k * (n - k) := by
  have heq : pbmChangeToWithinFinset θ₀ θ = pbmChangeToBetweenFinset θ θ₀ := by
    ext e; induction e using Sym2.ind with | _ i j =>
    simp only [mem_pbmChangeToWithinFinset_iff, mem_pbmChangeToBetweenFinset_iff]; tauto
  rw [heq, card_pbmChangeToBetweenFinset ((bisectionDist_comm θ θ₀).trans hk)]

private lemma prod_ratio_eq_zpow {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {M S T : ℕ} (hS : S ≤ M) (hT : T ≤ M) :
    ((q : ℝ) / (p : ℝ)) ^ S * ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (M - S) *
      (((p : ℝ) / (q : ℝ)) ^ T * ((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ (M - T)) =
    (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ ((S : ℤ) - (T : ℤ)) := by
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  set r : ℝ := ((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))
  have hr_pos : 0 < r := mul_pos (div_pos hp1' hp0) (div_pos hq0 hq1')
  set b : ℝ := (1 - (q : ℝ)) / (1 - (p : ℝ))
  have hb_ne : b ≠ 0 := (div_pos hq1' hp1').ne'
  have hb_inv : (1 - (p : ℝ)) / (1 - (q : ℝ)) = b⁻¹ := by simp [b, inv_div]
  have h1 : ((q : ℝ) / (p : ℝ)) * b⁻¹ = r := by simp only [r, b, inv_div]; ring
  have h2 : ((p : ℝ) / (q : ℝ)) * b = r⁻¹ := by simp only [r, b, mul_inv, inv_div]; ring
  have hM : b ^ M * (b⁻¹) ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb_ne, one_pow]
  have hS_split : b ^ (M - S) = b ^ M * (b⁻¹) ^ S := by
    have hmul : b ^ S * b ^ (M - S) = b ^ M := by rw [← pow_add, Nat.add_sub_of_le hS]
    calc b ^ (M - S) = (b⁻¹) ^ S * (b ^ S * b ^ (M - S)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb_ne, one_pow, one_mul]
      _ = b ^ M * (b⁻¹) ^ S := by rw [hmul, mul_comm]
  have hT_split : (b⁻¹) ^ (M - T) = (b⁻¹) ^ M * b ^ T := by
    have hmul : (b⁻¹) ^ T * (b⁻¹) ^ (M - T) = (b⁻¹) ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hT]
    calc (b⁻¹) ^ (M - T) = b ^ T * ((b⁻¹) ^ T * (b⁻¹) ^ (M - T)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb_ne, one_pow, one_mul]
      _ = (b⁻¹) ^ M * b ^ T := by rw [hmul, mul_comm]
  rw [hb_inv]
  calc ((q : ℝ) / (p : ℝ)) ^ S * b ^ (M - S) * (((p : ℝ) / (q : ℝ)) ^ T * (b⁻¹) ^ (M - T))
      = (((q : ℝ) / (p : ℝ)) * b⁻¹) ^ S * (((p : ℝ) / (q : ℝ)) * b) ^ T * (b ^ M * (b⁻¹) ^ M) := by
        rw [hS_split, hT_split, mul_pow, mul_pow]; ring
    _ = r ^ S * (r⁻¹) ^ T := by rw [h1, h2, hM, mul_one]
    _ = r ^ ((S : ℤ) - (T : ℤ)) := by
        rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- Exact likelihood ratio formula (Section 2.3, Eq. (10)): for `p, q ∈ (0, 1)` and
`bisectionDist θ₀ θ = k`, the likelihood ratio `pbmLikelihood p q θ G / pbmLikelihood p q θ₀ G`
equals `(((1 - p) / p) * (q / (1 - q))) ^ ((S : ℤ) - (T : ℤ))` where
`S = #(pbmChangeToBetweenFinset θ₀ θ ∩ G.edgeFinset)` and
`T = #(pbmChangeToWithinFinset θ₀ θ ∩ G.edgeFinset)`. -/
theorem pbmLikelihood_div_eq_zpow {n k : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {θ₀ θ : BisectionClass n} (hk : bisectionDist θ₀ θ = k)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] :
    pbmLikelihood p q θ G / pbmLikelihood p q θ₀ G =
      (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^
        ((((pbmChangeToBetweenFinset θ₀ θ ∩ G.edgeFinset).card : ℤ)) -
          (((pbmChangeToWithinFinset θ₀ θ ∩ G.edgeFinset).card : ℤ))) := by
  let U := SimpleGraph.nonDiagSym2Finset (Fin (2 * n))
  let A := pbmChangeToBetweenFinset θ₀ θ
  let B := pbmChangeToWithinFinset θ₀ θ
  let w : BisectionClass n → Sym2 (Fin (2 * n)) → ℝ := fun η e ↦
    if e ∈ G.edgeSet then (pbmEdgeProb p q η e : ℝ) else 1 - (pbmEdgeProb p q η e : ℝ)
  have hprod : pbmLikelihood p q θ G / pbmLikelihood p q θ₀ G = ∏ e ∈ U, (w θ e / w θ₀ e) := by
    rw [pbmLikelihood_def, pbmLikelihood_def, SimpleGraph.inhomogeneousWeight_def,
      SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_div_distrib]
  have hAB_sub : A ∪ B ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
  rw [hprod, ← Finset.prod_sdiff hAB_sub]
  have hrest : ∏ e ∈ U \ (A ∪ B), (w θ e / w θ₀ e) = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
    induction e using Sym2.ind with | _ i j =>
    have hnd : i ≠ j := by simpa [U] using he.1
    have hnotA : ¬ (θ₀.SameClass i j ∧ ¬ θ.SameClass i j) := fun h ↦
      he.2.1 (mem_pbmChangeToBetweenFinset_iff.mpr ⟨hnd, h.1, h.2⟩)
    have hnotB : ¬ (¬ θ₀.SameClass i j ∧ θ.SameClass i j) := fun h ↦
      he.2.2 (mem_pbmChangeToWithinFinset_iff.mpr ⟨hnd, h.1, h.2⟩)
    have heqProb : pbmEdgeProb p q θ s(i, j) = pbmEdgeProb p q θ₀ s(i, j) := by
      simp only [pbmEdgeProb_mk]
      by_cases h0 : θ₀.SameClass i j <;> by_cases h1 : θ.SameClass i j <;> simp_all
    have hw0_ne : w θ₀ s(i, j) ≠ 0 := by
      dsimp only [w]
      split_ifs <;> rcases pbmEdgeProb_mem_range p q θ₀ s(i, j) with h | h <;> rw [h] <;> linarith
    have hweq : w θ s(i, j) = w θ₀ s(i, j) := by simp only [w, heqProb]
    rw [hweq]; exact div_self hw0_ne
  rw [hrest, one_mul,
    Finset.prod_union (disjoint_pbmChangeToBetweenFinset_pbmChangeToWithinFinset θ₀ θ)]
  have hA_prod : ∏ e ∈ A, (w θ e / w θ₀ e) =
      ((q : ℝ) / (p : ℝ)) ^ (A ∩ G.edgeFinset).card *
        ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (A.card - (A ∩ G.edgeFinset).card) := by
    have hterm : ∀ e ∈ A, w θ e / w θ₀ e =
        if e ∈ G.edgeSet then (q : ℝ) / (p : ℝ) else (1 - (q : ℝ)) / (1 - (p : ℝ)) := by
      intro e he; induction e using Sym2.ind with | _ i j =>
      obtain ⟨_, h0, h1⟩ := mem_pbmChangeToBetweenFinset_iff.mp he
      dsimp only [w]; simp only [pbmEdgeProb_mk, h0, h1, ↓reduceIte]; split_ifs <;> rfl
    have h1 : A.filter (· ∈ G.edgeSet) = A ∩ G.edgeFinset := by
      ext e; simp [SimpleGraph.mem_edgeFinset]
    have h2 : A.filter (· ∉ G.edgeSet) = A \ (A ∩ G.edgeFinset) := by
      ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]
  have hB_prod : ∏ e ∈ B, (w θ e / w θ₀ e) =
      ((p : ℝ) / (q : ℝ)) ^ (B ∩ G.edgeFinset).card *
        ((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ (B.card - (B ∩ G.edgeFinset).card) := by
    have hterm : ∀ e ∈ B, w θ e / w θ₀ e =
        if e ∈ G.edgeSet then (p : ℝ) / (q : ℝ) else (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
      intro e he; induction e using Sym2.ind with | _ i j =>
      obtain ⟨_, h0, h1⟩ := mem_pbmChangeToWithinFinset_iff.mp he
      dsimp only [w]; simp only [pbmEdgeProb_mk, h0, h1, ↓reduceIte]; split_ifs <;> rfl
    have h1 : B.filter (· ∈ G.edgeSet) = B ∩ G.edgeFinset := by
      ext e; simp [SimpleGraph.mem_edgeFinset]
    have h2 : B.filter (· ∉ G.edgeSet) = B \ (B ∩ G.edgeFinset) := by
      ext e; simp [SimpleGraph.mem_edgeFinset]
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]
  rw [hA_prod, hB_prod, card_pbmChangeToBetweenFinset hk, card_pbmChangeToWithinFinset hk]
  exact prod_ratio_eq_zpow hp0 hp1 hq0 hq1
    ((Finset.card_le_card Finset.inter_subset_left).trans_eq (card_pbmChangeToBetweenFinset hk))
    ((Finset.card_le_card Finset.inter_subset_left).trans_eq (card_pbmChangeToWithinFinset hk))

end LikelihoodRatio

/-! ### 2. Hellinger gap and two-point testing-power bound -/

section TestingPower

/-- Squared Hellinger-type gap $\mu(p, q) = p + q - 2pq - 2\sqrt{p(1-p)q(1-q)}$ governing the
testing-power exponent in the planted bisection model. -/
noncomputable def pbmHellingerGap (p q : unitInterval) : ℝ :=
  (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) * (q : ℝ) -
    2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) * (1 - (q : ℝ)))

/-- Definitional unfolding of `pbmHellingerGap`. -/
theorem pbmHellingerGap_def (p q : unitInterval) :
    pbmHellingerGap p q =
      (p : ℝ) + (q : ℝ) - 2 * (p : ℝ) * (q : ℝ) -
        2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) * (1 - (q : ℝ))) := rfl

/-- Hellinger affinity factorization `1 - pbmHellingerGap p q = (√(pq) + √((1-p)(1-q))) ^ 2`. -/
theorem one_sub_pbmHellingerGap (p q : unitInterval) :
    1 - pbmHellingerGap p q =
      (Real.sqrt ((p : ℝ) * (q : ℝ)) + Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) ^ 2 := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hsq1 : Real.sqrt ((p : ℝ) * (q : ℝ)) ^ 2 = (p : ℝ) * (q : ℝ) :=
    Real.sq_sqrt (mul_nonneg hp0 hq0)
  have hsq2 : Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ))) ^ 2 = (1 - (p : ℝ)) * (1 - (q : ℝ)) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr q.2.2))
  have hmul : Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ))) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) * (1 - (q : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [pbmHellingerGap_def]; linarith [show
    (Real.sqrt ((p : ℝ) * (q : ℝ)) + Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) ^ 2 =
      Real.sqrt ((p : ℝ) * (q : ℝ)) ^ 2 +
        2 * (Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) +
        Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ))) ^ 2 by ring]

/-- `pbmHellingerGap p q` lies in `[0, 1]` for all `p, q : unitInterval`. -/
theorem pbmHellingerGap_mem_Icc (p q : unitInterval) :
    pbmHellingerGap p q ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · have hp0 : 0 ≤ (p : ℝ) := p.2.1; have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hq0 : 0 ≤ (q : ℝ) := q.2.1; have hq1 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    have hsq : 0 ≤ (Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) -
        Real.sqrt ((q : ℝ) * (1 - (p : ℝ)))) ^ 2 := sq_nonneg _
    have hsq1 : Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) ^ 2 = (p : ℝ) * (1 - (q : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt ((q : ℝ) * (1 - (p : ℝ))) ^ 2 = (q : ℝ) * (1 - (p : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) * Real.sqrt ((q : ℝ) * (1 - (p : ℝ))) =
        Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) * (1 - (q : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [pbmHellingerGap_def]; linarith [show
      (Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) - Real.sqrt ((q : ℝ) * (1 - (p : ℝ)))) ^ 2 =
        Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) ^ 2 -
          2 * (Real.sqrt ((p : ℝ) * (1 - (q : ℝ))) * Real.sqrt ((q : ℝ) * (1 - (p : ℝ)))) +
          Real.sqrt ((q : ℝ) * (1 - (p : ℝ))) ^ 2 by ring]
  · have h := one_sub_pbmHellingerGap p q
    have hsq : 0 ≤ 1 - pbmHellingerGap p q := h ▸ sq_nonneg _
    linarith

private lemma sum_prod_ite_edgeSet_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {a b : Sym2 V → ℝ} (ha : ∀ e ∈ SimpleGraph.nonDiagSym2Finset V, 0 ≤ a e)
    (hb : ∀ e ∈ SimpleGraph.nonDiagSym2Finset V, 0 ≤ b e) :
    ∑ G : SimpleGraph V,
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
      ∏ e ∈ SimpleGraph.nonDiagSym2Finset V, (a e + b e) := by
  classical
  by_cases hex : ∃ e₀ ∈ SimpleGraph.nonDiagSym2Finset V, a e₀ + b e₀ = 0
  · obtain ⟨e₀, he₀, h0⟩ := hex
    have ha0 : a e₀ = 0 := le_antisymm (by linarith [hb e₀ he₀]) (ha e₀ he₀)
    have hb0 : b e₀ = 0 := le_antisymm (by linarith [ha e₀ he₀]) (hb e₀ he₀)
    have hL : ∀ G : SimpleGraph V,
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) = 0 := fun G ↦
      Finset.prod_eq_zero he₀ (by split_ifs <;> assumption)
    simp_rw [hL, Finset.sum_const_zero]
    exact (Finset.prod_eq_zero he₀ h0).symm
  · push Not at hex
    have hpos : ∀ e ∈ SimpleGraph.nonDiagSym2Finset V, 0 < a e + b e := fun e he ↦
      lt_of_le_of_ne (add_nonneg (ha e he) (hb e he)) (hex e he).symm
    let r : Sym2 V → unitInterval := fun e ↦
      if he : e ∈ SimpleGraph.nonDiagSym2Finset V then
        ⟨a e / (a e + b e), div_nonneg (ha e he) (hpos e he).le,
          (div_le_one (hpos e he)).mpr (le_add_of_nonneg_right (hb e he))⟩
      else 0
    have hG : ∀ G : SimpleGraph V,
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset V, (a e + b e)) *
          SimpleGraph.inhomogeneousWeight r G := by
      intro G
      rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hr_val : (r e : ℝ) = a e / (a e + b e) := by simp only [r, he, ↓reduceDIte]
      have h1r_val : 1 - (r e : ℝ) = b e / (a e + b e) := by
        rw [hr_val, one_sub_div (hpos e he).ne', add_sub_cancel_left]
      by_cases heG : e ∈ G.edgeSet
      · simp only [heG, ↓reduceIte, hr_val, mul_div_cancel₀ _ (hpos e he).ne']
      · simp only [heG, ↓reduceIte, h1r_val, mul_div_cancel₀ _ (hpos e he).ne']
    simp_rw [hG, ← Finset.mul_sum, SimpleGraph.sum_inhomogeneousWeight_eq_one, mul_one]

/-- Hellinger affinity sum across all `2 * n`-vertex graphs at pair-exchange distance `k`:
`∑ G, √(pbmLikelihood p q θ₀ G * pbmLikelihood p q θ G) =`
`(1 - pbmHellingerGap p q) ^ (2 * k * (n - k))`. -/
theorem sum_sqrt_pbmLikelihood_mul {n k : ℕ} (p q : unitInterval)
    {θ₀ θ : BisectionClass n} (hk : bisectionDist θ₀ θ = k) :
    ∑ G : SimpleGraph (Fin (2 * n)),
        Real.sqrt (pbmLikelihood p q θ₀ G * pbmLikelihood p q θ G) =
      (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
  classical
  let U := SimpleGraph.nonDiagSym2Finset (Fin (2 * n))
  let a : Sym2 (Fin (2 * n)) → ℝ := fun e ↦
    Real.sqrt ((pbmEdgeProb p q θ₀ e : ℝ) * (pbmEdgeProb p q θ e : ℝ))
  let b : Sym2 (Fin (2 * n)) → ℝ := fun e ↦
    Real.sqrt ((1 - (pbmEdgeProb p q θ₀ e : ℝ)) * (1 - (pbmEdgeProb p q θ e : ℝ)))
  have hterm : ∀ G : SimpleGraph (Fin (2 * n)),
      Real.sqrt (pbmLikelihood p q θ₀ G * pbmLikelihood p q θ G) =
        ∏ e ∈ U, @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e) := by
    intro G
    rw [pbmLikelihood_def, pbmLikelihood_def, SimpleGraph.inhomogeneousWeight_def,
      SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_mul_distrib, Real.sqrt_prod]
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases heG : e ∈ G.edgeSet <;> simp [heG, a, b]
    · intro e _
      refine mul_nonneg ?_ ?_
      · split_ifs
        · exact (pbmEdgeProb p q θ₀ e).2.1
        · exact sub_nonneg.mpr (pbmEdgeProb p q θ₀ e).2.2
      · split_ifs
        · exact (pbmEdgeProb p q θ e).2.1
        · exact sub_nonneg.mpr (pbmEdgeProb p q θ e).2.2
  simp_rw [hterm]
  rw [sum_prod_ite_edgeSet_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)]
  let A := pbmChangeToBetweenFinset θ₀ θ
  let B := pbmChangeToWithinFinset θ₀ θ
  have hAB_sub : A ∪ B ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
  rw [← Finset.prod_sdiff hAB_sub]
  have hrest : ∏ e ∈ U \ (A ∪ B), (a e + b e) = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at he
    induction e using Sym2.ind with | _ i j =>
    have hnd : i ≠ j := by simpa [U] using he.1
    have hnotA : ¬ (θ₀.SameClass i j ∧ ¬ θ.SameClass i j) := fun h ↦
      he.2.1 (mem_pbmChangeToBetweenFinset_iff.mpr ⟨hnd, h.1, h.2⟩)
    have hnotB : ¬ (¬ θ₀.SameClass i j ∧ θ.SameClass i j) := fun h ↦
      he.2.2 (mem_pbmChangeToWithinFinset_iff.mpr ⟨hnd, h.1, h.2⟩)
    have heqProb : pbmEdgeProb p q θ s(i, j) = pbmEdgeProb p q θ₀ s(i, j) := by
      simp only [pbmEdgeProb_mk]
      by_cases h0 : θ₀.SameClass i j <;> by_cases h1 : θ.SameClass i j <;> simp_all
    dsimp only [a, b]
    rw [heqProb, Real.sqrt_mul_self (pbmEdgeProb p q θ₀ s(i, j)).2.1,
      Real.sqrt_mul_self (sub_nonneg.mpr (pbmEdgeProb p q θ₀ s(i, j)).2.2), add_sub_cancel]
  rw [hrest, one_mul,
    Finset.prod_union (disjoint_pbmChangeToBetweenFinset_pbmChangeToWithinFinset θ₀ θ)]
  set c := Real.sqrt ((p : ℝ) * (q : ℝ)) + Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))
  have hA_val : ∀ e ∈ A, a e + b e = c := by
    intro e he; induction e using Sym2.ind with | _ i j =>
    obtain ⟨_, h0, h1⟩ := mem_pbmChangeToBetweenFinset_iff.mp he
    simp [a, b, c, pbmEdgeProb_mk, h0, h1]
  have hB_val : ∀ e ∈ B, a e + b e = c := by
    intro e he; induction e using Sym2.ind with | _ i j =>
    obtain ⟨_, h0, h1⟩ := mem_pbmChangeToWithinFinset_iff.mp he
    simp [a, b, c, pbmEdgeProb_mk, h0, h1, mul_comm]
  rw [Finset.prod_congr rfl hA_val, Finset.prod_congr rfl hB_val, Finset.prod_const,
    Finset.prod_const, card_pbmChangeToBetweenFinset hk, card_pbmChangeToWithinFinset hk,
    ← pow_add, ← two_mul, pow_mul]
  dsimp only [c]; rw [one_sub_pbmHellingerGap]

/-- Hellinger two-point testing-power bound (Section 2.3, Lemma 2.5): for any
`p, q : unitInterval` and `θ₀, θ : BisectionClass n` at pair-exchange distance `k`, the
likelihood-ratio test achieves sum of Type-I and Type-II error probabilities at most
`(1 - pbmHellingerGap p q) ^ (2 * k * (n - k))`. -/
theorem exists_pbm_pair_test_le {n k : ℕ} (p q : unitInterval) {θ₀ θ : BisectionClass n}
    (hk : bisectionDist θ₀ θ = k) :
    ∃ φ : SimpleGraph (Fin (2 * n)) → ℝ, (∀ G, φ G ∈ Set.Icc 0 1) ∧
      (∫ G, φ G ∂pbmMeasure p q θ₀) + (∫ G, (1 - φ G) ∂pbmMeasure p q θ) ≤
        (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
  let φ : SimpleGraph (Fin (2 * n)) → ℝ := fun G ↦
    if pbmLikelihood p q θ₀ G ≤ pbmLikelihood p q θ G then 1 else 0
  refine ⟨φ, fun G ↦ by dsimp only [φ]; split_ifs <;> norm_num, ?_⟩
  rw [integral_pbmMeasure, integral_pbmMeasure, ← Finset.sum_add_distrib]
  have hpt : ∀ G : SimpleGraph (Fin (2 * n)),
      pbmLikelihood p q θ₀ G * φ G + pbmLikelihood p q θ G * (1 - φ G) ≤
        Real.sqrt (pbmLikelihood p q θ₀ G * pbmLikelihood p q θ G) := by
    intro G
    have hmin : pbmLikelihood p q θ₀ G * φ G + pbmLikelihood p q θ G * (1 - φ G) =
        min (pbmLikelihood p q θ₀ G) (pbmLikelihood p q θ G) := by
      dsimp only [φ]; split_ifs with hle
      · rw [mul_one, sub_self, mul_zero, add_zero, min_eq_left hle]
      · rw [mul_zero, sub_zero, mul_one, zero_add, min_eq_right (le_of_not_ge hle)]
    rw [hmin]
    have hnn : 0 ≤ min (pbmLikelihood p q θ₀ G) (pbmLikelihood p q θ G) :=
      le_min (pbmLikelihood_nonneg p q θ₀ G) (pbmLikelihood_nonneg p q θ G)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by
      rw [sq]
      exact mul_le_mul (min_le_left (pbmLikelihood p q θ₀ G) (pbmLikelihood p q θ G))
        (min_le_right (pbmLikelihood p q θ₀ G) (pbmLikelihood p q θ G)) hnn
        (pbmLikelihood_nonneg p q θ₀ G))
  exact (Finset.sum_le_sum fun G _ ↦ hpt G).trans_eq (sum_sqrt_pbmLikelihood_mul p q hk)

end TestingPower

/-! ### 3. Posterior tail sum bound and exact recovery -/

section ExactRecovery

private lemma isBayesPosterior_pbm {n : ℕ} (p q : unitInterval) :
    IsBayesPosterior (pbmUniformPrior n) (pbmKernel p q) (pbmPosteriorKernel p q) :=
  isBayesPosterior_iff_compProd_eq.mpr (map_swap_compProd_pbmKernel p q).symm

/-- Shell-summed posterior tail inequality: the expected posterior probability of
`bisectionTail θ₀ k₀` under `pbmMeasure p q θ₀` is bounded by
`∑ k ∈ Finset.Icc k₀ (n / 2),`
`((n.choose k : ℝ) ^ 2) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k))`. -/
theorem integral_pbmPosterior_bisectionTail_le {n k₀ : ℕ} (p q : unitInterval)
    (θ₀ : BisectionClass n) :
    ∫ G, (pbmPosterior p q G).real (bisectionTail θ₀ k₀) ∂pbmMeasure p q θ₀ ≤
      ∑ k ∈ Finset.Icc k₀ (n / 2),
        ((n.choose k : ℝ) ^ 2) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
  have hcoe : (bisectionTail θ₀ k₀ : Set (BisectionClass n)) =
      ⋃ k ∈ Finset.Icc k₀ (n / 2), (bisectionShell θ₀ k : Set (BisectionClass n)) := by
    ext θ; simp only [Finset.mem_coe, mem_bisectionTail_iff, Set.mem_iUnion, Finset.mem_Icc,
      mem_bisectionShell_iff]
    exact ⟨fun hk ↦ ⟨bisectionDist θ θ₀, ⟨hk, bisectionDist_le_div_two θ θ₀⟩, rfl⟩,
      fun ⟨k, hk, h⟩ ↦ h ▸ hk.1⟩
  have hsumG : ∀ G : SimpleGraph (Fin (2 * n)),
      (pbmPosterior p q G).real (bisectionTail θ₀ k₀) =
        ∑ k ∈ Finset.Icc k₀ (n / 2), (pbmPosterior p q G).real (bisectionShell θ₀ k) := fun G ↦ by
    rw [hcoe, measureReal_biUnion_finset
      (fun _ _ _ _ h ↦ Finset.disjoint_coe.mpr
        (pairwiseDisjoint_bisectionShell θ₀ Set.univ trivial trivial h))
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  simp_rw [hsumG]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hne : (bisectionShell θ₀ k).Nonempty
  · choose φθ hφθ_mem hφθ_le using fun θ : BisectionClass n ↦
      exists_pbm_pair_test_le (n := n) (k := bisectionDist θ₀ θ) p q rfl
    let φk : SimpleGraph (Fin (2 * n)) → ℝ := fun G ↦
      (bisectionShell θ₀ k).sup' hne (fun θ ↦ φθ θ G)
    have hφk_mem : ∀ G, φk G ∈ Set.Icc 0 1 := fun G ↦ by
      obtain ⟨θ₁, hθ₁⟩ := hne
      have hge0 : 0 ≤ φk G :=
        (hφθ_mem θ₁ G).1.trans (Finset.le_sup' (fun θ ↦ φθ θ G) hθ₁)
      have hle1 : φk G ≤ 1 :=
        Finset.sup'_le ⟨θ₁, hθ₁⟩ (fun θ ↦ φθ θ G) fun θ _ ↦ (hφθ_mem θ G).2
      exact ⟨hge0, hle1⟩
    have hbase := (isBayesPosterior_pbm p q).integral_posterior_uniform_le_sum_test
      θ₀ (bisectionShell θ₀ k) (Measurable.of_discrete) hφk_mem
    change ∫ G, (pbmPosterior p q G).real (bisectionShell θ₀ k) ∂pbmMeasure p q θ₀ ≤
      ∫ G, φk G ∂pbmMeasure p q θ₀ +
        ∑ θ ∈ bisectionShell θ₀ k, ∫ G, (1 - φk G) ∂pbmMeasure p q θ at hbase
    have h1 : ∫ G, φk G ∂pbmMeasure p q θ₀ ≤
        ∑ θ ∈ bisectionShell θ₀ k, ∫ G, φθ θ G ∂pbmMeasure p q θ₀ := by
      rw [← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact integral_mono Integrable.of_finite Integrable.of_finite fun G ↦
        Finset.sup'_le hne (fun θ ↦ φθ θ G) fun θ hθ ↦
          Finset.single_le_sum (fun η _ ↦ (hφθ_mem η G).1) hθ
    have h2 : ∑ θ ∈ bisectionShell θ₀ k, ∫ G, (1 - φk G) ∂pbmMeasure p q θ ≤
        ∑ θ ∈ bisectionShell θ₀ k, ∫ G, (1 - φθ θ G) ∂pbmMeasure p q θ :=
      Finset.sum_le_sum fun θ hθ ↦ integral_mono Integrable.of_finite Integrable.of_finite
        fun G ↦ sub_le_sub_left (Finset.le_sup' (fun η ↦ φθ η G) hθ) 1
    have h3 : ∑ θ ∈ bisectionShell θ₀ k,
        ((∫ G, φθ θ G ∂pbmMeasure p q θ₀) + (∫ G, (1 - φθ θ G) ∂pbmMeasure p q θ)) ≤
        ∑ _ ∈ bisectionShell θ₀ k, (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
      refine Finset.sum_le_sum fun θ hθ ↦ ?_
      have hd : bisectionDist θ₀ θ = k :=
        (bisectionDist_comm θ₀ θ).trans (mem_bisectionShell_iff.mp hθ)
      simpa [hd] using hφθ_le θ
    have hgap_nn : 0 ≤ (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) :=
      pow_nonneg (sub_nonneg.mpr (pbmHellingerGap_mem_Icc p q).2) _
    calc ∫ G, (pbmPosterior p q G).real (bisectionShell θ₀ k) ∂pbmMeasure p q θ₀
        ≤ ∫ G, φk G ∂pbmMeasure p q θ₀ +
            ∑ θ ∈ bisectionShell θ₀ k, ∫ G, (1 - φk G) ∂pbmMeasure p q θ := hbase
      _ ≤ ∑ θ ∈ bisectionShell θ₀ k, ∫ G, φθ θ G ∂pbmMeasure p q θ₀ +
            ∑ θ ∈ bisectionShell θ₀ k, ∫ G, (1 - φθ θ G) ∂pbmMeasure p q θ := add_le_add h1 h2
      _ = ∑ θ ∈ bisectionShell θ₀ k,
            ((∫ G, φθ θ G ∂pbmMeasure p q θ₀) + (∫ G, (1 - φθ θ G) ∂pbmMeasure p q θ)) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ _ ∈ bisectionShell θ₀ k, (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := h3
      _ = ((bisectionShell θ₀ k).card : ℝ) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n.choose k : ℝ) ^ 2) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k)) := by
          gcongr; exact_mod_cast card_bisectionShell_le θ₀ k
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, measureReal_empty,
      integral_zero]
    positivity [sub_nonneg.mpr (pbmHellingerGap_mem_Icc p q).2]

private lemma choose_sq_le_two_mul_choose {n k : ℕ} :
    (n.choose k) ^ 2 ≤ (2 * n).choose (2 * k) := by
  have hadd : (n + n).choose (2 * k) =
      ∑ ij ∈ Finset.antidiagonal (2 * k), n.choose ij.1 * n.choose ij.2 :=
    Nat.add_choose_eq n n (2 * k)
  rw [← two_mul] at hadd; rw [hadd]
  have hmem : (k, k) ∈ Finset.antidiagonal (2 * k) := Finset.mem_antidiagonal.mpr (by omega)
  have hterm : n.choose k * n.choose k = (n.choose k) ^ 2 := (sq _).symm
  exact hterm ▸ Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ n.choose ij.1 * n.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) hmem

/-- Elementary exponential inequality (Appendix A, Lemma A.3): for every positive natural number
`r` and real number `x > -(r : ℝ)`, `(1 + x / r) ^ r ≤ Real.exp x`. -/
theorem one_add_div_pow_le_exp {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : -(r : ℝ) < x) :
    (1 + x / (r : ℝ)) ^ r ≤ Real.exp x := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hbase_nn : 0 ≤ 1 + x / (r : ℝ) := by
    have hx' : -(1 : ℝ) ≤ x / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
    linarith
  have h1 : 1 + x / (r : ℝ) ≤ Real.exp (x / (r : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (r : ℝ))]
  calc (1 + x / (r : ℝ)) ^ r
      ≤ (Real.exp (x / (r : ℝ))) ^ r := pow_le_pow_left₀ hbase_nn h1 r
    _ = Real.exp ((r : ℝ) * (x / (r : ℝ))) := (Real.exp_nat_mul (x / (r : ℝ)) r).symm
    _ = Real.exp x := by rw [mul_div_cancel₀ x hr_pos.ne']

private lemma sum_shell_bound_sharp_split {n : ℕ} (hn : 2 ≤ n) (p q : unitInterval) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hgap : (1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ) ≤ pbmHellingerGap p q) :
    (∑ k ∈ Finset.Icc 1 (n / 2),
      ((n.choose k : ℝ) ^ 2) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k))) ≤
    (Real.exp (2 * Real.exp (-(δ / 8) * Real.log (n : ℝ))) - 1) +
      Real.exp ((n : ℝ) * (2 * Real.log 2 - (δ / 4) * Real.log (n : ℝ))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set r : ℝ := 1 - pbmHellingerGap p q
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (pbmHellingerGap_mem_Icc p q).2
  have hr_le_exp : r ≤ Real.exp (-((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ))) :=
    calc r = 1 - pbmHellingerGap p q := rfl
      _ ≤ 1 - (1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ) := by linarith
      _ ≤ Real.exp (-((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)))]
  have hr_pow_le : ∀ m : ℕ,
      r ^ m ≤ Real.exp (-(m : ℝ) * ((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ))) := fun m ↦
    calc r ^ m
        ≤ (Real.exp (-((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)))) ^ m :=
          pow_le_pow_left₀ hr_nn hr_le_exp m
      _ = Real.exp ((m : ℝ) * (-((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)))) :=
          (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) * ((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ))) := by
          congr 1; ring
  let I₁ : Finset ℕ := (Finset.Icc 1 (n / 2)).filter (fun k : ℕ ↦ (k : ℝ) ≤ δ * (n : ℝ) / 4)
  let I₂ : Finset ℕ := (Finset.Icc 1 (n / 2)).filter (fun k : ℕ ↦ ¬ ((k : ℝ) ≤ δ * (n : ℝ) / 4))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n / 2))
    (fun k : ℕ ↦ (k : ℝ) ≤ δ * (n : ℝ) / 4)]
  refine add_le_add ?_ ?_
  · -- Step 1: small-distance shells `1 ≤ k ≤ δ * n / 4`
    set z : ℝ := Real.exp (-(1 + δ / 8) * Real.log (n : ℝ))
    have hz_pos : 0 < z := Real.exp_pos _
    have hterm1 : ∀ k ∈ I₁,
        ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)) ≤
          ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k) := by
      intro k hk
      obtain ⟨hkI, hk_small⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Icc] at hkI
      have hkn : k ≤ n := by omega
      have hnk_ge : (1 - δ / 4) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkn]; linarith
      have hprod_ge : 1 + δ / 8 ≤ (1 - δ / 4) * (1 + δ / 2) := by nlinarith
      have hpow_k : r ^ (2 * k * (n - k)) ≤ z ^ (2 * k) := by
        refine (hr_pow_le (2 * k * (n - k))).trans ?_
        dsimp only [z]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hcast : ((2 * k * (n - k) : ℕ) : ℝ) *
            ((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)) =
            (2 * (k : ℝ)) * ((((n - k : ℕ) : ℝ) / (n : ℝ)) * (1 + δ / 2)) * Real.log (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']
        have hratio_ge : 1 - δ / 4 ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_pos).mpr hnk_ge
        have hcoef_ge : 1 + δ / 8 ≤ (((n - k : ℕ) : ℝ) / (n : ℝ)) * (1 + δ / 2) :=
          hprod_ge.trans (mul_le_mul_of_nonneg_right hratio_ge (by linarith))
        have hmul_ge : (2 * (k : ℝ)) * (1 + δ / 8) * Real.log (n : ℝ) ≤
            (2 * (k : ℝ)) * ((((n - k : ℕ) : ℝ) / (n : ℝ)) * (1 + δ / 2)) * Real.log (n : ℝ) := by
          have hk_nn : 0 ≤ 2 * (k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_ge hk_nn) hlog_pos.le
        rw [neg_mul, hcast]
        push_cast
        linarith
      exact mul_le_mul (by exact_mod_cast choose_sq_le_two_mul_choose) hpow_k
        (pow_nonneg hr_nn _) (by positivity)
    have hstep2 : (∑ k ∈ I₁, ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k)) ≤
        ∑ l ∈ Finset.Icc 1 (2 * n), ((2 * n).choose l : ℝ) * z ^ l := by
      calc ∑ k ∈ I₁, ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k)
          = ∑ l ∈ I₁.image (fun k ↦ 2 * k), ((2 * n).choose l : ℝ) * z ^ l := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h]
        _ ≤ ∑ l ∈ Finset.Icc 1 (2 * n), ((2 * n).choose l : ℝ) * z ^ l :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
              have hkI := (Finset.mem_filter.mp hk).1
              rw [Finset.mem_Icc] at hkI ⊢; omega) (fun _ _ _ ↦ by positivity)
    have hbinom : (1 + z) ^ (2 * n) =
        1 + ∑ l ∈ Finset.Icc 1 (2 * n), ((2 * n).choose l : ℝ) * z ^ l := by
      rw [add_comm 1 z, add_pow]
      have hrange : Finset.range (2 * n + 1) = insert 0 (Finset.Icc 1 (2 * n)) := by
        ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h2nz : ((2 * n : ℕ) : ℝ) * z = 2 * Real.exp (-(δ / 8) * Real.log (n : ℝ)) := by
      have hne : (n : ℝ) * z = Real.exp (-(δ / 8) * Real.log (n : ℝ)) := by
        dsimp only [z]; nth_rw 1 [← Real.exp_log hn_pos]; rw [← Real.exp_add]; congr 1; ring
      push_cast; rw [mul_assoc, hne]
    have hexp_bound :
        (1 + z) ^ (2 * n) ≤ Real.exp (2 * Real.exp (-(δ / 8) * Real.log (n : ℝ))) := by
      have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_gt : -((2 * n : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) * z := by
        linarith [mul_pos h2n_pos hz_pos]
      have hA3 := one_add_div_pow_le_exp (r := 2 * n) (by omega) hx_gt
      rw [mul_div_cancel_left₀ z h2n_pos.ne', h2nz] at hA3
      exact hA3
    calc (∑ k ∈ I₁, ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)))
        ≤ ∑ k ∈ I₁, ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k) := Finset.sum_le_sum hterm1
      _ ≤ ∑ l ∈ Finset.Icc 1 (2 * n), ((2 * n).choose l : ℝ) * z ^ l := hstep2
      _ = (1 + z) ^ (2 * n) - 1 := by linarith
      _ ≤ Real.exp (2 * Real.exp (-(δ / 8) * Real.log (n : ℝ))) - 1 := by linarith
  · -- Step 2: large-distance shells `δ * n / 4 < k ≤ n / 2`
    have hterm2 : ∀ k ∈ I₂,
        ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)) ≤
          ((2 * n).choose (2 * k) : ℝ) *
            Real.exp (-((n : ℝ) * ((δ / 4) * Real.log (n : ℝ)))) := by
      intro k hk
      obtain ⟨hkI, hk_big⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Icc] at hkI
      have hk_gt : δ * (n : ℝ) / 4 < (k : ℝ) := lt_of_not_ge hk_big
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n - k) := by omega
        have hreal : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_k : r ^ (2 * k * (n - k)) ≤
          Real.exp (-((n : ℝ) * ((δ / 4) * Real.log (n : ℝ)))) := by
        refine (hr_pow_le (2 * k * (n - k))).trans (Real.exp_le_exp.mpr ?_)
        have h2knk_ge : (δ / 4) * (n : ℝ) ^ 2 ≤ ((2 * k * (n - k) : ℕ) : ℝ) := by
          push_cast
          nlinarith [hk_gt, hnk_ge]
        have h1d_ge : (1 : ℝ) ≤ 1 + δ / 2 := by linarith
        have hmul : (n : ℝ) * ((δ / 4) * Real.log (n : ℝ)) ≤
            ((2 * k * (n - k) : ℕ) : ℝ) * ((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)) := by
          calc (n : ℝ) * ((δ / 4) * Real.log (n : ℝ))
              = ((δ / 4) * (n : ℝ) ^ 2) * (1 * Real.log (n : ℝ) / (n : ℝ)) := by
                  field_simp [hn_pos.ne']
            _ ≤ ((2 * k * (n - k) : ℕ) : ℝ) * ((1 + δ / 2) * Real.log (n : ℝ) / (n : ℝ)) := by
                  gcongr
        linarith
      exact mul_le_mul (by exact_mod_cast choose_sq_le_two_mul_choose) hpow_k
        (pow_nonneg hr_nn _) (by positivity)
    have hsum_choose : (∑ k ∈ I₂, ((2 * n).choose (2 * k) : ℝ)) ≤ (2 : ℝ) ^ (2 * n) := by
      calc (∑ k ∈ I₂, ((2 * n).choose (2 * k) : ℝ))
          = ∑ l ∈ I₂.image (fun k ↦ 2 * k), ((2 * n).choose l : ℝ) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h]
        _ ≤ ∑ l ∈ Finset.range (2 * n + 1), ((2 * n).choose l : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
              have hkI := (Finset.mem_filter.mp hk).1
              rw [Finset.mem_Icc] at hkI
              rw [Finset.mem_range]; omega) (fun _ _ _ ↦ by positivity)
        _ = (2 : ℝ) ^ (2 * n) := by exact_mod_cast Nat.sum_range_choose (2 * n)
    have h2pow : (2 : ℝ) ^ (2 * n) = Real.exp ((n : ℝ) * (2 * Real.log 2)) := by
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (∑ k ∈ I₂, ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)))
        ≤ ∑ k ∈ I₂, ((2 * n).choose (2 * k) : ℝ) *
            Real.exp (-((n : ℝ) * ((δ / 4) * Real.log (n : ℝ)))) := Finset.sum_le_sum hterm2
      _ = (∑ k ∈ I₂, ((2 * n).choose (2 * k) : ℝ)) *
            Real.exp (-((n : ℝ) * ((δ / 4) * Real.log (n : ℝ)))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * n) * Real.exp (-((n : ℝ) * ((δ / 4) * Real.log (n : ℝ)))) := by gcongr
      _ = Real.exp ((n : ℝ) * (2 * Real.log 2 - (δ / 4) * Real.log (n : ℝ))) := by
          rw [h2pow, ← Real.exp_add]; congr 1; ring

/-- Expected posterior mass on `{θ₀ n}` converges to `1` under the sharp Chernoff–Hellinger
exact-recovery condition of Theorem 3.1 (Eq. (12)): `p_n = a_n n⁻¹ log n`, `q_n = b_n n⁻¹ log n`
eventually, `p_n, q_n = O(n^{-1/2})`, and `(a_n + b_n - 2 √(a_n b_n) - 1) log n → ∞`. -/
theorem tendsto_integral_pbmPosterior_singleton {p q : ℕ → unitInterval} {a b : ℕ → ℝ}
    {θ₀ : ∀ n, BisectionClass n}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ))
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ))
    (hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hcrit : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 1) * Real.log (n : ℝ))
      atTop atTop) :
    Tendsto (fun n ↦ ∫ G, (pbmPosterior (p n) (q n) G).real {θ₀ n} ∂pbmMeasure (p n) (q n) (θ₀ n))
      atTop (nhds 1) := by
  have hcompl : ∀ n (G : SimpleGraph (Fin (2 * n))),
      (pbmPosterior (p n) (q n) G).real {θ₀ n} =
        1 - (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1) := fun n G ↦ by
    rw [coe_bisectionTail_one]
    linarith [probReal_add_probReal_compl (μ := pbmPosterior (p n) (q n) G)
      (measurableSet_singleton (θ₀ n))]
  simp_rw [hcompl]
  have hint : ∀ n,
      (∫ G, (1 - (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1))
        ∂pbmMeasure (p n) (q n) (θ₀ n)) =
      1 - ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
        ∂pbmMeasure (p n) (q n) (θ₀ n) := fun n ↦ by
    rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
  simp_rw [hint]
  -- Step 1: clamp `δ_n = min (a_n + b_n - 2 √(a_n b_n) - 1) (1 / 2)` so `δ_n ∈ (0, 1/2]`
  -- eventually while `δ_n * log n → ∞`.
  let δ : ℕ → ℝ := fun n ↦ min (a n + b n - 2 * Real.sqrt (a n * b n) - 1) (1 / 2)
  have hδ_log_top : Tendsto (fun n : ℕ ↦ δ n * Real.log (n : ℝ)) atTop atTop := by
    have hhalf_log : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    rw [tendsto_atTop] at hcrit hhalf_log ⊢
    intro M
    filter_upwards [hcrit M, hhalf_log M] with n hn1 hn2
    dsimp only [δ]
    rcases min_cases (a n + b n - 2 * Real.sqrt (a n * b n) - 1) (1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> assumption
  -- Step 2: upper-bound `2 * p_n * q_n ≤ 2 * C^2 / n` from `p_n, q_n = O(n^{-1/2})`.
  obtain ⟨Cp, hCp⟩ := hp_bigO.bound
  obtain ⟨Cq, hCq⟩ := hq_bigO.bound
  set C : ℝ := max 1 (max Cp Cq)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  -- Step 3: eventually `pbmHellingerGap (p n) (q n) ≥ (1 + δ n / 2) * log n / n`, giving the
  -- two-sum upper bound converging to `0`.
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      (∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
        ∂pbmMeasure (p n) (q n) (θ₀ n)) ≤
      (Real.exp (2 * Real.exp (-(δ n / 8) * Real.log (n : ℝ))) - 1) +
        Real.exp (-(n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hp, hq, hCp, hCq,
      (tendsto_atTop.mp hδ_log_top) (max (4 * C ^ 2) (8 * Real.log 2 + 4))]
      with n hn2 hpn hqn hCp_n hCq_n hδ_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hδ_log_pos : 0 < δ n * Real.log (n : ℝ) := by
      have h4C : 0 < 4 * C ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hC_pos)
      linarith [le_max_left (4 * C ^ 2) (8 * Real.log 2 + 4)]
    have hδ0 : 0 < δ n := pos_of_mul_pos_left hδ_log_pos hlog_pos.le
    have hδ1 : δ n ≤ 1 / 2 := min_le_right _ _
    have ha_nn : 0 ≤ a n := by
      have h0 : 0 ≤ a n * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc, ← hpn]; exact (p n).2.1
      exact nonneg_of_mul_nonneg_left h0 (div_pos hlog_pos hn_pos)
    have hb_nn : 0 ≤ b n := by
      have h0 : 0 ≤ b n * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc, ← hqn]; exact (q n).2.1
      exact nonneg_of_mul_nonneg_left h0 (div_pos hlog_pos hn_pos)
    have hpn_le : (p n : ℝ) ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.norm_of_nonneg (p n).2.1,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hCp_n
      exact hCp_n.trans (mul_le_mul_of_nonneg_right
        ((le_max_left Cp Cq).trans (le_max_right 1 _)) (Real.rpow_nonneg hn_pos.le _))
    have hqn_le : (q n : ℝ) ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.norm_of_nonneg (q n).2.1,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hCq_n
      exact hCq_n.trans (mul_le_mul_of_nonneg_right
        ((le_max_right Cp Cq).trans (le_max_right 1 _)) (Real.rpow_nonneg hn_pos.le _))
    have hpq_le : 2 * (p n : ℝ) * (q n : ℝ) ≤ (δ n / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hrpow_sq : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_add hn_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      have h2C : 2 * (p n : ℝ) * (q n : ℝ) ≤ 2 * C ^ 2 / (n : ℝ) := by
        calc 2 * (p n : ℝ) * (q n : ℝ)
            ≤ 2 * (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
              have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
              gcongr
          _ = 2 * C ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * C ^ 2 / (n : ℝ) := by rw [hrpow_sq, div_eq_mul_inv]
      have h4C : 4 * C ^ 2 ≤ δ n * Real.log (n : ℝ) :=
        (le_max_left (4 * C ^ 2) (8 * Real.log 2 + 4)).trans hδ_big
      refine h2C.trans ?_
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
      linarith
    have hsqrt_le : Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ)) * (q n : ℝ) * (1 - (q n : ℝ))) ≤
        Real.sqrt (a n * b n) * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hfac : (1 - (p n : ℝ)) * (1 - (q n : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (sub_le_self 1 (q n).2.1) (sub_nonneg.mpr (p n).2.2)).trans
          (by linarith [(p n).2.1])
      have h1 : (p n : ℝ) * (1 - (p n : ℝ)) * (q n : ℝ) * (1 - (q n : ℝ)) ≤
          (p n : ℝ) * (q n : ℝ) := by
        calc (p n : ℝ) * (1 - (p n : ℝ)) * (q n : ℝ) * (1 - (q n : ℝ))
            = ((p n : ℝ) * (q n : ℝ)) * ((1 - (p n : ℝ)) * (1 - (q n : ℝ))) := by ring
          _ ≤ ((p n : ℝ) * (q n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg (p n).2.1 (q n).2.1)
          _ = (p n : ℝ) * (q n : ℝ) := mul_one _
      calc Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ)) * (q n : ℝ) * (1 - (q n : ℝ)))
          ≤ Real.sqrt ((p n : ℝ) * (q n : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((a n * b n) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) := by
            rw [hpn, hqn]; congr 1; ring
        _ = Real.sqrt (a n * b n) * (Real.log (n : ℝ) / (n : ℝ)) := by
            rw [Real.sqrt_mul (mul_nonneg ha_nn hb_nn),
              Real.sqrt_sq (div_nonneg hlog_pos.le hn_pos.le)]
    have hgap : (1 + δ n / 2) * Real.log (n : ℝ) / (n : ℝ) ≤ pbmHellingerGap (p n) (q n) := by
      have hδ_le_ab : 1 + δ n ≤ a n + b n - 2 * Real.sqrt (a n * b n) := by
        have hmin : δ n ≤ a n + b n - 2 * Real.sqrt (a n * b n) - 1 := min_le_left _ _
        linarith
      rw [pbmHellingerGap_def]
      have hmain : (1 + δ n) * (Real.log (n : ℝ) / (n : ℝ)) ≤
          (p n : ℝ) + (q n : ℝ) - 2 * Real.sqrt (a n * b n) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [hpn, hqn]
        have hrew : a n * Real.log (n : ℝ) / (n : ℝ) + b n * Real.log (n : ℝ) / (n : ℝ) -
            2 * Real.sqrt (a n * b n) * (Real.log (n : ℝ) / (n : ℝ)) =
            (a n + b n - 2 * Real.sqrt (a n * b n)) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hδ_le_ab (div_nonneg hlog_pos.le hn_pos.le)
      have hrew2 : (1 + δ n / 2) * Real.log (n : ℝ) / (n : ℝ) =
          (1 + δ n) * (Real.log (n : ℝ) / (n : ℝ)) -
            (δ n / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      linarith [hmain, hsqrt_le, hpq_le, hrew2]
    have hsplit := (integral_pbmPosterior_bisectionTail_le (p n) (q n) (θ₀ n)).trans
      (sum_shell_bound_sharp_split hn2 (p n) (q n) hδ0 hδ1 hgap)
    have hlog2 : 8 * Real.log 2 + 4 ≤ δ n * Real.log (n : ℝ) :=
      (le_max_right (4 * C ^ 2) (8 * Real.log 2 + 4)).trans hδ_big
    have hsecond : Real.exp ((n : ℝ) * (2 * Real.log 2 - (δ n / 4) * Real.log (n : ℝ))) ≤
        Real.exp (-(n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hcoef : 2 * Real.log 2 - (δ n / 4) * Real.log (n : ℝ) ≤ -1 := by linarith
      nlinarith [hcoef, hn_pos]
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦
      Real.exp (2 * Real.exp (-(δ n / 8) * Real.log (n : ℝ))) - 1) atTop (nhds 0) := by
    have hexp_inner : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(δ n / 8) * Real.log (n : ℝ)))
        atTop (nhds 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -(δ n / 8) * Real.log (n : ℝ)) atTop atBot := by
        have hpos : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (δ n * Real.log (n : ℝ))) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8) hδ_log_top
        have hneg' := tendsto_neg_atTop_atBot.comp hpos
        refine hneg'.congr fun n ↦ by dsimp only [Function.comp_def]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
    have houter := Real.continuous_exp.continuousAt.tendsto.comp hexp_inner
    rw [Function.comp_def, Real.exp_zero] at houter
    simpa using houter.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have htail : Tendsto (fun n ↦ ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
      ∂pbmMeasure (p n) (q n) (θ₀ n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hlim1.add hlim2)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) hbound_ev
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htail

/-- Posterior exact recovery (Section 3.1, Theorem 3.1, Eqs. (12)–(13)): if
`p_n = a_n n⁻¹ log n` and `q_n = b_n n⁻¹ log n` eventually with `p_n, q_n = O(n^{-1/2})` and
`(a_n + b_n - 2 √(a_n b_n) - 1) log n → ∞`, then the posterior concentrates on `{θ₀ n}` in
`pbmMeasure (p n) (q n) (θ₀ n)`-probability. -/
theorem tendsto_pbmMeasure_posterior_singleton_gt {p q : ℕ → unitInterval} {a b : ℕ → ℝ}
    {θ₀ : ∀ n, BisectionClass n}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ))
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ))
    (hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hcrit : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 1) * Real.log (n : ℝ))
      atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - ε < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1) := by
  have hcompl_set : ∀ n,
      ({G | 1 - ε < (pbmPosterior (p n) (q n) G).real {θ₀ n}} :
        Set (SimpleGraph (Fin (2 * n))))ᶜ =
      {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)} := fun n ↦ by
    ext G; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, coe_bisectionTail_one]
    have h1 := probReal_add_probReal_compl (μ := pbmPosterior (p n) (q n) G)
      (measurableSet_singleton (θ₀ n))
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmarkov : ∀ n,
      (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)} ≤
      ε⁻¹ * ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
        ∂pbmMeasure (p n) (q n) (θ₀ n) := fun n ↦
    (le_inv_mul_iff₀ hε).mpr (mul_meas_ge_le_integral_of_nonneg
      (μ := pbmMeasure (p n) (q n) (θ₀ n))
      (f := fun G ↦ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) Integrable.of_finite ε)
  have htail_lim : Tendsto (fun n ↦ ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
      ∂pbmMeasure (p n) (q n) (θ₀ n)) atTop (nhds 0) := by
    have h1 : (fun n ↦ ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)
        ∂pbmMeasure (p n) (q n) (θ₀ n)) = fun n ↦
        1 - ∫ G, (pbmPosterior (p n) (q n) G).real {θ₀ n}
          ∂pbmMeasure (p n) (q n) (θ₀ n) := funext fun n ↦ by
      have hpt : ∀ G : SimpleGraph (Fin (2 * n)),
          (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1) =
            1 - (pbmPosterior (p n) (q n) G).real {θ₀ n} := fun G ↦ by
        rw [coe_bisectionTail_one]
        linarith [probReal_add_probReal_compl (μ := pbmPosterior (p n) (q n) G)
          (measurableSet_singleton (θ₀ n))]
      simp_rw [hpt]
      rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
    rw [h1]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_integral_pbmPosterior_singleton hp hq hp_bigO hq_bigO hcrit)
  have hcompl_lim : Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)}) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htail_lim.const_mul ε⁻¹) (fun _ ↦ measureReal_nonneg) hmarkov
  have hrew : (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - ε < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) = fun n ↦
      1 - (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) 1)} := funext fun n ↦ by
    have hm := (Set.toFinite ({G | 1 - ε < (pbmPosterior (p n) (q n) G).real {θ₀ n}} :
      Set (SimpleGraph (Fin (2 * n))))).measurableSet
    rw [← hcompl_set n]
    linarith [probReal_add_probReal_compl (μ := pbmMeasure (p n) (q n) (θ₀ n)) hm]
  rw [hrew]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_lim

/-- Simplified Chernoff–Hellinger threshold (Section 3.1, Eq. (22)): if
`p_n = a_n n⁻¹ log n` and `q_n = b_n n⁻¹ log n` eventually with `p_n, q_n = O(n^{-1/2})` and
`(√(a n) - √(b n)) ^ 2 > c` eventually for some `c > 1`, then the posterior recovers `θ₀`
exactly. -/
theorem tendsto_pbmMeasure_posterior_singleton_gt_of_sq_sqrt_sub_gt {p q : ℕ → unitInterval}
    {a b : ℕ → ℝ} {θ₀ : ∀ n, BisectionClass n}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ))
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ))
    (hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hgap : ∃ c > 1, ∀ᶠ n in atTop, c < (Real.sqrt (a n) - Real.sqrt (b n)) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 - ε < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1) := by
  obtain ⟨c, hc1, hce⟩ := hgap
  refine tendsto_pbmMeasure_posterior_singleton_gt hp hq hp_bigO hq_bigO ?_ hε
  have hlog_top : Tendsto (fun n : ℕ ↦ (c - 1) * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hc1)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hlog_top
  filter_upwards [hce, hp, hq, eventually_ge_atTop (2 : ℕ)] with n hcn hpn hqn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ha_nn : 0 ≤ a n := by
    have h0 : 0 ≤ a n * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [← mul_div_assoc, ← hpn]; exact (p n).2.1
    exact nonneg_of_mul_nonneg_left h0 (div_pos hlog_pos hn_pos)
  have hb_nn : 0 ≤ b n := by
    have h0 : 0 ≤ b n * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [← mul_div_assoc, ← hqn]; exact (q n).2.1
    exact nonneg_of_mul_nonneg_left h0 (div_pos hlog_pos hn_pos)
  have hsq : a n + b n - 2 * Real.sqrt (a n * b n) = (Real.sqrt (a n) - Real.sqrt (b n)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, Real.sqrt_mul ha_nn]; ring
  rw [hsq]; exact mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le

/-- Canonical maximum-likelihood / maximum a posteriori estimator on `BisectionClass n`, maximizing
`pbmLikelihood p q · G` (equivalent to maximizing the posterior density under the uniform prior).
-/
noncomputable def pbmMLE {n : ℕ} (p q : unitInterval)
    (G : SimpleGraph (Fin (2 * n))) : BisectionClass n :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun θ : BisectionClass n ↦ pbmLikelihood p q θ G) Finset.univ_nonempty)

/-- Likelihood maximality of `pbmMLE`:
`pbmLikelihood p q θ G ≤ pbmLikelihood p q (pbmMLE p q G) G` for every `θ : BisectionClass n`. -/
theorem pbmLikelihood_le_pbmMLE {n : ℕ} (p q : unitInterval)
    (G : SimpleGraph (Fin (2 * n))) (θ : BisectionClass n) :
    pbmLikelihood p q θ G ≤ pbmLikelihood p q (pbmMLE p q G) G :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun η : BisectionClass n ↦ pbmLikelihood p q η G) Finset.univ_nonempty)).2
    θ (Finset.mem_univ θ)

/-- Any MAP/ML estimator recovers `θ₀` exactly whenever the posterior concentrates on `{θ₀ n}`
with probability tending to `1`. -/
theorem recoversExactly_of_isMAP_of_tendsto_posterior {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n}
    (hmap : ∀ n G θ, pbmLikelihood (p n) (q n) θ G ≤ pbmLikelihood (p n) (q n) (θHat n G) G)
    (hrec : Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | 1 / 2 < (pbmPosterior (p n) (q n) G).real {θ₀ n}}) atTop (nhds 1)) :
    RecoversExactly p q θ₀ θHat := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hrec tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG ⊢
  by_contra hne
  have hdisj : Disjoint ({θ₀ n} : Set (BisectionClass n)) {θHat n G} :=
    Set.disjoint_singleton.mpr (Ne.symm hne)
  have hle_half : (pbmPosterior (p n) (q n) G).real {θ₀ n} ≤
      (pbmPosterior (p n) (q n) G).real {θHat n G} := by
    by_cases hsum : ∑ η : BisectionClass n, pbmLikelihood (p n) (q n) η G = 0
    · have hpp0 : (⇑(pbmKernel (p n) (q n)) ∘ₘ pbmUniformPrior n) {G} = 0 :=
        not_not.mp (mt (pbmPriorPredictive_singleton_ne_zero_iff (p n) (q n) G).mp
          (not_not.mpr hsum))
      have hpost_eq : pbmPosterior (p n) (q n) G = pbmUniformPrior n := by
        rw [pbmPosterior_def, pbmPosteriorKernel_def]
        exact countableBayesPosteriorKernel_apply_of_eq_zero (pbmUniformPrior n) hpp0
      simp [hpost_eq]
    · rw [pbmPosterior_real_singleton (p n) (q n) hsum (θ₀ n),
        pbmPosterior_real_singleton (p n) (q n) hsum (θHat n G)]
      exact div_le_div_of_nonneg_right (hmap n G (θ₀ n))
        (Finset.sum_nonneg fun η _ ↦ pbmLikelihood_nonneg _ _ _ _)
  have hsum_le : (pbmPosterior (p n) (q n) G).real {θ₀ n} +
      (pbmPosterior (p n) (q n) G).real {θHat n G} ≤ 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton _)]; exact measureReal_le_one
  linarith

/-- Exact recovery for MAP/ML estimators (Section 3.1, Corollary 3.2): under the conditions of
Theorem 3.1 (Eq. (12) with `p_n, q_n = O(n^{-1/2})`), any maximum-likelihood / maximum a
posteriori estimator `θHat` recovers `θ₀` exactly (`RecoversExactly`). -/
theorem recoversExactly_of_isMAP {p q : ℕ → unitInterval} {a b : ℕ → ℝ}
    {θ₀ : ∀ n, BisectionClass n} {θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n}
    (hmap : ∀ n G θ, pbmLikelihood (p n) (q n) θ G ≤ pbmLikelihood (p n) (q n) (θHat n G) G)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ))
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ))
    (hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hcrit : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 1) * Real.log (n : ℝ))
      atTop atTop) :
    RecoversExactly p q θ₀ θHat := by
  have h := tendsto_pbmMeasure_posterior_singleton_gt (θ₀ := θ₀) hp hq hp_bigO hq_bigO hcrit
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hhalf] at h
  exact recoversExactly_of_isMAP_of_tendsto_posterior hmap h

/-- Exact recovery of the canonical MAP/ML estimator `pbmMLE` under the conditions of Theorem 3.1
(Section 3.1, Corollary 3.2). -/
theorem recoversExactly_pbmMLE {p q : ℕ → unitInterval} {a b : ℕ → ℝ}
    {θ₀ : ∀ n, BisectionClass n}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ))
    (hq : ∀ᶠ n in atTop, (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ))
    (hp_bigO : (fun n ↦ (p n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hq_bigO : (fun n ↦ (q n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hcrit : Tendsto (fun n ↦ (a n + b n - 2 * Real.sqrt (a n * b n) - 1) * Real.log (n : ℝ))
      atTop atTop) :
    RecoversExactly p q θ₀ (fun n G ↦ pbmMLE (p n) (q n) G) :=
  recoversExactly_of_isMAP (fun n G θ ↦ pbmLikelihood_le_pbmMLE (p n) (q n) G θ)
    hp hq hp_bigO hq_bigO hcrit

end ExactRecovery

/-! ### 4. Posterior detection and weak-detection threshold -/

section Detection

private lemma nat_pow_le_factorial_mul_exp (m : ℕ) :
    (m : ℝ) ^ m ≤ (m.factorial : ℝ) * Real.exp (m : ℝ) := by
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (fun _ _ ↦ by positivity) hmem).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp h1
  rwa [mul_comm] at h2

private lemma choose_le_pow_div_factorial (m l : ℕ) :
    (m.choose l : ℝ) ≤ (m : ℝ) ^ l / (l.factorial : ℝ) := by
  by_cases hlm : l ≤ m
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos l))]
    have h1 : m.choose l * l.factorial = m.descFactorial l :=
      (mul_comm (m.choose l) l.factorial).trans
        (Nat.descFactorial_eq_factorial_mul_choose m l).symm
    exact_mod_cast h1.trans_le (Nat.descFactorial_le_pow m l)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hlm), Nat.cast_zero]; positivity

private lemma factorial_mul_factorial_le_factorial {a b : ℕ} (hab : a ≤ b) :
    a.factorial * (b - a).factorial ≤ b.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hab; rw [mul_assoc] at h
  have hpos : 1 ≤ b.choose a := Nat.choose_pos hab
  calc a.factorial * (b - a).factorial = 1 * (a.factorial * (b - a).factorial) := (one_mul _).symm
    _ ≤ b.choose a * (a.factorial * (b - a).factorial) := Nat.mul_le_mul_right _ hpos
    _ = b.factorial := h

private lemma sum_shell_bound_le_detect_pow {n k₀ : ℕ} (hk₀ : 1 ≤ k₀) (p q : unitInterval) :
    (∑ k ∈ Finset.Icc k₀ (n / 2),
      ((n.choose k : ℝ) ^ 2) * (1 - pbmHellingerGap p q) ^ (2 * k * (n - k))) ≤
    (((n : ℝ) / (k₀ : ℝ)) * (1 - pbmHellingerGap p q) ^ ((n : ℝ) / 2) *
      Real.exp (1 + ((n : ℝ) / (k₀ : ℝ)) *
        (1 - pbmHellingerGap p q) ^ ((n : ℝ) / 2))) ^ (2 * k₀) := by
  set r : ℝ := 1 - pbmHellingerGap p q
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (pbmHellingerGap_mem_Icc p q).2
  have hr_le : r ≤ 1 := sub_le_self 1 (pbmHellingerGap_mem_Icc p q).1
  set z : ℝ := r ^ ((n : ℝ) / 2)
  have _hz_nn : 0 ≤ z := Real.rpow_nonneg hr_nn _
  have hz_sq : z ^ 2 = r ^ n := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast hr_nn, show ((n : ℝ) / 2) * (2 : ℕ) = (n : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  by_cases hle_half : k₀ ≤ n / 2
  · set w : ℝ := 2 * (n : ℝ) * z
    have hw_nn : 0 ≤ w := by positivity
    have hstep1 : ∀ k ∈ Finset.Icc k₀ (n / 2),
        ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)) ≤
          ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hnk : n ≤ 2 * (n - k) := by omega
      have hpow : r ^ (2 * k * (n - k)) ≤ z ^ (2 * k) := by
        have hexp : n * k ≤ 2 * k * (n - k) := by
          calc n * k ≤ 2 * (n - k) * k := Nat.mul_le_mul_right k hnk
            _ = 2 * k * (n - k) := by ring
        calc r ^ (2 * k * (n - k)) ≤ r ^ (n * k) := pow_le_pow_of_le_one hr_nn hr_le hexp
          _ = (r ^ n) ^ k := pow_mul r n k
          _ = (z ^ 2) ^ k := by rw [hz_sq]
          _ = z ^ (2 * k) := (pow_mul z 2 k).symm
      exact mul_le_mul (by exact_mod_cast choose_sq_le_two_mul_choose) hpow
        (pow_nonneg hr_nn _) (by positivity)
    have hstep2 : (∑ k ∈ Finset.Icc k₀ (n / 2), ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k)) ≤
        ∑ l ∈ Finset.Icc (2 * k₀) n, ((2 * n).choose l : ℝ) * z ^ l := by
      calc ∑ k ∈ Finset.Icc k₀ (n / 2), ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k)
          = ∑ l ∈ (Finset.Icc k₀ (n / 2)).image (fun k ↦ 2 * k),
              ((2 * n).choose l : ℝ) * z ^ l := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h]
        _ ≤ ∑ l ∈ Finset.Icc (2 * k₀) n, ((2 * n).choose l : ℝ) * z ^ l :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
              rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ ↦ by positivity)
    have hstep3 : (∑ l ∈ Finset.Icc (2 * k₀) n, ((2 * n).choose l : ℝ) * z ^ l) ≤
        (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) * Real.exp w := by
      have hterm : ∀ l ∈ Finset.Icc (2 * k₀) n,
          ((2 * n).choose l : ℝ) * z ^ l ≤
            (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) *
              (w ^ (l - 2 * k₀) / ((l - 2 * k₀).factorial : ℝ)) := by
        intro l hl; rw [Finset.mem_Icc] at hl
        have hch : ((2 * n).choose l : ℝ) * z ^ l ≤ w ^ l / (l.factorial : ℝ) := by
          have hc := choose_le_pow_div_factorial (2 * n) l; push_cast at hc
          calc ((2 * n).choose l : ℝ) * z ^ l
              ≤ ((2 * (n : ℝ)) ^ l / (l.factorial : ℝ)) * z ^ l := by gcongr
            _ = w ^ l / (l.factorial : ℝ) := by
                dsimp only [w]; rw [div_mul_eq_mul_div, ← mul_pow]
        have hfac : (((2 * k₀).factorial : ℝ) * ((l - 2 * k₀).factorial : ℝ)) ≤
            (l.factorial : ℝ) := by exact_mod_cast factorial_mul_factorial_le_factorial hl.1
        have hw_pow : w ^ l = w ^ (2 * k₀) * w ^ (l - 2 * k₀) := by
          rw [← pow_add, Nat.add_sub_of_le hl.1]
        refine hch.trans ?_; rw [hw_pow, div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      calc (∑ l ∈ Finset.Icc (2 * k₀) n, ((2 * n).choose l : ℝ) * z ^ l)
          ≤ ∑ l ∈ Finset.Icc (2 * k₀) n,
              (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) *
                (w ^ (l - 2 * k₀) / ((l - 2 * k₀).factorial : ℝ)) := Finset.sum_le_sum hterm
        _ = (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) *
              ∑ j ∈ Finset.range (n - 2 * k₀ + 1), w ^ j / (j.factorial : ℝ) := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun l _ ↦ l - 2 * k₀)
              (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
              (fun l₁ hl₁ l₂ hl₂ heq ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
              (fun j hj ↦ ⟨j + 2 * k₀, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega),
                by omega⟩) (fun _ _ ↦ rfl)
        _ ≤ (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) * Real.exp w := by
            gcongr; exact Real.sum_le_exp_of_nonneg hw_nn _
    have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
    set u : ℝ := ((n : ℝ) / (k₀ : ℝ)) * z
    have hfac_bound : w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ) ≤
        (u * Real.exp 1) ^ (2 * k₀) := by
      have hst : ((2 * k₀ : ℕ) : ℝ) ^ (2 * k₀) ≤
          ((2 * k₀).factorial : ℝ) * Real.exp ((2 * k₀ : ℕ) : ℝ) :=
        nat_pow_le_factorial_mul_exp (2 * k₀)
      push_cast at hst
      have hdiv : w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ) ≤
          w ^ (2 * k₀) * Real.exp (2 * (k₀ : ℝ)) / (2 * (k₀ : ℝ)) ^ (2 * k₀) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)]
        calc w ^ (2 * k₀) * (2 * (k₀ : ℝ)) ^ (2 * k₀)
            ≤ w ^ (2 * k₀) * (((2 * k₀).factorial : ℝ) * Real.exp (2 * (k₀ : ℝ))) := by gcongr
          _ = w ^ (2 * k₀) * Real.exp (2 * (k₀ : ℝ)) * ((2 * k₀).factorial : ℝ) := by ring
      refine hdiv.trans_eq ?_
      have hrexp : Real.exp (2 * (k₀ : ℝ)) = (Real.exp 1) ^ (2 * k₀) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hw_div : w / (2 * (k₀ : ℝ)) = u := by dsimp only [w, u]; field_simp [hk₀_pos.ne']
      rw [hrexp, ← div_mul_eq_mul_div, ← div_pow, hw_div, ← mul_pow]
    have hexp_w : Real.exp w = (Real.exp u) ^ (2 * k₀) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [w, u]; push_cast; field_simp [hk₀_pos.ne']
    calc (∑ k ∈ Finset.Icc k₀ (n / 2), ((n.choose k : ℝ) ^ 2) * r ^ (2 * k * (n - k)))
        ≤ ∑ k ∈ Finset.Icc k₀ (n / 2), ((2 * n).choose (2 * k) : ℝ) * z ^ (2 * k) :=
          Finset.sum_le_sum hstep1
      _ ≤ ∑ l ∈ Finset.Icc (2 * k₀) n, ((2 * n).choose l : ℝ) * z ^ l := hstep2
      _ ≤ (w ^ (2 * k₀) / ((2 * k₀).factorial : ℝ)) * Real.exp w := hstep3
      _ ≤ (u * Real.exp 1) ^ (2 * k₀) * (Real.exp u) ^ (2 * k₀) := by rw [hexp_w]; gcongr
      _ = (u * Real.exp (1 + u)) ^ (2 * k₀) := by rw [← mul_pow, mul_assoc, ← Real.exp_add]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hle_half), Finset.sum_empty]
    exact pow_nonneg (by positivity) _

/-- Almost-exact posterior recovery at rate `k n` (Section 3.2, Theorem 3.3, Eqs. (23)–(24)): if
`∀ᶠ n in atTop, 1 ≤ k n` and
`(n / k n) * (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2) → 0`, then the posterior mass
outside distance `k n` from `θ₀ n` converges to `0` in `pbmMeasure (p n) (q n) (θ₀ n)`-probability.
-/
theorem tendsto_pbmMeasure_posterior_bisectionTail_ge {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {k : ℕ → ℕ}
    (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hcrit : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (k n : ℝ)) *
      (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))}) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦
    ((n : ℝ) / (k n : ℝ)) * (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ by
    dsimp only [u]; positivity [sub_nonneg.mpr (pbmHellingerGap_mem_Icc (p n) (q n)).2]
  let b : ℕ → ℝ := fun n ↦ u n * Real.exp (1 + u n)
  have hb_lim : Tendsto b atTop (nhds 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (1 + u n)) atTop (nhds (Real.exp 1)) := by
      have h1u : Tendsto (fun n : ℕ ↦ (1 : ℝ) + u n) atTop (nhds (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add hcrit
      have h0 := Real.continuous_exp.continuousAt.tendsto.comp h1u
      rw [Function.comp_def, add_zero] at h0; exact h0
    simpa using hcrit.mul hexp
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      (∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))
        ∂pbmMeasure (p n) (q n) (θ₀ n)) ≤ b n := by
    have hb_le1 : ∀ᶠ n : ℕ in atTop, b n ≤ 1 := hb_lim.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hk_pos, hb_le1] with n hkn hbn
    have hb_nn : 0 ≤ b n := mul_nonneg (hu_nn n) (Real.exp_pos _).le
    calc ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))
          ∂pbmMeasure (p n) (q n) (θ₀ n)
        ≤ (b n) ^ (2 * k n) :=
          (integral_pbmPosterior_bisectionTail_le (p n) (q n) (θ₀ n)).trans
            (sum_shell_bound_le_detect_pow hkn (p n) (q n))
      _ ≤ (b n) ^ 1 := pow_le_pow_of_le_one hb_nn hbn (by omega)
      _ = b n := pow_one _
  have htail_lim : Tendsto (fun n ↦ ∫ G, (pbmPosterior (p n) (q n) G).real
      (bisectionTail (θ₀ n) (k n)) ∂pbmMeasure (p n) (q n) (θ₀ n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) htail_ev
  have hmarkov : ∀ n,
      (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))} ≤
      ε⁻¹ * ∫ G, (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))
        ∂pbmMeasure (p n) (q n) (θ₀ n) := fun n ↦
    (le_inv_mul_iff₀ hε).mpr (mul_meas_ge_le_integral_of_nonneg
      (μ := pbmMeasure (p n) (q n) (θ₀ n))
      (f := fun G ↦ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n)))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) Integrable.of_finite ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htail_lim.const_mul ε⁻¹) (fun _ ↦ measureReal_nonneg) hmarkov

/-- Example 3.4 algebraic expansion of `pbmHellingerGap`. -/
theorem pbmHellingerGap_eq_sq_sqrt_sub_add (p q : unitInterval) :
    pbmHellingerGap p q =
      (Real.sqrt (p : ℝ) - Real.sqrt (q : ℝ)) ^ 2 +
        2 * Real.sqrt ((p : ℝ) * (q : ℝ)) * (1 - Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) -
        2 * (p : ℝ) * (q : ℝ) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hsq : (Real.sqrt (p : ℝ) - Real.sqrt (q : ℝ)) ^ 2 =
      (p : ℝ) - 2 * Real.sqrt ((p : ℝ) * (q : ℝ)) + (q : ℝ) := by
    rw [sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0, Real.sqrt_mul hp0]; ring
  have hmul : Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ))) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) * (1 - (q : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [pbmHellingerGap_def, hsq]
  linarith [show 2 * Real.sqrt ((p : ℝ) * (q : ℝ)) *
      (1 - Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) =
    2 * Real.sqrt ((p : ℝ) * (q : ℝ)) -
      2 * (Real.sqrt ((p : ℝ) * (q : ℝ)) * Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) by ring]

/-- Example 3.4 sparse asymptotics: when `p_n, q_n = O(n⁻¹)`,
`pbmHellingerGap (p n) (q n) - (√(p n) - √(q n)) ^ 2 = O(n⁻²)`. -/
theorem pbmHellingerGap_sub_sq_sqrt_isBigO {p q : ℕ → unitInterval}
    (hp : (fun n ↦ (p n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹))
    (hq : (fun n ↦ (q n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    (fun n ↦ pbmHellingerGap (p n) (q n) - (Real.sqrt (p n : ℝ) - Real.sqrt (q n : ℝ)) ^ 2)
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have hsum : (fun n ↦ (p n : ℝ) + (q n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := hp.add hq
  have hsq : (fun n ↦ ((p n : ℝ) + (q n : ℝ)) ^ 2) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa [inv_pow] using hsum.pow 2
  refine IsBigO.trans ?_ hsq
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1; have hp1 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have hq0 : 0 ≤ (q n : ℝ) := (q n).2.1; have hq1 : 0 ≤ 1 - (q n : ℝ) := sub_nonneg.mpr (q n).2.2
  set u : ℝ := (1 - (p n : ℝ)) * (1 - (q n : ℝ))
  have hu0 : 0 ≤ u := mul_nonneg hp1 hq1
  have hu1 : u ≤ 1 := (mul_le_mul_of_nonneg_left (sub_le_self 1 hq0) hp1).trans (by linarith)
  have hu_le_sqrt : u ≤ Real.sqrt u := by
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu0).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by nlinarith)
  have hamgm : 2 * Real.sqrt ((p n : ℝ) * (q n : ℝ)) ≤ (p n : ℝ) + (q n : ℝ) := by
    have h := sq_nonneg (Real.sqrt (p n : ℝ) - Real.sqrt (q n : ℝ))
    rw [sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0, mul_assoc 2, ← Real.sqrt_mul hp0] at h
    linarith
  have hterm1_nn : 0 ≤ 2 * Real.sqrt ((p n : ℝ) * (q n : ℝ)) * (1 - Real.sqrt u) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu1))
  have hterm1_le : 2 * Real.sqrt ((p n : ℝ) * (q n : ℝ)) * (1 - Real.sqrt u) ≤
      ((p n : ℝ) + (q n : ℝ)) ^ 2 := by
    have h1u : 1 - Real.sqrt u ≤ (p n : ℝ) + (q n : ℝ) := by dsimp only [u] at hu_le_sqrt; nlinarith
    nlinarith [hamgm, h1u, Real.sqrt_nonneg ((p n : ℝ) * (q n : ℝ))]
  have hterm2_nn : 0 ≤ 2 * (p n : ℝ) * (q n : ℝ) := by positivity
  have hterm2_le : 2 * (p n : ℝ) * (q n : ℝ) ≤ ((p n : ℝ) + (q n : ℝ)) ^ 2 := by nlinarith
  have hdiff : pbmHellingerGap (p n) (q n) - (Real.sqrt (p n : ℝ) - Real.sqrt (q n : ℝ)) ^ 2 =
      2 * Real.sqrt ((p n : ℝ) * (q n : ℝ)) * (1 - Real.sqrt u) - 2 * (p n : ℝ) * (q n : ℝ) := by
    rw [pbmHellingerGap_eq_sq_sqrt_sub_add]; dsimp only [u]; ring
  rw [hdiff, one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_one_sub_pbmHellingerGap_rpow_zero {p q : ℕ → unitInterval}
    (hcrit : Tendsto (fun n : ℕ ↦ (n : ℝ) * pbmHellingerGap (p n) (q n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2)) atTop (nhds 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * pbmHellingerGap (p n) (q n)) / 2))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp
    (Tendsto.atBot_div_const zero_lt_two (tendsto_neg_atTop_atBot.comp hcrit))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (pbmHellingerGap_mem_Icc _ _).2) _) fun n ↦ ?_
  have h1m : 1 - pbmHellingerGap (p n) (q n) ≤ Real.exp (-pbmHellingerGap (p n) (q n)) := by
    linarith [Real.add_one_le_exp (-pbmHellingerGap (p n) (q n))]
  calc (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2)
      ≤ (Real.exp (-pbmHellingerGap (p n) (q n))) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (sub_nonneg.mpr (pbmHellingerGap_mem_Icc (p n) (q n)).2) h1m
          (by positivity)
    _ = Real.exp (-((n : ℝ) * pbmHellingerGap (p n) (q n)) / 2) := by
        rw [← Real.exp_mul]; congr 1; ring

/-- Partial posterior recovery at any linear fraction `β > 0` (Section 3.2, Corollary 3.5,
Eq. (25)): whenever `n * pbmHellingerGap (p n) (q n) → ∞`, the posterior mass on parameters at
pair-exchange distance at least `⌈β * n⌉₊` (equivalently `≥ β * n`) from `θ₀ n` converges to `0`
in probability. -/
theorem tendsto_pbmMeasure_posterior_bisectionTail_mul_ge {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n}
    (hcrit : Tendsto (fun n : ℕ ↦ (n : ℝ) * pbmHellingerGap (p n) (q n)) atTop atTop)
    {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) ⌈β * (n : ℝ)⌉₊)})
      atTop (nhds 0) := by
  have hk_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌈β * (n : ℝ)⌉₊ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hβ (Nat.cast_pos.mpr hn))).ne'
  refine tendsto_pbmMeasure_posterior_bisectionTail_ge hk_pos ?_ hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_one_sub_pbmHellingerGap_rpow_zero hcrit).const_mul β⁻¹)
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
      (Real.rpow_nonneg (sub_nonneg.mpr (pbmHellingerGap_mem_Icc _ _).2) _)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hceil_ge : β * (n : ℝ) ≤ (⌈β * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hdiv_le : (n : ℝ) / (⌈β * (n : ℝ)⌉₊ : ℝ) ≤ β⁻¹ := by
    rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hβ hn_pos) hceil_ge)]
    calc (n : ℝ) = β⁻¹ * (β * (n : ℝ)) := by field_simp [hβ.ne']
      _ ≤ β⁻¹ * (⌈β * (n : ℝ)⌉₊ : ℝ) := by gcongr
  exact mul_le_mul_of_nonneg_right hdiv_le
    (Real.rpow_nonneg (sub_nonneg.mpr (pbmHellingerGap_mem_Icc _ _).2) _)

/-- Almost-exact posterior recovery under `n * μ_n → ∞` (Section 3.2, Corollary 3.5, Eq. (25)):
whenever `n * pbmHellingerGap (p n) (q n) → ∞`, there exists a sequence `k : ℕ → ℕ` with
`k n = o(n)` and `1 ≤ k n` eventually such that the posterior recovers `θ₀ n` at error rate `k n`.
-/
theorem exists_rate_tendsto_pbmMeasure_posterior_bisectionTail_ge {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n}
    (hcrit : Tendsto (fun n : ℕ ↦ (n : ℝ) * pbmHellingerGap (p n) (q n)) atTop atTop) :
    ∃ k : ℕ → ℕ, (fun n ↦ (k n : ℝ) / (n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ᶠ n in atTop, 1 ≤ k n) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ε ≤ (pbmPosterior (p n) (q n) G).real (bisectionTail (θ₀ n) (k n))})
        atTop (nhds 0) := by
  let z : ℕ → ℝ := fun n ↦ (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2)
  have hz_nn : ∀ n, 0 ≤ z n := fun n ↦
    Real.rpow_nonneg (sub_nonneg.mpr (pbmHellingerGap_mem_Icc (p n) (q n)).2) _
  have hz_lim : Tendsto z atTop (nhds 0) := tendsto_one_sub_pbmHellingerGap_rpow_zero hcrit
  have hsqrtz_lim : Tendsto (fun n ↦ Real.sqrt (z n)) atTop (nhds 0) := by
    have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hz_lim
    rw [Function.comp_def, Real.sqrt_zero] at h0; exact h0
  let k : ℕ → ℕ := fun n ↦ max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (z n)))
  refine ⟨k, ?_, Eventually.of_forall fun n ↦ le_max_left 1 _, fun ε hε ↦ ?_⟩
  · rw [isLittleO_one_iff]
    have hupper : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) + Real.sqrt (z n)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hsqrtz_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun (n : ℕ) ↦ by positivity)
      ((eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn1 ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hceil : (Nat.ceil ((n : ℝ) * Real.sqrt (z n)) : ℝ) ≤ (n : ℝ) * Real.sqrt (z n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hk_le : (k n : ℝ) ≤ 2 + (n : ℝ) * Real.sqrt (z n) := by
      dsimp only [k]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith [show (0 : ℝ) ≤ (n : ℝ) * Real.sqrt (z n) by positivity])
        (by linarith)
    calc (k n : ℝ) / (n : ℝ) ≤ (2 + (n : ℝ) * Real.sqrt (z n)) / (n : ℝ) := by gcongr
      _ = 2 / (n : ℝ) + Real.sqrt (z n) := by field_simp [hn_pos.ne']
  · refine tendsto_pbmMeasure_posterior_bisectionTail_ge
      (Eventually.of_forall fun n ↦ le_max_left 1 _) ?_ hε
    have hk_pos : ∀ n : ℕ, (0 : ℝ) < (k n : ℝ) := fun n ↦
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrtz_lim
      (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hz_nn n))
        (hk_pos n).le |>.trans_eq (div_mul_eq_mul_div _ _ _).symm)
      ((eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) _ ↦ ?_)
    by_cases hz0 : z n = 0
    · have hz0' : (1 - pbmHellingerGap (p n) (q n)) ^ ((n : ℝ) / 2) = 0 := hz0
      rw [hz0', hz0, mul_zero, Real.sqrt_zero]
    · have hceil_ge : (n : ℝ) * Real.sqrt (z n) ≤ (k n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hratio : ((n : ℝ) * Real.sqrt (z n)) / (k n : ℝ) ≤ 1 :=
        (div_le_one (hk_pos n)).mpr hceil_ge
      calc ((n : ℝ) / (k n : ℝ)) * z n
          = (((n : ℝ) * Real.sqrt (z n)) / (k n : ℝ)) * Real.sqrt (z n) := by
            rw [div_mul_eq_mul_div,
              show (n : ℝ) * z n = ((n : ℝ) * Real.sqrt (z n)) * Real.sqrt (z n) by
                rw [mul_assoc, Real.mul_self_sqrt (hz_nn n)], mul_div_right_comm]
        _ ≤ 1 * Real.sqrt (z n) := by gcongr
        _ = Real.sqrt (z n) := one_mul _

end Detection

end Papers.arxiv_1810_09533
