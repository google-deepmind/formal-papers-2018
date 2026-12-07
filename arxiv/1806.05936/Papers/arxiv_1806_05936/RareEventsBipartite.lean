module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.RandomHypergraphs
public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Law of Rare Events and Equal-Sided Bipartite Reduction

This module establishes the Poisson law of rare events, the finite-`N` binomial lower bound, and
the combinatorial subset/bipartite-cut lemmas used in the base case `k = 2` of Lemma 3.12
(`lem:seq`) in Bienvenu–Csima–Harrison-Trainor (`arXiv:1806.05936v2`, Section 3.3).

## Main declarations

- `Papers.arxiv_1806_05936.law_of_rare_events`: Poisson limit theorem for sums of `N`
  independent `Ber(λ / N)` random variables, from `tendsto_binomial_div_poissonMeasure`.
- `Papers.arxiv_1806_05936.binomial_ge_lower_of_mean_bounds`: finite-`N` lower bound on
  `Bin(N, p).real {k | m ≤ k}` via the exact point mass `C(N, m) p^m (1 - p)^(N - m)`.
- `Papers.arxiv_1806_05936.hasLaw_subsum_pi_bernoulliMeasure`: law of a finite subset sum
  `∑ i ∈ s, ω i` under `Measure.pi (fun _ : ι ↦ Ber((1 : ℕ), 0, p))` is `Bin(#s, p)`.
- `Papers.arxiv_1806_05936.exists_subset_largest_sum`: greedy `m`-subset maximizing a nonnegative
  weight sum satisfies both pointwise dominance over its complement and the averaging inequality.
- `Papers.arxiv_1806_05936.exists_bipartite_simple_subgraph`: equal-sided bipartite reduction
  retaining at least `(1 / 5) * #S` edges of any simple `2`-uniform edge family on `Fin (2 ^ n)`
  (`n ≥ 3`).

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v2`, Section 3.3):
  - Theorem 3.13 (Law of rare events, lines 747–749): `Papers.arxiv_1806_05936.law_of_rare_events`.
  - Bipartite reduction step at line 703:
    `Papers.arxiv_1806_05936.exists_bipartite_simple_subgraph`.
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Nat NNReal ProbabilityTheory Topology unitInterval

section RareEvents

/-- Law of rare events (Poisson limit theorem): for any `λ : ℝ≥0`, setting `p N = min(λ / N, 1)`,
the `Bin(N, p N)` distribution converges in total variation to `poissonMeasure λ`, and in
particular its point mass at every `K : ℕ` converges to `Real.exp (-λ) * λ ^ K / K!`. -/
theorem law_of_rare_events (lam : ℝ≥0) :
    let p : ℕ → unitInterval :=
      fun N ↦ Set.projIcc 0 1 zero_le_one ((lam : ℝ) / ((N + 1 : ℕ) : ℝ))
    Tendsto (fun N : ℕ ↦ tvDist (binomial (N + 1) (p N)) (poissonMeasure lam)) atTop (𝓝 0) ∧
    ∀ K : ℕ, Tendsto (fun N : ℕ ↦ (binomial (N + 1) (p N)).real {K}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ K / (K ! : ℝ))) := by
  intro p
  have htv := (tendsto_binomial_div_poissonMeasure lam).2
  refine ⟨htv, fun K ↦ ?_⟩
  rw [← poissonMeasure_real_singleton lam K]
  have hle : ∀ N : ℕ,
      |(binomial (N + 1) (p N)).real {K} - (poissonMeasure lam).real {K}| ≤
        tvDist (binomial (N + 1) (p N)) (poissonMeasure lam) := fun N ↦
    abs_measureReal_sub_le_tvDist (μ := binomial (N + 1) (p N)) (ν := poissonMeasure lam)
      (measurableSet_singleton K)
  have hzero : Tendsto
      (fun N : ℕ ↦ |(binomial (N + 1) (p N)).real {K} - (poissonMeasure lam).real {K}|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hle htv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)

/-- Elementary finite-`N` lower bound on the binomial point mass `Bin(N, p).real {m}` when
`2 * m ≤ N`, `p ≤ 1 / 2`, and `c ≤ N * p ≤ C`:
`Bin(N, p).real {m} ≥ (c / 2) ^ m / m! * exp (-2 * C)`. -/
theorem binomial_ge_lower_of_mean_bounds {N m : ℕ} {p : unitInterval} {c C : ℝ}
    (hmN : 2 * m ≤ N) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hc0 : 0 < c) (hc : c ≤ (N : ℝ) * (p : ℝ)) (hC : (N : ℝ) * (p : ℝ) ≤ C) :
    ((c / 2) ^ m / (m ! : ℝ)) * Real.exp (-2 * C) ≤
      (binomial N p).real {k : ℕ | m ≤ k} := by
  have hsub : ({m} : Set ℕ) ⊆ {k : ℕ | m ≤ k} := by
    intro k hk
    simpa using hk.symm.le
  have hmono : (binomial N p).real {m} ≤ (binomial N p).real {k : ℕ | m ≤ k} :=
    measureReal_mono hsub
  refine le_trans ?_ hmono
  rw [binomial_real_singleton]
  have hm_le_N : m ≤ N := by omega
  have hdesc_ge : ((N : ℝ) / 2) ^ m ≤ (Nat.descFactorial N m : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : ((N : ℝ) / 2) ^ m = ∏ _i ∈ Finset.range m, ((N : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i hi ↦ ?_)
    have hi_lt : i < m := Finset.mem_range.mp hi
    have h2 : N ≤ 2 * (N - i) := by omega
    have hR : (N : ℝ) ≤ 2 * ((N - i : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hchoose_ge : ((N : ℝ) / 2) ^ m / (m ! : ℝ) ≤ (N.choose m : ℝ) := by
    have hfac : (m ! : ℝ) * (N.choose m : ℝ) = (Nat.descFactorial N m : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m).symm
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos]
    linarith
  have h1sub_ge : Real.exp (-2 * (p : ℝ)) ≤ 1 - (p : ℝ) := by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hneg : 1 - (p : ℝ) > 0 := by linarith
    have hlog : Real.log (1 - (p : ℝ)) ≥ -2 * (p : ℝ) := by
      have h1 : Real.log ((1 - (p : ℝ))⁻¹) ≤ (1 - (p : ℝ))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hneg)
      rw [Real.log_inv] at h1
      have h2 : (1 - (p : ℝ))⁻¹ - 1 ≤ 2 * (p : ℝ) := by
        rw [inv_eq_one_div, div_sub_one hneg.ne']
        have h3 : (p : ℝ) / (1 - (p : ℝ)) ≤ 2 * (p : ℝ) := by
          rw [div_le_iff₀ hneg]
          nlinarith
        simpa [sub_sub_cancel] using h3
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hneg] at hexp
  have htail_ge : Real.exp (-2 * C) ≤ (1 - (p : ℝ)) ^ (N - m) := by
    have h1 : (Real.exp (-2 * (p : ℝ))) ^ (N - m) ≤ (1 - (p : ℝ)) ^ (N - m) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) h1sub_ge (N - m)
    rw [← Real.exp_nat_mul] at h1
    refine le_trans ?_ h1
    apply Real.exp_le_exp.mpr
    have hNm_le : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N m
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    nlinarith
  have hmain : (c / 2) ^ m / (m ! : ℝ) ≤ (N.choose m : ℝ) * (p : ℝ) ^ m := by
    have hcp : (c / 2) ^ m ≤ ((N : ℝ) / 2) ^ m * (p : ℝ) ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      linarith
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := by positivity
    calc
      (c / 2) ^ m / (m ! : ℝ)
        ≤ (((N : ℝ) / 2) ^ m * (p : ℝ) ^ m) / (m ! : ℝ) :=
          div_le_div_of_nonneg_right hcp hfac_pos.le
      _ = (((N : ℝ) / 2) ^ m / (m ! : ℝ)) * (p : ℝ) ^ m := by ring
      _ ≤ (N.choose m : ℝ) * (p : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hchoose_ge (pow_nonneg p.2.1 m)
  exact mul_le_mul hmain htail_ge (Real.exp_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 m))

/-- Under a product of independent `Ber((1 : ℕ), 0, p)` coordinates indexed by a finite type `ι`,
the sub-sum over any finset `s : Finset ι` has binomial law `Bin(#s, p)`. -/
theorem hasLaw_subsum_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : unitInterval)
    (s : Finset ι) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ i ∈ s, ω i) Bin(#s, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) := by
  have hmp : MeasurePreserving (fun (ω : ι → ℕ) (j : s) ↦ ω j.1)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p))
      (Measure.pi fun _ : s ↦ Ber((1 : ℕ), 0, p)) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ Ber((1 : ℕ), 0, p))
      (Function.Embedding.subtype (· ∈ s))
  have hsum : HasLaw (fun η : s → ℕ ↦ ∑ j : s, η j) Bin(#s, p)
      (Measure.pi fun _ : s ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_coe] using hasLaw_sum_pi_bernoulliMeasure (↥s) p
  have hcomp : HasLaw ((fun η : s → ℕ ↦ ∑ j : s, η j) ∘ (fun (ω : ι → ℕ) (j : s) ↦ ω j.1))
      Bin(#s, p) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
    { aemeasurable := Measurable.aemeasurable Measurable.of_discrete
      map_eq := by
        rw [← Measure.map_map Measurable.of_discrete hmp.measurable, hmp.map_eq, hsum.map_eq] }
  have hfun : ((fun η : s → ℕ ↦ ∑ j : s, η j) ∘ (fun (ω : ι → ℕ) (j : s) ↦ ω j.1)) =
      (fun ω : ι → ℕ ↦ ∑ i ∈ s, ω i) := by
    funext ω
    exact Finset.sum_attach s ω
  rwa [hfun] at hcomp

end RareEvents

section BipartiteReduction

/-- Greedy maximum-weight `m`-subset lemma: any finset `s` of size `≥ m` has an `m`-element
subset `A ⊆ s` maximizing `∑ x ∈ A, w x`, so every element of `A` has weight at least every
element of `s \ A` and `m * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ A, w x`. -/
theorem exists_subset_largest_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℕ) (m : ℕ) (hm : m ≤ #s) :
    ∃ A ⊆ s, #A = m ∧
      (∀ x ∈ A, ∀ y ∈ s \ A, w y ≤ w x) ∧
      m * (∑ x ∈ s, w x) ≤ #s * (∑ x ∈ A, w x) := by
  classical
  have hne : (s.powersetCard m).Nonempty := Finset.powersetCard_nonempty.mpr hm
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image (s.powersetCard m)
    (fun T ↦ ∑ x ∈ T, w x) hne
  obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
  have hord : ∀ x ∈ A, ∀ y ∈ s \ A, w y ≤ w x := by
    intro x hx y hy
    have hy_s : y ∈ s := (Finset.mem_sdiff.mp hy).1
    have hy_not : y ∉ A := (Finset.mem_sdiff.mp hy).2
    let A' : Finset α := insert y (A.erase x)
    have hA'_sub : A' ⊆ s := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hy_s
      · exact hA_sub (Finset.mem_of_mem_erase hz')
    have hy_not_erase : y ∉ A.erase x := fun h ↦ hy_not (Finset.mem_of_mem_erase h)
    have hA'_card : #A' = m := by
      rw [Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hx, hA_card]
      have hpos : 0 < #A := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hle := hA_max A' (Finset.mem_powersetCard.mpr ⟨hA'_sub, hA'_card⟩)
    have hsum1 : ∑ z ∈ A', w z = w y + ∑ z ∈ A.erase x, w z :=
      Finset.sum_insert hy_not_erase
    have hsum2 : ∑ z ∈ A, w z = w x + ∑ z ∈ A.erase x, w z :=
      (Finset.add_sum_erase A w hx).symm
    omega
  have havg : m * (∑ x ∈ s, w x) ≤ #s * (∑ x ∈ A, w x) := by
    have hsplit : ∑ x ∈ s, w x = (∑ x ∈ A, w x) + (∑ y ∈ s \ A, w y) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
    have hcross : #A * (∑ y ∈ s \ A, w y) ≤ #(s \ A) * (∑ x ∈ A, w x) := by
      calc
        #A * (∑ y ∈ s \ A, w y) = ∑ _x ∈ A, ∑ y ∈ s \ A, w y := by
          rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ x ∈ A, ∑ y ∈ s \ A, w y := rfl
        _ ≤ ∑ x ∈ A, ∑ _y ∈ s \ A, w x :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hord x hx y hy
        _ = ∑ x ∈ A, #(s \ A) * w x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]
        _ = #(s \ A) * (∑ x ∈ A, w x) := (Finset.mul_sum A w _).symm
    have hcard_s : #s = #A + #(s \ A) := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hA_sub]
    rw [hsplit, hcard_s, ← hA_card]
    nlinarith
  exact ⟨A, hA_sub, hA_card, hord, havg⟩

/-- Equal-sided bipartite reduction: given a finite simple set `S` of `2`-element subsets of
`Fin (2 ^ n)` with `n ≥ 3`, there exist disjoint `L, R ⊆ Fin (2 ^ n)` of size `2 ^ (n - 1)` each
such that at least `(1 / 5) * #S` pairs in `S` have one endpoint in `L` and one in `R`. -/
theorem exists_bipartite_simple_subgraph {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Finset (Fin (2 ^ n)))) (hS : ∀ e ∈ S, #e = 2) :
    ∃ (L R : Finset (Fin (2 ^ n))),
      Disjoint L R ∧ #L = 2 ^ (n - 1) ∧ #R = 2 ^ (n - 1) ∧
      (#S : ℝ) ≤ 5 * (#(S.filter fun e ↦ (e ∩ L).Nonempty ∧ (e ∩ R).Nonempty) : ℝ) := by
  classical
  let V : Finset (Fin (2 ^ n)) := Finset.univ
  have hV_card : #V = 2 ^ n := by simp [V]
  let h : ℕ := 2 ^ (n - 1)
  have h2h : 2 * h = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hh_ge4 : 4 ≤ h := by
    have h2 : 2 ≤ n - 1 := by omega
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) h2
  let P := V.powersetCard h
  have hP_card : #P = Nat.choose (2 ^ n) h := by
    simp [P, hV_card]
  have hP_pos : 0 < #P := by
    rw [hP_card]
    exact Nat.choose_pos (by omega)
  let cutCount (L : Finset (Fin (2 ^ n))) : ℕ :=
    #(S.filter fun e ↦ (e ∩ L).Nonempty ∧ (e ∩ (V \ L)).Nonempty)
  have hpair_count : ∀ e ∈ S,
      #(P.filter fun L ↦ (e ∩ L).Nonempty ∧ (e ∩ (V \ L)).Nonempty) =
        2 * Nat.choose (2 ^ n - 2) (h - 1) := by
    intro e he
    have he2 : #e = 2 := hS e he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hsplit : P.filter (fun L ↦ ({u, v} ∩ L).Nonempty ∧ ({u, v} ∩ (V \ L)).Nonempty) =
        (P.filter fun L ↦ u ∈ L ∧ v ∉ L) ∪ (P.filter fun L ↦ v ∈ L ∧ u ∉ L) := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_union, Finset.Nonempty, Finset.mem_inter,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, V, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hLP, ⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · exact absurd ha2 hb2
        · exact Or.inl ⟨hLP, ha2, hb2⟩
        · exact Or.inr ⟨hLP, ha2, hb2⟩
        · exact absurd ha2 hb2
      · rintro (⟨hLP, hu, hv⟩ | ⟨hLP, hv, hu⟩)
        · exact ⟨hLP, ⟨u, Or.inl rfl, hu⟩, ⟨v, Or.inr rfl, hv⟩⟩
        · exact ⟨hLP, ⟨v, Or.inr rfl, hv⟩, ⟨u, Or.inl rfl, hu⟩⟩
    have hdisj : Disjoint (P.filter fun L ↦ u ∈ L ∧ v ∉ L) (P.filter fun L ↦ v ∈ L ∧ u ∉ L) := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hcnt : ∀ a b : Fin (2 ^ n), a ≠ b →
        #(P.filter fun L ↦ a ∈ L ∧ b ∉ L) = Nat.choose (2 ^ n - 2) (h - 1) := by
      intro a b hab
      let W : Finset (Fin (2 ^ n)) := (V.erase a).erase b
      have hW_card : #W = 2 ^ n - 2 := by
        have hb_mem : b ∈ V.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a), hV_card]
        omega
      have hbij : #(P.filter fun L ↦ a ∈ L ∧ b ∉ L) = #(W.powersetCard (h - 1)) := by
        refine Finset.card_bij (fun L _ ↦ L.erase a) ?_ ?_ ?_
        · intro L hL
          obtain ⟨hLP, haL, hbL⟩ := Finset.mem_filter.mp hL
          obtain ⟨_, hLcard⟩ := Finset.mem_powersetCard.mp hLP
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro z hz
            obtain ⟨hza, hzL⟩ := Finset.mem_erase.mp hz
            have hzb : z ≠ b := fun hzb ↦ hbL (hzb ▸ hzL)
            exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩⟩
          · rw [Finset.card_erase_of_mem haL, hLcard]
        · intro L₁ hL₁ L₂ hL₂ heq
          have ha₁ := (Finset.mem_filter.mp hL₁).2.1
          have ha₂ := (Finset.mem_filter.mp hL₂).2.1
          rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
        · intro T hT
          obtain ⟨hTW, hTcard⟩ := Finset.mem_powersetCard.mp hT
          have ha_not : a ∉ T := fun ha ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hTW ha)).2).1 rfl
          have hb_not : b ∉ T := fun hb ↦
            (Finset.mem_erase.mp (hTW hb)).1 rfl
          refine ⟨insert a T, ?_, Finset.erase_insert ha_not⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_insert_self a T, ?_⟩
          · rw [Finset.card_insert_of_notMem ha_not, hTcard]
            omega
          · intro hb
            rcases Finset.mem_insert.mp hb with rfl | hbT
            · exact hab rfl
            · exact hb_not hbT
      rw [hbij, Finset.card_powersetCard, hW_card]
    rw [hcnt u v huv, hcnt v u huv.symm, two_mul]
  have hsum : ∑ L ∈ P, cutCount L = #S * (2 * Nat.choose (2 ^ n - 2) (h - 1)) := by
    calc
      ∑ L ∈ P, cutCount L
        = ∑ L ∈ P, ∑ e ∈ S, if (e ∩ L).Nonempty ∧ (e ∩ (V \ L)).Nonempty then 1 else 0 := by
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          dsimp only [cutCount]
          rw [Finset.card_filter]
      _ = ∑ e ∈ S, ∑ L ∈ P, if (e ∩ L).Nonempty ∧ (e ∩ (V \ L)).Nonempty then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ e ∈ S, #(P.filter fun L ↦ (e ∩ L).Nonempty ∧ (e ∩ (V \ L)).Nonempty) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ _e ∈ S, (2 * Nat.choose (2 ^ n - 2) (h - 1)) := Finset.sum_congr rfl hpair_count
      _ = #S * (2 * Nat.choose (2 ^ n - 2) (h - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨L, hLP, hLmax⟩ := Finset.exists_max_image P cutCount (Finset.card_pos.mp hP_pos)
  have hsum_le : ∑ L' ∈ P, cutCount L' ≤ #P * cutCount L := by
    calc
      ∑ L' ∈ P, cutCount L' ≤ ∑ _L' ∈ P, cutCount L := Finset.sum_le_sum hLmax
      _ = #P * cutCount L := by rw [Finset.sum_const, smul_eq_mul]
  have hratio : Nat.choose (2 ^ n) h ≤ 5 * (2 * Nat.choose (2 ^ n - 2) (h - 1)) := by
    have hch1 : 2 ^ n * Nat.choose (2 ^ n - 1) (h - 1) = h * Nat.choose (2 ^ n) h := by
      have h1 := Nat.add_one_mul_choose_eq (2 ^ n - 1) (h - 1)
      have e1 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
      have e2 : h - 1 + 1 = h := by omega
      rw [e1, e2] at h1
      linarith
    have hch2 : (2 ^ n - 1) * Nat.choose (2 ^ n - 2) (h - 1) =
        (2 ^ n - h) * Nat.choose (2 ^ n - 1) (h - 1) := by
      have hsym1 := Nat.choose_mul_factorial_mul_factorial (show h - 1 ≤ 2 ^ n - 1 by omega)
      have hsym2 := Nat.choose_mul_factorial_mul_factorial (show h - 1 ≤ 2 ^ n - 2 by omega)
      have e4 : 2 ^ n - 1 - (h - 1) = 2 ^ n - h := by omega
      have e5 : 2 ^ n - 2 - (h - 1) = 2 ^ n - h - 1 := by omega
      rw [e4] at hsym1
      rw [e5] at hsym2
      have hfac1 : (2 ^ n - 1)! = (2 ^ n - 1) * (2 ^ n - 2)! := by
        have e : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
        conv_lhs => rw [e]
        rw [Nat.factorial_succ, ← e]
      have hfac2 : (2 ^ n - h)! = (2 ^ n - h) * (2 ^ n - h - 1)! := by
        have e : 2 ^ n - h = (2 ^ n - h - 1) + 1 := by omega
        conv_lhs => rw [e]
        rw [Nat.factorial_succ, ← e]
      have hposF : 0 < (h - 1)! * (2 ^ n - h - 1)! := by positivity
      have hmul_eq :
          (2 ^ n - 1) * Nat.choose (2 ^ n - 2) (h - 1) * ((h - 1)! * (2 ^ n - h - 1)!) =
            (2 ^ n - h) * Nat.choose (2 ^ n - 1) (h - 1) * ((h - 1)! * (2 ^ n - h - 1)!) := by
        calc
          (2 ^ n - 1) * Nat.choose (2 ^ n - 2) (h - 1) * ((h - 1)! * (2 ^ n - h - 1)!)
            = (2 ^ n - 1) * (Nat.choose (2 ^ n - 2) (h - 1) * (h - 1)! * (2 ^ n - h - 1)!) := by
              ring
          _ = (2 ^ n - 1) * (2 ^ n - 2)! := by rw [hsym2]
          _ = (2 ^ n - 1)! := hfac1.symm
          _ = Nat.choose (2 ^ n - 1) (h - 1) * (h - 1)! * (2 ^ n - h)! := hsym1.symm
          _ = Nat.choose (2 ^ n - 1) (h - 1) * (h - 1)! *
              ((2 ^ n - h) * (2 ^ n - h - 1)!) := by rw [hfac2]
          _ = (2 ^ n - h) * Nat.choose (2 ^ n - 1) (h - 1) *
              ((h - 1)! * (2 ^ n - h - 1)!) := by ring
      exact Nat.eq_of_mul_eq_mul_right hposF hmul_eq
    have hrel : 2 * (2 ^ n - 1) * (2 * Nat.choose (2 ^ n - 2) (h - 1)) =
        2 ^ n * Nat.choose (2 ^ n) h := by
      have heq_sub : 2 ^ n - h = h := by omega
      rw [heq_sub] at hch2
      calc
        2 * (2 ^ n - 1) * (2 * Nat.choose (2 ^ n - 2) (h - 1))
          = 4 * ((2 ^ n - 1) * Nat.choose (2 ^ n - 2) (h - 1)) := by ring
        _ = 4 * (h * Nat.choose (2 ^ n - 1) (h - 1)) := by rw [hch2]
        _ = 2 * (2 * h * Nat.choose (2 ^ n - 1) (h - 1)) := by ring
        _ = 2 * (2 ^ n * Nat.choose (2 ^ n - 1) (h - 1)) := by rw [h2h]
        _ = 2 * (h * Nat.choose (2 ^ n) h) := by rw [hch1]
        _ = (2 * h) * Nat.choose (2 ^ n) h := by ring
        _ = 2 ^ n * Nat.choose (2 ^ n) h := by rw [h2h]
    have h5 : 2 * (2 ^ n - 1) ≤ 5 * 2 ^ n := by omega
    have hmul_le : 2 ^ n * Nat.choose (2 ^ n) h ≤
        2 ^ n * (5 * (2 * Nat.choose (2 ^ n - 2) (h - 1))) := by
      rw [← hrel]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul_le (by positivity)
  have hcut_nat : #S ≤ 5 * cutCount L := by
    have h1 : #S * Nat.choose (2 ^ n) h ≤ #S * (5 * (2 * Nat.choose (2 ^ n - 2) (h - 1))) :=
      Nat.mul_le_mul_left (#S) hratio
    have h2 : #S * (2 * Nat.choose (2 ^ n - 2) (h - 1)) ≤ #P * cutCount L := by
      rw [← hsum]; exact hsum_le
    rw [hP_card] at h2
    have h3 : #S * Nat.choose (2 ^ n) h ≤ (5 * cutCount L) * Nat.choose (2 ^ n) h := by
      calc
        #S * Nat.choose (2 ^ n) h
          ≤ 5 * (#S * (2 * Nat.choose (2 ^ n - 2) (h - 1))) := by linarith
        _ ≤ 5 * (Nat.choose (2 ^ n) h * cutCount L) := Nat.mul_le_mul_left 5 h2
        _ = (5 * cutCount L) * Nat.choose (2 ^ n) h := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by rw [← hP_card]; exact hP_pos)
  obtain ⟨hLV, hLcard⟩ := Finset.mem_powersetCard.mp hLP
  refine ⟨L, V \ L, Finset.disjoint_sdiff, hLcard, ?_, by exact_mod_cast hcut_nat⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), hV_card, hLcard]
  omega

end BipartiteReduction

end Papers.arxiv_1806_05936

end
