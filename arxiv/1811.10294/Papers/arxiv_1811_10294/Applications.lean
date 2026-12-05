module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: R. Kargar and J. Sokół, "On starlike functions related
with the convex conic domain", arXiv:1811.10294 (v1),
https://arxiv.org/abs/1811.10294. Original paper copyright (c) 2018 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_10294.CoeffBounds
public import Papers.arxiv_1811_10294.Operators

/-!
# Conic Starlike Membership of the Hypergeometric–Bessel Convolution Operator

This module formalizes the main theorems, corollaries, valence boundary analysis, and non-vacuity
witnesses from Section 3 (lines 385–433) of R. Kargar and J. Sokół, *On starlike functions related
with the convex conic domain* (`arXiv:1811.10294v1`, dated 2018-11-26):

* Sufficient Pochhammer-series criteria for the $p$-th order hypergeometric–Bessel Hadamard
  convolution function $\mathcal{I}_{c, d}^{a, b}(p, e, \delta)$
  (`Papers.arxiv_1811_10294.hypergeomBesselConvOp`) to belong to the holomorphic conic starlike
  class `Papers.arxiv_1811_10294.IsConicStarlikeHol`
  (`Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp_of_pos`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp`) and, under $p$-valence on
  the open unit disc $\Delta = B(0, 1)$, to the $p$-valent conic starlike class
  $\mathcal{M}_p(\alpha, \beta)$ (`Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp`).
* Specializations at $p = 1$ for $\mathcal{MD}(\alpha, \beta) = \mathcal{M}_1(\alpha, \beta)$ and
  at $(p, \beta) = (1, 0)$ for $\mathcal{M}(\alpha) = \mathcal{M}_1(\alpha, 0)$, both in
  holomorphic form (`Papers.arxiv_1811_10294.isConicStarlikeHol_one_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_one_zero_hypergeomBesselConvOp`) and in univalent
  conic starlike form under either `Papers.arxiv_1811_10294.IsPValentOn 1` or the
  Noshiro–Warschawski coefficient bound
  (`Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one`).
* An explicit counterexample showing that the Section 3 parameter conditions together with the
  weighted Pochhammer-series inequality imply `Papers.arxiv_1811_10294.IsConicStarlikeHol` without
  forcing global univalence on $B(0, 1)$
  (`Papers.arxiv_1811_10294.not_isPValent_hypergeomBesselConvOp_witness`), paired with concrete
  non-monomial joint non-vacuity witnesses satisfying all hypotheses and univalent membership in
  `Papers.arxiv_1811_10294.IsConicStarlike`
  (`Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp_witness`,
  `Papers.arxiv_1811_10294.isConicStarlike_zero_beta_hypergeomBesselConvOp_witness`).

## Main declarations

* `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp_of_pos`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp`: Pochhammer-series sufficiency
  criteria for `hypergeomBesselConvOp` in `IsConicStarlikeHol` and `IsConicStarlike`.
* `Papers.arxiv_1811_10294.isConicStarlikeHol_one_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`: order-$1$
  specializations for $\mathcal{MD}(\alpha, \beta) = \mathcal{M}_1(\alpha, \beta)$.
* `Papers.arxiv_1811_10294.isConicStarlikeHol_one_zero_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one`:
  specializations at $p = 1, \beta = 0$ for $\mathcal{M}(\alpha) = \mathcal{M}_1(\alpha, 0)$.
* `Papers.arxiv_1811_10294.not_isPValent_hypergeomBesselConvOp_witness`: concrete non-univalent
  witness satisfying all Section 3 parameter and Pochhammer-series hypotheses at
  $(a, b, c, p, d, e, \delta, \alpha, \beta) = (1, 1, 4, 1, 1/100, -1, 3/25, 20, 0)$.
* `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp_witness`,
  `Papers.arxiv_1811_10294.isConicStarlike_zero_beta_hypergeomBesselConvOp_witness`: concrete
  non-monomial joint non-vacuity witnesses in `IsConicStarlike` for $\beta = -1$ and $\beta = 0$.

## Source correspondence

In `main.tex` (`arXiv:1811.10294v1`, Section 3, lines 385–433):

* Theorem 3.1, Eq. (3.3) (lines 386–407):
  `isConicStarlikeHol_hypergeomBesselConvOp_of_pos`,
  `isConicStarlikeHol_hypergeomBesselConvOp`,
  `isConicStarlike_hypergeomBesselConvOp`,
  `isConicStarlike_hypergeomBesselConvOp_witness`.
* Corollary 3.1 (lines 409–418):
  `isConicStarlikeHol_one_hypergeomBesselConvOp`,
  `isConicStarlike_one_hypergeomBesselConvOp`,
  `isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`,
  `isConicStarlike_hypergeomBesselConvOp_witness`.
* Corollary 3.2 (lines 420–432):
  `isConicStarlikeHol_one_zero_hypergeomBesselConvOp`,
  `isConicStarlike_one_zero_hypergeomBesselConvOp`,
  `isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one`,
  `not_isPValent_hypergeomBesselConvOp_witness`,
  `isConicStarlike_zero_beta_hypergeomBesselConvOp_witness`.

## Formalization notes

* In `main.tex` (`arXiv:1811.10294v1`), Theorem 3.1 (lines 386–407), Corollary 3.1 (lines
  409–418), and Corollary 3.2 (lines 420–432) deduce membership in $\mathcal{M}_p(\alpha, \beta)$
  (respectively $\mathcal{MD}(\alpha, \beta)$ and $\mathcal{M}(\alpha)$) from the weighted
  Pochhammer-series bound Eq. (3.3) via Theorem 2.3, while line 399 of the proof assumes membership
  in $\mathcal{A}_p$. As with Theorem 2.3, the series inequality Eq. (3.3) implies the holomorphic
  conic starlike condition `IsConicStarlikeHol` (`isConicStarlikeHol_hypergeomBesselConvOp`,
  `isConicStarlikeHol_one_hypergeomBesselConvOp`,
  `isConicStarlikeHol_one_zero_hypergeomBesselConvOp`), but does not by itself force $p$-valence on
  $\Delta = B(0, 1)$: at $a = b = 1$, $c = 4$, $p = 1$, $d = 1/100$, $e = -1$, $\delta = 3/25$,
  $\alpha = 20$, $\beta = 0$, every parameter assumption and the strict series bound hold, yet
  $\mathcal{I}_{4, 1/100}^{1, 1}(1, -1, 3/25)$ attains the value $3/10$ twice on $(0, 1)$ and is
  therefore not $1$-valent (`not_isPValent_hypergeomBesselConvOp_witness`). Supplying
  `IsPValentOn p` on `B(0, 1)` (or, when $p = 1$, the sufficient univalence series bound $< 1$)
  yields `IsConicStarlike` (`isConicStarlike_hypergeomBesselConvOp`,
  `isConicStarlike_one_hypergeomBesselConvOp`,
  `isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`,
  `isConicStarlike_one_zero_hypergeomBesselConvOp`,
  `isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one`). See `README.md`
  (`## Formalization Notes`).
-/

public section
noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1811_10294

/-! ### Conic starlike membership criteria for `hypergeomBesselConvOp` -/

/-- Sufficient Pochhammer-series criterion for `hypergeomBesselConvOp` to belong to
`IsConicStarlikeHol p α β` under `0 < c`, `0 ≤ δ`, and `0 < u_r` with
`d + (e + 1) / 2 = (u_r : ℂ)`. Because `normGenBesselU` is entire, the Hadamard convolution series
converges on `Metric.ball (0 : ℂ) 1` without requiring `a ≠ 0`, `b ≠ 0`, or
`‖a‖ + ‖b‖ + 1 < c`. -/
theorem isConicStarlikeHol_hypergeomBesselConvOp_of_pos {p : ℕ} {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (hc : 0 < c)
    (hδ : 0 ≤ δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hlt : (∑' m : ℕ,
      ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      (p : ℝ) * (α - 1)) :
    IsConicStarlikeHol p α β (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) := by
  have hu_re : 0 < (d + (e + 1) / 2).re := by
    rw [hu_eq, ofReal_re]
    exact hu_pos
  have hf_norm :
      IsNormalizedAnalyticOfOrder p (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) :=
    isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_of_re_pos a b (c : ℂ) p (δ : ℂ) hu_re
  have hsum := summable_hypergeomBesselConvOp_weighted α β a b (c : ℂ) p d e (δ : ℂ)
  have htsum_eq := tsum_hypergeomBesselConvOp_weighted_eq α β a b p hc hδ hu_pos hu_eq
  exact isConicStarlikeHol_of_taylor_coeff_ineq hp hα hβ hf_norm hsum (htsum_eq.trans_lt hlt)

/-- Sufficient Pochhammer-series criterion for `hypergeomBesselConvOp` to belong to
`IsConicStarlikeHol p α β` under `1 ≤ p`, `1 < α`, `β ≤ 0`, `a ≠ 0`, `b ≠ 0`, `0 < δ`,
`0 < u_r`, `d + (e + 1) / 2 = (u_r : ℂ)`, and `‖a‖ + ‖b‖ + 1 < c`. -/
theorem isConicStarlikeHol_hypergeomBesselConvOp {p : ℕ} {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hlt : (∑' m : ℕ,
      ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      (p : ℝ) * (α - 1)) :
    IsConicStarlikeHol p α β (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) := by
  have hc_pos : 0 < c :=
    (add_pos (add_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)) zero_lt_one).trans hc
  exact isConicStarlikeHol_hypergeomBesselConvOp_of_pos hp hα hβ hc_pos hδ.le hu_pos hu_eq hlt

/-- Sufficient Pochhammer-series criterion for $p$-valent conic starlikeness
`IsConicStarlike p α β (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ))` when
`hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)` is $p$-valent on `Metric.ball (0 : ℂ) 1`. -/
theorem isConicStarlike_hypergeomBesselConvOp {p : ℕ} {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hpval : IsPValentOn p (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) (Metric.ball 0 1))
    (hlt : (∑' m : ℕ,
      ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      (p : ℝ) * (α - 1)) :
    IsConicStarlike p α β (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) :=
  isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mpr
    ⟨isConicStarlikeHol_hypergeomBesselConvOp hp hα hβ ha hb hδ hu_pos hu_eq hc hlt, hpval⟩

/-! ### Order-`1` specializations for $\mathcal{MD}(\alpha, \beta)$ and $\mathcal{M}(\alpha)$ -/

/-- Order-`1` Pochhammer-series criterion for `IsConicStarlikeHol 1 α β` on
`hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)`. -/
theorem isConicStarlikeHol_one_hypergeomBesselConvOp {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (hβ : β ≤ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hlt : (∑' m : ℕ,
      (α + β + (2 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1) :
    IsConicStarlikeHol 1 α β (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) := by
  refine isConicStarlikeHol_hypergeomBesselConvOp le_rfl hα hβ ha hb hδ hu_pos hu_eq hc ?_
  rw [show ((1 : ℕ) : ℝ) * (α - 1) = α - 1 by norm_num]
  refine (tsum_congr fun m ↦ ?_).trans_lt hlt
  congr 1
  push_cast
  ring

/-- Order-`1` Pochhammer-series criterion for univalent conic starlikeness
`IsConicStarlike 1 α β (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ))` under `1`-valence on
`Metric.ball (0 : ℂ) 1`. -/
theorem isConicStarlike_one_hypergeomBesselConvOp {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (hβ : β ≤ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hpval : IsPValentOn 1 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) (Metric.ball 0 1))
    (hlt : (∑' m : ℕ,
      (α + β + (2 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1) :
    IsConicStarlike 1 α β (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) :=
  isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mpr
    ⟨isConicStarlikeHol_one_hypergeomBesselConvOp hα hβ ha hb hδ hu_pos hu_eq hc hlt, hpval⟩

/-- Order-`1` Pochhammer-series criterion for univalent conic starlikeness
`IsConicStarlike 1 α β (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ))` when the derivative
tail series with weight `2 + m` is strictly less than `1`. -/
theorem isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one {α β : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (hβ : β ≤ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hlt : (∑' m : ℕ,
      (α + β + (2 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1)
    (hmul_lt : (∑' m : ℕ,
      (2 + m : ℝ) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) < 1) :
    IsConicStarlike 1 α β (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) := by
  have hc_pos : 0 < c :=
    (add_pos (add_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)) zero_lt_one).trans hc
  have hu_re : 0 < (d + (e + 1) / 2).re := by
    rw [hu_eq, ofReal_re]
    exact hu_pos
  have hf_norm :
      IsNormalizedAnalyticOfOrder 1 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) :=
    isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_of_re_pos a b (c : ℂ) 1 (δ : ℂ) hu_re
  have hsum : Summable (fun m : ℕ ↦
      (α + β + (2 + m : ℝ) * (1 - β)) *
        ‖taylorCoeffZero (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) (2 + m)‖) := by
    refine (summable_hypergeomBesselConvOp_weighted α β a b (c : ℂ) 1 d e (δ : ℂ)).congr
      fun m ↦ ?_
    rw [show 1 + 1 + m = 2 + m by omega]
    congr 1
    push_cast
    ring
  have htc_norm : ∀ m : ℕ,
      ‖taylorCoeffZero (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) (2 + m)‖ =
        ‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)) := fun m ↦ by
    rw [show 2 + m = 1 + (m + 1) by omega]
    exact norm_taylorCoeffZero_hypergeomBesselConvOp_add a b 1 (m + 1) hc_pos hδ.le hu_pos hu_eq
  refine isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one hα hβ hf_norm hsum ?_ ?_
  · exact (tsum_congr fun m ↦ by rw [htc_norm m]).trans_lt hlt
  · exact (tsum_congr fun m ↦ by rw [htc_norm m]).trans_lt hmul_lt

/-- Specialization at `p = 1, β = 0` for `IsConicStarlikeHol 1 α 0` on
`hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)`. -/
theorem isConicStarlikeHol_one_zero_hypergeomBesselConvOp {α : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hlt : (∑' m : ℕ,
      (α + (2 + m : ℝ)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1) :
    IsConicStarlikeHol 1 α 0 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) := by
  refine isConicStarlikeHol_one_hypergeomBesselConvOp hα le_rfl ha hb hδ hu_pos hu_eq hc ?_
  refine (tsum_congr fun m ↦ ?_).trans_lt hlt
  congr 1
  ring

/-- Specialization at `p = 1, β = 0` for univalent conic starlikeness
`IsConicStarlike 1 α 0 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ))` under `1`-valence on
`Metric.ball (0 : ℂ) 1`. -/
theorem isConicStarlike_one_zero_hypergeomBesselConvOp {α : ℝ} {a b : ℂ} {c : ℝ}
    {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hpval : IsPValentOn 1 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) (Metric.ball 0 1))
    (hlt : (∑' m : ℕ,
      (α + (2 + m : ℝ)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1) :
    IsConicStarlike 1 α 0 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) :=
  isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mpr
    ⟨isConicStarlikeHol_one_zero_hypergeomBesselConvOp hα ha hb hδ hu_pos hu_eq hc hlt, hpval⟩

/-- Specialization at `p = 1, β = 0` for univalent conic starlikeness
`IsConicStarlike 1 α 0 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ))` when the derivative
tail series with weight `2 + m` is strictly less than `1`. -/
theorem isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one {α : ℝ} {a b : ℂ}
    {c : ℝ} {d e : ℂ} {δ u_r : ℝ} (hα : 1 < α) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : 0 < δ) (hu_pos : 0 < u_r) (hu_eq : d + (e + 1) / 2 = (u_r : ℂ))
    (hc : ‖a‖ + ‖b‖ + 1 < c)
    (hlt : (∑' m : ℕ,
      (α + (2 + m : ℝ)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) <
      α - 1)
    (hmul_lt : (∑' m : ℕ,
      (2 + m : ℝ) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) < 1) :
    IsConicStarlike 1 α 0 (hypergeomBesselConvOp a b (c : ℂ) 1 d e (δ : ℂ)) := by
  refine isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one hα le_rfl ha hb hδ hu_pos
    hu_eq hc ?_ hmul_lt
  refine (tsum_congr fun m ↦ ?_).trans_lt hlt
  congr 1
  ring

/-! ### Pochhammer series bounds at `a = b = 1` -/

private lemma ascPochhammer_eval_one_complex (n : ℕ) :
    Polynomial.eval (1 : ℂ) (ascPochhammer ℂ n) = (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_ofReal_eq (x : ℝ) (n : ℕ) :
    Polynomial.eval (x : ℂ) (ascPochhammer ℂ n) =
      ((Polynomial.eval x (ascPochhammer ℝ n) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma ascPochhammer_eval_pos_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < Polynomial.eval x (ascPochhammer ℝ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma pow_le_ascPochhammer_eval {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Polynomial.eval x (ascPochhammer ℝ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    exact mul_le_mul ih (le_add_of_nonneg_right (Nat.cast_nonneg n)) hx
      ((pow_nonneg hx n).trans ih)

private lemma self_le_ascPochhammer_eval_succ {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ≤ Polynomial.eval u (ascPochhammer ℝ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    have h1 : 1 ≤ u + ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ih.trans (le_mul_of_one_le_right (hu.trans ih) h1)

private lemma mul_succ_le_ascPochhammer_eval_add_two {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u * ((k + 1 : ℕ) : ℝ) ≤ Polynomial.eval u (ascPochhammer ℝ (k + 2)) := by
  rw [ascPochhammer_succ_eval]
  have h1 := self_le_ascPochhammer_eval_succ hu k
  exact mul_le_mul h1 (le_add_of_nonneg_left hu) (Nat.cast_nonneg _) (hu.trans h1)

private lemma unit_pochhammer_quotient_eq (c u_r δ : ℝ) (m : ℕ) :
    ‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
        Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
      (δ / 4) ^ (m + 1) /
      (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
        Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)) =
    (δ / 4) ^ (m + 1) /
      (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
        Polynomial.eval u_r (ascPochhammer ℝ (m + 1))) := by
  rw [ascPochhammer_eval_one_complex, norm_mul, norm_natCast, ← sq]
  have hfac_ne : (((m + 1)! : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
  field_simp [hfac_ne]

private lemma tsum_unit_pochhammer_weighted_le {w : ℕ → ℝ} {C c u_r δ : ℝ}
    (hw_nn : ∀ m : ℕ, 0 ≤ w m)
    (hw_le : ∀ k : ℕ, w (k + 1) ≤ C * ((k + 1 : ℕ) : ℝ))
    (hc : 0 < c) (hu : 0 < u_r) (hδ : 0 ≤ δ) (hδc : δ < 4 * c) :
    Summable (fun m : ℕ ↦
      w m * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
        (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) ∧
    (∑' m : ℕ,
      w m * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
        (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) ≤
      w 0 * δ / (4 * c * u_r) +
        (C / u_r) * ((δ / (4 * c)) ^ 2 / (1 - δ / (4 * c))) := by
  let T : ℕ → ℝ := fun m ↦
    w m * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
        Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
      (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
        Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))
  have hT_simp : ∀ m : ℕ, T m =
      w m * ((δ / 4) ^ (m + 1) /
        (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval u_r (ascPochhammer ℝ (m + 1)))) := fun m ↦ by
    dsimp only [T]
    rw [unit_pochhammer_quotient_eq]
  let r : ℝ := δ / (4 * c)
  have hr_nn : 0 ≤ r := div_nonneg hδ (by positivity)
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hδc
  have hgeom : HasSum (fun k : ℕ ↦ (C / u_r * r ^ 2) * r ^ k)
      ((C / u_r) * (r ^ 2 / (1 - r))) := by
    rw [div_eq_mul_inv (r ^ 2), ← mul_assoc]
    exact (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (C / u_r * r ^ 2)
  have hT_tail_nn : ∀ k : ℕ, 0 ≤ T (k + 1) := fun k ↦ by
    rw [hT_simp]
    have hc_k := ascPochhammer_eval_pos_real hc (k + 2)
    have hu_k := ascPochhammer_eval_pos_real hu (k + 2)
    have hδ4 : 0 ≤ δ / 4 := div_nonneg hδ (by norm_num)
    exact mul_nonneg (hw_nn (k + 1)) (div_nonneg (pow_nonneg hδ4 _) (mul_pos hc_k hu_k).le)
  have hT_tail_le : ∀ k : ℕ, T (k + 1) ≤ (C / u_r * r ^ 2) * r ^ k := fun k ↦ by
    rw [hT_simp]
    have hδ4 : 0 ≤ δ / 4 := div_nonneg hδ (by norm_num)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hden_lb : c ^ (k + 2) * (u_r * ((k + 1 : ℕ) : ℝ)) ≤
        Polynomial.eval c (ascPochhammer ℝ (k + 2)) *
          Polynomial.eval u_r (ascPochhammer ℝ (k + 2)) :=
      mul_le_mul (pow_le_ascPochhammer_eval hc.le (k + 2))
        (mul_succ_le_ascPochhammer_eval_add_two hu.le k)
        (mul_pos hu hk1_pos).le (ascPochhammer_eval_pos_real hc (k + 2)).le
    have hden_pos : 0 < c ^ (k + 2) * (u_r * ((k + 1 : ℕ) : ℝ)) := by positivity
    have hnum_ub : w (k + 1) * (δ / 4) ^ (k + 2) ≤
        C * ((k + 1 : ℕ) : ℝ) * (δ / 4) ^ (k + 2) :=
      mul_le_mul_of_nonneg_right (hw_le k) (pow_nonneg hδ4 (k + 2))
    rw [← mul_div_assoc]
    calc w (k + 1) * (δ / 4) ^ (k + 2) /
          (Polynomial.eval c (ascPochhammer ℝ (k + 2)) *
            Polynomial.eval u_r (ascPochhammer ℝ (k + 2)))
        ≤ w (k + 1) * (δ / 4) ^ (k + 2) / (c ^ (k + 2) * (u_r * ((k + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (mul_nonneg (hw_nn _) (pow_nonneg hδ4 _)) hden_pos hden_lb
      _ ≤ (C * ((k + 1 : ℕ) : ℝ) * (δ / 4) ^ (k + 2)) /
            (c ^ (k + 2) * (u_r * ((k + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right hnum_ub hden_pos.le
      _ = (C / u_r * r ^ 2) * r ^ k := by
          have hr_pow : (δ / 4) ^ (k + 2) / c ^ (k + 2) = r ^ 2 * r ^ k := by
            rw [← div_pow, div_div, show k + 2 = 2 + k by omega, pow_add]
          have hc_pow_ne : c ^ (k + 2) ≠ 0 := pow_ne_zero _ hc.ne'
          calc (C * ((k + 1 : ℕ) : ℝ) * (δ / 4) ^ (k + 2)) /
                (c ^ (k + 2) * (u_r * ((k + 1 : ℕ) : ℝ)))
              = (C / u_r) * (((δ / 4) ^ (k + 2) / c ^ (k + 2)) *
                  (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
                  field_simp [hc_pow_ne, hu.ne', hk1_pos.ne']
            _ = (C / u_r * r ^ 2) * r ^ k := by
                  rw [hr_pow, div_self hk1_pos.ne', mul_one, mul_assoc]
  have hT_shift_sum : Summable (fun k : ℕ ↦ T (k + 1)) :=
    Summable.of_nonneg_of_le hT_tail_nn hT_tail_le hgeom.summable
  have hT_sum : Summable T := (summable_nat_add_iff 1).mp hT_shift_sum
  have hT0 : T 0 = w 0 * δ / (4 * c * u_r) := by
    rw [hT_simp 0]
    simp only [zero_add, pow_one, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul,
      Nat.cast_zero, add_zero]
    field_simp [hc.ne', hu.ne']
  have htsum_tail : (∑' k : ℕ, T (k + 1)) ≤ (C / u_r) * (r ^ 2 / (1 - r)) :=
    (hT_shift_sum.tsum_le_tsum hT_tail_le hgeom.summable).trans_eq hgeom.tsum_eq
  refine ⟨hT_sum, ?_⟩
  rw [← hT_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hT0]
  linarith

private lemma tsum_unit_pochhammer_weighted_lt {w : ℕ → ℝ} {C c u_r δ B : ℝ}
    (hw_nn : ∀ m : ℕ, 0 ≤ w m)
    (hw_le : ∀ k : ℕ, w (k + 1) ≤ C * ((k + 1 : ℕ) : ℝ))
    (hc : 0 < c) (hu : 0 < u_r) (hδ : 0 ≤ δ) (hδc : δ < 4 * c)
    (hbound : w 0 * δ / (4 * c * u_r) +
        (C / u_r) * ((δ / (4 * c)) ^ 2 / (1 - δ / (4 * c))) < B) :
    Summable (fun m : ℕ ↦
      w m * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
        (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) ∧
    (∑' m : ℕ,
      w m * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
        (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2)))) < B := by
  obtain ⟨hsum, hle⟩ := tsum_unit_pochhammer_weighted_le hw_nn hw_le hc hu hδ hδc
  exact ⟨hsum, hle.trans_lt hbound⟩

/-! ### Valence counterexample and intended-domain non-vacuity witnesses -/

private def counterexampleRealCoeff (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) *
    ((3 / 100 : ℝ) ^ (m + 1) /
      (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
        Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (m + 1))))

private def counterexampleRealFun (x : ℝ) : ℝ :=
  x + ∑' m : ℕ, counterexampleRealCoeff m * x ^ (2 + m)

private lemma counterexampleRealFun_eq_and_cont :
    (∀ x : ℝ, |x| < 1 →
      hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25) (x : ℂ) =
        (counterexampleRealFun x : ℂ)) ∧
    ContinuousOn counterexampleRealFun (Set.Ioo (-1 : ℝ) 1) := by
  have hu_ne : ∀ n : ℕ, (1 / 100 : ℂ) + ((-1 : ℂ) + 1) / 2 ≠ -(n : ℂ) := by
    intro n h
    have hre : (1 / 100 : ℝ) = -(n : ℝ) := by
      have h1 := congrArg Complex.re h
      norm_num at h1
      exact h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨habs_sum, _⟩ := tsum_unit_pochhammer_weighted_le
    (w := fun _ ↦ (1 : ℝ)) (C := 1) (c := 4) (u_r := 1 / 100) (δ := 3 / 25)
    (fun _ ↦ zero_le_one) (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrc_abs : ∀ m : ℕ, |counterexampleRealCoeff m| =
      1 * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
        ((3 / 25 : ℝ) / 4) ^ (m + 1) /
        (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
          Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2))) := by
    intro m
    rw [one_mul, unit_pochhammer_quotient_eq, show ((3 / 25 : ℝ) / 4) = 3 / 100 by norm_num]
    have hc_pos := ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 4) (m + 1)
    have hu_pos := ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 1 / 100) (m + 1)
    simp only [counterexampleRealCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 / 100) ^ (m + 1)),
      abs_of_pos (mul_pos hc_pos hu_pos)]
  have hrc_sum : Summable (fun m : ℕ ↦ |counterexampleRealCoeff m|) :=
    habs_sum.congr fun m ↦ (hrc_abs m).symm
  have hex_real : ∀ x : ℝ, |x| < 1 →
      hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25) (x : ℂ) =
        (counterexampleRealFun x : ℂ) := by
    intro x hx
    have hxz : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      exact hx
    have htail_c := hasSum_hypergeomBesselConvOp_tail 1 1 4 1 (3 / 25) hu_ne hxz
    have hrx_sum : Summable (fun m : ℕ ↦ counterexampleRealCoeff m * x ^ (2 + m)) :=
      Summable.of_norm_bounded hrc_sum fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx.le)
    have htail_r : HasSum (fun m : ℕ ↦ ((counterexampleRealCoeff m * x ^ (2 + m) : ℝ) : ℂ))
        ((∑' m : ℕ, counterexampleRealCoeff m * x ^ (2 + m) : ℝ) : ℂ) :=
      hasSum_ofReal.mpr hrx_sum.hasSum
    have hterm_eq : ∀ m : ℕ,
        (-1 : ℂ) ^ (m + 1) *
          (Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) * ((3 / 25 : ℂ) / 4) ^ (m + 1)) /
          (Polynomial.eval (4 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval ((1 / 100 : ℂ) + (-1 + 1) / 2) (ascPochhammer ℂ (m + 1)) *
              (((m + 1)! : ℂ) ^ 2)) * (x : ℂ) ^ (1 + 1 + m) =
        ((counterexampleRealCoeff m * x ^ (2 + m) : ℝ) : ℂ) := by
      intro m
      have h4 : Polynomial.eval (4 : ℂ) (ascPochhammer ℂ (m + 1)) =
          ((Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) : ℝ) : ℂ) := by
        simpa using ascPochhammer_eval_ofReal_eq 4 (m + 1)
      have hu_c : (1 / 100 : ℂ) + (-1 + 1) / 2 = ((1 / 100 : ℝ) : ℂ) := by norm_num
      have hδ_c : (3 / 25 : ℂ) / 4 = ((3 / 100 : ℝ) : ℂ) := by norm_num
      have hfac_ne : ((m + 1)! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hc_ne : (((Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) : ℝ) : ℂ)) ≠ 0 :=
        ofReal_ne_zero.mpr
          (ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 4) (m + 1)).ne'
      have hu_ne_m : (((Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (m + 1)) : ℝ) : ℂ)) ≠ 0 :=
        ofReal_ne_zero.mpr
          (ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 1 / 100) (m + 1)).ne'
      rw [ascPochhammer_eval_one_complex, hδ_c, h4, hu_c,
        ascPochhammer_eval_ofReal_eq (1 / 100) (m + 1), show 1 + 1 + m = 2 + m by omega]
      simp only [counterexampleRealCoeff]
      push_cast
      field_simp [hfac_ne, hc_ne, hu_ne_m]
    have huniq := (htail_c.congr_fun fun m ↦ (hterm_eq m).symm).unique htail_r
    rw [pow_one] at huniq
    rw [counterexampleRealFun, ofReal_add, ← huniq, add_sub_cancel]
  refine ⟨hex_real, ?_⟩
  have hf_cont : ContinuousOn (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25))
      (Metric.ball 0 1) :=
    (differentiableOn_hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)).continuousOn
  have hcomp : ContinuousOn
      (fun x : ℝ ↦ (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25) (x : ℂ)).re)
      (Set.Ioo (-1 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (hf_cont.comp continuous_ofReal.continuousOn
      fun x hx ↦ ?_)
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr hx
  refine hcomp.congr fun x hx ↦ ?_
  dsimp only
  rw [hex_real x (abs_lt.mpr hx), ofReal_re]

private lemma counterexampleRealFun_quad_approx {x : ℝ} (hx : |x| ≤ 1) :
    |counterexampleRealFun x - (x - (3 / 4 : ℝ) * x ^ 2)| ≤ 9 / 1588 := by
  let w : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 1
  obtain ⟨hw_sum, hw_le_bound⟩ := tsum_unit_pochhammer_weighted_le
    (w := w) (C := 1) (c := 4) (u_r := 1 / 100) (δ := 3 / 25)
    (fun m ↦ by dsimp only [w]; split_ifs <;> norm_num)
    (fun k ↦ by dsimp only [w]; simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw0 : w 0 * (3 / 25 : ℝ) / (4 * 4 * (1 / 100)) +
      (1 / (1 / 100 : ℝ)) * (((3 / 25 : ℝ) / (4 * 4)) ^ 2 / (1 - (3 / 25 : ℝ) / (4 * 4))) =
      9 / 1588 := by
    dsimp only [w]
    norm_num
  rw [hw0] at hw_le_bound
  have hrc_tail_le : ∀ k : ℕ, |counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))| ≤
      w (k + 1) * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (k + 2)) *
          Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (k + 2))‖ * ((3 / 25 : ℝ) / 4) ^ (k + 2) /
        (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (k + 2)) *
          Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (k + 2)) * (((k + 2)! : ℝ) ^ 2))) := by
    intro k
    have hwk : w (k + 1) = 1 := by simp [w]
    rw [hwk, one_mul, unit_pochhammer_quotient_eq 4 (1 / 100) (3 / 25) (k + 1),
      show ((3 / 25 : ℝ) / 4) = 3 / 100 by norm_num, abs_mul, abs_pow]
    have hc_pos := ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 4) (k + 2)
    have hu_pos := ascPochhammer_eval_pos_real (by norm_num : (0 : ℝ) < 1 / 100) (k + 2)
    have habs_rc : |counterexampleRealCoeff (k + 1)| =
        (3 / 100 : ℝ) ^ (k + 2) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (k + 2)) *
            Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (k + 2))) := by
      simp only [counterexampleRealCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 / 100) ^ (k + 2)),
        abs_of_pos (mul_pos hc_pos hu_pos)]
    rw [habs_rc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) hx)
  have hw_shift_sum := (summable_nat_add_iff 1).mpr hw_sum
  have hrx_tail_abs_sum :
      Summable (fun k : ℕ ↦ |counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hrc_tail_le hw_shift_sum
  have hrx_tail_sum :
      Summable (fun k : ℕ ↦ counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))) :=
    Summable.of_norm hrx_tail_abs_sum
  have hrx_sum : Summable (fun m : ℕ ↦ counterexampleRealCoeff m * x ^ (2 + m)) :=
    (summable_nat_add_iff 1).mp hrx_tail_sum
  have hrc0 : counterexampleRealCoeff 0 = -(3 / 4 : ℝ) := by
    simp only [counterexampleRealCoeff, zero_add, pow_one, ascPochhammer_succ_eval,
      ascPochhammer_zero, eval_one, one_mul, Nat.cast_zero, add_zero]
    norm_num
  have hsplit : counterexampleRealFun x - (x - (3 / 4 : ℝ) * x ^ 2) =
      ∑' k : ℕ, counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1)) := by
    rw [counterexampleRealFun, ← hrx_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hrc0]
    ring
  have hw_split := hw_sum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hw_split
  have hw_zero_term : w 0 * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ 1) *
        Polynomial.eval (1 : ℂ) (ascPochhammer ℂ 1)‖ * ((3 / 25 : ℝ) / 4) ^ 1 /
      (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ 1) *
        Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ 1) * ((1! : ℝ) ^ 2))) = 0 := by
    dsimp only [w]
    simp
  rw [hw_zero_term, zero_add] at hw_split
  rw [hsplit, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))‖
      ≤ ∑' k : ℕ, ‖counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))‖ :=
        norm_tsum_le_tsum_norm hrx_tail_abs_sum
    _ = ∑' k : ℕ, |counterexampleRealCoeff (k + 1) * x ^ (2 + (k + 1))| :=
        tsum_congr fun _ ↦ Real.norm_eq_abs _
    _ ≤ ∑' k : ℕ, w (k + 1) * (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (k + 2)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (k + 2))‖ * ((3 / 25 : ℝ) / 4) ^ (k + 2) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (k + 2)) *
            Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (k + 2)) * (((k + 2)! : ℝ) ^ 2))) :=
        hrx_tail_abs_sum.tsum_le_tsum hrc_tail_le hw_shift_sum
    _ ≤ 9 / 1588 := hw_split.trans_le hw_le_bound

/-- Concrete witness at `a = 1, b = 1, c = 4, p = 1, d = 1 / 100, e = -1, δ = 3 / 25,
u_r = 1 / 100, α = 20, β = 0`: every parameter hypothesis and the strict Pochhammer-series
inequality `< 20 - 1` hold, so `hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)` belongs to
`IsConicStarlikeHol 1 20 0`, yet it attains `(3 / 10 : ℂ)` at two distinct points in `(0, 1)` and
therefore fails both `IsPValentOn 1 ... (Metric.ball 0 1)` and `IsConicStarlike 1 20 0`. -/
theorem not_isPValent_hypergeomBesselConvOp_witness :
    ((1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 3 / 25 ∧ (0 : ℝ) < 1 / 100 ∧
      (1 / 100 : ℂ) + (-1 + 1) / 2 = ((1 / 100 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ)) ∧
    Summable (fun m : ℕ ↦
      ((20 : ℝ) + (2 + m : ℝ)) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((3 / 25 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) ∧
    (∑' m : ℕ,
      ((20 : ℝ) + (2 + m : ℝ)) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((3 / 25 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (1 / 100 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) < (20 : ℝ) - 1 ∧
    IsConicStarlikeHol 1 20 0 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)) ∧
    ¬ IsPValentOn 1 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)) (Metric.ball 0 1) ∧
    ¬ IsConicStarlike 1 20 0 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)) := by
  have hparams : (1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 3 / 25 ∧ (0 : ℝ) < 1 / 100 ∧
      (1 / 100 : ℂ) + (-1 + 1) / 2 = ((1 / 100 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ) := by
    refine ⟨one_ne_zero, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num
  obtain ⟨hsum, hlt⟩ := tsum_unit_pochhammer_weighted_lt
    (w := fun m : ℕ ↦ (20 : ℝ) + (2 + m : ℝ))
    (C := 23) (c := 4) (u_r := 1 / 100) (δ := 3 / 25) (B := (20 : ℝ) - 1)
    (fun m ↦ by positivity)
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhol :
      IsConicStarlikeHol 1 20 0 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)) := by
    have hhol' := isConicStarlikeHol_one_zero_hypergeomBesselConvOp (by norm_num : (1 : ℝ) < 20)
      hparams.1 hparams.1 hparams.2.1 hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 hlt
    have hc_eq : ((4 : ℝ) : ℂ) = 4 := by norm_num
    have hδ_eq : ((3 / 25 : ℝ) : ℂ) = 3 / 25 := by norm_num
    rwa [hc_eq, hδ_eq] at hhol'
  obtain ⟨hex_real, hg_cont⟩ := counterexampleRealFun_eq_and_cont
  have hg0 : counterexampleRealFun 0 < 3 / 10 := by
    have hb0 := (abs_le.mp (counterexampleRealFun_quad_approx (x := 0) (by norm_num))).2
    linarith
  have hg_mid : 3 / 10 < counterexampleRealFun (2 / 3) := by
    have hbm := (abs_le.mp (counterexampleRealFun_quad_approx (x := 2 / 3) (by norm_num))).1
    linarith
  have hg_hi : counterexampleRealFun (24 / 25) < 3 / 10 := by
    have hbh := (abs_le.mp (counterexampleRealFun_quad_approx (x := 24 / 25) (by norm_num))).2
    linarith
  have hsub1 : Set.Icc (0 : ℝ) (2 / 3) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub2 : Set.Icc (2 / 3 : ℝ) (24 / 25) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc (by norm_num) (hg_cont.mono hsub1)
    ⟨hg0.le, hg_mid.le⟩
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' (by norm_num) (hg_cont.mono hsub2)
    ⟨hg_hi.le, hg_mid.le⟩
  have hx₁_lt : x₁ < 2 / 3 := lt_of_le_of_ne hx₁_mem.2 fun h ↦ by linarith [h ▸ hx₁_eq]
  have hx₂_gt : 2 / 3 < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h ↦ by linarith [h.symm ▸ hx₂_eq]
  have hnot_pval :
      ¬ IsPValentOn 1 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25))
          (Metric.ball 0 1) := by
    rw [isPValentOn_one_iff_injOn]
    intro hinj
    have hz₁ : (x₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr (hsub1 hx₁_mem)
    have hz₂ : (x₂ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr (hsub2 hx₂_mem)
    have hfx₁ : hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25) (x₁ : ℂ) = 3 / 10 := by
      rw [hex_real x₁ (abs_lt.mpr (hsub1 hx₁_mem)), hx₁_eq]
      norm_num
    have hfx₂ : hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25) (x₂ : ℂ) = 3 / 10 := by
      rw [hex_real x₂ (abs_lt.mpr (hsub2 hx₂_mem)), hx₂_eq]
      norm_num
    have heq : x₁ = x₂ := ofReal_inj.mp (hinj hz₁ hz₂ (hfx₁.trans hfx₂.symm))
    linarith
  have hnot_cs :
      ¬ IsConicStarlike 1 20 0 (hypergeomBesselConvOp 1 1 4 1 (1 / 100) (-1) (3 / 25)) :=
    fun hcs ↦ hnot_pval (isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mp hcs).2
  exact ⟨hparams, hsum, hlt, hhol, hnot_pval, hnot_cs⟩

private lemma witness_common_props :
    ((1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 2 ∧
      (1 : ℂ) + (1 + 1) / 2 = ((2 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ)) ∧
    (∑' m : ℕ,
      (2 + m : ℝ) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((1 / 10 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (2 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) < 1 ∧
    taylorCoeffZero (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) 2 ≠ 0 := by
  have hparams : (1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 2 ∧
      (1 : ℂ) + (1 + 1) / 2 = ((2 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ) := by
    refine ⟨one_ne_zero, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num
  obtain ⟨_, hmul_lt⟩ := tsum_unit_pochhammer_weighted_lt
    (w := fun m : ℕ ↦ (2 + m : ℝ)) (C := 3) (c := 4) (u_r := 2) (δ := 1 / 10) (B := 1)
    (fun m ↦ by positivity)
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htc_ne : taylorCoeffZero (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) 2 ≠ 0 := by
    have hnorm := norm_taylorCoeffZero_hypergeomBesselConvOp_add (1 : ℂ) 1 1 1
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) < 2)
      hparams.2.2.2.1
    have hc_eq : ((4 : ℝ) : ℂ) = 4 := by norm_num
    have hδ_eq : ((1 / 10 : ℝ) : ℂ) = 1 / 10 := by norm_num
    rw [hc_eq, hδ_eq, unit_pochhammer_quotient_eq 4 2 (1 / 10) 0] at hnorm
    simp only [zero_add, pow_one, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul,
      Nat.cast_zero, add_zero] at hnorm
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨hparams, hmul_lt, htc_ne⟩

/-- Joint intended-domain non-vacuity witness at `p = 1, α = 2, β = -1, a = 1, b = 1, c = 4,
d = 1, e = 1, δ = 1 / 10, u_r = 2`: all parameter and Pochhammer-series hypotheses hold
simultaneously, the second Taylor coefficient at `0` is nonzero (so the function is genuinely
non-monomial), and `hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)` is `1`-valent and belongs to
`IsConicStarlike 1 2 (-1)`. -/
theorem isConicStarlike_hypergeomBesselConvOp_witness :
    ((1 : ℕ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ (-1 : ℝ) ≤ 0 ∧ (1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 1 / 10 ∧
      (0 : ℝ) < 2 ∧ (1 : ℂ) + (1 + 1) / 2 = ((2 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ)) ∧
    Summable (fun m : ℕ ↦
      ((1 : ℝ) * 2 + (-1) + (1 + 1 + m : ℝ) * (1 - (-1))) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((1 / 10 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (2 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) ∧
    (∑' m : ℕ,
      ((1 : ℝ) * 2 + (-1) + (1 + 1 + m : ℝ) * (1 - (-1))) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((1 / 10 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (2 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) < (1 : ℝ) * (2 - 1) ∧
    taylorCoeffZero (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) 2 ≠ 0 ∧
    IsPValentOn 1 (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) (Metric.ball 0 1) ∧
    IsConicStarlike 1 2 (-1) (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) := by
  obtain ⟨hparams, hmul_lt, htc_ne⟩ := witness_common_props
  obtain ⟨hsum, hlt⟩ := tsum_unit_pochhammer_weighted_lt
    (w := fun m : ℕ ↦ (1 : ℝ) * 2 + (-1) + (1 + 1 + m : ℝ) * (1 - (-1)))
    (C := 7) (c := 4) (u_r := 2) (δ := 1 / 10) (B := (1 : ℝ) * (2 - 1))
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hlt_one⟩ := tsum_unit_pochhammer_weighted_lt
    (w := fun m : ℕ ↦ (2 : ℝ) + (-1) + (2 + m : ℝ) * (1 - (-1)))
    (C := 7) (c := 4) (u_r := 2) (δ := 1 / 10) (B := (2 : ℝ) - 1)
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcs : IsConicStarlike 1 2 (-1) (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) := by
    have hcs' := isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (-1 : ℝ) ≤ 0) hparams.1 hparams.1 hparams.2.1
      hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 hlt_one hmul_lt
    have hc_eq : ((4 : ℝ) : ℂ) = 4 := by norm_num
    have hδ_eq : ((1 / 10 : ℝ) : ℂ) = 1 / 10 := by norm_num
    rwa [hc_eq, hδ_eq] at hcs'
  exact ⟨⟨le_rfl, by norm_num, by norm_num, hparams.1, hparams.2.1, hparams.2.2.1,
      hparams.2.2.2.1, hparams.2.2.2.2⟩,
    hsum, hlt, htc_ne, (isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mp hcs).2, hcs⟩

/-- Joint intended-domain non-vacuity witness at `p = 1, α = 2, β = 0, a = 1, b = 1, c = 4,
d = 1, e = 1, δ = 1 / 10, u_r = 2`: all parameter and Pochhammer-series hypotheses hold
simultaneously, the second Taylor coefficient at `0` is nonzero, and
`hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)` is `1`-valent and belongs to
`IsConicStarlike 1 2 0`. -/
theorem isConicStarlike_zero_beta_hypergeomBesselConvOp_witness :
    ((1 : ℝ) < 2 ∧ (1 : ℂ) ≠ 0 ∧ (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 2 ∧
      (1 : ℂ) + (1 + 1) / 2 = ((2 : ℝ) : ℂ) ∧
      ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ + 1 < (4 : ℝ)) ∧
    Summable (fun m : ℕ ↦
      ((2 : ℝ) + (2 + m : ℝ)) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((1 / 10 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (2 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) ∧
    (∑' m : ℕ,
      ((2 : ℝ) + (2 + m : ℝ)) *
        (‖Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (1 : ℂ) (ascPochhammer ℂ (m + 1))‖ *
          ((1 / 10 : ℝ) / 4) ^ (m + 1) /
          (Polynomial.eval (4 : ℝ) (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval (2 : ℝ) (ascPochhammer ℝ (m + 1)) *
              (((m + 1)! : ℝ) ^ 2)))) < (2 : ℝ) - 1 ∧
    taylorCoeffZero (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) 2 ≠ 0 ∧
    IsPValentOn 1 (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) (Metric.ball 0 1) ∧
    IsConicStarlike 1 2 0 (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) := by
  obtain ⟨hparams, hmul_lt, htc_ne⟩ := witness_common_props
  obtain ⟨hsum, hlt⟩ := tsum_unit_pochhammer_weighted_lt
    (w := fun m : ℕ ↦ (2 : ℝ) + (2 + m : ℝ))
    (C := 5) (c := 4) (u_r := 2) (δ := 1 / 10) (B := (2 : ℝ) - 1)
    (fun m ↦ by positivity)
    (fun k ↦ by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcs : IsConicStarlike 1 2 0 (hypergeomBesselConvOp 1 1 4 1 1 1 (1 / 10)) := by
    have hcs' := isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one
      (by norm_num : (1 : ℝ) < 2) hparams.1 hparams.1 hparams.2.1 hparams.2.2.1 hparams.2.2.2.1
      hparams.2.2.2.2 hlt hmul_lt
    have hc_eq : ((4 : ℝ) : ℂ) = 4 := by norm_num
    have hδ_eq : ((1 / 10 : ℝ) : ℂ) = 1 / 10 := by norm_num
    rwa [hc_eq, hδ_eq] at hcs'
  exact ⟨⟨by norm_num, hparams.1, hparams.2.1, hparams.2.2.1, hparams.2.2.2.1, hparams.2.2.2.2⟩,
    hsum, hlt, htc_ne, (isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mp hcs).2, hcs⟩

end Papers.arxiv_1811_10294

end
