module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Mecheri, Sid Ahmed Ould Ahmed
   Mahmoud, "Classes of operators related to m-isometric operators", arXiv:1812.05722,
   https://arxiv.org/abs/1812.05722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_05722.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nilpotent Perturbations, Examples, and Discrepancy Counterexamples

Nilpotent perturbations of $(m, C)$-isometries and $n$-quasi-$(m, C)$-isometries, finite-dimensional
matrix examples, and formal counterexamples and repairs for Salah Mecheri and Sid Ahmed Ould Ahmed
Mahmoud, *Classes of operators related to $m$-isometric operators* (`arXiv:1812.05722`),
formalized in Lean with standard Lean axioms:

1. **Trinomial expansion and nilpotent perturbations (Lemma 2.17, Theorem 2.18, Theorem 2.19)**:
   - `lemma2_4`: trinomial expansion of $\Lambda_m(T + Q)$ for commuting operators $T, Q$
     (Lemma 2.17, `main.tex`, lines 433–440).
   - `theorem2_7`: $T + Q$ is an $(m + 2p - 2, C)$-isometry when $T$ is an $(m, C)$-isometry,
     $Q^p = 0$ ($p \ge 1$), and $TQ = QT$ (Theorem 2.18, `main.tex`, lines 447–456).
   - `theorem2_8`: $T + Q$ is an $(n + p)$-quasi-$(m + 2p - 2, C)$-isometry when $T$ is an
     $n$-quasi-$(m, C)$-isometry, $Q^p = 0$ ($p \ge 1$), $TQ = QT$, $T(CQC) = (CQC)T$, and
     $T(CTC) = (CTC)T$ (Theorem 2.19, `main.tex`, lines 460–483).
2. **Finite-dimensional examples (Example 2.20)**:
   - `antiDiagConj3`, `isConjugation_antiDiagConj3`, `example2_2Nilpotent`, `example2_2Op`, and
     `example2_2` (Example 2.20, `main.tex`, lines 485–495).
3. **Counterexamples and repairs for statement discrepancies (Example 2.5, Lemma 2.9,
   Theorem 2.12)**:
   - `example2_1PaperMap`, `example2_1_not_conjugation`, `swapConj2`, `isConjugation_swapConj2`,
     `example2_1Op`, `example2_1_pow_three`, and `example2_1_not_self` (Remark 2.4 and
     Example 2.5, `main.tex`, lines 235–249).
   - `lemma2_2_literal_counterexample` (Lemma 2.9, `main.tex`, lines 297–312).
   - `theorem2_5DiagOp` and `theorem2_5_hypothesis_counterexample` (Theorem 2.12, `main.tex`,
     line 353).

## Main declarations

- `Papers.arxiv_1812_05722.lemma2_4`
- `Papers.arxiv_1812_05722.theorem2_7`
- `Papers.arxiv_1812_05722.theorem2_8`
- `Papers.arxiv_1812_05722.antiDiagConj3`,
  `Papers.arxiv_1812_05722.isConjugation_antiDiagConj3`,
  `Papers.arxiv_1812_05722.example2_2Nilpotent`,
  `Papers.arxiv_1812_05722.example2_2Op`,
  `Papers.arxiv_1812_05722.example2_2`
- `Papers.arxiv_1812_05722.example2_1PaperMap`,
  `Papers.arxiv_1812_05722.example2_1_not_conjugation`,
  `Papers.arxiv_1812_05722.swapConj2`,
  `Papers.arxiv_1812_05722.isConjugation_swapConj2`,
  `Papers.arxiv_1812_05722.example2_1Op`,
  `Papers.arxiv_1812_05722.example2_1Op_pow_three`,
  `Papers.arxiv_1812_05722.example2_1_pow_three_isMCIsometry`,
  `Papers.arxiv_1812_05722.example2_1_pow_three`,
  `Papers.arxiv_1812_05722.example2_1_not_self`
- `Papers.arxiv_1812_05722.lemma2_2_literal_counterexample`
- `Papers.arxiv_1812_05722.theorem2_5DiagOp`,
  `Papers.arxiv_1812_05722.theorem2_5_hypothesis_counterexample`

## Source correspondence

- `main.tex` (`arXiv:1812.05722`):
  - Remark 2.4 and Example 2.5 (lines 235–249): `example2_1PaperMap`,
    `example2_1_not_conjugation`, `swapConj2`, `isConjugation_swapConj2`, `example2_1Op`,
    `example2_1Op_pow_three`, `example2_1_pow_three_isMCIsometry`, `example2_1_pow_three`,
    `example2_1_not_self`.
  - Lemma 2.9 (lines 297–312): `lemma2_2_literal_counterexample`.
  - Theorem 2.12 (line 353): `theorem2_5DiagOp`, `theorem2_5_hypothesis_counterexample`.
  - Lemma 2.17 (lines 433–440): `lemma2_4`.
  - Theorem 2.18 (lines 447–456): `theorem2_7`.
  - Theorem 2.19 (lines 460–483): `theorem2_8`.
  - Example 2.20 (lines 485–495): `antiDiagConj3`, `isConjugation_antiDiagConj3`,
    `example2_2Nilpotent`, `example2_2Op`, `example2_2`.

## Formalization notes

- **Example 2.5 (`main.tex`, lines 239–249)**: The map $C(x_1, x_2) = (\overline{x_2},
  -\overline{x_1})$ satisfies $C^2 = -I \ne I$, so it is not a conjugation
  (`example2_1_not_conjugation`). Replacing $C$ by the swap conjugation
  $C_{\mathrm{swap}}(x_1, x_2) = (\overline{x_2}, \overline{x_1})$ (`swapConj2`) restores the
  intended conclusion of Remark 2.4 and Example 2.5 (`example2_1_pow_three`,
  `example2_1_not_self`).
- **Lemma 2.9 (`main.tex`, lines 297–312)**: Equation `(2.3)` swaps $p = \min(m, l)$ and
  $q = \gcd(r, s)$, printing $\sum_{k=0}^q (-1)^k \binom{q}{k} a_{pk} = 0$ instead of
  $\sum_{k=0}^p (-1)^k \binom{p}{k} a_{qk} = 0$; for $a_j = j$ and $(r, s, m, l) = (2, 3, 2, 2)$,
  the printed sum equals $-2 \ne 0$ (`lemma2_2_literal_counterexample`).
- **Theorem 2.12 (`main.tex`, line 353)**: The theorem statement prints $T(CSC) = S(CTC)$ in place
  of the commutation hypothesis $T(CSC) = (CSC)T$ used in its proof (line 365);
  `theorem2_5_hypothesis_counterexample` constructs operators satisfying all hypotheses of
  Theorem 2.12 with $T(CSC) = (CSC)T$ for which $T(CSC) \ne S(CTC)$.
-/

public section

namespace Papers.arxiv_1812_05722

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace
open scoped InnerProductSpace

/-! ### 1. Trinomial Expansion and Nilpotent Perturbation Theorems -/

section NilpotentPerturbations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_pow_eq (T : H →L[ℂ] H) (k : ℕ) : (T ^ k).adjoint = T.adjoint ^ k := by
  simp [← star_eq_adjoint, star_pow]

private lemma commute_adjoint_of_commute {A B : H →L[ℂ] H} (hAB : A * B = B * A) :
    Commute A.adjoint B.adjoint := by
  rw [Commute, SemiconjBy, ← star_eq_adjoint, ← star_eq_adjoint, ← star_mul B A, ← hAB,
    star_mul A B]

private noncomputable def mcLeftEnd (C : H ≃ₗᵢ⋆[ℂ] H) (T Q : H →L[ℂ] H) :
    Module.End ℂ (H →L[ℂ] H) where
  toFun X := (T + Q).adjoint * X * conjOp C Q
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private noncomputable def mcMidEnd (C : H ≃ₗᵢ⋆[ℂ] H) (T Q : H →L[ℂ] H) :
    Module.End ℂ (H →L[ℂ] H) where
  toFun X := Q.adjoint * X * conjOp C T
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private lemma mcDeltaEnd_add_eq (C : H ≃ₗᵢ⋆[ℂ] H) (T Q : H →L[ℂ] H) :
    mcDeltaEnd C (T + Q) = mcLeftEnd C T Q + mcMidEnd C T Q + mcDeltaEnd C T := by
  ext X : 1
  simp only [mcDeltaEnd_apply, LinearMap.add_apply, mcLeftEnd, mcMidEnd, LinearMap.coe_mk,
    AddHom.coe_mk, map_add, conjOp_add]
  noncomm_ring

private lemma commute_mcLeftEnd_mcMidEnd {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T Q : H →L[ℂ] H} (hTQ : T * Q = Q * T) :
    Commute (mcLeftEnd C T Q) (mcMidEnd C T Q) := by
  have hAdj : Commute (T + Q).adjoint Q.adjoint := by
    rw [map_add]
    exact (commute_adjoint_of_commute hTQ).add_left (Commute.refl Q.adjoint)
  have hConj : Commute (conjOp C Q) (conjOp C T) := by
    rw [Commute, SemiconjBy, ← hC.conjOp_mul, ← hC.conjOp_mul, hTQ]
  ext X : 1
  simp only [mul_apply_eq_comp, mcLeftEnd, mcMidEnd, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (T + Q).adjoint * (Q.adjoint * X * conjOp C T) * conjOp C Q
        = ((T + Q).adjoint * Q.adjoint) * X * (conjOp C T * conjOp C Q) := by noncomm_ring
    _ = (Q.adjoint * (T + Q).adjoint) * X * (conjOp C Q * conjOp C T) := by
          rw [hAdj.eq, hConj.eq]
    _ = Q.adjoint * ((T + Q).adjoint * X * conjOp C Q) * conjOp C T := by noncomm_ring

private lemma commute_mcLeftEnd_mcDeltaEnd {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T Q : H →L[ℂ] H} (hTQ : T * Q = Q * T) :
    Commute (mcLeftEnd C T Q) (mcDeltaEnd C T) := by
  have hAdj : Commute (T + Q).adjoint T.adjoint := by
    rw [map_add]
    exact (Commute.refl T.adjoint).add_left (commute_adjoint_of_commute hTQ).symm
  have hConj : Commute (conjOp C Q) (conjOp C T) := by
    rw [Commute, SemiconjBy, ← hC.conjOp_mul, ← hC.conjOp_mul, hTQ]
  ext X : 1
  simp only [mul_apply_eq_comp, mcLeftEnd, mcDeltaEnd_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_sub, sub_mul]
  congr 1
  calc
    (T + Q).adjoint * (T.adjoint * X * conjOp C T) * conjOp C Q
        = ((T + Q).adjoint * T.adjoint) * X * (conjOp C T * conjOp C Q) := by noncomm_ring
    _ = (T.adjoint * (T + Q).adjoint) * X * (conjOp C Q * conjOp C T) := by
          rw [hAdj.eq, hConj.eq]
    _ = T.adjoint * ((T + Q).adjoint * X * conjOp C Q) * conjOp C T := by noncomm_ring

private lemma commute_mcMidEnd_mcDeltaEnd {C : H ≃ₗᵢ⋆[ℂ] H}
    {T Q : H →L[ℂ] H} (hTQ : T * Q = Q * T) :
    Commute (mcMidEnd C T Q) (mcDeltaEnd C T) := by
  have hAdj : Commute Q.adjoint T.adjoint := (commute_adjoint_of_commute hTQ).symm
  ext X : 1
  simp only [mul_apply_eq_comp, mcMidEnd, mcDeltaEnd_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_sub, sub_mul]
  congr 1
  calc
    Q.adjoint * (T.adjoint * X * conjOp C T) * conjOp C T
        = (Q.adjoint * T.adjoint) * X * (conjOp C T * conjOp C T) := by noncomm_ring
    _ = (T.adjoint * Q.adjoint) * X * (conjOp C T * conjOp C T) := by rw [hAdj.eq]
    _ = T.adjoint * (Q.adjoint * X * conjOp C T) * conjOp C T := by noncomm_ring

private lemma mcLeftEnd_pow_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T Q X : H →L[ℂ] H) :
    ∀ i : ℕ, (mcLeftEnd C T Q ^ i) X = (T + Q).adjoint ^ i * X * conjOp C (Q ^ i)
  | 0 => by simp [hC.conjOp_one]
  | i + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mcLeftEnd_pow_apply hC T Q X i]
    simp only [mcLeftEnd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [pow_succ Q i, hC.conjOp_mul, pow_succ' (T + Q).adjoint i]
    noncomm_ring

private lemma mcMidEnd_pow_apply {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (T Q X : H →L[ℂ] H) :
    ∀ j : ℕ, (mcMidEnd C T Q ^ j) X = Q.adjoint ^ j * X * conjOp C (T ^ j)
  | 0 => by simp [hC.conjOp_one]
  | j + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mcMidEnd_pow_apply hC T Q X j]
    simp only [mcMidEnd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [pow_succ T j, hC.conjOp_mul, pow_succ' Q.adjoint j]
    noncomm_ring

private lemma choose_mul_choose_eq_factorial_div {m i j k : ℕ}
    (hij : i + j + k = m) :
    (m.choose i * (m - i).choose j : ℤ) =
      (Nat.factorial m / (Nat.factorial i * Nat.factorial j * Nat.factorial k) : ℤ) := by
  have him : i ≤ m := by omega
  have hmi : m - i = j + k := by omega
  have hjk : j ≤ m - i := by omega
  have hmk : m - i - j = k := by omega
  have hdvd1 : Nat.factorial i * Nat.factorial (m - i) ∣ Nat.factorial m :=
    Nat.factorial_mul_factorial_dvd_factorial him
  have hdvd2 : Nat.factorial j * Nat.factorial k ∣ Nat.factorial (m - i) := by
    simpa [hmk] using Nat.factorial_mul_factorial_dvd_factorial hjk
  obtain ⟨r, hr⟩ := hdvd1
  obtain ⟨q, hq⟩ := hdvd2
  have hpos1 : 0 < Nat.factorial i * Nat.factorial (m - i) :=
    Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (m - i))
  have hpos2 : 0 < Nat.factorial j * Nat.factorial k :=
    Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos k)
  have hpos3 : 0 < Nat.factorial i * Nat.factorial j * Nat.factorial k := by
    rw [mul_assoc]
    exact Nat.mul_pos (Nat.factorial_pos i) hpos2
  have hc1 : m.choose i = r := by
    rw [Nat.choose_eq_factorial_div_factorial him, hr, Nat.mul_div_cancel_left r hpos1]
  have hc2 : (m - i).choose j = q := by
    rw [Nat.choose_eq_factorial_div_factorial hjk, hmk, hq, Nat.mul_div_cancel_left q hpos2]
  have hm_eq :
      Nat.factorial m = (Nat.factorial i * Nat.factorial j * Nat.factorial k) * (r * q) := by
    calc
      Nat.factorial m = (Nat.factorial i * Nat.factorial (m - i)) * r := hr
      _ = (Nat.factorial i * ((Nat.factorial j * Nat.factorial k) * q)) * r := by rw [hq]
      _ = (Nat.factorial i * Nat.factorial j * Nat.factorial k) * (r * q) := by ring
  have hdiv :
      Nat.factorial m / (Nat.factorial i * Nat.factorial j * Nat.factorial k) = r * q := by
    rw [hm_eq, Nat.mul_div_cancel_left (r * q) hpos3]
  exact_mod_cast (by rw [hc1, hc2, hdiv] : m.choose i * (m - i).choose j =
    Nat.factorial m / (Nat.factorial i * Nat.factorial j * Nat.factorial k))

/-- Trinomial expansion of $\Lambda_m(T + Q)$ for commuting bounded operators $T, Q$ and a
conjugation $C$ (`main.tex`, Lemma 2.17, lines 433–440). -/
theorem lemma2_4 {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T Q : H →L[ℂ] H}
    (hTQ : T * Q = Q * T) (m : ℕ) :
    mcIsometryOp m C (T + Q) =
      ∑ x ∈ Finset.antidiagonal m,
        ∑ y ∈ Finset.antidiagonal x.2,
          (Nat.factorial m /
            (Nat.factorial x.1 * Nat.factorial y.1 * Nat.factorial y.2) : ℤ) •
            ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
              conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) := by
  have hcomm12 := commute_mcLeftEnd_mcMidEnd hC hTQ
  have hcomm13 := commute_mcLeftEnd_mcDeltaEnd hC hTQ
  have hcomm23 := commute_mcMidEnd_mcDeltaEnd (C := C) hTQ
  have hcomm1_23 : Commute (mcLeftEnd C T Q) (mcMidEnd C T Q + mcDeltaEnd C T) :=
    hcomm12.add_right hcomm13
  rw [← mcIsometryOp_eq_mcDeltaEnd_pow hC, mcDeltaEnd_add_eq, add_assoc,
    hcomm1_23.add_pow m, LinearMap.sum_apply, ← Nat.succ_eq_add_one,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦
        ((mcLeftEnd C T Q ^ i * (mcMidEnd C T Q + mcDeltaEnd C T) ^ j) *
          (m.choose i : Module.End ℂ (H →L[ℂ] H))) 1) m]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hxm : m - x.1 = x.2 := by omega
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, mul_apply_eq_comp,
    hcomm23.add_pow x.2, LinearMap.sum_apply, ← Nat.succ_eq_add_one,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦
        ((mcMidEnd C T Q ^ j * mcDeltaEnd C T ^ k) *
          (x.2.choose j : Module.End ℂ (H →L[ℂ] H))) 1) x.2,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hysum : y.1 + y.2 = x.2 := Finset.mem_antidiagonal.mp hy
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, map_nsmul,
    mul_apply_eq_comp, mcIsometryOp_eq_mcDeltaEnd_pow hC,
    mcMidEnd_pow_apply hC, mcLeftEnd_pow_apply hC, smul_smul, ← natCast_zsmul, ← hxm,
    Nat.cast_mul, choose_mul_choose_eq_factorial_div (by omega : x.1 + y.1 + y.2 = m)]
  congr 1

private lemma mcIsometryOp_eq_zero_of_le {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} {m k : ℕ} (hm : mcIsometryOp m C T = 0) (hmk : m ≤ k) :
    mcIsometryOp k C T = 0 := by
  induction k, hmk using Nat.le_induction with
  | base => exact hm
  | succ k _ ih => rw [mcIsometryOp_succ hC, ih, mul_zero, zero_mul, sub_self]

private lemma pow_eq_zero_of_le {R : Type*} [MonoidWithZero R] {a : R} {p k : ℕ}
    (hp : a ^ p = 0) (hpk : p ≤ k) : a ^ k = 0 := by
  rw [← Nat.add_sub_of_le hpk, pow_add, hp, zero_mul]

/-- If $T$ is an $(m, C)$-isometry, $Q^p = 0$ ($p \ge 1$), and $TQ = QT$, then $T + Q$ is an
$(m + 2p - 2, C)$-isometry (`main.tex`, Theorem 2.18, lines 447–456). -/
theorem theorem2_7 {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T Q : H →L[ℂ] H}
    (hTQ : T * Q = Q * T) {m p : ℕ} (hp : 1 ≤ p) (hT : IsMCIsometry m C T)
    (hQ : Q ^ p = 0) :
    IsMCIsometry (m + 2 * p - 2) C (T + Q) := by
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_left 2 hp) m, isMCIsometry_iff, lemma2_4 hC hTQ]
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
  have hxsum : x.1 + x.2 = m + (2 * p - 2) := Finset.mem_antidiagonal.mp hx
  have hysum : y.1 + y.2 = x.2 := Finset.mem_antidiagonal.mp hy
  by_cases hxi : p ≤ x.1
  · simp [pow_eq_zero_of_le hQ hxi]
  · by_cases hyj : p ≤ y.1
    · have hQadj : Q.adjoint ^ y.1 = 0 := by
        rw [← adjoint_pow_eq, pow_eq_zero_of_le hQ hyj, map_zero]
      simp [hQadj]
    · have hmk : m ≤ y.2 := by omega
      simp [mcIsometryOp_eq_zero_of_le hC (isMCIsometry_iff.mp hT) hmk]

private lemma quasi_mcIsometryOp_eq_zero_of_le {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} (hTCT : T * conjOp C T = conjOp C T * T) {n m k : ℕ}
    (hm : (T.adjoint ^ n) * mcIsometryOp m C T * (T ^ n) = 0) (hmk : m ≤ k) :
    (T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n) = 0 := by
  induction k, hmk using Nat.le_induction with
  | base => exact hm
  | succ k _ ih =>
    have hcomm : conjOp C T * T ^ n = T ^ n * conjOp C T :=
      ((show Commute T (conjOp C T) from hTCT).pow_left n).eq.symm
    have hadj : T.adjoint ^ n * T.adjoint = T.adjoint * T.adjoint ^ n :=
      (pow_succ T.adjoint n).symm.trans (pow_succ' T.adjoint n)
    rw [mcIsometryOp_succ hC]
    calc
      (T.adjoint ^ n) * (T.adjoint * mcIsometryOp k C T * conjOp C T - mcIsometryOp k C T) *
          (T ^ n)
          = (T.adjoint ^ n * T.adjoint) * mcIsometryOp k C T * (conjOp C T * T ^ n) -
              (T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n) := by noncomm_ring
      _ = (T.adjoint * T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n * conjOp C T) -
            (T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n) := by rw [hadj, hcomm]
      _ = T.adjoint * ((T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n)) * conjOp C T -
            (T.adjoint ^ n) * mcIsometryOp k C T * (T ^ n) := by noncomm_ring
      _ = 0 := by rw [ih, mul_zero, zero_mul, sub_self]

/-- If $T$ is an $n$-quasi-$(m, C)$-isometry, $Q^p = 0$ ($p \ge 1$), $TQ = QT$,
$T(CQC) = (CQC)T$, and $T(CTC) = (CTC)T$, then $T + Q$ is an
$(n + p)$-quasi-$(m + 2p - 2, C)$-isometry (`main.tex`, Theorem 2.19, lines 460–483). -/
theorem theorem2_8 {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T Q : H →L[ℂ] H}
    (hTQ : T * Q = Q * T) (hTCQ : T * conjOp C Q = conjOp C Q * T)
    (hTCT : T * conjOp C T = conjOp C T * T) {n m p : ℕ} (hp : 1 ≤ p)
    (hT : IsNQuasiMCIsometry n m C T) (hQ : Q ^ p = 0) :
    IsNQuasiMCIsometry (n + p) (m + 2 * p - 2) C (T + Q) := by
  rw [isNQuasiMCIsometry_iff] at hT
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_left 2 hp) m, isNQuasiMCIsometry_iff]
  set γ := n + p
  have hAdjComm : Commute Q.adjoint T.adjoint := (commute_adjoint_of_commute hTQ).symm
  have hL : (T + Q).adjoint ^ γ =
      ∑ r ∈ Finset.range (γ + 1),
        (Q.adjoint ^ r * T.adjoint ^ (γ - r)) * (γ.choose r : H →L[ℂ] H) := by
    rw [map_add, add_comm T.adjoint Q.adjoint, hAdjComm.add_pow γ]
  have hR : (T + Q) ^ γ =
      ∑ s ∈ Finset.range (γ + 1),
        (T ^ s * Q ^ (γ - s)) * (γ.choose s : H →L[ℂ] H) :=
    (show Commute T Q from hTQ).add_pow γ
  rw [hL, hR, lemma2_4 hC hTQ, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hrle : r ≤ γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsle : s ≤ γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hxsum : x.1 + x.2 = m + (2 * p - 2) := Finset.mem_antidiagonal.mp hx
  have hysum : y.1 + y.2 = x.2 := Finset.mem_antidiagonal.mp hy
  by_cases hpr : p ≤ r
  · have hQadj : Q.adjoint ^ r = 0 := by
      rw [← adjoint_pow_eq, pow_eq_zero_of_le hQ hpr, map_zero]
    simp [hQadj]
  · by_cases hps : p ≤ γ - s
    · simp [pow_eq_zero_of_le hQ hps]
    · by_cases hpi : p ≤ x.1
      · simp [pow_eq_zero_of_le hQ hpi]
      · by_cases hpj : p ≤ y.1
        · have hQadj : Q.adjoint ^ y.1 = 0 := by
            rw [← adjoint_pow_eq, pow_eq_zero_of_le hQ hpj, map_zero]
          simp [hQadj]
        · have hmk : m ≤ y.2 := by omega
          have hnr : n ≤ γ - r := by omega
          have hns : n ≤ s := by omega
          have hquasi_k : (T.adjoint ^ n) * mcIsometryOp y.2 C T * (T ^ n) = 0 :=
            quasi_mcIsometryOp_eq_zero_of_le hC hTCT hT hmk
          have hTadj_split :
              T.adjoint ^ (γ - r) = T.adjoint ^ ((γ - r) - n) * T.adjoint ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hnr]
          have hT_split : T ^ s = T ^ n * T ^ (s - n) := by
            rw [← pow_add, Nat.add_sub_of_le hns]
          have hCommLeft1 :
              Commute (T.adjoint ^ (γ - r)) ((T + Q).adjoint ^ x.1) := by
            have h1 : Commute T.adjoint (T + Q).adjoint := by
              rw [map_add]
              exact (Commute.refl T.adjoint).add_right hAdjComm.symm
            exact (h1.pow_left (γ - r)).pow_right x.1
          have hCommLeft2 : Commute (T.adjoint ^ (γ - r)) (Q.adjoint ^ y.1) :=
            (hAdjComm.symm.pow_left (γ - r)).pow_right y.1
          have hCommRight1 : Commute (T ^ s) (conjOp C (T ^ y.1)) := by
            rw [hC.conjOp_pow]
            exact ((show Commute T (conjOp C T) from hTCT).pow_left s).pow_right y.1
          have hCommRight2 : Commute (T ^ s) (conjOp C (Q ^ x.1)) := by
            rw [hC.conjOp_pow]
            exact ((show Commute T (conjOp C Q) from hTCQ).pow_left s).pow_right x.1
          have hcore :
              (T.adjoint ^ (γ - r)) *
                ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                  conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * (T ^ s) = 0 := by
            calc
              (T.adjoint ^ (γ - r)) *
                  ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                    conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * (T ^ s)
                  = (((T.adjoint ^ (γ - r) * (T + Q).adjoint ^ x.1) * Q.adjoint ^ y.1) *
                      mcIsometryOp y.2 C T) *
                      ((conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * T ^ s) := by noncomm_ring
              _ = (((T + Q).adjoint ^ x.1 * (T.adjoint ^ (γ - r) * Q.adjoint ^ y.1)) *
                    mcIsometryOp y.2 C T) *
                    (conjOp C (T ^ y.1) * (conjOp C (Q ^ x.1) * T ^ s)) := by
                  rw [hCommLeft1.eq, mul_assoc ((T + Q).adjoint ^ x.1),
                    mul_assoc (conjOp C (T ^ y.1))]
              _ = (((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1 * T.adjoint ^ (γ - r))) *
                    mcIsometryOp y.2 C T) *
                    ((conjOp C (T ^ y.1) * T ^ s) * conjOp C (Q ^ x.1)) := by
                  rw [hCommLeft2.eq, hCommRight2.symm.eq, ← mul_assoc (conjOp C (T ^ y.1))]
              _ = (((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1 * T.adjoint ^ (γ - r))) *
                    mcIsometryOp y.2 C T) *
                    ((T ^ s * conjOp C (T ^ y.1)) * conjOp C (Q ^ x.1)) := by
                  rw [hCommRight1.symm.eq]
              _ = ((T + Q).adjoint ^ x.1 * Q.adjoint ^ y.1 * T.adjoint ^ ((γ - r) - n)) *
                    ((T.adjoint ^ n) * mcIsometryOp y.2 C T * (T ^ n)) *
                    (T ^ (s - n) * conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) := by
                  rw [hTadj_split, hT_split]
                  noncomm_ring
              _ = 0 := by rw [hquasi_k, mul_zero, zero_mul]
          have hnat_comm :
              (γ.choose r : H →L[ℂ] H) *
                ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                  conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) =
              ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) *
                (γ.choose r : H →L[ℂ] H) :=
            (Nat.commute_cast _ _).symm.eq
          have hnat_s :
              (γ.choose r : H →L[ℂ] H) * T ^ s = T ^ s * (γ.choose r : H →L[ℂ] H) :=
            (Nat.commute_cast _ _).symm.eq
          have hnat_q :
              (γ.choose r : H →L[ℂ] H) * Q ^ (γ - s) = Q ^ (γ - s) * (γ.choose r : H →L[ℂ] H) :=
            (Nat.commute_cast _ _).symm.eq
          calc
            (Q.adjoint ^ r * T.adjoint ^ (γ - r)) * (γ.choose r : H →L[ℂ] H) *
                ((Nat.factorial (m + (2 * p - 2)) /
                  (Nat.factorial x.1 * Nat.factorial y.1 * Nat.factorial y.2) : ℤ) •
                  ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                    conjOp C (T ^ y.1) * conjOp C (Q ^ x.1))) *
                ((T ^ s * Q ^ (γ - s)) * (γ.choose s : H →L[ℂ] H))
                = (Nat.factorial (m + (2 * p - 2)) /
                    (Nat.factorial x.1 * Nat.factorial y.1 * Nat.factorial y.2) : ℤ) •
                    (Q.adjoint ^ r *
                      ((T.adjoint ^ (γ - r)) *
                        ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                          conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * (T ^ s)) *
                      (Q ^ (γ - s) * (γ.choose r : H →L[ℂ] H) * (γ.choose s : H →L[ℂ] H))) := by
                  rw [mul_smul_comm, smul_mul_assoc]
                  congr 1
                  calc
                    Q.adjoint ^ r * T.adjoint ^ (γ - r) * (γ.choose r : H →L[ℂ] H) *
                        ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                          conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) *
                        (T ^ s * Q ^ (γ - s) * (γ.choose s : H →L[ℂ] H))
                        = Q.adjoint ^ r * T.adjoint ^ (γ - r) *
                            ((γ.choose r : H →L[ℂ] H) *
                              ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                                conjOp C (T ^ y.1) * conjOp C (Q ^ x.1))) *
                            (T ^ s * Q ^ (γ - s) * (γ.choose s : H →L[ℂ] H)) := by noncomm_ring
                    _ = Q.adjoint ^ r *
                          (T.adjoint ^ (γ - r) *
                            ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                              conjOp C (T ^ y.1) * conjOp C (Q ^ x.1))) *
                          ((γ.choose r : H →L[ℂ] H) * T ^ s) * Q ^ (γ - s) *
                          (γ.choose s : H →L[ℂ] H) := by rw [hnat_comm]; noncomm_ring
                    _ = Q.adjoint ^ r *
                          (T.adjoint ^ (γ - r) *
                            ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                              conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * T ^ s) *
                          ((γ.choose r : H →L[ℂ] H) * Q ^ (γ - s)) *
                          (γ.choose s : H →L[ℂ] H) := by rw [hnat_s]; noncomm_ring
                    _ = Q.adjoint ^ r *
                          ((T.adjoint ^ (γ - r)) *
                            ((T + Q).adjoint ^ x.1 * (Q.adjoint ^ y.1) * mcIsometryOp y.2 C T *
                              conjOp C (T ^ y.1) * conjOp C (Q ^ x.1)) * (T ^ s)) *
                          (Q ^ (γ - s) * (γ.choose r : H →L[ℂ] H) *
                            (γ.choose s : H →L[ℂ] H)) := by rw [hnat_q]; noncomm_ring
            _ = 0 := by rw [hcore, mul_zero, zero_mul, smul_zero]

end NilpotentPerturbations

/-! ### 2. Conjugations on $\mathbb{C}^3$ and Nilpotent Perturbation Example (Example 2.20) -/

section Example2_2

/-- Anti-diagonal conjugation $C(x_0, x_1, x_2) = (\overline{x_2}, \overline{x_1},
\overline{x_0})$ on $\mathbb{C}^3$ (`main.tex`, Example 2.20, line 486). -/
@[expose] def antiDiagConj3 :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 2), starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
  invFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 2), starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring

/-- Coordinate evaluation of `antiDiagConj3`. -/
@[simp, grind =]
theorem antiDiagConj3_apply (x : EuclideanSpace ℂ (Fin 3)) :
    antiDiagConj3 x =
      WithLp.toLp 2 ![starRingEnd ℂ (x 2), starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)] :=
  rfl

/-- `antiDiagConj3` is a conjugation on $\mathbb{C}^3$. -/
theorem isConjugation_antiDiagConj3 : IsConjugation antiDiagConj3 := by
  intro x
  exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp

/-- Nilpotent matrix $Q = \begin{pmatrix} 0 & 0 & \alpha \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$
on $\mathbb{C}^3$ (`main.tex`, Example 2.20, lines 487–493). -/
@[expose] noncomputable def example2_2Nilpotent (α : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![α * x 2, 0, 0]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_left_comm] }

/-- Evaluation of `example2_2Nilpotent`. -/
@[simp, grind =]
theorem example2_2Nilpotent_apply (α : ℂ) (x : EuclideanSpace ℂ (Fin 3)) :
    example2_2Nilpotent α x = WithLp.toLp 2 ![α * x 2, 0, 0] :=
  rfl

/-- `example2_2Nilpotent α` is nilpotent of order $2$: $Q^2 = 0$. -/
theorem example2_2Nilpotent_sq (α : ℂ) : example2_2Nilpotent α ^ 2 = 0 := by
  ext x i
  rw [sq]
  fin_cases i <;> simp

/-- Operator $T = I + Q = \begin{pmatrix} 1 & 0 & \alpha \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$
on $\mathbb{C}^3$ (`main.tex`, Example 2.20, lines 487–493). -/
@[expose] noncomputable def example2_2Op (α : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  1 + example2_2Nilpotent α

/-- Definitional expansion of `example2_2Op`. -/
theorem example2_2Op_def (α : ℂ) : example2_2Op α = 1 + example2_2Nilpotent α :=
  rfl

/-- Evaluation of `example2_2Op`. -/
@[simp, grind =]
theorem example2_2Op_apply (α : ℂ) (x : EuclideanSpace ℂ (Fin 3)) :
    example2_2Op α x = x + WithLp.toLp 2 ![α * x 2, 0, 0] :=
  rfl

/-- For every $\alpha \in \mathbb{C}$, $n \in \mathbb{N}$, and $m \ge 1$, `example2_2Op α` is an
$(n + 2)$-quasi-$(m + 2, C)$-isometry with respect to `antiDiagConj3` (`main.tex`, Example 2.20,
lines 485–495). -/
theorem example2_2 (α : ℂ) {n m : ℕ} (hm : 1 ≤ m) :
    IsNQuasiMCIsometry (n + 2) (m + 2) antiDiagConj3 (example2_2Op α) := by
  have h1 : IsNQuasiMCIsometry n m antiDiagConj3
      (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    (isMCIsometry_one hm isConjugation_antiDiagConj3).isNQuasiMCIsometry n
  have hmain := theorem2_8 isConjugation_antiDiagConj3
    (one_mul (example2_2Nilpotent α) |>.trans (mul_one _).symm)
    (one_mul _ |>.trans (mul_one _).symm)
    (one_mul _ |>.trans (mul_one _).symm)
    (by omega : 1 ≤ 2) h1 (example2_2Nilpotent_sq α)
  have hm2 : m + 2 * 2 - 2 = m + 2 := by omega
  rwa [hm2] at hmain

end Example2_2

/-! ### 3. Counterexamples and Repairs for Statement Discrepancies (Example 2.5, Lemma 2.9,
Theorem 2.12) -/

section ErrataCounterexamples

/-- Antiunitary map $C(x_0, x_1) = (\overline{x_1}, -\overline{x_0})$ printed in
`main.tex`, Example 2.5 (line 240). -/
@[expose] def example2_1PaperMap :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 1), -starRingEnd ℂ (x 0)]
  invFun x := WithLp.toLp 2 ![-starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

/-- Evaluation of `example2_1PaperMap`. -/
@[simp, grind =]
theorem example2_1PaperMap_apply (x : EuclideanSpace ℂ (Fin 2)) :
    example2_1PaperMap x = WithLp.toLp 2 ![starRingEnd ℂ (x 1), -starRingEnd ℂ (x 0)] :=
  rfl

/-- `example2_1PaperMap` is not a conjugation because $C^2 = -I \ne I$ (`main.tex`,
Example 2.5, line 240). -/
theorem example2_1_not_conjugation : ¬ IsConjugation example2_1PaperMap := by
  intro hC
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (hC (WithLp.toLp 2 ![(1 : ℂ), 0]))
  simp at h
  norm_num at h

/-- Swap conjugation $C_{\mathrm{swap}}(x_0, x_1) = (\overline{x_1}, \overline{x_0})$ on
$\mathbb{C}^2$ repairing Example 2.5 (`main.tex`, line 240). -/
@[expose] def swapConj2 :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
  invFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

/-- Evaluation of `swapConj2`. -/
@[simp, grind =]
theorem swapConj2_apply (x : EuclideanSpace ℂ (Fin 2)) :
    swapConj2 x = WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)] :=
  rfl

/-- `swapConj2` is a conjugation on $\mathbb{C}^2$. -/
theorem isConjugation_swapConj2 : IsConjugation swapConj2 := by
  intro x
  exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp

/-- Operator matrix $T = \begin{pmatrix} -1 & -1 \\ 3 & 2 \end{pmatrix}$ on $\mathbb{C}^2$
(`main.tex`, Example 2.5, lines 241–246). -/
@[expose] noncomputable def example2_1Op :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 0 - x 1, 3 * x 0 + 2 * x 1]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp <;> ring }

/-- Evaluation of `example2_1Op`. -/
@[simp, grind =]
theorem example2_1Op_apply (x : EuclideanSpace ℂ (Fin 2)) :
    example2_1Op x = WithLp.toLp 2 ![-x 0 - x 1, 3 * x 0 + 2 * x 1] :=
  rfl

/-- The cube of `example2_1Op` equals $-I$. -/
theorem example2_1Op_pow_three : example2_1Op ^ 3 = -1 := by
  ext x i
  rw [pow_succ, sq]
  fin_cases i <;> simp <;> ring

private lemma example2_1Op_adjoint_apply (x : EuclideanSpace ℂ (Fin 2)) :
    example2_1Op.adjoint x = WithLp.toLp 2 ![-x 0 + 3 * x 1, -x 0 + 2 * x 1] := by
  let adjOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 ![-y 0 + 3 * y 1, -y 0 + 2 * y 1]
        map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp <;> ring
        map_smul' := fun c u ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
          fin_cases i <;> simp <;> ring }
  have hadj : example2_1Op.adjoint = adjOp := by
    refine ((ContinuousLinearMap.eq_adjoint_iff adjOp example2_1Op).mpr fun u v ↦ ?_).symm
    simp [adjOp, EuclideanSpace.inner_eq_star_dotProduct, example2_1Op_apply, Matrix.vecHead,
      Matrix.vecTail]
    ring
  exact DFunLike.congr_fun hadj x

/-- `example2_1Op ^ 3` is a $(1, C_{\mathrm{swap}})$-isometry. -/
theorem example2_1_pow_three_isMCIsometry :
    IsMCIsometry 1 swapConj2 (example2_1Op ^ 3) := by
  rw [isMCIsometry_iff, mcIsometryOp_one isConjugation_swapConj2, example2_1Op_pow_three,
    map_neg, ← star_eq_adjoint, star_one, conjOp_neg, isConjugation_swapConj2.conjOp_one]
  noncomm_ring

/-- `example2_1Op ^ 3` is a $1$-quasi-$(1, C_{\mathrm{swap}})$-isometry (`main.tex`,
Example 2.5, line 248). -/
theorem example2_1_pow_three :
    IsNQuasiMCIsometry 1 1 swapConj2 (example2_1Op ^ 3) :=
  example2_1_pow_three_isMCIsometry.isNQuasiMCIsometry 1

/-- `example2_1Op` itself is not a $1$-quasi-$(1, C_{\mathrm{swap}})$-isometry (`main.tex`,
Example 2.5, line 248). -/
theorem example2_1_not_self :
    ¬ IsNQuasiMCIsometry 1 1 swapConj2 example2_1Op := by
  intro h
  rw [isNQuasiMCIsometry_iff, pow_one, pow_one, mcIsometryOp_one isConjugation_swapConj2] at h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun h (WithLp.toLp 2 ![(1 : ℂ), 0]))
  simp only [zero_apply, mul_apply_eq_comp, sub_apply, conjOp_apply, example2_1Op_apply,
    swapConj2_apply, example2_1Op_adjoint_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0
  norm_num [Complex.conj_ofNat] at h0

/-- Counterexample to the printed index order in `main.tex`, Lemma 2.9, equation `(2.3)`
(lines 297–312): for $a_j = j$ and $(r, s, m, l) = (2, 3, 2, 2)$, both `(2.1)` and `(2.2)` hold
for all $j \ge 0$, while $\sum_{k=0}^{\gcd(2,3)} (-1)^k \binom{\gcd(2,3)}{k} a_{\min(2,2) k}
= -2 \ne 0$. -/
theorem lemma2_2_literal_counterexample :
    (∀ j : ℕ,
      ∑ k ∈ Finset.range (2 + 1),
        (-1 : ℂ) ^ k * ((2 : ℕ).choose k : ℂ) * ((2 * k + j : ℕ) : ℂ) = 0) ∧
    (∀ j : ℕ,
      ∑ k ∈ Finset.range (2 + 1),
        (-1 : ℂ) ^ k * ((2 : ℕ).choose k : ℂ) * ((3 * k + j : ℕ) : ℂ) = 0) ∧
    (∑ k ∈ Finset.range (Nat.gcd 2 3 + 1),
        (-1 : ℂ) ^ k * ((Nat.gcd 2 3).choose k : ℂ) * ((min 2 2 * k : ℕ) : ℂ) ≠ 0) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp [Finset.sum_range_succ, Nat.choose]
    ring
  · simp [Finset.sum_range_succ, Nat.choose]
    ring
  · have hgcd : Nat.gcd 2 3 = 1 := by decide
    have hmin : min 2 2 = 2 := by decide
    rw [hgcd, hmin]
    norm_num [Finset.sum_range_succ, Nat.choose]

/-- Diagonal operator $\mathrm{diag}(2, 1/2)$ on $\mathbb{C}^2$ used in
`theorem2_5_hypothesis_counterexample`. -/
@[expose] noncomputable def theorem2_5DiagOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, (1 / 2 : ℂ) * x 1]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_left_comm] }

/-- Evaluation of `theorem2_5DiagOp`. -/
@[simp, grind =]
theorem theorem2_5DiagOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    theorem2_5DiagOp x = WithLp.toLp 2 ![2 * x 0, (1 / 2 : ℂ) * x 1] :=
  rfl

private lemma theorem2_5DiagOp_adjoint_apply (x : EuclideanSpace ℂ (Fin 2)) :
    theorem2_5DiagOp.adjoint x = WithLp.toLp 2 ![2 * x 0, (1 / 2 : ℂ) * x 1] := by
  have hadj : theorem2_5DiagOp.adjoint = theorem2_5DiagOp := by
    refine ((ContinuousLinearMap.eq_adjoint_iff theorem2_5DiagOp theorem2_5DiagOp).mpr
      fun u v ↦ ?_).symm
    simp [EuclideanSpace.inner_eq_star_dotProduct, theorem2_5DiagOp_apply, Matrix.vecHead,
      Matrix.vecTail]
    ring
  rw [hadj, theorem2_5DiagOp_apply]

/-- Counterexample showing that the hypothesis $T(CSC) = S(CTC)$ printed in `main.tex`,
Theorem 2.12 (line 353) is a misprint for $T(CSC) = (CSC)T$: on $\mathbb{C}^2$ with `swapConj2`,
`T = theorem2_5DiagOp` and `S = 1` are doubly commuting $(1, C_{\mathrm{swap}})$-isometries
satisfying $T(CTC) = (CTC)T$, $T(CSC) = (CSC)T$, and $S^*(CTC) = (CTC)S^*$, yet
$T(CSC) \ne S(CTC)$. -/
theorem theorem2_5_hypothesis_counterexample :
    IsConjugation swapConj2 ∧
    theorem2_5DiagOp * (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * theorem2_5DiagOp ∧
    theorem2_5DiagOp *
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint *
        theorem2_5DiagOp ∧
    theorem2_5DiagOp * conjOp swapConj2 theorem2_5DiagOp =
      conjOp swapConj2 theorem2_5DiagOp * theorem2_5DiagOp ∧
    theorem2_5DiagOp *
        conjOp swapConj2 (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      conjOp swapConj2 (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        theorem2_5DiagOp ∧
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint *
        conjOp swapConj2 theorem2_5DiagOp =
      conjOp swapConj2 theorem2_5DiagOp *
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∧
    IsNQuasiMCIsometry 0 1 swapConj2 theorem2_5DiagOp ∧
    IsNQuasiMCIsometry 0 1 swapConj2
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
    theorem2_5DiagOp *
        conjOp swapConj2 (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        conjOp swapConj2 theorem2_5DiagOp := by
  have hC := isConjugation_swapConj2
  have hTCT_eq :
      theorem2_5DiagOp.adjoint * conjOp swapConj2 theorem2_5DiagOp = 1 := by
    ext x i
    fin_cases i <;>
      simp [theorem2_5DiagOp_adjoint_apply, conjOp_apply, swapConj2_apply,
        theorem2_5DiagOp_apply, Complex.conj_ofNat]
  have hT_mc : IsMCIsometry 1 swapConj2 theorem2_5DiagOp := by
    rw [isMCIsometry_iff, mcIsometryOp_one hC, hTCT_eq, sub_self]
  have hT_comm :
      theorem2_5DiagOp * conjOp swapConj2 theorem2_5DiagOp =
        conjOp swapConj2 theorem2_5DiagOp * theorem2_5DiagOp := by
    ext x i
    fin_cases i <;>
      simp [conjOp_apply, swapConj2_apply, theorem2_5DiagOp_apply, Complex.conj_ofNat]
  refine ⟨hC, (mul_one _).trans (one_mul _).symm, ?_, hT_comm, ?_, ?_,
    isNQuasiMCIsometry_zero_left.mpr hT_mc,
    isNQuasiMCIsometry_zero_left.mpr (isMCIsometry_one le_rfl hC), ?_⟩
  · rw [← star_eq_adjoint, star_one, mul_one, one_mul]
  · simp [hC.conjOp_one]
  · rw [← star_eq_adjoint, star_one, mul_one, one_mul]
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun heq (WithLp.toLp 2 ![(1 : ℂ), 0]))
    simp [hC.conjOp_one, conjOp_apply, swapConj2_apply, theorem2_5DiagOp_apply,
      Complex.conj_ofNat] at h0
    norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_1812_05722
