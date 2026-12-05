module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Baghdad and Mohamed Chraibi
   Kaadoud, "An application of normaloid operators" (arXiv record: "Closed numerical ranges"),
   arXiv:1805.09939v3, https://arxiv.org/abs/1805.09939v3. Original paper copyright (c) 2018-2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_09939.SupModulus

/-!
# Normaloid Operator Characterizations via Scalar Shifts and Numerical-Range Suprema

Paper-specific proofs, shift-supremum filter equivalence, and formalization-note witnesses for
the normaloid characterizations in `main.tex` (`arXiv:1805.09939v3`), building on the general
characterizations in `PaperLib.Analysis.InnerProductSpace.NormEquality`.

## Main declarations

- `Papers.arxiv_1805_09939.norm_mul_norm_mem_closure_numericalRange_star_smul`: Barraa–Boumazgour
  numerical-range membership `‖c‖ * ‖A‖ ∈ closure (star c • A).numericalRange` and scaling
  `closure (star c • A).numericalRange = (star c * ·) '' closure A.numericalRange` deduced from
  `‖A + c • 1‖ = ‖A‖ + ‖c‖`.
- `exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero` (in
  `Papers.arxiv_1805_09939`): for nonzero normaloid `A`, constructs
  `c ∈ closure A.numericalRange` with `c ≠ 0`, `‖c‖ = ‖A‖`, and `‖A + c • 1‖ = ‖A‖ + ‖c‖` via
  `Papers.arxiv_1805_09939.exists_mem_ne_zero_supModulus_add_eq`.
- `Papers.arxiv_1805_09939.sSup_closure_numericalRange_norm_add_eq_filter`: equivalence between
  the supremum of `‖A + c • 1‖` over `closure A.numericalRange` and its restriction to `‖c‖ ≤ ‖A‖`,
  both equal to `2 * ‖A‖` for normaloid `A` (deduced via
  `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq`).
- `Papers.arxiv_1805_09939.zeroOp_isNormaloid_and_not_exists_ne_zero_mem_closure_numericalRange`,
  `Papers.arxiv_1805_09939.jordanShiftFinTwo_not_isNormaloid_and_sSup_ne_add_numericalRadius`:
  explicit witnesses on `EuclideanSpace ℂ (Fin 2)` for the two proof-step notes below (the latter
  deduced directly from `ContinuousLinearMap.jordanShiftFinTwo_sSup_norm_add_smul_one_lt`).
- Reused from `PaperLib.Analysis.InnerProductSpace.NormEquality`:
  `ContinuousLinearMap.exists_mem_closure_numericalRange_norm_add_smul_one_eq`,
  `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq`,
  `ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid`,
  `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq`.

## Source correspondence

`main.tex` (`arXiv:1805.09939v3`):
- Section 2 (Theorem 2.3, lines 222–238):
  - `(1) ⇒ (2)` (lines 233–235, nonzero case via Lemma 2.2):
    `exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero` in
    `Papers.arxiv_1805_09939`.
  - `(2) ⇒ (1)` (lines 236–237, Barraa–Boumazgour step):
    `Papers.arxiv_1805_09939.norm_mul_norm_mem_closure_numericalRange_star_smul`.
  - Full equivalence (with `A = 0` handled by `c = 1`):
    `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq` in
    `PaperLib.Analysis.InnerProductSpace.NormEquality`.
- Section 2 (Corollary 2.4, lines 240–251):
  `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq` (reverse direction via
  `ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid`) in
  `PaperLib.Analysis.InnerProductSpace.NormEquality`.
- Section 2 (Remark 2.5 and Equation (3), lines 253–258):
  `ContinuousLinearMap.exists_mem_closure_numericalRange_norm_add_smul_one_eq` (in
  `PaperLib.Analysis.InnerProductSpace.NormEquality`) and
  `Papers.arxiv_1805_09939.sSup_closure_numericalRange_norm_add_eq_filter`.

## Formalization notes

Two minor proof-step details arise in Section 2 of `main.tex` (`arXiv:1805.09939v3`); the
statements of Theorem 2.3 (on a nontrivial complex Hilbert space) and Corollary 2.4 hold as
stated (see also `README.md`):
1. **Theorem 2.3, `(1) ⇒ (2)` (lines 233–234)**: the proof applies Lemma 2.2 to
   $K = \overline{W(A)}$ without separating $A = 0$. On a nontrivial space, $A = 0$ is normaloid
   yet $\overline{W(0)} = \{0\}$, so the hypothesis $K \neq \{0\}$ of Lemma 2.2 is not met and no
   nonzero scalar lies in $\overline{W(0)}$
   (`zeroOp_isNormaloid_and_not_exists_ne_zero_mem_closure_numericalRange`). The implication holds
   for $A = 0$ directly via any nonzero scalar such as $c = 1$, while Lemma 2.2 applies directly
   whenever $A \neq 0$
   (`exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero`, combined with
   the $A = 0$ case in `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq`).
2. **Corollary 2.4, converse direction (lines 249–251)**: for $\mu \in \overline{W(A)}$ maximizing
   $\|A\| + |\lambda|$ (so $|\mu| = w(A)$), the proof writes
   $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda\| = \|A\| + |\mu| < 2\|A\|$ when $A$ is not
   normaloid. In fact, every non-normaloid operator on a nontrivial complex Hilbert space satisfies
   the strict inequality $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda\| < \|A\| + w(A)$
   (`ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid`), as
   witnessed by the $2 \times 2$ nilpotent Jordan shift `ContinuousLinearMap.jordanShiftFinTwo`
   (`jordanShiftFinTwo_not_isNormaloid_and_sSup_ne_add_numericalRadius`). Replacing `$=$` by
   `$\le$` (or `$<$`) preserves the conclusion
   $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda\| < 2\|A\|$.
-/

public section

namespace Papers.arxiv_1805_09939

open ContinuousLinearMap

section NormAddChar

/-- Barraa–Boumazgour numerical-range condition for scalar-shift norm additivity: if
`‖A + c • 1‖ = ‖A‖ + ‖c‖` on a nontrivial complex Hilbert space, then
`‖c‖ * ‖A‖ ∈ closure (star c • A).numericalRange`, and
`closure (star c • A).numericalRange = (star c * ·) '' closure A.numericalRange`. -/
theorem norm_mul_norm_mem_closure_numericalRange_star_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : H →L[ℂ] H} {c : ℂ} (h : ‖A + c • (1 : H →L[ℂ] H)‖ = ‖A‖ + ‖c‖) :
    ((‖c‖ * ‖A‖ : ℝ) : ℂ) ∈ closure (star c • A).numericalRange ∧
      closure (star c • A).numericalRange = (star c * ·) '' closure A.numericalRange :=
  ⟨(norm_add_smul_one_eq_iff A c).mp h, closure_numericalRange_smul (star c) A⟩

/-- On a nontrivial complex Hilbert space, every nonzero normaloid operator `A` admits a nonzero
scalar `c ∈ closure A.numericalRange` with `‖c‖ = ‖A‖` and `‖A + c • 1‖ = ‖A‖ + ‖c‖`. -/
theorem exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : H →L[ℂ] H} (hN : A.IsNormaloid) (hA : A ≠ 0) :
    ∃ c ∈ closure A.numericalRange,
      c ≠ 0 ∧ ‖c‖ = ‖A‖ ∧ ‖A + c • (1 : H →L[ℂ] H)‖ = ‖A‖ + ‖c‖ := by
  have hw : A.numericalRadius = ‖A‖ := (isNormaloid_iff_numericalRadius_eq_norm A).mp hN
  let K : Set ℂ := closure A.numericalRange ∩ Metric.sphere (0 : ℂ) ‖A‖
  have hK_ne : K.Nonempty := by
    obtain ⟨z, hz, hznorm⟩ := A.exists_mem_closure_numericalRange_norm_eq_numericalRadius
    exact ⟨z, hz, Metric.mem_sphere.mpr (by rw [dist_zero_right, hznorm, hw])⟩
  have hK_cpt : IsCompact K := A.isCompact_closure_numericalRange.inter_right Metric.isClosed_sphere
  have hK_ne0 : K ≠ {0} := by
    intro h0
    obtain ⟨z, hz⟩ := hK_ne
    have hz0 : z = 0 := by simpa [h0] using hz
    have hznorm : ‖z‖ = ‖A‖ := by simpa [K, dist_zero_right] using hz.2
    rw [hz0, norm_zero] at hznorm
    exact hA (norm_eq_zero.mp hznorm.symm)
  obtain ⟨c, hcK, hc0, hadd⟩ := exists_mem_ne_zero_supModulus_add_eq hK_ne hK_cpt hK_ne0
  have hc_mem : c ∈ closure A.numericalRange := hcK.1
  have hc_norm : ‖c‖ = ‖A‖ := by simpa [K, dist_zero_right] using hcK.2
  have hsupK : supModulus K = ‖A‖ := by
    refine le_antisymm (supModulus_le_of_forall_le (norm_nonneg A) fun z hz ↦ ?_) ?_
    · exact (by simpa [K, dist_zero_right] using hz.2 : ‖z‖ = ‖A‖).le
    · rw [← hc_norm]
      exact norm_le_supModulus hK_cpt.isBounded hcK
  have hsub : (· + c) '' K ⊆ closure (A + c • (1 : H →L[ℂ] H)).numericalRange := by
    rw [A.closure_numericalRange_add_smul_one c]
    exact Set.image_mono Set.inter_subset_left
  have hlow : ‖A‖ + ‖c‖ ≤ ‖A + c • (1 : H →L[ℂ] H)‖ := by
    calc ‖A‖ + ‖c‖ = supModulus K + ‖c‖ := by rw [hsupK]
      _ = supModulus ((· + c) '' K) := hadd.symm
      _ ≤ supModulus (closure (A + c • (1 : H →L[ℂ] H)).numericalRange) :=
          supModulus_le_of_forall_le (supModulus_nonneg _) fun w hw ↦
            norm_le_supModulus
              (A + c • (1 : H →L[ℂ] H)).isBounded_numericalRange.closure (hsub hw)
      _ = (A + c • (1 : H →L[ℂ] H)).numericalRadius := (supModulus_numericalRange _).2
      _ ≤ ‖A + c • (1 : H →L[ℂ] H)‖ := numericalRadius_le_opNorm _
  have hup : ‖A + c • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + ‖c‖ := by
    calc ‖A + c • (1 : H →L[ℂ] H)‖
        ≤ ‖A‖ + ‖c • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ = ‖A‖ + ‖c‖ := by rw [norm_smul, norm_one, mul_one]
  exact ⟨c, hc_mem, hc0, hc_norm, le_antisymm hup hlow⟩

/-- For any normaloid operator `A : H →L[ℂ] H` on a complex Hilbert space, restricting the
supremum over `closure A.numericalRange` by `‖c‖ ≤ ‖A‖` leaves it unchanged and equal to
`2 * ‖A‖`. -/
theorem sSup_closure_numericalRange_norm_add_eq_filter {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hN : A.IsNormaloid) :
    sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) =
        sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) ''
          {c ∈ closure A.numericalRange | ‖c‖ ≤ ‖A‖}) ∧
      sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) ''
          {c ∈ closure A.numericalRange | ‖c‖ ≤ ‖A‖}) =
        2 * ‖A‖ := by
  have hset : {c ∈ closure A.numericalRange | ‖c‖ ≤ ‖A‖} = closure A.numericalRange := by
    ext c
    exact ⟨fun hc ↦ hc.1, fun hc ↦ ⟨hc,
      (norm_le_numericalRadius_of_mem_closure hc).trans A.numericalRadius_le_opNorm⟩⟩
  have hsup : sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) =
      2 * ‖A‖ :=
    (isNormaloid_iff_sSup_norm_add_smul_one_eq A).mp hN
  rw [hset]
  exact ⟨rfl, hsup⟩

/-- On `EuclideanSpace ℂ (Fin 2)`, the zero operator is normaloid yet `closure (0).numericalRange`
contains no nonzero element. -/
theorem zeroOp_isNormaloid_and_not_exists_ne_zero_mem_closure_numericalRange :
    (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsNormaloid ∧
      ¬ ∃ c ∈ closure (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)).numericalRange, c ≠ 0 := by
  refine ⟨(isNormaloid_iff _).mpr fun k hk ↦ by
    rw [zero_pow (by omega), norm_zero, zero_pow (by omega)], ?_⟩
  rintro ⟨c, hc, hc0⟩
  rw [numericalRange_zero, closure_singleton, Set.mem_singleton_iff] at hc
  exact hc0 hc

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` on `EuclideanSpace ℂ (Fin 2)` is not
normaloid and its supremum of `‖jordanShiftFinTwo + c • 1‖` over
`closure jordanShiftFinTwo.numericalRange` is strictly less than (hence unequal to)
`‖jordanShiftFinTwo‖ + jordanShiftFinTwo.numericalRadius`. -/
theorem jordanShiftFinTwo_not_isNormaloid_and_sSup_ne_add_numericalRadius :
    ¬ jordanShiftFinTwo.IsNormaloid ∧
      sSup ((fun c : ℂ ↦
          ‖jordanShiftFinTwo +
              c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) ''
          closure jordanShiftFinTwo.numericalRange) ≠
        ‖jordanShiftFinTwo‖ + jordanShiftFinTwo.numericalRadius ∧
      sSup ((fun c : ℂ ↦
          ‖jordanShiftFinTwo +
              c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) ''
          closure jordanShiftFinTwo.numericalRange) <
        ‖jordanShiftFinTwo‖ + jordanShiftFinTwo.numericalRadius := by
  have h := jordanShiftFinTwo_sSup_norm_add_smul_one_lt
  exact ⟨h.1, h.2.ne, h.2⟩

end NormAddChar

end Papers.arxiv_1805_09939
