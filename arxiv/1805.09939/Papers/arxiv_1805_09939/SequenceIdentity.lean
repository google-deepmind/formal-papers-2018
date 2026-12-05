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

public import Papers.arxiv_1805_09939.NormaloidChar

/-!
# Complex Sequence Shift Identity via Normaloid Diagonal Operators

Formalization of the main theorem of Baghdad and Kaadoud (`main.tex`, `arXiv:1805.09939v3`): for
every bounded complex sequence $x = (x_n)_n$ with $M_x = \sup_n |x_n|$,
$$
  \sup_{\lambda \in \mathbb{C},\, |\lambda| \le M_x} \sup_n |x_n + \lambda| = 2 M_x.
$$
The proof embeds $x$ as a bounded diagonal operator $A_x$ on $\ell^2$, verifies that $A_x$ is
normaloid with $\|A_x\| = w(A_x) = M_x$ and $\|A_x + c \cdot 1\| = \sup_i |x_i + c|$, applies
`Papers.arxiv_1805_09939.sSup_closure_numericalRange_norm_add_eq_filter`, and matches against the
triangle-inequality upper bound `Papers.arxiv_1805_09939.sSup_iSup_norm_add_le_two_mul`.

## Main declarations

- `Papers.arxiv_1805_09939.familyBounded`, `Papers.arxiv_1805_09939.familyBounded_def`,
  `Papers.arxiv_1805_09939.familyBounded_apply`, `Papers.arxiv_1805_09939.norm_familyBounded`:
  embedding a norm-bounded complex family into `ℓ^∞(ι, ℂ)`.
- `Papers.arxiv_1805_09939.familyDiagOp`, `Papers.arxiv_1805_09939.familyDiagOp_def`,
  `Papers.arxiv_1805_09939.familyDiagOp_apply`, `Papers.arxiv_1805_09939.isNormaloid_familyDiagOp`,
  `Papers.arxiv_1805_09939.norm_familyDiagOp`,
  `Papers.arxiv_1805_09939.numericalRadius_familyDiagOp`,
  `Papers.arxiv_1805_09939.norm_familyDiagOp_add_smul_one`: diagonal operator on `ℓ^2(ι, ℂ)`
  associated with a bounded complex family, together with its normaloid property, norm, numerical
  radius, and scalar-shift operator norm.
- `Papers.arxiv_1805_09939.seqDiagOp`, `Papers.arxiv_1805_09939.seqDiagOp_def`,
  `Papers.arxiv_1805_09939.seqDiagOp_apply`, `Papers.arxiv_1805_09939.isNormaloid_seqDiagOp`,
  `Papers.arxiv_1805_09939.norm_seqDiagOp`,
  `Papers.arxiv_1805_09939.norm_seqDiagOp_add_smul_one`: specialization of `familyDiagOp` to
  `ℕ`-indexed bounded complex sequences on `ℓ^2(ℕ, ℂ)`.
- `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul`: main identity for any nonempty index
  type `ι`.
- `Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul`: specialization to `ℕ`-indexed bounded
  complex sequences, deduced directly from `sSup_iSup_norm_add_eq_two_mul`.
- `Papers.arxiv_1805_09939.bddAbove_skewUnattainedSeq`,
  `Papers.arxiv_1805_09939.sSup_sup_norm_add_skewUnattainedSeq_eq`: boundedness and evaluation to
  `2` of the shift-supremum identity on the concrete sequence `lp.skewUnattainedSeq` from
  `PaperLib.Analysis.InnerProductSpace.NormEquality` (whose coordinate norms strictly approach `1`
  without attaining their supremum).

## Source correspondence

`main.tex` (`arXiv:1805.09939v3`):
- Section 1 (Equation (2), lines 188–190):
  `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul`,
  `Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul`.
- Section 2 (Theorem 2.6, lines 262–284):
  - Diagonal operator $A_x$, normaloid property $w(A_x) = \|A_x\| = M_x$, and shift norm
    $\|A_x + \lambda\| = \sup_n |x_n + \lambda|$ (lines 269–281):
    `Papers.arxiv_1805_09939.familyDiagOp`, `Papers.arxiv_1805_09939.isNormaloid_familyDiagOp`,
    `Papers.arxiv_1805_09939.norm_familyDiagOp`,
    `Papers.arxiv_1805_09939.numericalRadius_familyDiagOp`,
    `Papers.arxiv_1805_09939.norm_familyDiagOp_add_smul_one`,
    `Papers.arxiv_1805_09939.seqDiagOp`, `Papers.arxiv_1805_09939.isNormaloid_seqDiagOp`,
    `Papers.arxiv_1805_09939.norm_seqDiagOp`,
    `Papers.arxiv_1805_09939.norm_seqDiagOp_add_smul_one`.
  - Theorem 2.6 deduction from Equation (3) and Equation (1) (lines 262–284):
    `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul` and its `ℕ`-indexed specialization
    `Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul`.
-/

public section

open scoped ENNReal lp

namespace Papers.arxiv_1805_09939

section DiagonalOperators

/-- Embed a norm-bounded complex family `x : ι → ℂ` as an element of `ℓ^∞(ι, ℂ)`. -/
@[expose]
def familyBounded {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    ℓ^∞(ι, ℂ) :=
  ⟨x, memℓp_infty hx⟩

/-- Definitional coercion lemma for `Papers.arxiv_1805_09939.familyBounded`. -/
theorem familyBounded_def {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    (familyBounded x hx : ι → ℂ) = x :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_1805_09939.familyBounded`. -/
@[simp, grind =]
theorem familyBounded_apply {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖))
    (i : ι) : familyBounded x hx i = x i :=
  rfl

/-- The `ℓ^∞` norm of `familyBounded x hx` equals `sSup (Set.range fun i ↦ ‖x i‖)`. -/
theorem norm_familyBounded {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    ‖familyBounded x hx‖ = sSup (Set.range fun i ↦ ‖x i‖) := by
  rw [lp.norm_eq_ciSup]
  rfl

/-- The diagonal bounded linear operator on `ℓ^2(ι, ℂ)` induced by a norm-bounded complex family
`x : ι → ℂ`. -/
@[expose]
noncomputable def familyDiagOp {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) : ℓ^2(ι, ℂ) →L[ℂ] ℓ^2(ι, ℂ) :=
  lp.diagonalCLM (p := 2) (familyBounded x hx)

/-- Definitional unfolding lemma for `Papers.arxiv_1805_09939.familyDiagOp`. -/
theorem familyDiagOp_def {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    familyDiagOp x hx = lp.diagonalCLM (p := 2) (familyBounded x hx) :=
  rfl

/-- Coordinatewise action of `Papers.arxiv_1805_09939.familyDiagOp`. -/
@[simp, grind =]
theorem familyDiagOp_apply {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖))
    (y : ℓ^2(ι, ℂ)) (i : ι) : familyDiagOp x hx y i = x i * y i := by
  rw [familyDiagOp_def, lp.diagonalCLM_apply, familyBounded_apply]

/-- Every diagonal operator `familyDiagOp x hx` on `ℓ^2(ι, ℂ)` is normaloid. -/
theorem isNormaloid_familyDiagOp {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) : (familyDiagOp x hx).IsNormaloid := by
  rw [familyDiagOp_def]
  exact lp.isNormaloid_diagonalCLM (familyBounded x hx)

/-- The operator norm of `familyDiagOp x hx` equals `sSup (Set.range fun i ↦ ‖x i‖)`. -/
theorem norm_familyDiagOp {ι : Type*} (x : ι → ℂ) (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    ‖familyDiagOp x hx‖ = sSup (Set.range fun i ↦ ‖x i‖) := by
  rw [familyDiagOp_def, lp.norm_diagonalCLM, norm_familyBounded]

/-- The numerical radius of `familyDiagOp x hx` equals `sSup (Set.range fun i ↦ ‖x i‖)`. -/
theorem numericalRadius_familyDiagOp {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    (familyDiagOp x hx).numericalRadius = sSup (Set.range fun i ↦ ‖x i‖) := by
  rw [familyDiagOp_def, lp.numericalRadius_diagonalCLM, norm_familyBounded]

/-- The operator norm of `familyDiagOp x hx + c • 1` equals `sSup (Set.range fun i ↦ ‖x i + c‖)`.
-/
theorem norm_familyDiagOp_add_smul_one {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) (c : ℂ) :
    ‖familyDiagOp x hx + c • (1 : ℓ^2(ι, ℂ) →L[ℂ] ℓ^2(ι, ℂ))‖ =
      sSup (Set.range fun i ↦ ‖x i + c‖) := by
  rw [familyDiagOp_def, lp.norm_diagonalCLM_add_smul_one, lp.norm_eq_ciSup]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.infty_coeFn_one, Pi.one_apply, mul_one, familyBounded_apply]
  rfl

/-- The diagonal bounded linear operator on `ℓ^2(ℕ, ℂ)` associated with a norm-bounded complex
sequence `x : ℕ → ℂ`. -/
@[expose]
noncomputable def seqDiagOp (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  familyDiagOp x hx

/-- Definitional unfolding lemma for `Papers.arxiv_1805_09939.seqDiagOp`. -/
theorem seqDiagOp_def (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    seqDiagOp x hx = familyDiagOp x hx :=
  rfl

/-- Coordinatewise action of `Papers.arxiv_1805_09939.seqDiagOp`. -/
@[simp, grind =]
theorem seqDiagOp_apply (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖))
    (y : ℓ^2(ℕ, ℂ)) (n : ℕ) : seqDiagOp x hx y n = x n * y n := by
  rw [seqDiagOp_def, familyDiagOp_apply]

/-- Every sequence diagonal operator `seqDiagOp x hx` on `ℓ^2(ℕ, ℂ)` is normaloid. -/
theorem isNormaloid_seqDiagOp (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    (seqDiagOp x hx).IsNormaloid := by
  rw [seqDiagOp_def]
  exact isNormaloid_familyDiagOp x hx

/-- The operator norm of `seqDiagOp x hx` equals `sSup (Set.range fun n ↦ ‖x n‖)`. -/
theorem norm_seqDiagOp (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    ‖seqDiagOp x hx‖ = sSup (Set.range fun n ↦ ‖x n‖) := by
  rw [seqDiagOp_def, norm_familyDiagOp]

/-- The operator norm of `seqDiagOp x hx + c • 1` equals `sSup (Set.range fun n ↦ ‖x n + c‖)`. -/
theorem norm_seqDiagOp_add_smul_one (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖))
    (c : ℂ) :
    ‖seqDiagOp x hx + c • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))‖ =
      sSup (Set.range fun n ↦ ‖x n + c‖) := by
  rw [seqDiagOp_def, norm_familyDiagOp_add_smul_one]

end DiagonalOperators

section MainTheorem

/-- For any nonempty index type `ι` and any norm-bounded complex family `x : ι → ℂ` with
`M = sSup (Set.range fun i ↦ ‖x i‖)`, the supremum of `sSup (Set.range fun i ↦ ‖x i + c‖)` over
`c : ℂ` with `‖c‖ ≤ M` equals `2 * M`. -/
theorem sSup_iSup_norm_add_eq_two_mul {ι : Type*} [Nonempty ι] (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    sSup ((fun c : ℂ ↦ sSup (Set.range fun i ↦ ‖x i + c‖)) ''
        {c : ℂ | ‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)}) =
      2 * sSup (Set.range fun i ↦ ‖x i‖) := by
  classical
  refine le_antisymm (sSup_iSup_norm_add_le_two_mul x hx) ?_
  let A : ℓ^2(ι, ℂ) →L[ℂ] ℓ^2(ι, ℂ) := familyDiagOp x hx
  have hfilter :=
    (sSup_closure_numericalRange_norm_add_eq_filter (isNormaloid_familyDiagOp x hx)).2
  simp_rw [norm_familyDiagOp_add_smul_one x hx, norm_familyDiagOp x hx] at hfilter
  rw [← hfilter]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsingle_ne : lp.single (E := fun _ : ι ↦ ℂ) 2 i₀ (1 : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : ℓ^2(ι, ℂ) ↦ f i₀) h0
    simp at h1
  have hnt : Nontrivial ℓ^2(ι, ℂ) := ⟨⟨lp.single 2 i₀ (1 : ℂ), 0, hsingle_ne⟩⟩
  obtain ⟨c₀, hc₀⟩ := A.numericalRange_nonempty.closure
  have hc₀_norm : ‖c₀‖ ≤ sSup (Set.range fun i ↦ ‖x i‖) :=
    (ContinuousLinearMap.norm_le_numericalRadius_of_mem_closure hc₀).trans
      (A.numericalRadius_le_opNorm.trans_eq (norm_familyDiagOp x hx))
  have hne : ((fun c : ℂ ↦ sSup (Set.range fun i ↦ ‖x i + c‖)) ''
      {c ∈ closure A.numericalRange | ‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)}).Nonempty :=
    ⟨sSup (Set.range fun i ↦ ‖x i + c₀‖), c₀, ⟨hc₀, hc₀_norm⟩, rfl⟩
  have hbdd : BddAbove ((fun c : ℂ ↦ sSup (Set.range fun i ↦ ‖x i + c‖)) ''
      {c : ℂ | ‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)}) :=
    ⟨2 * sSup (Set.range fun i ↦ ‖x i‖), by
      rintro _ ⟨c, hc, rfl⟩
      exact sSup_range_norm_add_le_two_mul_of_mem x hx hc⟩
  exact csSup_le_csSup hbdd hne (Set.image_mono fun _ hc ↦ hc.2)

/-- For any norm-bounded complex sequence `x : ℕ → ℂ` with
`M = sSup (Set.range fun n ↦ ‖x n‖)`, the supremum of `sSup (Set.range fun n ↦ ‖x n + c‖)` over
`c : ℂ` with `‖c‖ ≤ M` equals `2 * M`. -/
theorem sSup_sup_norm_add_eq_two_mul (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    sSup ((fun c : ℂ ↦ sSup (Set.range fun n ↦ ‖x n + c‖)) ''
        {c : ℂ | ‖c‖ ≤ sSup (Set.range fun n ↦ ‖x n‖)}) =
      2 * sSup (Set.range fun n ↦ ‖x n‖) :=
  sSup_iSup_norm_add_eq_two_mul x hx

end MainTheorem

section ConcreteWitness

/-- The sequence of coordinate norms of `lp.skewUnattainedSeq` is bounded above. -/
theorem bddAbove_skewUnattainedSeq :
    BddAbove (Set.range fun n ↦ ‖(lp.skewUnattainedSeq : ℕ → ℂ) n‖) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (lp.norm_skewUnattainedSeq_lt_one n).le⟩

/-- On `lp.skewUnattainedSeq`, the shift-supremum identity evaluates to `2`. -/
theorem sSup_sup_norm_add_skewUnattainedSeq_eq :
    sSup ((fun c : ℂ ↦ sSup (Set.range fun n ↦ ‖(lp.skewUnattainedSeq : ℕ → ℂ) n + c‖)) ''
        {c : ℂ | ‖c‖ ≤ 1}) = 2 := by
  have hsup : sSup (Set.range fun n ↦ ‖(lp.skewUnattainedSeq : ℕ → ℂ) n‖) = 1 :=
    (lp.norm_eq_ciSup lp.skewUnattainedSeq).symm.trans lp.norm_skewUnattainedSeq
  have h := sSup_sup_norm_add_eq_two_mul
    (fun n ↦ (lp.skewUnattainedSeq : ℕ → ℂ) n) bddAbove_skewUnattainedSeq
  rwa [hsup, mul_one] at h

end ConcreteWitness

end Papers.arxiv_1805_09939
