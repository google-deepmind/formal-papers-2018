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

public import PaperLib.Analysis.InnerProductSpace.NormEquality

/-!
# Supremum Modulus, Compact Shift Additivity, and Sequence Shift Bounds

Supremum modulus $|\Delta| = \sup \{|z| : z \in \Delta\}$ for complex sets, its invariance under
topological closure and identification with the numerical radius of a bounded linear operator,
compact self-additive shift realization $|K + s| = |K| + |s|$, and the elementary
triangle-inequality upper bound $\sup_{|c| \le M_x} \sup_n |x_n + c| \le 2 M_x$ for bounded
complex sequences (`main.tex`, `arXiv:1805.09939v3`).

## Main declarations

- `Papers.arxiv_1805_09939.supModulus`, `Papers.arxiv_1805_09939.supModulus_def`,
  `Papers.arxiv_1805_09939.supModulus_empty`, `Papers.arxiv_1805_09939.supModulus_nonneg`,
  `Papers.arxiv_1805_09939.norm_le_supModulus`,
  `Papers.arxiv_1805_09939.supModulus_le_of_forall_le`,
  `Papers.arxiv_1805_09939.supModulus_closure`,
  `Papers.arxiv_1805_09939.supModulus_numericalRange`: supremum modulus of a set of complex
  numbers, boundedness and closure properties, and agreement with
  `ContinuousLinearMap.numericalRadius`.
- `Papers.arxiv_1805_09939.exists_mem_ne_zero_supModulus_add_eq`: every nonempty compact subset
  $K \neq \{0\}$ of $\mathbb{C}$ contains a nonzero element $s \in K$ with
  $|K + s| = |K| + |s|$.
- `Papers.arxiv_1805_09939.sSup_range_norm_add_le_two_mul_of_mem`,
  `Papers.arxiv_1805_09939.sSup_iSup_norm_add_le_two_mul`,
  `Papers.arxiv_1805_09939.sSup_sup_norm_add_le_two_mul`: triangle-inequality upper bound
  $2 M_x$ for shifts of bounded complex families and sequences.

## Source correspondence

`main.tex` (`arXiv:1805.09939v3`):
- Section 1 (Equation (1), lines 184–186):
  `Papers.arxiv_1805_09939.sSup_range_norm_add_le_two_mul_of_mem`,
  `Papers.arxiv_1805_09939.sSup_iSup_norm_add_le_two_mul`,
  `Papers.arxiv_1805_09939.sSup_sup_norm_add_le_two_mul`.
- Section 2 (Definition 2.1, lines 208–212): `Papers.arxiv_1805_09939.supModulus`,
  `Papers.arxiv_1805_09939.supModulus_def`, `Papers.arxiv_1805_09939.supModulus_empty`,
  `Papers.arxiv_1805_09939.supModulus_nonneg`, `Papers.arxiv_1805_09939.norm_le_supModulus`,
  `Papers.arxiv_1805_09939.supModulus_le_of_forall_le`,
  `Papers.arxiv_1805_09939.supModulus_closure`,
  `Papers.arxiv_1805_09939.supModulus_numericalRange`.
- Section 2 (Lemma 2.2, lines 214–219):
  `Papers.arxiv_1805_09939.exists_mem_ne_zero_supModulus_add_eq`.
-/

public section

namespace Papers.arxiv_1805_09939

private lemma bddAbove_norm_image_of_isBounded {Δ : Set ℂ} (hΔ : Bornology.IsBounded Δ) :
    BddAbove (norm '' Δ) := by
  obtain ⟨r, hr⟩ := hΔ.subset_closedBall (0 : ℂ)
  refine ⟨r, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hr hz

/-- The *supremum modulus* of a set `Δ : Set ℂ`, defined as `sSup (norm '' Δ)` (defaulting to
`0` when `Δ` is empty or unbounded above in norm). -/
@[expose]
noncomputable def supModulus (Δ : Set ℂ) : ℝ :=
  sSup (norm '' Δ)

/-- Definitional unfolding lemma for `Papers.arxiv_1805_09939.supModulus`. -/
theorem supModulus_def (Δ : Set ℂ) : supModulus Δ = sSup (norm '' Δ) :=
  rfl

/-- The supremum modulus of the empty set is `0`. -/
@[simp, grind =]
theorem supModulus_empty : supModulus ∅ = 0 := by
  simp [supModulus_def]

/-- The supremum modulus of any set of complex numbers is nonnegative. -/
theorem supModulus_nonneg (Δ : Set ℂ) : 0 ≤ supModulus Δ := by
  rw [supModulus_def]
  exact Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- Every element of a bounded set `Δ : Set ℂ` has norm at most `supModulus Δ`. -/
theorem norm_le_supModulus {Δ : Set ℂ} (hΔ : Bornology.IsBounded Δ) {z : ℂ} (hz : z ∈ Δ) :
    ‖z‖ ≤ supModulus Δ := by
  rw [supModulus_def]
  exact le_csSup (bddAbove_norm_image_of_isBounded hΔ) ⟨z, hz, rfl⟩

/-- If `0 ≤ M` and `‖z‖ ≤ M` for every `z ∈ Δ`, then `supModulus Δ ≤ M`. -/
theorem supModulus_le_of_forall_le {Δ : Set ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ Δ, ‖z‖ ≤ M) : supModulus Δ ≤ M := by
  rw [supModulus_def]
  exact Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hM

/-- Taking the topological closure of a bounded set `Δ : Set ℂ` preserves `supModulus`. -/
theorem supModulus_closure {Δ : Set ℂ} (hΔ : Bornology.IsBounded Δ) :
    supModulus (closure Δ) = supModulus Δ := by
  refine le_antisymm ?_ ?_
  · refine supModulus_le_of_forall_le (supModulus_nonneg Δ) fun z hz ↦ ?_
    have hsub : closure Δ ⊆ Metric.closedBall (0 : ℂ) (supModulus Δ) :=
      closure_minimal
        (fun w hw ↦ Metric.mem_closedBall.mpr
          (by simpa [dist_zero_right] using norm_le_supModulus hΔ hw))
        Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz
  · by_cases hne : Δ.Nonempty
    · rw [supModulus_def, supModulus_def]
      exact csSup_le_csSup (bddAbove_norm_image_of_isBounded hΔ.closure) (hne.image norm)
        (Set.image_mono subset_closure)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- For any bounded linear operator `A` on a complex inner product space, the supremum moduli of
`A.numericalRange` and `closure A.numericalRange` both equal `A.numericalRadius`. -/
theorem supModulus_numericalRange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) :
    supModulus A.numericalRange = supModulus (closure A.numericalRange) ∧
      supModulus (closure A.numericalRange) = A.numericalRadius := by
  refine ⟨(supModulus_closure A.isBounded_numericalRange).symm, ?_⟩
  rw [supModulus_def, A.sSup_norm_closure_numericalRange]

/-- Every nonempty compact set `K : Set ℂ` other than `{0}` contains a nonzero element `s ∈ K`
satisfying `supModulus ((· + s) '' K) = supModulus K + ‖s‖`. -/
theorem exists_mem_ne_zero_supModulus_add_eq {K : Set ℂ} (hne : K.Nonempty) (hK : IsCompact K)
    (hK0 : K ≠ {0}) :
    ∃ s ∈ K, s ≠ 0 ∧ supModulus ((· + s) '' K) = supModulus K + ‖s‖ := by
  obtain ⟨s, hsK, hs0, -, hadd⟩ :=
    NormedSpace.exists_mem_ne_zero_sSup_norm_add_eq_of_isCompact hK hne hK0
  refine ⟨s, hsK, hs0, ?_⟩
  simpa only [supModulus_def] using hadd

/-- For any norm-bounded family `x : ι → ℂ` and scalar `c : ℂ` with
`‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)`, the supremum of `‖x i + c‖` is at most
`2 * sSup (Set.range fun i ↦ ‖x i‖)`. -/
theorem sSup_range_norm_add_le_two_mul_of_mem {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) {c : ℂ}
    (hc : ‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)) :
    sSup (Set.range fun i ↦ ‖x i + c‖) ≤ 2 * sSup (Set.range fun i ↦ ‖x i‖) := by
  have hM : 0 ≤ sSup (Set.range fun i ↦ ‖x i‖) :=
    Real.sSup_nonneg (by rintro _ ⟨i, rfl⟩; exact norm_nonneg (x i))
  refine Real.sSup_le ?_ (mul_nonneg (by norm_num) hM)
  rintro _ ⟨i, rfl⟩
  calc
    ‖x i + c‖ ≤ ‖x i‖ + ‖c‖ := norm_add_le (x i) c
    _ ≤ sSup (Set.range fun i ↦ ‖x i‖) + sSup (Set.range fun i ↦ ‖x i‖) :=
        add_le_add (le_csSup hx ⟨i, rfl⟩) hc
    _ = 2 * sSup (Set.range fun i ↦ ‖x i‖) := (two_mul _).symm

/-- For any norm-bounded family `x : ι → ℂ`, the supremum of
`sSup (Set.range fun i ↦ ‖x i + c‖)` over `c : ℂ` with `‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)` is
at most `2 * sSup (Set.range fun i ↦ ‖x i‖)`. -/
theorem sSup_iSup_norm_add_le_two_mul {ι : Type*} (x : ι → ℂ)
    (hx : BddAbove (Set.range fun i ↦ ‖x i‖)) :
    sSup ((fun c : ℂ ↦ sSup (Set.range fun i ↦ ‖x i + c‖)) ''
        {c : ℂ | ‖c‖ ≤ sSup (Set.range fun i ↦ ‖x i‖)}) ≤
      2 * sSup (Set.range fun i ↦ ‖x i‖) := by
  have hM : 0 ≤ sSup (Set.range fun i ↦ ‖x i‖) :=
    Real.sSup_nonneg (by rintro _ ⟨i, rfl⟩; exact norm_nonneg (x i))
  refine Real.sSup_le ?_ (mul_nonneg (by norm_num) hM)
  rintro _ ⟨c, hc, rfl⟩
  exact sSup_range_norm_add_le_two_mul_of_mem x hx hc

/-- For any norm-bounded complex sequence `x : ℕ → ℂ`, the supremum of
`sSup (Set.range fun n ↦ ‖x n + c‖)` over `c : ℂ` with `‖c‖ ≤ sSup (Set.range fun n ↦ ‖x n‖)` is
at most `2 * sSup (Set.range fun n ↦ ‖x n‖)`. -/
theorem sSup_sup_norm_add_le_two_mul (x : ℕ → ℂ) (hx : BddAbove (Set.range fun n ↦ ‖x n‖)) :
    sSup ((fun c : ℂ ↦ sSup (Set.range fun n ↦ ‖x n + c‖)) ''
        {c : ℂ | ‖c‖ ≤ sSup (Set.range fun n ↦ ‖x n‖)}) ≤
      2 * sSup (Set.range fun n ↦ ‖x n‖) :=
  sSup_iSup_norm_add_le_two_mul x hx

end Papers.arxiv_1805_09939
