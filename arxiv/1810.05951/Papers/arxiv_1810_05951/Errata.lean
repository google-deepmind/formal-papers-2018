module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Shouchuan Zhang, Zhengtang Tan,
   "The relationship between graphs and Nichols braided Lie algebras", arXiv:1810.05951,
   https://arxiv.org/abs/1810.05951v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_05951.AugmentedDynkin
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies and Repaired Statements

Formal counterexample and repaired statement for the parenthetical gloss on augmented Dynkin
graph disconnectedness in Section 2 (`main.tex`, `arXiv:1810.05951`,
line 177):

1. **Discrepancy (`main.tex` line 177)**: Proposition `7.5`(i) defines disconnectedness between
   monomials `u` and `v` in `\Gamma_a(V)` via the undirected graph `\Gamma_a(V)` (edges
   `{i, j}` whenever `i ≠ j` and `p_{i,j} ≠ 1` or `p_{j,i} ≠ 1`), and adds the parenthetical
   gloss `(i.e. p_{x_i, x_j} = 1 for any x_i \in \mu(u), x_j \in \mu(v) and i ≠ j)`. Under a
   one-sided condition `p_{i,j} = 1` alone (without `p_{j,i} = 1`), two monomials can fail to
   commute and can be connected by an edge of `\Gamma_a(V)`.
2. **Counterexample (`one_sided_commutation_counterexample`)**: Over `ℚ` on `Fin 2` with braiding
   matrix `q = [[1, 1], [2, 1]]`, `u = \iota q 0` and `v = \iota q 1` are nonzero monomials of
   distinct generators with `q 0 1 = 1`, yet `q 1 0 = 2 ≠ 1`, `{0, 1}` is an edge of
   `augmentedDynkinGraph q`, and `lieBracketMinus (R := ℚ) u v ≠ 0`.
3. **Repaired statement (`proposition_7_5_i_repaired`)**: Requiring the symmetric undirected
   condition `∀ i ∈ \mu(u), ∀ j ∈ \mu(v), i ≠ j → q i j = 1 ∧ q j i = 1` (together with
   `Disjoint (\mu(u)) (\mu(v))` or no self-obstruction, which is automatic under `q i j = q j i = 1`
   when `i ≠ j`) implies `AreMonomialsDisconnected q u v` and `lieBracketMinus u v = 0`.

## Main declarations

- `Papers.arxiv_1810_05951.one_sided_commutation_counterexample`
- `Papers.arxiv_1810_05951.proposition_7_5_i_repaired`

## Source correspondence

- `main.tex` (`arXiv:1810.05951`): Proposition `7.5`(i) (`line 177`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1810_05951

open NicholsAlgebra

/-- Counterexample over `ℚ` (and equally over `ℂ`, an algebraically closed field of characteristic
zero) on `Fin 2` showing that the one-sided condition `q 0 1 = 1` for distinct vertices `0 ≠ 1`
does not imply disconnectedness in `augmentedDynkinGraph q` or
`lieBracketMinus (ι q 0) (ι q 1) = 0`: with `q = [[1, 1], [2, 1]]` (`q i j ≠ 0`), we have
`q 0 1 = 1`, while `q 1 0 = 2 ≠ 1`, `(augmentedDynkinGraph q).Adj 0 1`, `ι q 0 ≠ 0`, `ι q 1 ≠ 0`,
and `lieBracketMinus (R := ℚ) (ι q 0) (ι q 1) ≠ 0`. -/
theorem one_sided_commutation_counterexample :
    let q : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 1
    let u : NicholsAlgebra q := ι q 0
    let v : NicholsAlgebra q := ι q 1
    (∀ i j : Fin 2, q i j ≠ 0) ∧
      q 0 1 = 1 ∧
      u ≠ 0 ∧ v ≠ 0 ∧
      (augmentedDynkinGraph q).Adj 0 1 ∧
      ¬ AreMonomialsDisconnected q u v ∧
      lieBracketMinus (R := ℚ) u v ≠ 0 := by
  intro q u v
  have hnz : ∀ i j : Fin 2, q i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [q]
  have h01 : q 0 1 = 1 := rfl
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmk : mk q (FreeAlgebra.ι ℚ (0 : Fin 2)) = 0 := by simpa [u, ← mk_ι] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [0]
    simp [skewDeriv_ι_self] at hsd
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmk : mk q (FreeAlgebra.ι ℚ (1 : Fin 2)) = 0 := by simpa [v, ← mk_ι] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [1]
    simp [skewDeriv_ι_self] at hsd
  have hadj : (augmentedDynkinGraph q).Adj 0 1 := by
    rw [augmentedDynkinGraph_adj]
    refine ⟨by decide, Or.inr ?_⟩
    simp [q]
  have hnot_disj : ¬ AreMonomialsDisconnected q u v := by
    intro hdisj
    have hu_supp : (0 : Fin 2) ∈ monomialSupport q u := by
      have hu_eq : u = (([0] : List (Fin 2)).map (ι q)).prod := by simp [u]
      rw [hu_eq, monomialSupport_list_prod q (hu_eq ▸ hu_ne)]
      simp
    have hv_supp : (1 : Fin 2) ∈ monomialSupport q v := by
      have hv_eq : v = (([1] : List (Fin 2)).map (ι q)).prod := by simp [v]
      rw [hv_eq, monomialSupport_list_prod q (hv_eq ▸ hv_ne)]
      simp
    exact hdisj 0 hu_supp 1 hv_supp hadj
  have hcomm_ne : lieBracketMinus (R := ℚ) u v ≠ 0 := by
    intro hbr
    have hmul : ι q 0 * ι q 1 = (q 0 1 : ℚ) • (ι q 1 * ι q 0) := by
      rw [lieBracketMinus_apply, sub_eq_zero] at hbr
      simpa [u, v, h01, one_smul] using hbr.symm
    have hnot_diag : ¬ (diagramGraph q).Adj 0 1 :=
      (mul_ι_eq_smul_comm_iff_not_adj q (by decide : (0 : Fin 2) ≠ 1)).mp hmul
    apply hnot_diag
    rw [diagramGraph_adj, mutualBraiding_def]
    refine ⟨by decide, ?_⟩
    simp [q]
  exact ⟨hnz, h01, hu_ne, hv_ne, hadj, hnot_disj, hcomm_ne⟩

/-- The same counterexample holds over any field `F` of characteristic zero (in particular any
algebraically closed field of characteristic zero, matching the paper's standing base-field
assumption): `q = [[1, 1], [2, 1]]` has all entries in `Fˣ`, satisfies `q 0 1 = 1`, yet `0` and
`1` are adjacent in `augmentedDynkinGraph` and `[ι _ 0, ι _ 1]⁻ ≠ 0`. -/
theorem one_sided_commutation_counterexample_charZero {F : Type*} [Field F] [CharZero F] :
    let q : Matrix (Fin 2) (Fin 2) Fˣ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 1
        | 1, 0 => Units.mk0 (2 : F) two_ne_zero
        | 1, 1 => 1
    let u : NicholsAlgebra (valMatrix q) := ι (valMatrix q) 0
    let v : NicholsAlgebra (valMatrix q) := ι (valMatrix q) 1
    (valMatrix q) 0 1 = 1 ∧
      u ≠ 0 ∧ v ≠ 0 ∧
      (augmentedDynkinGraph (valMatrix q)).Adj 0 1 ∧
      ¬ AreMonomialsDisconnected (valMatrix q) u v ∧
      lieBracketMinus (R := F) u v ≠ 0 := by
  intro q u v
  have h01 : (valMatrix q) 0 1 = 1 := rfl
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmk : mk (valMatrix q) (FreeAlgebra.ι F (0 : Fin 2)) = 0 := by
      simpa [u, ← mk_ι] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [0]
    simp [skewDeriv_ι_self] at hsd
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmk : mk (valMatrix q) (FreeAlgebra.ι F (1 : Fin 2)) = 0 := by
      simpa [v, ← mk_ι] using h0
    rw [mk_eq_zero_iff] at hmk
    have hsd := hmk [1]
    simp [skewDeriv_ι_self] at hsd
  have hadj : (augmentedDynkinGraph (valMatrix q)).Adj 0 1 := by
    rw [augmentedDynkinGraph_adj]
    refine ⟨by decide, Or.inr ?_⟩
    simp only [valMatrix_apply, q, Matrix.of_apply, Units.val_mk0]
    norm_num
  have hnot_disj : ¬ AreMonomialsDisconnected (valMatrix q) u v := by
    intro hdisj
    have hu_supp : (0 : Fin 2) ∈ monomialSupport (valMatrix q) u := by
      have hu_eq : u = (([0] : List (Fin 2)).map (ι (valMatrix q))).prod := by simp [u]
      rw [hu_eq, monomialSupport_list_prod (valMatrix q) (hu_eq ▸ hu_ne)]
      simp
    have hv_supp : (1 : Fin 2) ∈ monomialSupport (valMatrix q) v := by
      have hv_eq : v = (([1] : List (Fin 2)).map (ι (valMatrix q))).prod := by simp [v]
      rw [hv_eq, monomialSupport_list_prod (valMatrix q) (hv_eq ▸ hv_ne)]
      simp
    exact hdisj 0 hu_supp 1 hv_supp hadj
  have hcomm_ne : lieBracketMinus (R := F) u v ≠ 0 := by
    intro hbr
    have hmul : ι (valMatrix q) 0 * ι (valMatrix q) 1 =
        (valMatrix q 0 1 : F) • (ι (valMatrix q) 1 * ι (valMatrix q) 0) := by
      rw [lieBracketMinus_apply, sub_eq_zero] at hbr
      rw [h01, one_smul]
      exact hbr.symm
    have hnot_diag : ¬ (diagramGraph (valMatrix q)).Adj 0 1 :=
      (mul_ι_eq_smul_comm_iff_not_adj (valMatrix q) (by decide : (0 : Fin 2) ≠ 1)).mp hmul
    apply hnot_diag
    rw [diagramGraph_adj, mutualBraiding_def]
    refine ⟨by decide, ?_⟩
    simp only [valMatrix_apply, q, Matrix.of_apply, Units.val_one, Units.val_mk0, one_mul]
    norm_num
  exact ⟨h01, hu_ne, hv_ne, hadj, hnot_disj, hcomm_ne⟩

/-- Sharp repaired form of the parenthetical characterization in Proposition `7.5`(i):
requiring the symmetric condition `q i j = 1 ∧ q j i = 1` for all `i ∈ μ(u)`, `j ∈ μ(v)` with
`i ≠ j` (whenever `u` and `v` are monomials) implies `AreMonomialsDisconnected q u v` and hence
`lieBracketMinus u v = 0`. -/
theorem proposition_7_5_i_repaired {I R : Type*} [CommRing R] (q : Matrix I I R)
    {u v : NicholsAlgebra q} (hu : IsMonomial q u) (hv : IsMonomial q v)
    (hsym : ∀ i ∈ monomialSupport q u, ∀ j ∈ monomialSupport q v,
      i ≠ j → q i j = 1 ∧ q j i = 1) :
    AreMonomialsDisconnected q u v ∧ lieBracketMinus (R := R) u v = 0 := by
  have hdisj : AreMonomialsDisconnected q u v := fun i hi j hj hadj ↦ by
    rw [augmentedDynkinGraph_adj] at hadj
    obtain ⟨hqij, hqji⟩ := hsym i hi j hj hadj.1
    rcases hadj.2 with h | h
    · exact h hqij
    · exact h hqji
  exact ⟨hdisj, proposition_7_5_i q hu hv hdisj⟩

end Papers.arxiv_1810_05951
