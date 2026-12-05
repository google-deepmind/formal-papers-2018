module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.OctahedronRecurrence
public import Papers.arxiv_1810_03699.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Conifold Quiver: Aztec Diamond Pyramids, Stabilization, and Step Bijection (Section 4)

Formalization of Section 4 of Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`,
lines 464–862) under standard Lean axioms:

1. **Multigraph mutation & Lemma 4.1 (`L464–519`)**: `conifoldMultigraphEdges`,
   `conifoldMutatedEdges`, `framedMultigraphEdgesAt_conifold`, and
   `framedMultigraphCMatrixAt_conifold` (recovering `kroneckerCMatrix k` and `oddCMatrix k`).
2. **Cluster $F$-variables & EKLP Theorem 4.5 (`L488–628`)**: `conifoldFVar`, `conifoldFPoly`,
   `framedMultigraphSeedAt_conifold_x_inl`, `polyToCoeffField_conifoldFPoly`,
   `ad{2,3}_stone_counts`, `conifoldFPoly_{two,three}`, `polyMatrixTransform_conifold_*`, and
   Example 4.4 (`exampleConifold45`).
3. **Stabilization, limit $T$, parity divergence & step bijection (`L511–519`, `L630–862`)**:
   `transformExp_oddCMatrix_aztec_*`, `tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT`
   (Theorem 4.6 & Proposition 4.11), `not_tendstoCoeffwise_conifoldCMatrixInv*`,
   `conifoldStep`, `conifoldStep_stats`, `conifoldStepFiberEquiv`, `exampleConifold49`, and
   `conifoldStep_exampleConifold49`.

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 4 (`L464–519`, Figure 4, Lemma 4.1)
  - Section 4.1 (`L521–628`, Example 4.4, Theorem 4.5)
  - Section 4.2 (`L630–762`, Theorem 4.6, step bijection $\phi$, Example 4.7)
  - Section 4.3 (`L837–852`, Proposition 4.11)

## Formalization notes

Lemma 4.1 (`lines 511–519`) and Theorem 4.6 (`line 688`) adopt `oddCMatrix k` uniformly after
dropping the even case. For literal `kroneckerCMatrixInv k`, even and odd subsequences converge to
variable-swapped limits and the full sequence diverges at `y₀^1`
(`not_tendstoCoeffwise_conifoldCMatrixInv`, `not_tendstoCoeffwise_conifoldCMatrixInv_succ`).
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

/-! ### 1. Conifold Directed Multigraph Mutation and Lemma 4.1 -/

/-- Mutable directed edge multiplicity matrix of the conifold quiver (`0 ⇒ 1` and `1 ⇒ 0`). -/
def conifoldMultigraphEdges : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else 2

theorem conifoldMultigraphEdges_def :
    conifoldMultigraphEdges = Matrix.of fun i j ↦ if i = j then 0 else 2 := by rfl

@[simp, grind =] theorem conifoldMultigraphEdges_apply (i j : Fin 2) :
    conifoldMultigraphEdges i j = if i = j then 0 else 2 := by rfl

/-- Signed adjacency matrix of `conifoldMultigraphEdges` vanishes identically. -/
@[simp, grind =] theorem signedAdjacency_conifoldMultigraphEdges :
    signedAdjacency conifoldMultigraphEdges = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit directed edge multiplicities of the `k`-step mutated framed conifold multigraph on
`Fin 2 ⊕ Fin 2`. -/
def conifoldMutatedEdges (k : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℕ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j => conifoldMultigraphEdges i j
    | Sum.inr i, Sum.inl j => (kroneckerCMatrix k i j)⁺.toNat
    | Sum.inl i, Sum.inr j => (kroneckerCMatrix k j i)⁻.toNat
    | Sum.inr _, Sum.inr _ => 0

theorem conifoldMutatedEdges_def (k : ℕ) :
    conifoldMutatedEdges k = Matrix.of fun u v ↦ match u, v with
      | Sum.inl i, Sum.inl j => conifoldMultigraphEdges i j
      | Sum.inr i, Sum.inl j => (kroneckerCMatrix k i j)⁺.toNat
      | Sum.inl i, Sum.inr j => (kroneckerCMatrix k j i)⁻.toNat
      | Sum.inr _, Sum.inr _ => 0 := by rfl

@[grind =] theorem conifoldMutatedEdges_inl_inl (k : ℕ) (i j : Fin 2) :
    conifoldMutatedEdges k (Sum.inl i) (Sum.inl j) = conifoldMultigraphEdges i j := by rfl

@[grind =] theorem conifoldMutatedEdges_inr_inl (k : ℕ) (i j : Fin 2) :
    conifoldMutatedEdges k (Sum.inr i) (Sum.inl j) = (kroneckerCMatrix k i j)⁺.toNat := by rfl

@[grind =] theorem conifoldMutatedEdges_inl_inr (k : ℕ) (i j : Fin 2) :
    conifoldMutatedEdges k (Sum.inl i) (Sum.inr j) = (kroneckerCMatrix k j i)⁻.toNat := by rfl

@[simp, grind =] theorem conifoldMutatedEdges_inr_inr (k : ℕ) (i j : Fin 2) :
    conifoldMutatedEdges k (Sum.inr i) (Sum.inr j) = 0 := by rfl

private lemma nat_sub_min_eq_posPart {a b : ℕ} :
    a - min a b = (((a : ℤ) - (b : ℤ))⁺).toNat := by
  rcases le_total a b with hab | hba
  · rw [Nat.min_eq_left hab, Nat.sub_self, posPart_eq_zero.mpr (by omega)]; rfl
  · rw [Nat.min_eq_right hba, posPart_eq_self.mpr (by omega), ← Int.ofNat_sub hba]; simp

private lemma nat_sub_min_eq_negPart {a b : ℕ} :
    b - min b a = (((a : ℤ) - (b : ℤ))⁻).toNat := by
  rw [nat_sub_min_eq_posPart, ← neg_sub (a : ℤ) (b : ℤ), posPart_neg]

private lemma toNat_posPart_sub_negPart (z : ℤ) :
    ((z⁺).toNat : ℤ) - ((z⁻).toNat : ℤ) = z := by
  rw [Int.toNat_of_nonneg (posPart_nonneg z), Int.toNat_of_nonneg (negPart_nonneg z),
    posPart_sub_negPart]

private lemma kroneckerCMatrix_col_nonpos (k : ℕ) (i : Fin 2) :
    kroneckerCMatrix k i (alternatingMutSeq k) ≤ 0 := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [alternatingMutSeq_of_even hk]; fin_cases i <;> simp [hk]
  · rw [alternatingMutSeq_of_odd hk]
    fin_cases i <;> simp [Nat.not_even_iff_odd.mpr hk]

private lemma kroneckerCMatrix_succ_eq_neg (k : ℕ) (i : Fin 2) :
    kroneckerCMatrix (k + 1) i (alternatingMutSeq k) =
      -kroneckerCMatrix k i (alternatingMutSeq k) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [alternatingMutSeq_of_even hk]
    fin_cases i <;> simp [hk, Nat.not_even_iff_odd.mpr hk.add_one]
  · rw [alternatingMutSeq_of_odd hk]
    fin_cases i <;> simp [Nat.not_even_iff_odd.mpr hk, hk.add_one]

private lemma kroneckerCMatrix_succ_ne (k : ℕ) (i : Fin 2) {j : Fin 2}
    (hj : j ≠ alternatingMutSeq k) :
    kroneckerCMatrix (k + 1) i j =
      kroneckerCMatrix k i j + 2 * kroneckerCMatrix k i (alternatingMutSeq k) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [alternatingMutSeq_of_even hk] at hj ⊢
    fin_cases i <;> fin_cases j <;> simp at hj <;>
      simp [hk, Nat.not_even_iff_odd.mpr hk.add_one] <;> ring
  · rw [alternatingMutSeq_of_odd hk] at hj ⊢
    fin_cases i <;> fin_cases j <;> simp at hj <;>
      simp [Nat.not_even_iff_odd.mpr hk, hk.add_one] <;> ring

/-- Exact multigraph edge multiplicity formula along the alternating mutation sequence of the
framed conifold quiver (`framedMultigraphEdgesAt`). -/
theorem framedMultigraphEdgesAt_conifold (k : ℕ) :
    framedMultigraphEdgesAt alternatingMutSeq conifoldMultigraphEdges k =
      conifoldMutatedEdges k := by
  induction k with
  | zero =>
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [conifoldMutatedEdges_inl_inl, conifoldMutatedEdges_inr_inl,
        conifoldMutatedEdges_inl_inr]
  | succ k ih =>
    have hzero : ∀ i,
        conifoldMutatedEdges k (Sum.inr i) (Sum.inl (alternatingMutSeq k)) = 0 := fun i ↦ by
      rw [conifoldMutatedEdges_inr_inl,
        posPart_eq_zero.mpr (kroneckerCMatrix_col_nonpos k i)]
      rfl
    have hrev : ∀ i,
        ((conifoldMutatedEdges k (Sum.inl (alternatingMutSeq k)) (Sum.inr i) : ℕ) : ℤ) =
          -kroneckerCMatrix k i (alternatingMutSeq k) := fun i ↦ by
      rw [conifoldMutatedEdges_inl_inr, Int.toNat_of_nonneg (negPart_nonneg _),
        negPart_eq_neg.mpr (kroneckerCMatrix_col_nonpos k i)]
    have hdif : ∀ i {j}, j ≠ alternatingMutSeq k →
        ((conifoldMutatedEdges k (Sum.inr i) (Sum.inl j) : ℕ) : ℤ) -
          ((conifoldMutatedEdges k (Sum.inl j) (Sum.inr i) +
            2 * conifoldMutatedEdges k (Sum.inl (alternatingMutSeq k)) (Sum.inr i) : ℕ) : ℤ) =
          kroneckerCMatrix (k + 1) i j := fun i {j} hj ↦ by
      push_cast
      rw [conifoldMutatedEdges_inr_inl, conifoldMutatedEdges_inl_inr, hrev i,
        kroneckerCMatrix_succ_ne k i hj]
      linarith [toNat_posPart_sub_negPart (kroneckerCMatrix k i j)]
    rw [framedMultigraphEdgesAt_succ, ih, mutateMultigraphEdgesWithTwoCycles_def]
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [conifoldMutatedEdges_inl_inl]
      · have hor : i = alternatingMutSeq k ∨ j = alternatingMutSeq k := by
          have ha : alternatingMutSeq k = 0 ∨ alternatingMutSeq k = 1 := by
            generalize alternatingMutSeq k = a; fin_cases a <;> simp
          fin_cases i <;> fin_cases j <;> rcases ha with h | h <;> simp_all
        rcases hor with rfl | rfl <;>
          simp [reverseIncidentArrows_apply, addTwoPaths_apply,
            conifoldMutatedEdges_inl_inl, conifoldMultigraphEdges_apply, hij, Ne.symm hij]
    · by_cases hi : i = alternatingMutSeq k
      · subst hi
        have hpos : 0 ≤ kroneckerCMatrix (k + 1) j (alternatingMutSeq k) := by
          rw [kroneckerCMatrix_succ_eq_neg]; linarith [kroneckerCMatrix_col_nonpos k j]
        rw [conifoldMutatedEdges_inl_inr, negPart_eq_zero.mpr hpos]
        simp [reverseIncidentArrows_apply, hzero j]
      · have h : conifoldMutatedEdges (k + 1) (Sum.inl i) (Sum.inr j) =
            (conifoldMutatedEdges k (Sum.inl i) (Sum.inr j) +
              2 * conifoldMutatedEdges k (Sum.inl (alternatingMutSeq k)) (Sum.inr j)) -
            min (conifoldMutatedEdges k (Sum.inl i) (Sum.inr j) +
              2 * conifoldMutatedEdges k (Sum.inl (alternatingMutSeq k)) (Sum.inr j))
              (conifoldMutatedEdges k (Sum.inr j) (Sum.inl i)) := by
          rw [conifoldMutatedEdges_inl_inr, ← hdif j hi, ← nat_sub_min_eq_negPart]
        rw [h]; simp [reverseIncidentArrows_apply, addTwoPaths_apply, hi, Ne.symm hi, hzero j,
          conifoldMutatedEdges_inl_inl, conifoldMultigraphEdges_apply]
    · by_cases hj : j = alternatingMutSeq k
      · subst hj
        rw [conifoldMutatedEdges_inr_inl, kroneckerCMatrix_succ_eq_neg, posPart_neg]
        simp [reverseIncidentArrows_apply, hzero i, conifoldMutatedEdges_inl_inr]
      · have h : conifoldMutatedEdges (k + 1) (Sum.inr i) (Sum.inl j) =
            conifoldMutatedEdges k (Sum.inr i) (Sum.inl j) -
            min (conifoldMutatedEdges k (Sum.inr i) (Sum.inl j))
              (conifoldMutatedEdges k (Sum.inl j) (Sum.inr i) +
                2 * conifoldMutatedEdges k (Sum.inl (alternatingMutSeq k)) (Sum.inr i)) := by
          rw [conifoldMutatedEdges_inr_inl, ← hdif i hj, ← nat_sub_min_eq_posPart]
        rw [h]; simp [reverseIncidentArrows_apply, addTwoPaths_apply, hj, Ne.symm hj, hzero i,
          conifoldMutatedEdges_inl_inl, conifoldMultigraphEdges_apply]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [reverseIncidentArrows_apply, addTwoPaths_apply, hzero i, hzero j, hij]

/-- Exact $C$-matrix along the alternating conifold mutation sequence equals
`kroneckerCMatrix k` (which equals `oddCMatrix k` for all odd `k`). -/
theorem framedMultigraphCMatrixAt_conifold (k : ℕ) :
    framedMultigraphCMatrixAt alternatingMutSeq conifoldMultigraphEdges k =
      kroneckerCMatrix k := by
  ext i j
  rw [framedMultigraphCMatrixAt_apply, signedAdjacency_apply, framedMultigraphEdgesAt_conifold,
    conifoldMutatedEdges_inr_inl, conifoldMutatedEdges_inl_inr, toNat_posPart_sub_negPart]

@[simp] theorem framedMultigraphCMatrixAt_conifold_mul_inv (k : ℕ) :
    framedMultigraphCMatrixAt alternatingMutSeq conifoldMultigraphEdges k *
      kroneckerCMatrixInv k = 1 := by
  rw [framedMultigraphCMatrixAt_conifold, kroneckerCMatrix_mul_inv]

@[simp] theorem inv_mul_framedMultigraphCMatrixAt_conifold (k : ℕ) :
    kroneckerCMatrixInv k *
      framedMultigraphCMatrixAt alternatingMutSeq conifoldMultigraphEdges k = 1 := by
  rw [framedMultigraphCMatrixAt_conifold, kroneckerCMatrixInv_mul]

theorem framedMultigraphCMatrixAt_conifold_of_odd {k : ℕ} (hk : Odd k) :
    framedMultigraphCMatrixAt alternatingMutSeq conifoldMultigraphEdges k = oddCMatrix k := by
  rw [framedMultigraphCMatrixAt_conifold]; ext i j
  simp [kroneckerCMatrix_apply, Nat.not_even_iff_odd.mpr hk]

@[simp, grind =] theorem framedMultigraphCMatrixAt_conifold_two_mul_add_one (m : ℕ) :
    framedMultigraphCMatrixAt alternatingMutSeq conifoldMultigraphEdges (2 * m + 1) =
      oddCMatrix (2 * m + 1) :=
  framedMultigraphCMatrixAt_conifold_of_odd ⟨m, rfl⟩

/-! ### 2. Conifold $F$-Variables, EKLP 2-Color Theorem 4.5, Expansions, and Examples -/

/-- Sequence of conifold $F$-variables `F_k ∈ CoeffField (Fin 2) R`. -/
noncomputable def conifoldFVar (R : Type*) [CommRing R] [IsDomain R] :
    ℕ → CoeffField (Fin 2) R :=
  framedMultigraphFVar (R := R) alternatingMutSeq conifoldMultigraphEdges

theorem conifoldFVar_def (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    conifoldFVar R k =
      framedMultigraphFVar (R := R) alternatingMutSeq conifoldMultigraphEdges k := by rfl

/-- 2-color Aztec diamond pyramid generating polynomial `conifoldFPoly R k` (`F_k`). -/
noncomputable def conifoldFPoly (R : Type*) [CommSemiring R] (k : ℕ) : MvPolynomial (Fin 2) R :=
  aztecGenFun2 k (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem conifoldFPoly_def (R : Type*) [CommSemiring R] (k : ℕ) :
    conifoldFPoly R k = aztecGenFun2 k (MvPolynomial.X 0) (MvPolynomial.X 1) := by rfl

@[simp, grind =] theorem conifoldFPoly_zero (R : Type*) [CommSemiring R] :
    conifoldFPoly R 0 = 1 := aztecGenFun2_zero _ _

@[simp, grind =] theorem conifoldFPoly_one (R : Type*) [CommSemiring R] :
    conifoldFPoly R 1 = 1 + MvPolynomial.X 0 := aztecGenFun2_one _ _

/-- Bilinear octahedron recurrence for `conifoldFPoly R` (`2 ≤ k`). -/
theorem conifoldFPoly_mul_sub_two_eq (R : Type*) [CommSemiring R] {k : ℕ} (hk : 2 ≤ k) :
    conifoldFPoly R k * conifoldFPoly R (k - 2) =
      conifoldFPoly R (k - 1) ^ 2 +
        MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (k - 1) * conifoldFPoly R (k - 1) ^ 2 := by
  simpa only [conifoldFPoly_def, Nat.sub_add_cancel (by omega : 1 ≤ k),
    show k - 1 - 1 = k - 2 by omega] using
    aztecGenFun2_octahedron (by omega : 1 ≤ k - 1) (MvPolynomial.X 0) (MvPolynomial.X 1)

private lemma pairExp_eq_iff (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d ↔ a = d 0 ∧ b = d 1 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp

private lemma conifoldFPoly_eq_sum_monomial (R : Type*) [CommSemiring R] (k : ℕ) :
    conifoldFPoly R k = ∑ P : AztecPyramidPartition k, MvPolynomial.monomial
      (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) (1 : R) := by
  rw [conifoldFPoly_def, aztecGenFun2_def]
  refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- Exact coefficient of `conifoldFPoly R k` at exponent `d : Fin 2 →₀ ℕ`. -/
theorem conifoldFPoly_coeff_eq_card (R : Type*) [CommSemiring R] (k : ℕ) (d : Fin 2 →₀ ℕ) :
    (conifoldFPoly R k).coeff d = ((Finset.univ.filter fun P : AztecPyramidPartition k ↦
      P.evenRemoved.card = d 0 ∧ P.oddRemoved.card = d 1).card : R) := by
  classical rw [conifoldFPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, pairExp_eq_iff, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

@[simp, grind =] theorem conifoldFPoly_coeff_zero (R : Type*) [CommSemiring R] (k : ℕ) :
    (conifoldFPoly R k).coeff 0 = 1 := by
  rw [conifoldFPoly_coeff_eq_card]
  have hflt : (Finset.univ.filter fun P : AztecPyramidPartition k ↦
      P.evenRemoved.card = (0 : Fin 2 →₀ ℕ) 0 ∧ P.oddRemoved.card = (0 : Fin 2 →₀ ℕ) 1) =
      {AztecPyramidPartition.empty k} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.coe_zero,
      Pi.zero_apply, Finset.mem_singleton, AztecPyramidPartition.eq_empty_iff_evenRemoved_eq_empty,
      Finset.card_eq_zero]
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rw [(AztecPyramidPartition.eq_empty_iff_evenRemoved_eq_empty P).mpr h]; simp
  rw [hflt, Finset.card_singleton, Nat.cast_one]

/-- Over any nontrivial commutative semiring `R`, `conifoldFPoly R k` is nonzero. -/
theorem conifoldFPoly_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (k : ℕ) :
    conifoldFPoly R k ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff 0) h; simp at hc

private lemma framedMultigraphSeedAt_conifold_step_inl (R : Type*) [CommRing R] [IsDomain R]
    (m : ℕ) (v : Fin 2) (hv : alternatingMutSeq (m + 1) = v)
    (h_same : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges
      (m + 1)).x (Sum.inl v) = polyToCoeffField (conifoldFPoly R m))
    (h_other : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges
      (m + 1)).x (Sum.inl (1 - v)) = polyToCoeffField (conifoldFPoly R (m + 1))) :
    (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges (m + 2)).x
        (Sum.inl v) = polyToCoeffField (conifoldFPoly R (m + 2)) ∧
      (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges (m + 2)).x
        (Sum.inl (1 - v)) = polyToCoeffField (conifoldFPoly R (m + 1)) := by
  set n := m + 1
  have hne0 : polyToCoeffField (conifoldFPoly R m) ≠ (0 : CoeffField (Fin 2) R) := by
    rw [ne_eq, polyToCoeffField_eq_zero_iff]; exact conifoldFPoly_ne_zero R m
  have hrec := congrArg (polyToCoeffField (K := Fin 2) (R := R))
    (conifoldFPoly_mul_sub_two_eq R (k := n + 1) (by omega))
  simp only [map_mul, map_add, map_pow, polyToCoeffField_X, Nat.add_sub_cancel,
    show n + 1 - 2 = m by omega] at hrec
  have hnz : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges n).x
      (Sum.inl v) ≠ 0 := h_same ▸ hne0
  have hpos : ∀ {z : ℤ}, 0 ≤ z → ((-z)⁺).toNat = 0 := fun hz ↦ by
    rw [posPart_eq_zero.mpr (by omega)]; rfl
  have hneg : ∀ {z : ℤ}, 0 ≤ z → ((-z)⁻).toNat = z.toNat := fun hz ↦ by
    rw [negPart_neg, posPart_eq_self.mpr hz]
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n; have hn1 : (0 : ℤ) ≤ n + 1 := by omega
  have hmul : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges
        (n + 1)).x (Sum.inl v) * polyToCoeffField (conifoldFPoly R m) =
      polyToCoeffField (conifoldFPoly R (n + 1)) * polyToCoeffField (conifoldFPoly R m) := by
    rw [← h_same, framedMultigraphSeedAt_succ, hv, mutateMultigraphWithTwoCycles_x,
      mutateMultigraphLabels_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      div_mul_cancel₀ _ hnz, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    fin_cases v <;> dsimp at h_same ⊢
    · have hn : Even n :=
        Nat.even_iff.mpr (by simpa [alternatingMutSeq_def] using congrArg Fin.val hv)
      have ho : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges n).x
          (Sum.inl 1) = polyToCoeffField (conifoldFPoly R n) := h_other
      simp only [framedMultigraphSeedAt_E, framedMultigraphEdgesAt_conifold,
        framedMultigraphSeedAt_x_inr, ho, h_same, hn, ↓reduceIte, conifoldMutatedEdges_inl_inl,
        conifoldMutatedEdges_inr_inl, conifoldMutatedEdges_inl_inr, conifoldMultigraphEdges_apply,
        kroneckerCMatrix_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, pow_zero,
        one_mul, mul_one, hpos hn0, hneg hn0, hpos hn1, hneg hn1, Int.toNat_natCast,
        show ((n : ℤ) + 1).toNat = n + 1 by omega]
      convert hrec.symm using 1; ring
    · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr
        (Nat.odd_iff.mpr (by simpa [alternatingMutSeq_def] using congrArg Fin.val hv))
      have ho : (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges n).x
          (Sum.inl 0) = polyToCoeffField (conifoldFPoly R n) := h_other
      simp only [framedMultigraphSeedAt_E, framedMultigraphEdgesAt_conifold,
        framedMultigraphSeedAt_x_inr, ho, h_same, hn, ↓reduceIte, conifoldMutatedEdges_inl_inl,
        conifoldMutatedEdges_inr_inl, conifoldMutatedEdges_inl_inr, conifoldMultigraphEdges_apply,
        kroneckerCMatrix_apply, oddCMatrix_apply, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
        pow_zero, mul_one, hpos hn0, hneg hn0, hpos hn1, hneg hn1, Int.toNat_natCast,
        show ((n : ℤ) + 1).toNat = n + 1 by omega]
      convert hrec.symm using 1; ring
  refine ⟨mul_right_cancel₀ hne0 hmul, ?_⟩
  rw [framedMultigraphSeedAt_succ, mutateMultigraphWithTwoCycles_x, mutateMultigraphLabels_apply,
    ite_eq_right_iff.mpr (fun h ↦ by rw [hv] at h; fin_cases v <;> simp at h), h_other]

/-- Simultaneous formula for both mutable variables of `framedMultigraphSeedAt` along the
alternating conifold mutation sequence. -/
theorem framedMultigraphSeedAt_conifold_x_inl (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges k).x (Sum.inl 0) =
        (if Even k then polyToCoeffField (conifoldFPoly R (k - 1))
          else polyToCoeffField (conifoldFPoly R k)) ∧
      (framedMultigraphSeedAt (R := R) alternatingMutSeq conifoldMultigraphEdges k).x
          (Sum.inl 1) =
        (if Even k then polyToCoeffField (conifoldFPoly R k)
          else polyToCoeffField (conifoldFPoly R (k - 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · refine ⟨?_, ?_⟩
      · rw [framedMultigraphSeedAt_succ, framedMultigraphSeedAt_zero, alternatingMutSeq_zero,
          mutateMultigraphWithTwoCycles_x, mutateMultigraphLabels_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
        simp [show ¬ Even 1 by decide]
      · rw [framedMultigraphSeedAt_succ, framedMultigraphSeedAt_zero, alternatingMutSeq_zero,
          mutateMultigraphWithTwoCycles_x, mutateMultigraphLabels_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
        simp [show ¬ Even 1 by decide]
    · rcases Nat.even_or_odd (m + 1) with hn | hn
      · simpa [Nat.not_even_iff_odd.mpr hn.add_one] using
          framedMultigraphSeedAt_conifold_step_inl R m 0 (alternatingMutSeq_of_even hn)
            (by simpa [hn] using ih.1) (by simpa [hn] using ih.2)
      · have hn' : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hn
        simpa [hn.add_one] using (framedMultigraphSeedAt_conifold_step_inl R m 1
          (alternatingMutSeq_of_odd hn) (by simpa [hn'] using ih.2)
          (by simpa [hn'] using ih.1)).symm

/-- Identification of `conifoldFPoly R k` inside `CoeffField (Fin 2) R` with the conifold
cluster $F$-variable `conifoldFVar R k`. -/
theorem polyToCoeffField_conifoldFPoly (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    polyToCoeffField (conifoldFPoly R k) = conifoldFVar R k := by
  cases k with
  | zero => simp [conifoldFVar_def]
  | succ k =>
    rw [conifoldFVar_def, framedMultigraphFVar_succ]; rcases Nat.even_or_odd k with hk | hk
    · rw [alternatingMutSeq_of_even hk, (framedMultigraphSeedAt_conifold_x_inl R (k + 1)).1]
      simp [Nat.not_even_iff_odd.mpr hk.add_one]
    · rw [alternatingMutSeq_of_odd hk, (framedMultigraphSeedAt_conifold_x_inl R (k + 1)).2]
      simp [hk.add_one]

@[simp, grind =] theorem conifoldFVar_zero (R : Type*) [CommRing R] [IsDomain R] :
    conifoldFVar R 0 = 1 := by rw [conifoldFVar_def, framedMultigraphFVar_zero]

@[simp, grind =] theorem conifoldFVar_one (R : Type*) [CommRing R] [IsDomain R] :
    conifoldFVar R 1 = frozenY 0 + 1 := by
  rw [← polyToCoeffField_conifoldFPoly, conifoldFPoly_one, map_add, map_one, polyToCoeffField_X,
    add_comm]

/-- Exchange recurrence for the conifold $F$-variables `conifoldFVar R` (`2 ≤ k`). -/
theorem conifoldFVar_mul_sub_two_eq (R : Type*) [CommRing R] [IsDomain R] {k : ℕ} (hk : 2 ≤ k) :
    conifoldFVar R k * conifoldFVar R (k - 2) =
      conifoldFVar R (k - 1) ^ 2 +
        frozenY 0 ^ k * frozenY 1 ^ (k - 1) * conifoldFVar R (k - 1) ^ 2 := by
  simp_rw [← polyToCoeffField_conifoldFPoly]
  simpa only [map_mul, map_add, map_pow, polyToCoeffField_X] using
    congrArg (polyToCoeffField (K := Fin 2) (R := R)) (conifoldFPoly_mul_sub_two_eq R hk)

/-- Stone counts of `AD_2` (`4` white stones, `1` black stone). -/
theorem ad2_stone_counts :
    Fintype.card (AztecEvenStone 2) = 4 ∧ Fintype.card (AztecOddStone 2) = 1 := by
  simp [Fintype.card_sigma, Fintype.sum_sigma, Fin.sum_univ_two]

/-- Stone counts of `AD_3` (`10` white stones, `4` black stones). -/
theorem ad3_stone_counts :
    Fintype.card (AztecEvenStone 3) = 10 ∧ Fintype.card (AztecOddStone 3) = 4 := by
  simp [Fintype.card_sigma, Fintype.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two]

private noncomputable def conifoldPairPoly (R : Type*) [CommSemiring R] (L : List (ℕ × ℕ × ℕ)) :
    MvPolynomial (Fin 2) R :=
  (L.map fun t ↦ (t.1 : MvPolynomial (Fin 2) R) * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2).sum

private lemma map_conifoldPairPoly (R : Type*) [CommSemiring R] (L : List (ℕ × ℕ × ℕ)) :
    MvPolynomial.map (Nat.castRingHom R) (conifoldPairPoly ℕ L) = conifoldPairPoly R L := by
  induction L with
  | nil => simp [conifoldPairPoly]
  | cons t ts ih =>
    simp only [conifoldPairPoly, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      map_natCast, MvPolynomial.map_X] at ih ⊢; rw [ih]

private lemma map_natCast_conifoldFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    MvPolynomial.map (Nat.castRingHom R) (conifoldFPoly ℕ k) = conifoldFPoly R k := by
  simp [conifoldFPoly_def, map_aztecGenFun2]

private def conifoldF2Data : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 4, 1, 2, 5), (2, 3, 1, 1, 3), (1, 2, 1, 0, 1), (1, 2, 0, 2, 4), (2, 1, 0, 1, 2),
   (1, 0, 0, 0, 0)]

private def conifoldF3Data : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 10, 4, 14, 8), (3, 9, 4, 11, 6), (3, 8, 4, 8, 4), (2, 8, 3, 12, 7), (1, 7, 4, 5, 2),
   (6, 7, 3, 9, 5), (1, 7, 2, 13, 8), (6, 6, 3, 6, 3), (4, 6, 2, 10, 6), (2, 5, 3, 3, 1),
   (6, 5, 2, 7, 4), (2, 5, 1, 11, 7), (4, 4, 2, 4, 2), (6, 4, 1, 8, 5), (1, 3, 2, 1, 0),
   (6, 3, 1, 5, 3), (1, 3, 0, 9, 6), (2, 2, 1, 2, 1), (3, 2, 0, 6, 4), (3, 1, 0, 3, 2),
   (1, 0, 0, 0, 0)]

private lemma conifoldFPoly_two_pair (R : Type*) [CommSemiring R] :
    conifoldFPoly R 2 =
      conifoldPairPoly R (conifoldF2Data.map fun t ↦ (t.1, t.2.1, t.2.2.1)) := by
  rw [← map_natCast_conifoldFPoly, ← map_conifoldPairPoly]
  congr 1
  have h2 := conifoldFPoly_mul_sub_two_eq ℕ (k := 2) le_rfl
  simp only [Nat.sub_self, conifoldFPoly_zero, mul_one, show 2 - 1 = 1 by decide,
    conifoldFPoly_one, pow_one] at h2
  rw [h2]; simp [conifoldPairPoly, conifoldF2Data]; ring

private lemma conifoldFPoly_three_pair (R : Type*) [CommSemiring R] :
    conifoldFPoly R 3 =
      conifoldPairPoly R (conifoldF3Data.map fun t ↦ (t.1, t.2.1, t.2.2.1)) := by
  have hZ : conifoldFPoly ℤ 3 =
      conifoldPairPoly ℤ (conifoldF3Data.map fun t ↦ (t.1, t.2.1, t.2.2.1)) := by
    have hnz : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff 0) h; simp at hc
    apply mul_right_cancel₀ hnz
    have h3 := conifoldFPoly_mul_sub_two_eq ℤ (k := 3) (by omega)
    simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, conifoldFPoly_one,
      conifoldFPoly_two_pair ℤ] at h3
    rw [h3]; simp [conifoldPairPoly, conifoldF2Data, conifoldF3Data]; ring
  have hN : conifoldFPoly ℕ 3 =
      conifoldPairPoly ℕ (conifoldF3Data.map fun t ↦ (t.1, t.2.1, t.2.2.1)) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    rwa [map_natCast_conifoldFPoly, map_conifoldPairPoly]
  rw [← map_natCast_conifoldFPoly, ← map_conifoldPairPoly, hN]

/-- Explicit expansion for `conifoldFPoly R 2`. -/
theorem conifoldFPoly_two (R : Type*) [CommSemiring R] :
    conifoldFPoly R 2 =
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 + 2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 +
        2 * MvPolynomial.X 0 + 1 := by
  rw [conifoldFPoly_two_pair]; simp [conifoldPairPoly, conifoldF2Data]; ring

/-- Explicit expansion for `conifoldFPoly R 3`. -/
theorem conifoldFPoly_three (R : Type*) [CommSemiring R] :
    conifoldFPoly R 3 =
      MvPolynomial.X 0 ^ 10 * MvPolynomial.X 1 ^ 4 +
        3 * MvPolynomial.X 0 ^ 9 * MvPolynomial.X 1 ^ 4 +
        3 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 4 +
        2 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 2 +
        6 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 3 +
        4 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 3 +
        6 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 +
        4 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        6 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        6 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 +
        2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 ^ 2 +
        3 * MvPolynomial.X 0 + 1 := by
  rw [conifoldFPoly_three_pair]; simp [conifoldPairPoly, conifoldF3Data]; ring

private lemma monomial_pair (R : Type*) [CommSemiring R] (c : R) (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]; simp [mul_assoc]

private lemma polyMatrixTransform_conifoldPairList {R : Type*} [CommSemiring R]
    (U : Matrix (Fin 2) (Fin 2) ℤ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hL : ∀ t ∈ L, U 0 0 * t.2.1 + U 0 1 * t.2.2.1 = t.2.2.2.1 ∧
      U 1 0 * t.2.1 + U 1 1 * t.2.2.1 = t.2.2.2.2) :
    NonnegTransformedSupport U
        (conifoldPairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1))) ∧
      polyMatrixTransform U
          (conifoldPairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1))) =
        conifoldPairPoly R (L.map fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)) := by
  induction L with
  | nil => simp [conifoldPairPoly]
  | cons t ts ih =>
    have ht := hL t List.mem_cons_self
    have hts := ih fun s hs ↦ hL s (List.mem_cons_of_mem t hs)
    have hmon : (t.1 : MvPolynomial (Fin 2) R) * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2.1 = MvPolynomial.monomial
        (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1) (t.1 : R) := by
      rw [monomial_pair, map_natCast]
    have htexp : ∀ i : Fin 2,
        transformExp U (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1) i =
          if i = 0 then (t.2.2.2.1 : ℤ) else t.2.2.2.2 := by
      intro i; fin_cases i <;> simp [transformExp_apply, Fin.sum_univ_two, ht.1, ht.2]
    have hnn_hd : NonnegTransformedSupport U ((t.1 : MvPolynomial (Fin 2) R) *
        MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2.1) := by
      rw [hmon, nonnegTransformedSupport_iff]; intro d hd i
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [htexp]; split_ifs <;> exact Int.natCast_nonneg _
    have he : (transformExp U (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1)).mapRange
        Int.toNat rfl = Finsupp.single 0 t.2.2.2.1 + Finsupp.single 1 t.2.2.2.2 := by
      ext i; fin_cases i <;> simp [Finsupp.mapRange_apply, ht.1, ht.2]
    simp only [conifoldPairPoly, List.map_cons, List.sum_cons] at hts ⊢
    exact ⟨hnn_hd.add hts.1, by
      rw [polyMatrixTransform_add hnn_hd hts.1, hts.2, hmon, polyMatrixTransform_monomial, he,
        monomial_pair, map_natCast]⟩

/-- Transformed conifold polynomial for `k = 1`: `y₀ + 1`. -/
theorem polyMatrixTransform_conifold_one (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 1) (conifoldFPoly R 1) = MvPolynomial.X 0 + 1 := by
  let L : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 1, 0, 1, 0), (1, 0, 0, 0, 0)]
  rw [show conifoldFPoly R 1 = conifoldPairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1)) by
      rw [conifoldFPoly_one]; simp [conifoldPairPoly, L]; ring,
    (polyMatrixTransform_conifoldPairList _ L (by
      simp only [kroneckerCMatrixInv_apply, oddCMatrix_apply, show ¬ Even 1 by decide, ↓reduceIte]
      decide)).2]
  simp [conifoldPairPoly, L]

/-- Transformed conifold polynomial for `k = 2`:
`y₀² y₁⁵ + y₀² y₁⁴ + 2 y₀ y₁³ + 2 y₀ y₁² + y₁ + 1`. -/
theorem polyMatrixTransform_conifold_two (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 2) (conifoldFPoly R 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 5 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 + 1 := by
  rw [conifoldFPoly_two_pair R, (polyMatrixTransform_conifoldPairList _ conifoldF2Data (by
    simp only [kroneckerCMatrixInv_apply, show Even 2 by decide, ↓reduceIte]; decide)).2]
  simp [conifoldPairPoly, conifoldF2Data]; ring

/-- Transformed conifold polynomial for `k = 3`. -/
theorem polyMatrixTransform_conifold_three (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 3) (conifoldFPoly R 3) =
      MvPolynomial.X 0 ^ 14 * MvPolynomial.X 1 ^ 8 +
        MvPolynomial.X 0 ^ 13 * MvPolynomial.X 1 ^ 8 +
        2 * MvPolynomial.X 0 ^ 12 * MvPolynomial.X 1 ^ 7 +
        2 * MvPolynomial.X 0 ^ 11 * MvPolynomial.X 1 ^ 7 +
        3 * MvPolynomial.X 0 ^ 11 * MvPolynomial.X 1 ^ 6 +
        4 * MvPolynomial.X 0 ^ 10 * MvPolynomial.X 1 ^ 6 +
        MvPolynomial.X 0 ^ 9 * MvPolynomial.X 1 ^ 6 +
        6 * MvPolynomial.X 0 ^ 9 * MvPolynomial.X 1 ^ 5 +
        6 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 5 +
        3 * MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 4 +
        3 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 3 +
        6 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 +
        4 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        3 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 := by
  rw [conifoldFPoly_three_pair R, (polyMatrixTransform_conifoldPairList _ conifoldF3Data (by
    simp only [kroneckerCMatrixInv_apply, oddCMatrix_apply, show ¬ Even 3 by decide, ↓reduceIte]
    decide)).2]
  simp [conifoldPairPoly, conifoldF3Data]; ring

private def twoRowInterval (k a b : ℕ) (ha : 1 < a) (hak : a ≤ k) (hb : 1 < b)
    (hbk : b ≤ k - 1) (r : AztecRowIndex k) : RowPyramidPartition (k - r.1.1) :=
  if _ : r.1.1 = 0 then RowPyramidPartition.ofInterval (k - r.1.1) 1 a ha (by omega)
  else if _ : r.1.1 = 1 ∧ r.2.1 = 1 then
    RowPyramidPartition.ofInterval (k - r.1.1) 1 b hb (by omega)
  else RowPyramidPartition.empty (k - r.1.1)

private lemma twoRowInterval_inter (k a b : ℕ) (ha : 1 < a) (hak : a ≤ k) (hb : 1 < b)
    (hba : b + 1 ≤ a) :
    AztecPyramidPartition.IsInterRowStable
      (twoRowInterval k a b ha hak hb (by omega)) := by
  rw [AztecPyramidPartition.isInterRowStable_iff]; intro h j i hi
  have hne0 : h.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  dsimp only [twoRowInterval] at hi
  simp only [hne0, ↓reduceDIte] at hi
  by_cases h1 : h.1 + 1 = 1 ∧ j.1 = 1
  · simp only [eq_true h1, ↓reduceDIte, RowPyramidPartition.mem_ofInterval_whiteRemoved] at hi
    refine ⟨fun _ ↦ ?_, fun hle ↦ False.elim (by omega)⟩
    dsimp only [twoRowInterval]
    have hh0 : h.1 = 0 := by omega
    simp only [hh0, ↓reduceDIte, RowPyramidPartition.mem_ofInterval_blackRemoved]
    omega
  · simp only [h1, ↓reduceDIte, RowPyramidPartition.empty_whiteRemoved, Finset.notMem_empty] at hi

private def ofTwoRowInterval (k a b : ℕ) (ha : 1 < a) (hak : a ≤ k) (hb : 1 < b)
    (hba : b + 1 ≤ a) : AztecPyramidPartition k :=
  AztecPyramidPartition.ofRowPartitions (twoRowInterval k a b ha hak hb (by omega))
    (twoRowInterval_inter k a b ha hak hb hba)

private lemma ofTwoRowInterval_stats (k a b : ℕ) (ha : 1 < a) (hak : a ≤ k) (hb : 1 < b)
    (hba : b + 1 ≤ a) :
    let P := ofTwoRowInterval k a b ha hak hb hba
    P.IsSimple ∧
      P.alteredRows = {⟨⟨0, by omega⟩, 0⟩, ⟨⟨1, by omega⟩, ⟨1, Nat.lt_succ_self 1⟩⟩} ∧
      P.alteredRows.card = 2 ∧ P.evenRemoved.card = (a - 1) + (b - 1) ∧
      P.oddRemoved.card = (a - 2) + (b - 2) := by
  intro P
  have hs : P.IsSimple := by
    change (ofTwoRowInterval k a b ha hak hb hba).IsSimple
    rw [ofTwoRowInterval, AztecPyramidPartition.isSimple_ofRowPartitions]; intro r
    dsimp only [twoRowInterval]
    split_ifs <;> [exact RowPyramidPartition.isSimple_ofInterval _ _ _ _ _;
      exact RowPyramidPartition.isSimple_ofInterval _ _ _ _ _;
      exact RowPyramidPartition.isSimple_empty _]
  let r₀ : AztecRowIndex k := ⟨⟨0, by omega⟩, 0⟩
  let r₁ : AztecRowIndex k := ⟨⟨1, by omega⟩, ⟨1, Nat.lt_succ_self 1⟩⟩
  have hr_ne : r₀ ≠ r₁ := fun h ↦ by
    have h1 := congrArg (fun r ↦ r.1.1) h; simp [r₀, r₁] at h1
  have hal : P.alteredRows = {r₀, r₁} := by
    ext ⟨⟨h, hh⟩, ⟨j, hj⟩⟩
    simp only [AztecPyramidPartition.mem_alteredRows_iff, P, ofTwoRowInterval,
      AztecPyramidPartition.rowRestriction_ofRowPartitions, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp only [twoRowInterval]
    split_ifs with h0 h1
    · subst h0; obtain rfl : j = 0 := by dsimp at hj; omega
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ RowPyramidPartition.isAltered_ofInterval _ _ _ _ _⟩
    · rcases h1 with ⟨rfl, rfl⟩
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ RowPyramidPartition.isAltered_ofInterval _ _ _ _ _⟩
    · simp only [RowPyramidPartition.isAltered_iff_ne_empty, ne_eq, not_true_eq_false, false_iff,
        not_or]
      exact ⟨fun hc ↦ h0 (congrArg (fun r ↦ r.1.1) hc),
        fun hc ↦ h1 ⟨congrArg (fun r ↦ r.1.1) hc, congrArg (fun r ↦ r.2.1) hc⟩⟩
  have halc : P.alteredRows.card = 2 := by rw [hal, Finset.card_pair hr_ne]
  have hev : P.evenRemoved.card = (a - 1) + (b - 1) := by
    rw [AztecPyramidPartition.evenRemoved_card_eq_sum]
    have hsub : (∑ r : AztecRowIndex k, (P.rowRestriction r).whiteRemoved.card) =
        ∑ r ∈ P.alteredRows, (P.rowRestriction r).whiteRemoved.card := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hna ↦ ?_
      rw [AztecPyramidPartition.mem_alteredRows_iff, RowPyramidPartition.isAltered_iff_ne_empty,
        not_not] at hna
      simp [hna]
    rw [hsub, hal, Finset.sum_pair hr_ne]
    simp [P, ofTwoRowInterval, twoRowInterval, r₀, r₁,
      RowPyramidPartition.ofInterval_whiteRemoved_card]
  have hod : P.oddRemoved.card = (a - 2) + (b - 2) := by
    have heq := (AztecPyramidPartition.evenRemoved_card_eq_add_alteredRows_card_iff P).mpr hs
    omega
  exact ⟨hs, hal, halc, hev, hod⟩

/-- Explicit simple partition of `AD_4` with weight `y₀^4 y₁^2` and 2 altered rows. -/
def exampleConifold45 : AztecPyramidPartition 4 :=
  ofTwoRowInterval 4 4 2 (by omega) le_rfl (by omega) (by omega)

private lemma exampleConifold45_eq :
    exampleConifold45 = ofTwoRowInterval 4 4 2 (by omega) le_rfl (by omega) (by omega) := by rfl

theorem exampleConifold45_properties :
    exampleConifold45.IsSimple ∧ exampleConifold45.evenRemoved.card = 4 ∧
      exampleConifold45.oddRemoved.card = 2 ∧ exampleConifold45.alteredRows.card = 2 := by
  simp_rw [exampleConifold45_eq]
  have h := ofTwoRowInterval_stats 4 4 2 (by omega) le_rfl (by omega) (by omega)
  exact ⟨h.1, by simpa using h.2.2.2.1, by simpa using h.2.2.2.2, h.2.2.1⟩

/-! ### 3. Stabilization, Limit Series $T$, Parity Divergence, and Step Bijection $\phi$ -/

private lemma transformExp_oddCMatrix_zero (k : ℕ) (a : Fin 2 →₀ ℕ) :
    transformExp (oddCMatrix k) a 0 = (k : ℤ) * (a 0 : ℤ) - ((k : ℤ) + 1) * (a 1 : ℤ) := by
  rw [transformExp_apply, Fin.sum_univ_two]; simp [oddCMatrix_apply]; ring

private lemma transformExp_oddCMatrix_one (k : ℕ) (a : Fin 2 →₀ ℕ) :
    transformExp (oddCMatrix k) a 1 = ((k : ℤ) - 1) * (a 0 : ℤ) - (k : ℤ) * (a 1 : ℤ) := by
  rw [transformExp_apply, Fin.sum_univ_two]; simp [oddCMatrix_apply]; ring

/-- Second coordinate of `transformExp (oddCMatrix k)` on any partition `P` of `AD_k`:
`x(P) + h(P) + k * (w - b - |R|)`. -/
theorem transformExp_oddCMatrix_aztec_one {k : ℕ} (P : AztecPyramidPartition k) :
    transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) 1 =
      (P.remainingWhiteInAltered : ℤ) + P.height +
        k * ((P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card) := by
  have hcons : (P.remainingWhiteInAltered : ℤ) + P.height + P.evenRemoved.card =
      P.alteredRows.card * k := by
    exact_mod_cast P.remainingWhiteInAltered_add_height_add_evenRemoved_card
  rw [transformExp_oddCMatrix_one]; simp; linarith

/-- First coordinate of `transformExp (oddCMatrix k)` on any partition `P` of `AD_k`:
`x(P) + h(P) + k * (w - b - |R|) + (w - b)`. -/
theorem transformExp_oddCMatrix_aztec_zero {k : ℕ} (P : AztecPyramidPartition k) :
    transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) 0 =
      (P.remainingWhiteInAltered : ℤ) + P.height +
        k * ((P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card) +
        ((P.evenRemoved.card : ℤ) - P.oddRemoved.card) := by
  have hcons : (P.remainingWhiteInAltered : ℤ) + P.height + P.evenRemoved.card =
      P.alteredRows.card * k := by
    exact_mod_cast P.remainingWhiteInAltered_add_height_add_evenRemoved_card
  rw [transformExp_oddCMatrix_zero]; simp; linarith

private lemma oddCMatrix_nonneg_aztec {k : ℕ} (P : AztecPyramidPartition k) (i : Fin 2) :
    0 ≤ transformExp (oddCMatrix k)
      (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) i := by
  have hle := P.oddRemoved_card_add_alteredRows_card_le
  have h1 : (0 : ℤ) ≤ (P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card := by
    omega
  have h2 : (0 : ℤ) ≤ (P.evenRemoved.card : ℤ) - P.oddRemoved.card := by omega
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [transformExp_oddCMatrix_aztec_zero]; nlinarith
  · rw [transformExp_oddCMatrix_aztec_one]; nlinarith

/-- Every exponent in `conifoldFPoly R k` transforms under `oddCMatrix k` to a nonnegative
exponent vector. -/
theorem nonnegTransformedSupport_oddCMatrix_conifoldFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    NonnegTransformedSupport (oddCMatrix k) (conifoldFPoly R k) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hc : (conifoldFPoly R k).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  rw [conifoldFPoly_coeff_eq_card] at hc
  have hne : (Finset.univ.filter fun P : AztecPyramidPartition k ↦
      P.evenRemoved.card = a 0 ∧ P.oddRemoved.card = a 1).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc)
  obtain ⟨P, hP⟩ := hne; obtain ⟨hw, hb⟩ := (Finset.mem_filter.mp hP).2
  have haeq : a = Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card := by
    ext j; fin_cases j <;> simp [hw, hb]
  rw [haeq]; exact oddCMatrix_nonneg_aztec P i

/-- Every exponent in `conifoldFPoly R k` transforms under `kroneckerCMatrixInv k` to a
nonnegative exponent vector. -/
theorem nonnegTransformedSupport_kroneckerCMatrixInv_conifoldFPoly (R : Type*) [CommSemiring R]
    (k : ℕ) : NonnegTransformedSupport (kroneckerCMatrixInv k) (conifoldFPoly R k) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hodd := (nonnegTransformedSupport_iff.mp
    (nonnegTransformedSupport_oddCMatrix_conifoldFPoly R k)) a ha
  rcases Nat.even_or_odd k with hk | hk
  · rw [kroneckerCMatrixInv_of_even hk, show transformExp ((oddCMatrix k).submatrix
      (Equiv.swap 0 1) id) a i = transformExp (oddCMatrix k) a (Equiv.swap 0 1 i) by
      simp [transformExp_apply]]
    exact hodd (Equiv.swap 0 1 i)
  · rw [kroneckerCMatrixInv_of_odd hk]; exact hodd i

/-- Partition expansion of `polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k)`. -/
theorem polyMatrixTransform_oddCMatrix_conifoldFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k) =
      ∑ P : AztecPyramidPartition k, MvPolynomial.monomial
        ((transformExp (oddCMatrix k)
          (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card)).mapRange
          Int.toNat rfl) (1 : R) := by
  rw [conifoldFPoly_eq_sum_monomial, polyMatrixTransform_sum]
  · exact Fintype.sum_congr _ _ fun P ↦ polyMatrixTransform_monomial _ _ _
  · intro P _; rw [nonnegTransformedSupport_iff]; intro a ha i
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    exact oddCMatrix_nonneg_aztec P i

/-- Exact coefficient count for `polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k)` at
exponent `d : Fin 2 →₀ ℕ`. -/
theorem polyMatrixTransform_oddCMatrix_conifoldFPoly_coeff_eq_card (R : Type*) [CommSemiring R]
    (k : ℕ) (d : Fin 2 →₀ ℕ) :
    (polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k)).coeff d =
      ((Finset.univ.filter fun P : AztecPyramidPartition k ↦
        transformExp (oddCMatrix k)
          (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) =
          Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ)).card : R) := by
  classical rw [polyMatrixTransform_oddCMatrix_conifoldFPoly, MvPolynomial.coeff_sum]
  have heq : ∀ P : AztecPyramidPartition k,
      (transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card)).mapRange
        Int.toNat rfl = d ↔
      transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ) := by
    intro P; rw [Finsupp.ext_iff, Finsupp.ext_iff]
    refine forall_congr' fun i ↦ ?_
    have hnn := oddCMatrix_nonneg_aztec P i
    change ((transformExp (oddCMatrix k)
      (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) i).toNat) =
      d i ↔ _ = (d i : ℤ)
    exact ⟨fun h ↦ by rw [← h, Int.toNat_of_nonneg hnn], fun h ↦ by rw [h, Int.toNat_natCast]⟩
  simp_rw [MvPolynomial.coeff_monomial, heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private lemma altered_fst_le_height {k : ℕ} {Q : AztecPyramidPartition k}
    {r : AztecRowIndex k} (hr : r ∈ Q.alteredRows) : r.1.1 ≤ Q.height := by
  rw [AztecPyramidPartition.height_def]
  exact Finset.single_le_sum (f := fun r : AztecRowIndex k ↦ r.1.1) (fun _ _ ↦ Nat.zero_le _) hr

private lemma hasMinTwoWhiteRemoved_of_rem_add_height {k : ℕ} {P : AztecPyramidPartition k}
    (h : P.remainingWhiteInAltered + P.height + 2 ≤ k) :
    InfAztecPyramidPartition.HasMinTwoWhiteRemoved P := by
  rw [InfAztecPyramidPartition.hasMinTwoWhiteRemoved_iff]; intro r hr
  have hrh := altered_fst_le_height hr
  have hrw : (P.rowRestriction r).remainingWhite ≤ P.remainingWhiteInAltered := by
    rw [AztecPyramidPartition.remainingWhiteInAltered_def]
    exact Finset.single_le_sum (f := fun r : AztecRowIndex k ↦
      (P.rowRestriction r).remainingWhite) (fun _ _ ↦ Nat.zero_le _) hr
  have hlen := (P.rowRestriction r).whiteRemoved_card_le
  have hrem := (P.rowRestriction r).remainingWhite_def
  have hlt := r.1.2; omega

/-- Stabilization equivalence: when `d 1 + 2 ≤ k`, partitions of `AD_k` transforming to `d` are
precisely simple partitions of `AD_k` with `HasMinTwoWhiteRemoved` and matching
`(x + h + |R|, x + h)` exponent. -/
theorem transformExp_oddCMatrix_aztec_eq_iff_of_le {k : ℕ} {d : Fin 2 →₀ ℕ} (hk : d 1 + 2 ≤ k)
    (P : AztecPyramidPartition k) :
    transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm (fun i ↦ (d i : ℤ)) ↔
      P.IsSimple ∧ InfAztecPyramidPartition.HasMinTwoWhiteRemoved P ∧
        P.remainingWhiteInAltered + P.height + P.alteredRows.card = d 0 ∧
        P.remainingWhiteInAltered + P.height = d 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, _, hd0, hd1⟩ ↦ ?_⟩
  · have h0 : transformExp (oddCMatrix k) (Finsupp.single 0 P.evenRemoved.card +
        Finsupp.single 1 P.oddRemoved.card) 0 = (d 0 : ℤ) := congrArg (· 0) h
    have h1 : transformExp (oddCMatrix k) (Finsupp.single 0 P.evenRemoved.card +
        Finsupp.single 1 P.oddRemoved.card) 1 = (d 1 : ℤ) := congrArg (· 1) h
    rw [transformExp_oddCMatrix_aztec_zero] at h0; rw [transformExp_oddCMatrix_aztec_one] at h1
    have hle := P.oddRemoved_card_add_alteredRows_card_le
    have hdiff0 : (P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card = 0 := by
      by_contra hne
      have hge1 : 1 ≤ (P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card := by
        omega
      nlinarith
    have hs : P.IsSimple := (P.evenRemoved_card_eq_add_alteredRows_card_iff).mp (by omega)
    have hd1 : P.remainingWhiteInAltered + P.height = d 1 := by
      rw [hdiff0, mul_zero, add_zero] at h1; omega
    have hd0 : P.remainingWhiteInAltered + P.height + P.alteredRows.card = d 0 := by
      rw [hdiff0, mul_zero, add_zero] at h0; omega
    exact ⟨hs, hasMinTwoWhiteRemoved_of_rem_add_height (by omega), hd0, hd1⟩
  · have heq := (P.evenRemoved_card_eq_add_alteredRows_card_iff).mpr hs
    have hdiff0 : (P.evenRemoved.card : ℤ) - P.oddRemoved.card - P.alteredRows.card = 0 := by
      omega
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change _ = (d 0 : ℤ); rw [transformExp_oddCMatrix_aztec_zero, hdiff0, mul_zero, add_zero]
      omega
    · change _ = (d 1 : ℤ); rw [transformExp_oddCMatrix_aztec_one, hdiff0, mul_zero, add_zero]
      omega

/-- Under the uniform odd-`k` convention, `polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k)`
converges coefficientwise to `conifoldLimitT R`. -/
theorem tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT (R : Type*) [CommSemiring R] :
    TendstoCoeffwise
      (fun k ↦ (polyMatrixTransform (oddCMatrix k) (conifoldFPoly R k)).toMvPowerSeries)
      (conifoldLimitT R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d; refine ⟨d 1 + 2, fun k hk ↦ ?_⟩
  rw [MvPolynomial.coeff_coe, polyMatrixTransform_oddCMatrix_conifoldFPoly_coeff_eq_card,
    coeff_conifoldLimitT_eq_card_finite R d hk]
  congr 2; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact transformExp_oddCMatrix_aztec_eq_iff_of_le hk P

/-- Odd subsequence `2 * m + 1` of the literal `C_k⁻¹`-transformed conifold $F$-polynomials
converges coefficientwise to `conifoldLimitT R`. -/
theorem tendstoCoeffwise_kroneckerCMatrixInv_odd_conifoldFPoly_limitT (R : Type*)
    [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m + 1))
      (conifoldFPoly R (2 * m + 1))).toMvPowerSeries) (conifoldLimitT R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
    (tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT R) d
  exact ⟨N, fun m hm ↦ by
    rw [kroneckerCMatrixInv_two_mul_add_one]; exact hN (2 * m + 1) (by omega)⟩

/-- Even subsequence `2 * m` of the literal `C_k⁻¹`-transformed conifold $F$-polynomials converges
coefficientwise to `MvPowerSeries.rename (Equiv.swap 0 1) (conifoldLimitT R)`. -/
theorem tendstoCoeffwise_kroneckerCMatrixInv_even_conifoldFPoly_limitT (R : Type*)
    [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m))
      (conifoldFPoly R (2 * m))).toMvPowerSeries)
      (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (conifoldLimitT R)) := by
  have heven : TendstoCoeffwise (fun m ↦ (polyMatrixTransform (oddCMatrix (2 * m))
      (conifoldFPoly R (2 * m))).toMvPowerSeries) (conifoldLimitT R) := by
    rw [tendstoCoeffwise_iff_eventually_eq]; intro d
    obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
      (tendstoCoeffwise_oddCMatrix_conifoldFPoly_limitT R) d
    exact ⟨N, fun m hm ↦ hN (2 * m) (by omega)⟩
  have hren := heven.rename (Equiv.swap (0 : Fin 2) 1)
  have hfun : (fun m ↦ MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)
      (polyMatrixTransform (oddCMatrix (2 * m)) (conifoldFPoly R (2 * m))).toMvPowerSeries) =
      (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m))
        (conifoldFPoly R (2 * m))).toMvPowerSeries) := by
    ext1 m; rw [MvPowerSeries.rename_coe,
      ← polyMatrixTransform_kroneckerCMatrixInv_of_even (even_two_mul m)]
  rwa [hfun] at hren

/-- Positive even subsequence `2 * (m + 1)` of the literal `C_k⁻¹`-transformed conifold
$F$-polynomials converges coefficientwise to the swapped limit series. -/
theorem tendstoCoeffwise_kroneckerCMatrixInv_even_succ_conifoldFPoly_limitT (R : Type*)
    [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * (m + 1)))
      (conifoldFPoly R (2 * (m + 1)))).toMvPowerSeries)
      (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (conifoldLimitT R)) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
    (tendstoCoeffwise_kroneckerCMatrixInv_even_conifoldFPoly_limitT R) d
  exact ⟨N, fun m hm ↦ hN (m + 1) (Nat.le_succ_of_le hm)⟩

private lemma coeff_conifoldPairPoly (L : List (ℕ × ℕ × ℕ)) (u v : ℕ) :
    (conifoldPairPoly ℕ L).coeff (Finsupp.single 0 u + Finsupp.single 1 v) =
      (L.map fun t ↦ if t.2.1 = u ∧ t.2.2 = v then t.1 else 0).sum := by
  induction L with
  | nil => simp [conifoldPairPoly]
  | cons t ts ih =>
    classical simp only [conifoldPairPoly, List.map_cons, List.sum_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at ih ⊢
    rw [ih, ← MvPolynomial.C_eq_natCast, ← monomial_pair, MvPolynomial.coeff_monomial]
    simp [pairExp_eq_iff]

/-- Over any nontrivial commutative semiring `R`, the un-subsequenced literal
`kroneckerCMatrixInv k` conifold sequence diverges at `y₀^1`. -/
theorem not_tendstoCoeffwise_conifoldCMatrixInv (R : Type*) [CommSemiring R] [Nontrivial R]
    (g : MvPowerSeries (Fin 2) R) :
    ¬ TendstoCoeffwise
      (fun k ↦ (polyMatrixTransform (kroneckerCMatrixInv k) (conifoldFPoly R k)).toMvPowerSeries)
      g := by
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hT1 : MvPowerSeries.coeff d₀ (conifoldLimitT R) = 1 := by
    have h2 : MvPowerSeries.coeff d₀ ((polyMatrixTransform (oddCMatrix 2)
        (conifoldFPoly R 2)).toMvPowerSeries) = MvPowerSeries.coeff d₀ (conifoldLimitT R) := by
      rw [MvPolynomial.coeff_coe, polyMatrixTransform_oddCMatrix_conifoldFPoly_coeff_eq_card,
        coeff_conifoldLimitT_eq_card_finite R d₀ (k := 2) (by simp [d₀])]
      congr 2; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact transformExp_oddCMatrix_aztec_eq_iff_of_le (by simp [d₀]) P
    rw [← h2, MvPolynomial.coeff_coe]
    let L2 := conifoldF2Data.map fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.2, t.2.2.2.1)
    have hL2_eq : (L2.map fun t ↦ (t.1, t.2.1, t.2.2.1)) =
        conifoldF2Data.map fun t ↦ (t.1, t.2.1, t.2.2.1) := by simp [L2]
    have hL2 : polyMatrixTransform (oddCMatrix 2) (conifoldFPoly R 2) =
        conifoldPairPoly R (L2.map fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)) := by
      rw [conifoldFPoly_two_pair R, ← hL2_eq, (polyMatrixTransform_conifoldPairList _ L2 (by
        simp [L2, conifoldF2Data])).2]
    rw [hL2, ← map_conifoldPairPoly, MvPolynomial.coeff_map,
      show d₀ = Finsupp.single 0 1 + Finsupp.single 1 0 by simp [d₀], coeff_conifoldPairPoly,
      show ((L2.map fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)).map fun t ↦
        if t.2.1 = 1 ∧ t.2.2 = 0 then t.1 else 0).sum = 1 by decide]
    exact map_one (Nat.castRingHom R)
  have heven : ∀ m ≥ 1, MvPowerSeries.coeff d₀ ((polyMatrixTransform (kroneckerCMatrixInv (2 * m))
      (conifoldFPoly R (2 * m))).toMvPowerSeries) = 0 := by
    intro m _; classical
    rw [MvPolynomial.coeff_coe, coeff_polyMatrixTransform (kroneckerCMatrix_mul_inv (2 * m))
      (nonnegTransformedSupport_kroneckerCMatrixInv_conifoldFPoly R (2 * m)), ite_eq_right]
    intro hnonneg; have h0 := hnonneg 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d₀] at h0; omega
  have hodd : ∀ m ≥ 1, MvPowerSeries.coeff d₀ ((polyMatrixTransform (kroneckerCMatrixInv
      (2 * m + 1)) (conifoldFPoly R (2 * m + 1))).toMvPowerSeries) = 1 := by
    intro m _
    rw [MvPolynomial.coeff_coe, kroneckerCMatrixInv_two_mul_add_one,
      polyMatrixTransform_oddCMatrix_conifoldFPoly_coeff_eq_card, ← hT1,
      coeff_conifoldLimitT_eq_card_finite R d₀ (k := 2 * m + 1) (by simp [d₀]; omega)]
    congr 2; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact transformExp_oddCMatrix_aztec_eq_iff_of_le (by simp [d₀]; omega) P
  exact not_tendstoCoeffwise_of_even_odd_ne heven hodd zero_ne_one g

/-- Positive-index version (`k + 1`) of `not_tendstoCoeffwise_conifoldCMatrixInv`. -/
theorem not_tendstoCoeffwise_conifoldCMatrixInv_succ (R : Type*) [CommSemiring R] [Nontrivial R]
    (g : MvPowerSeries (Fin 2) R) :
    ¬ TendstoCoeffwise (fun k ↦ (polyMatrixTransform (kroneckerCMatrixInv (k + 1))
      (conifoldFPoly R (k + 1))).toMvPowerSeries) g := by
  intro hg; refine not_tendstoCoeffwise_conifoldCMatrixInv R g ?_
  rw [tendstoCoeffwise_iff_eventually_eq] at hg ⊢; intro d; obtain ⟨N, hN⟩ := hg d
  exact ⟨N + 1, fun k hk ↦ by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hN (k - 1) (by omega)⟩

private def hasWhite {L : ℕ} (Q : RowPyramidPartition L) (n : ℕ) : Bool :=
  if h : n < L then decide ((⟨n, h⟩ : Fin L) ∈ Q.whiteRemoved) else false

private lemma hasWhite_of_lt {L : ℕ} (Q : RowPyramidPartition L) {n : ℕ} (h : n < L) :
    hasWhite Q n = true ↔ (⟨n, h⟩ : Fin L) ∈ Q.whiteRemoved := by simp [hasWhite, h]

private lemma hasWhite_of_le {L : ℕ} (Q : RowPyramidPartition L) {n : ℕ} (h : L ≤ n) :
    hasWhite Q n = false := by simp [hasWhite, Nat.not_lt.mpr h]

private lemma hasWhite_empty {L n : ℕ} :
    hasWhite (RowPyramidPartition.empty L) n = false := by
  by_cases h : n < L <;> simp [hasWhite, h]

private lemma hasWhite_ofInterval {L l r : ℕ} (hlr : l < r) (hrL : r ≤ L) (n : ℕ) :
    hasWhite (RowPyramidPartition.ofInterval L l r hlr hrL) n = true ↔ l ≤ n ∧ n < r := by
  by_cases h : n < L <;>
    simp [hasWhite, h, RowPyramidPartition.mem_ofInterval_whiteRemoved]; omega

private def stepRow {L L' : ℕ} (_hL : L + 1 = L') (Q : RowPyramidPartition L) :
    RowPyramidPartition L' where
  whiteRemoved := Finset.univ.filter fun x : Fin L' ↦
    hasWhite Q x.1 = true ∨ (1 ≤ x.1 ∧ hasWhite Q (x.1 - 1) = true)
  blackRemoved := Finset.univ.filter fun i : Fin (L' - 1) ↦
    (hasWhite Q i.1 = true ∨ (1 ≤ i.1 ∧ hasWhite Q (i.1 - 1) = true)) ∧
    (hasWhite Q (i.1 + 1) = true ∨ hasWhite Q i.1 = true)
  is_stable i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_add_left,
      Nat.add_sub_cancel] at hi ⊢
    exact hi

private lemma mem_stepRow_white {L L' : ℕ} (_hL : L + 1 = L') (Q : RowPyramidPartition L)
    (x : Fin L') :
    x ∈ (stepRow _hL Q).whiteRemoved ↔
      hasWhite Q x.1 = true ∨ (1 ≤ x.1 ∧ hasWhite Q (x.1 - 1) = true) := by simp [stepRow]

private lemma mem_stepRow_black {L L' : ℕ} (_hL : L + 1 = L') (Q : RowPyramidPartition L)
    (i : Fin (L' - 1)) :
    i ∈ (stepRow _hL Q).blackRemoved ↔
      (⟨i.1, by omega⟩ : Fin L') ∈ (stepRow _hL Q).whiteRemoved ∧
        (⟨i.1 + 1, by omega⟩ : Fin L') ∈ (stepRow _hL Q).whiteRemoved := by simp [stepRow]

private lemma stepRow_empty {L L' : ℕ} (_hL : L + 1 = L') :
    stepRow _hL (RowPyramidPartition.empty L) = RowPyramidPartition.empty L' := by
  ext x
  · simp [mem_stepRow_white, hasWhite_empty]
  · simp [mem_stepRow_black, mem_stepRow_white, hasWhite_empty]

private lemma stepRow_ofInterval {L L' l r : ℕ} (_hL : L + 1 = L') (hlr : l < r) (hrL : r ≤ L) :
    stepRow _hL (RowPyramidPartition.ofInterval L l r hlr hrL) =
      RowPyramidPartition.ofInterval L' l (r + 1) (by omega) (by omega) := by
  ext x
  · simp [mem_stepRow_white, hasWhite_ofInterval hlr hrL,
      RowPyramidPartition.mem_ofInterval_whiteRemoved]; omega
  · simp [mem_stepRow_black, mem_stepRow_white, hasWhite_ofInterval hlr hrL,
      RowPyramidPartition.mem_ofInterval_blackRemoved]; omega

private def shrinkRow {L' L : ℕ} (_hL : L' + 1 = L) (Q : RowPyramidPartition L) :
    RowPyramidPartition L' where
  whiteRemoved := Finset.univ.filter fun x : Fin L' ↦
    (⟨x.1, by omega⟩ : Fin L) ∈ Q.whiteRemoved ∧
      (⟨x.1 + 1, by omega⟩ : Fin L) ∈ Q.whiteRemoved
  blackRemoved := Finset.univ.filter fun i : Fin (L' - 1) ↦
    ((⟨i.1, by omega⟩ : Fin L) ∈ Q.whiteRemoved ∧
      (⟨i.1 + 1, by omega⟩ : Fin L) ∈ Q.whiteRemoved) ∧
    ((⟨i.1 + 1, by omega⟩ : Fin L) ∈ Q.whiteRemoved ∧
      (⟨i.1 + 2, by omega⟩ : Fin L) ∈ Q.whiteRemoved)
  is_stable i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi

private lemma mem_shrinkRow_white {L' L : ℕ} (_hL : L' + 1 = L) (Q : RowPyramidPartition L)
    (x : Fin L') :
    x ∈ (shrinkRow _hL Q).whiteRemoved ↔
      (⟨x.1, by omega⟩ : Fin L) ∈ Q.whiteRemoved ∧
        (⟨x.1 + 1, by omega⟩ : Fin L) ∈ Q.whiteRemoved := by simp [shrinkRow]

private lemma mem_shrinkRow_black {L' L : ℕ} (_hL : L' + 1 = L) (Q : RowPyramidPartition L)
    (i : Fin (L' - 1)) :
    i ∈ (shrinkRow _hL Q).blackRemoved ↔
      (⟨i.1, by omega⟩ : Fin L') ∈ (shrinkRow _hL Q).whiteRemoved ∧
        (⟨i.1 + 1, by omega⟩ : Fin L') ∈ (shrinkRow _hL Q).whiteRemoved := by simp [shrinkRow]

private lemma shrinkRow_empty {L' L : ℕ} (_hL : L' + 1 = L) :
    shrinkRow _hL (RowPyramidPartition.empty L) = RowPyramidPartition.empty L' := by
  ext x
  · simp [mem_shrinkRow_white]
  · simp [mem_shrinkRow_black, mem_shrinkRow_white]

private lemma shrinkRow_ofInterval {L' L l r : ℕ} (_hL : L' + 1 = L) (hlr : l + 1 < r)
    (hrL : r ≤ L) :
    shrinkRow _hL (RowPyramidPartition.ofInterval L l r (by omega) hrL) =
      RowPyramidPartition.ofInterval L' l (r - 1) (by omega) (by omega) := by
  ext x
  · simp [mem_shrinkRow_white, RowPyramidPartition.mem_ofInterval_whiteRemoved]; omega
  · simp [mem_shrinkRow_black, mem_shrinkRow_white,
      RowPyramidPartition.mem_ofInterval_blackRemoved]; omega

private def conifoldStepRow {k : ℕ} (P : AztecPyramidPartition k)
    (r : AztecRowIndex (k + 1)) : RowPyramidPartition (k + 1 - r.1.1) :=
  if h : r.1.1 < k then stepRow (by dsimp; omega) (P.rowRestriction ⟨⟨r.1.1, h⟩, r.2⟩)
  else RowPyramidPartition.empty (k + 1 - r.1.1)

private lemma conifoldStepRow_inter {k : ℕ} (P : AztecPyramidPartition k) :
    AztecPyramidPartition.IsInterRowStable (conifoldStepRow P) := by
  rw [AztecPyramidPartition.isInterRowStable_iff]; intro h j i hi
  have hk1 : h.1 + 1 < k := by
    by_contra hnot
    simp only [conifoldStepRow, hnot, ↓reduceDIte, RowPyramidPartition.empty_whiteRemoved,
      Finset.notMem_empty] at hi
  have hk0 : h.1 < k := by omega
  dsimp only [conifoldStepRow] at hi ⊢
  simp only [hk1, hk0, ↓reduceDIte] at hi ⊢
  rw [mem_stepRow_white] at hi
  simp only [mem_stepRow_black, mem_stepRow_white]
  have hinter := (AztecPyramidPartition.isInterRowStable_iff P.rowRestriction).mp
    P.isInterRowStable_rowRestriction ⟨h.1, by omega⟩ j
  have hstep : ∀ j₀ : Fin (h.1 + 1),
      (∀ x : Fin (k - (h.1 + 1)),
        x ∈ (P.rowRestriction ⟨⟨h.1 + 1, hk1⟩, j⟩).whiteRemoved →
        (⟨x.1, by omega⟩ : Fin (k - h.1 - 1)) ∈
          (P.rowRestriction ⟨⟨h.1, hk0⟩, j₀⟩).blackRemoved) →
      let R := P.rowRestriction ⟨⟨h.1, hk0⟩, j₀⟩
      (hasWhite R i.1 = true ∨ 1 ≤ i.1 ∧ hasWhite R (i.1 - 1) = true) ∧
      (hasWhite R (i.1 + 1) = true ∨ 1 ≤ i.1 + 1 ∧ hasWhite R (i.1 + 1 - 1) = true) := by
    intro j₀ himpl R
    rcases hi with hi0 | ⟨hi1, hi0⟩
    · have hx : i.1 < k - (h.1 + 1) := by
        by_contra hnot
        rw [hasWhite_of_le _ (Nat.not_lt.mp hnot)] at hi0; exact absurd hi0 (by decide)
      have hb := R.is_stable _ (himpl ⟨i.1, hx⟩ ((hasWhite_of_lt _ hx).mp hi0))
      exact ⟨Or.inl ((hasWhite_of_lt _ _).mpr hb.1), Or.inl ((hasWhite_of_lt _ _).mpr hb.2)⟩
    · have hx : i.1 - 1 < k - (h.1 + 1) := by
        by_contra hnot
        rw [hasWhite_of_le _ (Nat.not_lt.mp hnot)] at hi0; exact absurd hi0 (by decide)
      have hb := R.is_stable _ (himpl ⟨i.1 - 1, hx⟩ ((hasWhite_of_lt _ hx).mp hi0))
      have hmid : hasWhite R i.1 = true := by
        rw [hasWhite_of_lt _ (by dsimp [R]; omega)]; convert hb.2 using 2; dsimp [R]; omega
      exact ⟨Or.inl hmid, Or.inr ⟨Nat.le_add_left _ _, by simpa using hmid⟩⟩
  exact ⟨fun hj1 ↦ hstep ⟨j.1 - 1, by have := j.2; omega⟩ fun x hx ↦ (hinter x hx).1 hj1,
    fun hj2 ↦ hstep ⟨j.1, by omega⟩ fun x hx ↦ (hinter x hx).2 hj2⟩

/-- Explicit row-extension step map `AD_k → AD_{k+1}`. -/
def conifoldStep {k : ℕ} (P : AztecPyramidPartition k) : AztecPyramidPartition (k + 1) :=
  AztecPyramidPartition.ofRowPartitions (conifoldStepRow P) (conifoldStepRow_inter P)

private lemma rowRestriction_conifoldStep_of_lt {k : ℕ} (P : AztecPyramidPartition k)
    {r : AztecRowIndex (k + 1)} (hr : r.1.1 < k) :
    (conifoldStep P).rowRestriction r =
      stepRow (by dsimp; omega) (P.rowRestriction ⟨⟨r.1.1, hr⟩, r.2⟩) := by
  simp only [conifoldStep, AztecPyramidPartition.rowRestriction_ofRowPartitions, conifoldStepRow,
    hr, ↓reduceDIte]

@[simp, grind =] theorem rowRestriction_conifoldStep_of_eq {k : ℕ} (P : AztecPyramidPartition k)
    {r : AztecRowIndex (k + 1)} (hr : r.1.1 = k) :
    (conifoldStep P).rowRestriction r = RowPyramidPartition.empty (k + 1 - r.1.1) := by
  have hnot : ¬ r.1.1 < k := by omega
  simp only [conifoldStep, AztecPyramidPartition.rowRestriction_ofRowPartitions, conifoldStepRow,
    hnot, ↓reduceDIte]

/-- On any row `r` with `r.1.1 < k` where `P` restricts to an interval `[l, r')`, `conifoldStep P`
restricts to `[l, r' + 1)`. -/
theorem rowRestriction_conifoldStep_ofInterval {k : ℕ} (P : AztecPyramidPartition k)
    {r : AztecRowIndex (k + 1)} (hr : r.1.1 < k) {l r' : ℕ} (hlr : l < r')
    (hrL : r' ≤ k - r.1.1)
    (hInt : P.rowRestriction ⟨⟨r.1.1, hr⟩, r.2⟩ =
      RowPyramidPartition.ofInterval (k - r.1.1) l r' hlr hrL) :
    (conifoldStep P).rowRestriction r =
      RowPyramidPartition.ofInterval (k + 1 - r.1.1) l (r' + 1) (by omega) (by omega) := by
  rw [rowRestriction_conifoldStep_of_lt P hr, hInt, stepRow_ofInterval _ hlr hrL]

/-- `conifoldStep P` preserves simplicity. -/
theorem conifoldStep_isSimple {k : ℕ} {P : AztecPyramidPartition k}
    (hs : P.IsSimple) : (conifoldStep P).IsSimple := by
  rw [AztecPyramidPartition.isSimple_iff]; intro r
  by_cases hr : r.1.1 < k
  · rw [rowRestriction_conifoldStep_of_lt P hr]
    rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
        ((AztecPyramidPartition.isSimple_iff P).mp hs ⟨⟨r.1.1, hr⟩, r.2⟩) with
      h0 | ⟨l, r', hlr, hrL, hInt⟩
    · rw [h0, stepRow_empty]; exact RowPyramidPartition.isSimple_empty _
    · rw [hInt, stepRow_ofInterval _ hlr hrL]
      exact RowPyramidPartition.isSimple_ofInterval _ _ _ _ _
  · rw [rowRestriction_conifoldStep_of_eq P (by have := r.1.2; omega)]
    exact RowPyramidPartition.isSimple_empty _

/-- Every altered row of `conifoldStep P` removes at least 2 white stones when `P` is simple. -/
theorem conifoldStep_hasMinTwoWhiteRemoved {k : ℕ} {P : AztecPyramidPartition k}
    (hs : P.IsSimple) : InfAztecPyramidPartition.HasMinTwoWhiteRemoved (conifoldStep P) := by
  rw [InfAztecPyramidPartition.hasMinTwoWhiteRemoved_iff]; intro r hr
  rw [AztecPyramidPartition.mem_alteredRows_iff] at hr
  have hrk : r.1.1 < k := by
    by_contra hnot; rw [rowRestriction_conifoldStep_of_eq P (by have := r.1.2; omega)] at hr
    exact (RowPyramidPartition.isAltered_iff_ne_empty _).mp hr rfl
  rw [rowRestriction_conifoldStep_of_lt P hrk] at hr ⊢
  rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
      ((AztecPyramidPartition.isSimple_iff P).mp hs ⟨⟨r.1.1, hrk⟩, r.2⟩) with
    h0 | ⟨l, r', hlr, hrL, hInt⟩
  · rw [h0, stepRow_empty] at hr
    exact False.elim ((RowPyramidPartition.isAltered_iff_ne_empty _).mp hr rfl)
  · rw [hInt, stepRow_ofInterval _ hlr hrL, RowPyramidPartition.ofInterval_whiteRemoved_card]
    omega

private def liftRowIdx (k : ℕ) (r : AztecRowIndex k) : AztecRowIndex (k + 1) :=
  ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, r.2⟩

private lemma liftRowIdx_inj (k : ℕ) : Function.Injective (liftRowIdx k) :=
  fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl

/-- Statistic preservation under `conifoldStep`: `alteredRows` shifts canonically,
`height` and `remainingWhiteInAltered` are invariant, and `evenRemoved.card` and
`oddRemoved.card` each increase by `alteredRows.card`. -/
theorem conifoldStep_stats {k : ℕ} {P : AztecPyramidPartition k} (hs : P.IsSimple) :
    (conifoldStep P).alteredRows.card = P.alteredRows.card ∧
      (conifoldStep P).height = P.height ∧
      (conifoldStep P).remainingWhiteInAltered = P.remainingWhiteInAltered ∧
      (conifoldStep P).evenRemoved.card = P.evenRemoved.card + P.alteredRows.card ∧
      (conifoldStep P).oddRemoved.card = P.oddRemoved.card + P.alteredRows.card := by
  have hrow_stat : ∀ r : AztecRowIndex k,
      ((stepRow (by omega : (k - r.1.1) + 1 = k + 1 - r.1.1)
          (P.rowRestriction r)).IsAltered ↔ (P.rowRestriction r).IsAltered) ∧
      ((P.rowRestriction r).IsAltered →
        (stepRow (by omega : (k - r.1.1) + 1 = k + 1 - r.1.1)
          (P.rowRestriction r)).remainingWhite = (P.rowRestriction r).remainingWhite) := by
    intro r
    rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
        ((AztecPyramidPartition.isSimple_iff P).mp hs r) with h0 | ⟨l, r', hlr, hrL, hInt⟩
    · rw [h0, stepRow_empty]; simp [RowPyramidPartition.isAltered_iff]
    · rw [hInt, stepRow_ofInterval _ hlr hrL]
      simp only [RowPyramidPartition.isAltered_ofInterval,
        RowPyramidPartition.ofInterval_remainingWhite, iff_self, true_imp_iff]
      exact ⟨trivial, by omega⟩
  have hA : (conifoldStep P).alteredRows =
      P.alteredRows.map ⟨liftRowIdx k, liftRowIdx_inj k⟩ := by
    ext r; simp only [AztecPyramidPartition.mem_alteredRows_iff, Finset.mem_map,
      Function.Embedding.coeFn_mk, liftRowIdx]
    refine ⟨fun hr ↦ ?_, fun ⟨r', hr', hrr⟩ ↦ ?_⟩
    · rcases r with ⟨⟨h, hh⟩, j⟩
      have hrk : h < k := by
        by_contra hnot
        rw [rowRestriction_conifoldStep_of_eq P (by dsimp; omega)] at hr
        exact (RowPyramidPartition.isAltered_iff_ne_empty _).mp hr rfl
      rw [rowRestriction_conifoldStep_of_lt P hrk] at hr
      exact ⟨⟨⟨h, hrk⟩, j⟩, (hrow_stat _).1.mp hr, rfl⟩
    · subst hrr
      rw [rowRestriction_conifoldStep_of_lt P r'.1.2]
      exact (hrow_stat r').1.mpr hr'
  have hAc : (conifoldStep P).alteredRows.card = P.alteredRows.card := by rw [hA, Finset.card_map]
  have hh : (conifoldStep P).height = P.height := by
    rw [AztecPyramidPartition.height_def, AztecPyramidPartition.height_def, hA, Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hrem : (conifoldStep P).remainingWhiteInAltered = P.remainingWhiteInAltered := by
    rw [AztecPyramidPartition.remainingWhiteInAltered_def,
      AztecPyramidPartition.remainingWhiteInAltered_def, hA, Finset.sum_map]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    change ((conifoldStep P).rowRestriction (liftRowIdx k r')).remainingWhite = _
    rw [rowRestriction_conifoldStep_of_lt P r'.1.2]
    exact (hrow_stat r').2 ((AztecPyramidPartition.mem_alteredRows_iff P r').mp hr')
  have hev : (conifoldStep P).evenRemoved.card = P.evenRemoved.card + P.alteredRows.card := by
    have h1 := (conifoldStep P).remainingWhiteInAltered_add_height_add_evenRemoved_card
    have h2 := P.remainingWhiteInAltered_add_height_add_evenRemoved_card
    rw [hrem, hh, hAc, mul_add, mul_one] at h1; omega
  have hod : (conifoldStep P).oddRemoved.card = P.oddRemoved.card + P.alteredRows.card := by
    have hs1 := (AztecPyramidPartition.evenRemoved_card_eq_add_alteredRows_card_iff P).mpr hs
    have hs2 :=
      (AztecPyramidPartition.evenRemoved_card_eq_add_alteredRows_card_iff (conifoldStep P)).mpr
        (conifoldStep_isSimple hs)
    omega
  exact ⟨hAc, hh, hrem, hev, hod⟩

private def conifoldStepBackRow {k : ℕ} (Q : AztecPyramidPartition (k + 1))
    (r : AztecRowIndex k) : RowPyramidPartition (k - r.1.1) :=
  shrinkRow (by dsimp; have := r.1.2; omega)
    (Q.rowRestriction ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, r.2⟩)

private lemma conifoldStepBackRow_inter {k : ℕ} (Q : AztecPyramidPartition (k + 1)) :
    AztecPyramidPartition.IsInterRowStable (conifoldStepBackRow Q) := by
  rw [AztecPyramidPartition.isInterRowStable_iff]; intro h j i hi
  dsimp only [conifoldStepBackRow] at hi ⊢
  rw [mem_shrinkRow_white] at hi; simp only [mem_shrinkRow_black, mem_shrinkRow_white]
  have hinter := (AztecPyramidPartition.isInterRowStable_iff Q.rowRestriction).mp
    Q.isInterRowStable_rowRestriction ⟨h.1, by omega⟩ j
  have hstep : ∀ j₀ : Fin (h.1 + 1),
      (∀ x : Fin (k + 1 - (h.1 + 1)),
        x ∈ (Q.rowRestriction ⟨⟨h.1 + 1, by omega⟩, j⟩).whiteRemoved →
        (⟨x.1, by omega⟩ : Fin (k + 1 - h.1 - 1)) ∈
          (Q.rowRestriction ⟨⟨h.1, by omega⟩, j₀⟩).blackRemoved) →
      let R := Q.rowRestriction ⟨⟨h.1, by omega⟩, j₀⟩
      ((⟨i.1, by omega⟩ : Fin (k + 1 - h.1)) ∈ R.whiteRemoved ∧
        (⟨i.1 + 1, by omega⟩ : Fin (k + 1 - h.1)) ∈ R.whiteRemoved) ∧
      ((⟨i.1 + 1, by omega⟩ : Fin (k + 1 - h.1)) ∈ R.whiteRemoved ∧
        (⟨i.1 + 2, by omega⟩ : Fin (k + 1 - h.1)) ∈ R.whiteRemoved) := by
    intro j₀ himpl R
    have hb0 := R.is_stable _ (himpl ⟨i.1, by omega⟩ hi.1)
    have hb1 := R.is_stable _ (himpl ⟨i.1 + 1, by omega⟩ hi.2)
    exact ⟨⟨hb0.1, hb0.2⟩, ⟨hb1.1, hb1.2⟩⟩
  exact ⟨fun hj1 ↦ hstep ⟨j.1 - 1, by have := j.2; omega⟩ fun x hx ↦ (hinter x hx).1 hj1,
    fun hj2 ↦ hstep ⟨j.1, by omega⟩ fun x hx ↦ (hinter x hx).2 hj2⟩

private def conifoldStepBack {k : ℕ} (Q : AztecPyramidPartition (k + 1)) :
    AztecPyramidPartition k :=
  AztecPyramidPartition.ofRowPartitions (conifoldStepBackRow Q) (conifoldStepBackRow_inter Q)

private lemma conifoldStepBack_step {k : ℕ} {P : AztecPyramidPartition k} (hs : P.IsSimple) :
    conifoldStepBack (conifoldStep P) = P := by
  refine AztecPyramidPartition.ext_rowRestriction fun ⟨⟨h, hh⟩, j⟩ ↦ ?_
  rw [conifoldStepBack, AztecPyramidPartition.rowRestriction_ofRowPartitions, conifoldStepBackRow,
    rowRestriction_conifoldStep_of_lt P hh]
  rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
      ((AztecPyramidPartition.isSimple_iff P).mp hs ⟨⟨h, hh⟩, j⟩) with
    h0 | ⟨l, r', hlr, hrL, hInt⟩
  · rw [h0, stepRow_empty, shrinkRow_empty]
  · have h1 : l + 1 < r' + 1 := by omega
    have h2 : r' + 1 ≤ k + 1 - h := by dsimp at hrL; omega
    rw [hInt, stepRow_ofInterval _ hlr hrL,
      shrinkRow_ofInterval (L' := k - h) (by omega) h1 h2]
    simp

private lemma step_conifoldStepBack {k : ℕ} {Q : AztecPyramidPartition (k + 1)} (hs : Q.IsSimple)
    (hm : InfAztecPyramidPartition.HasMinTwoWhiteRemoved Q)
    (hbot : ∀ r ∈ Q.alteredRows, r.1.1 < k) :
    conifoldStep (conifoldStepBack Q) = Q := by
  refine AztecPyramidPartition.ext_rowRestriction fun ⟨⟨h, hh⟩, j⟩ ↦ ?_
  by_cases hrk : h < k
  · rw [rowRestriction_conifoldStep_of_lt _ hrk, conifoldStepBack,
      AztecPyramidPartition.rowRestriction_ofRowPartitions, conifoldStepBackRow]
    rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
        ((AztecPyramidPartition.isSimple_iff Q).mp hs ⟨⟨h, hh⟩, j⟩) with
      h0 | ⟨l, r₀, hlr, hrL, hInt⟩
    · rw [h0, shrinkRow_empty, stepRow_empty]
    · have ha' : (⟨⟨h, hh⟩, j⟩ : AztecRowIndex (k + 1)) ∈ Q.alteredRows :=
        (AztecPyramidPartition.mem_alteredRows_iff Q _).mpr
          (by rw [hInt]; exact RowPyramidPartition.isAltered_ofInterval _ _ _ _ _)
      have h2 := InfAztecPyramidPartition.hasMinTwoWhiteRemoved_mp hm ha'
      rw [hInt, RowPyramidPartition.ofInterval_whiteRemoved_card] at h2
      have h1 : l + 1 < r₀ := by omega
      have h1' : l < r₀ - 1 := by omega
      have hrL' : r₀ - 1 ≤ k - h := by dsimp at hrL; omega
      rw [hInt, shrinkRow_ofInterval (L' := k - h) (by dsimp; omega) h1 hrL,
        stepRow_ofInterval (L' := k + 1 - h) (by omega) h1' hrL']
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ r₀)]
  · rw [rowRestriction_conifoldStep_of_eq _ (by dsimp; omega)]
    have hna : (⟨⟨h, hh⟩, j⟩ : AztecRowIndex (k + 1)) ∉ Q.alteredRows :=
      fun ha ↦ absurd (hbot _ ha) (by dsimp; omega)
    rw [AztecPyramidPartition.mem_alteredRows_iff, RowPyramidPartition.isAltered_iff_ne_empty,
      not_not] at hna
    exact hna.symm

private lemma alteredRows_fst_lt_of_transform {k : ℕ} {d : Fin 2 →₀ ℕ} (hk : d 1 + 2 ≤ k)
    {Q : AztecPyramidPartition (k + 1)}
    (hQ : transformExp (oddCMatrix (k + 1))
      (Finsupp.single 0 Q.evenRemoved.card + Finsupp.single 1 Q.oddRemoved.card) =
      Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ)) :
    ∀ r ∈ Q.alteredRows, r.1.1 < k := fun r hr ↦ by
  rcases (transformExp_oddCMatrix_aztec_eq_iff_of_le (by omega) Q).mp hQ with ⟨_, _, _, hd1⟩
  have hh := altered_fst_le_height hr; omega

private lemma conifoldStepBack_preserves {k : ℕ} {d : Fin 2 →₀ ℕ} (hk : d 1 + 2 ≤ k)
    {Q : AztecPyramidPartition (k + 1)}
    (hQ : transformExp (oddCMatrix (k + 1))
      (Finsupp.single 0 Q.evenRemoved.card + Finsupp.single 1 Q.oddRemoved.card) =
      Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ)) :
    transformExp (oddCMatrix k) (Finsupp.single 0 (conifoldStepBack Q).evenRemoved.card +
        Finsupp.single 1 (conifoldStepBack Q).oddRemoved.card) =
      Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ) := by
  rcases (transformExp_oddCMatrix_aztec_eq_iff_of_le (by omega) Q).mp hQ with
    ⟨hs, hm, hd0, hd1⟩
  have hbot := alteredRows_fst_lt_of_transform hk hQ
  have hsP : (conifoldStepBack Q).IsSimple := by
    rw [AztecPyramidPartition.isSimple_iff]; intro r
    rw [conifoldStepBack, AztecPyramidPartition.rowRestriction_ofRowPartitions, conifoldStepBackRow]
    let r' : AztecRowIndex (k + 1) := ⟨⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩, r.2⟩
    rcases RowPyramidPartition.eq_empty_or_exists_ofInterval_of_isSimple
        ((AztecPyramidPartition.isSimple_iff Q).mp hs r') with
      h0 | ⟨l, r₀, hlr, hrL, hInt⟩
    · rw [h0, shrinkRow_empty]; exact RowPyramidPartition.isSimple_empty _
    · have ha' : r' ∈ Q.alteredRows :=
        (AztecPyramidPartition.mem_alteredRows_iff Q _).mpr
          (by rw [hInt]; exact RowPyramidPartition.isAltered_ofInterval _ _ _ _ _)
      have h2 := InfAztecPyramidPartition.hasMinTwoWhiteRemoved_mp hm ha'
      rw [hInt, RowPyramidPartition.ofInterval_whiteRemoved_card] at h2
      have h1 : l + 1 < r₀ := by omega
      rw [hInt, shrinkRow_ofInterval _ h1 hrL]
      exact RowPyramidPartition.isSimple_ofInterval _ _ _ _ _
  have hst := conifoldStep_stats hsP
  rw [step_conifoldStepBack hs hm hbot] at hst
  exact (transformExp_oddCMatrix_aztec_eq_iff_of_le hk _).mpr
    ⟨hsP, hasMinTwoWhiteRemoved_of_rem_add_height (by omega), by omega, by omega⟩

/-- Explicit step bijection between partitions of `AD_k` and `AD_{k+1}` contributing to a
stabilized monomial `y₀^{d 0} y₁^{d 1}` (`d 1 + 2 ≤ k`). -/
def conifoldStepFiberEquiv {k : ℕ} (d : Fin 2 →₀ ℕ) (hk : d 1 + 2 ≤ k) :
    { P : AztecPyramidPartition k // transformExp (oddCMatrix k)
        (Finsupp.single 0 P.evenRemoved.card + Finsupp.single 1 P.oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ) } ≃
      { Q : AztecPyramidPartition (k + 1) // transformExp (oddCMatrix (k + 1))
        (Finsupp.single 0 Q.evenRemoved.card + Finsupp.single 1 Q.oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm fun i ↦ (d i : ℤ) } where
  toFun P := ⟨conifoldStep P.1, by
    rcases (transformExp_oddCMatrix_aztec_eq_iff_of_le hk P.1).mp P.2 with ⟨hs, _, hd0, hd1⟩
    have hst := conifoldStep_stats hs
    exact (transformExp_oddCMatrix_aztec_eq_iff_of_le (by omega) (conifoldStep P.1)).mpr
      ⟨conifoldStep_isSimple hs, conifoldStep_hasMinTwoWhiteRemoved hs, by omega, by omega⟩⟩
  invFun Q := ⟨conifoldStepBack Q.1, conifoldStepBack_preserves hk Q.2⟩
  left_inv P := Subtype.ext (conifoldStepBack_step
    ((transformExp_oddCMatrix_aztec_eq_iff_of_le hk P.1).mp P.2).1)
  right_inv Q := by
    rcases (transformExp_oddCMatrix_aztec_eq_iff_of_le (by omega) Q.1).mp Q.2 with
      ⟨hs, hm, _, _⟩
    exact Subtype.ext (step_conifoldStepBack hs hm (alteredRows_fst_lt_of_transform hk Q.2))

/-- Simple partition of `AD_3` with weight `y₀^3 y₁` and an altered row removing only one
white stone. -/
def exampleConifold49 : AztecPyramidPartition 3 :=
  ofTwoRowInterval 3 3 2 (by omega) le_rfl (by omega) (by omega)

private lemma exampleConifold49_eq :
    exampleConifold49 = ofTwoRowInterval 3 3 2 (by omega) le_rfl (by omega) (by omega) := by rfl

theorem exampleConifold49_properties :
    exampleConifold49.IsSimple ∧ exampleConifold49.evenRemoved.card = 3 ∧
      exampleConifold49.oddRemoved.card = 1 ∧ exampleConifold49.alteredRows.card = 2 ∧
      ¬ InfAztecPyramidPartition.HasMinTwoWhiteRemoved exampleConifold49 ∧
      transformExp (oddCMatrix 3)
        (Finsupp.single 0 exampleConifold49.evenRemoved.card +
          Finsupp.single 1 exampleConifold49.oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm ![5, 3] := by
  have h := ofTwoRowInterval_stats 3 3 2 (by omega) le_rfl (by omega) (by omega)
  simp_rw [← exampleConifold49_eq] at h
  rcases h with ⟨hs, hal, halc, hev, hod⟩
  have hnot : ¬ InfAztecPyramidPartition.HasMinTwoWhiteRemoved exampleConifold49 := fun hm ↦ by
    have h2 := InfAztecPyramidPartition.hasMinTwoWhiteRemoved_mp hm
      (by rw [hal]; simp : (⟨⟨1, by omega⟩, ⟨1, Nat.lt_succ_self 1⟩⟩ : AztecRowIndex 3) ∈
        exampleConifold49.alteredRows)
    rw [exampleConifold49_eq] at h2
    simp [ofTwoRowInterval, twoRowInterval, RowPyramidPartition.ofInterval_whiteRemoved_card] at h2
  have hexp : transformExp (oddCMatrix 3)
      (Finsupp.single 0 exampleConifold49.evenRemoved.card +
        Finsupp.single 1 exampleConifold49.oddRemoved.card) =
      Finsupp.equivFunOnFinite.symm ![5, 3] := by
    rw [hev, hod]; ext i; fin_cases i <;> simp [transformExp_apply, Fin.sum_univ_two]
  exact ⟨hs, by simpa using hev, by simpa using hod, halc, hnot, hexp⟩

/-- Image `conifoldStep exampleConifold49` in `AD_4`: row intervals, weight `y₀^5 y₁^3`,
`HasMinTwoWhiteRemoved`, and preserved transformed exponent `(5, 3)`. -/
theorem conifoldStep_exampleConifold49 :
    (conifoldStep exampleConifold49).rowRestriction ⟨⟨0, by omega⟩, 0⟩ =
        RowPyramidPartition.ofInterval 4 1 4 (by omega) (by omega) ∧
      (conifoldStep exampleConifold49).rowRestriction
          ⟨⟨1, by omega⟩, ⟨1, Nat.lt_succ_self 1⟩⟩ =
        RowPyramidPartition.ofInterval 3 1 3 (by omega) (by omega) ∧
      (conifoldStep exampleConifold49).evenRemoved.card = 5 ∧
      (conifoldStep exampleConifold49).oddRemoved.card = 3 ∧
      InfAztecPyramidPartition.HasMinTwoWhiteRemoved (conifoldStep exampleConifold49) ∧
      transformExp (oddCMatrix 4)
        (Finsupp.single 0 (conifoldStep exampleConifold49).evenRemoved.card +
          Finsupp.single 1 (conifoldStep exampleConifold49).oddRemoved.card) =
        Finsupp.equivFunOnFinite.symm ![5, 3] := by
  have hs := exampleConifold49_properties.1
  have hst := conifoldStep_stats hs
  have hev : (conifoldStep exampleConifold49).evenRemoved.card = 5 := by
    rw [hst.2.2.2.1, exampleConifold49_properties.2.1, exampleConifold49_properties.2.2.2.1]
  have hod : (conifoldStep exampleConifold49).oddRemoved.card = 3 := by
    rw [hst.2.2.2.2, exampleConifold49_properties.2.2.1, exampleConifold49_properties.2.2.2.1]
  refine ⟨?_, ?_, hev, hod, conifoldStep_hasMinTwoWhiteRemoved hs, ?_⟩
  · exact rowRestriction_conifoldStep_ofInterval exampleConifold49 (by dsimp; omega) (by omega)
      (by dsimp; omega) (by rw [exampleConifold49_eq]; simp [ofTwoRowInterval, twoRowInterval])
  · exact rowRestriction_conifoldStep_ofInterval exampleConifold49 (by dsimp; omega) (by omega)
      (by dsimp; omega) (by rw [exampleConifold49_eq]; simp [ofTwoRowInterval, twoRowInterval])
  · rw [hev, hod]; ext i; fin_cases i <;> simp [transformExp_apply, Fin.sum_univ_two]

end Papers.arxiv_1810_03699

end
