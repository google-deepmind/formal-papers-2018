module

public import PaperLib.Combinatorics.GraphMinor.TreewidthDegeneracy
public import Papers.arxiv_1810_13300.DegreeAndMethod

import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Clique/Independence Polynomials, Degeneracy, Treewidth, and Applications

Formalization of Section 5 and the corresponding application bullets from Section 1 of
Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
Discrete Mathematics & Theoretical Computer Science 21(1) (2019), arXiv:1810.13300
(`DP3polFinal.tex`; source distributed under CC0 1.0,
`https://creativecommons.org/publicdomain/zero/1.0/`).

## Main declarations

- **Clique and independence polynomials (`Section 5.1` and `Section 1`)**:
  - `cliqueClass`, `indepClass`, `isGraphClass_cliqueClass`,
    `isHereditaryGraphClass_cliqueClass`, `isGraphClass_indepClass`,
    `isHereditaryGraphClass_indepClass`, `graphComplClass_cliqueClass`,
    `graphComplClass_indepClass`
  - `cliquePoly`, `cliquePoly_coeff`, `cliquePoly_coeff_zero`,
    `cliquePoly_ne_zero`, `cliquePoly_eq_one_add_sum`,
    `cliquePoly_natDegree_eq_cliqueNum`, `isGraphPolynomial_cliquePoly`
  - `indepPoly`, `indepPoly_eq_cliquePoly_compl`,
    `indepPoly_coeff`, `indepPoly_coeff_zero`,
    `indepPoly_ne_zero`, `indepPoly_eq_one_add_sum`,
    `indepPoly_natDegree_eq_indepNum`, `isGraphPolynomial_indepPoly`
  - `isCliqueFunc_cliqueClass`, `isIndepFunc_indepClass`,
    `theorem_indep_weaklyDistinguishing`,
    `theorem_clique_weaklyDistinguishing`, `theorem_clique_ind`,
    `theorem_indep_almostAll`, `theorem_indep_almostAllUnlabeled`,
    `theorem_clique_almostAll`, `theorem_clique_almostAllUnlabeled`,
    `theorem_clique_ind_almostAll`,
    `theorem_clique_ind_almostAllUnlabeled`
  - Concrete witnesses: `cliquePoly_completeGraph_fin_three`,
    `indepPoly_completeGraph_fin_three`, `cliquePoly_cycleGraph_four`,
    `indepPoly_cycleGraph_four`
- **Degeneracy, treewidth, and generating functions (`Section 5.2`)**:
  - `proposition_10`, `proposition_10_isDegenerate`
  - `lemma_11`, `lemma_11_ncard`
  - `proposition_12`, `proposition_12_isDegenerate`
  - `prop_degenerate_indep`, `prop_degenerate_indep_le_indepNum`
  - `degenerateClass`, `isGraphClass_degenerateClass`,
    `isHereditaryGraphClass_degenerateClass`,
    `isIndepFunc_of_forall_isSubgraphDegenerate`,
    `cor_degenerate_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_degenerateClass`
  - `treewidthClass`, `isGraphClass_treewidthClass`,
    `isHereditaryGraphClass_treewidthClass`,
    `isIndepFunc_of_forall_hasTreewidthLe`,
    `cor_treewidth_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_treewidthClass`
- **Bounded degree, planar, `k`-colorable, and repaired $\mathcal{C}$-colorable classes
  (`Section 1`)**:
  - `boundedDegreeClass`, `boundedDegreeClass_iff_maxDegree_le`,
    `isGraphClass_boundedDegreeClass`,
    `isHereditaryGraphClass_boundedDegreeClass`,
    `isIndepFunc_of_forall_maxDegree_le`,
    `cor_maxDegree_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_boundedDegreeClass`
  - `planarClass`, `isGraphClass_planarClass`,
    `isHereditaryGraphClass_planarClass`,
    `isIndepFunc_of_forall_isTopologicallyPlanar`,
    `cor_planar_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_planarClass`
  - `colorableClass`, `isGraphClass_colorableClass`,
    `isHereditaryGraphClass_colorableClass`,
    `isIndepFunc_of_forall_colorable`,
    `cor_colorable_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_colorableClass`
  - `IsCColorable`, `IsGraphClass.isCColorable`,
    `cColorableClass`, `isGraphClass_cColorableClass`,
    `isHereditaryGraphClass_cColorableClass`,
    `graphComplClass_cColorableClass`,
    `isIndepFunc_cColorableClass_repaired`,
    `isCliqueFunc_cColorableClass_repaired`,
    `cor_cColorable_weaklyDistinguishing`,
    `weaklyDistinguishing_propPoly_cColorableClass`,
    `weaklyDistinguishing_propPoly_cColorableClass_degenerate`

## Source correspondence

Formalizes Section 5 and Section 1 (lines 140–146, 174–193) of `DP3polFinal.tex` (all declarations
in `namespace Papers.arxiv_1810_13300`):
- Section 1 (Theorem 2, lines 140–146) & Section 5.1 (Definitions 5–6 and Theorem 2,
  lines 376–399): `cliqueClass`, `indepClass`, `cliquePoly`, `indepPoly`,
  `theorem_indep_weaklyDistinguishing`, `theorem_clique_weaklyDistinguishing`,
  `theorem_clique_ind`, and concrete witnesses.
- Section 5.2 (Proposition 9.1, lines 411–424): `proposition_10`, `proposition_10_isDegenerate`.
- Section 5.2 (Lemma 10, lines 426–435): `lemma_11`, `lemma_11_ncard`.
- Section 5.2 (Proposition 10.1, lines 437–444): `proposition_12`, `proposition_12_isDegenerate`.
- Section 5.2 (Proposition 10.2, lines 445–460) & Section 1 (lines 177–179):
  `prop_degenerate_indep`, `prop_degenerate_indep_le_indepNum`.
- Section 5.2 (Corollaries 10.1–10.2, lines 461–467): `cor_degenerate_weaklyDistinguishing`,
  `weaklyDistinguishing_propPoly_degenerateClass`, `cor_treewidth_weaklyDistinguishing`,
  `weaklyDistinguishing_propPoly_treewidthClass`.
- Section 1 (Bullets 1–3, lines 180–182): `cor_maxDegree_weaklyDistinguishing`,
  `weaklyDistinguishing_propPoly_boundedDegreeClass`, `cor_planar_weaklyDistinguishing`,
  `weaklyDistinguishing_propPoly_planarClass`, `cor_colorable_weaklyDistinguishing`,
  `weaklyDistinguishing_propPoly_colorableClass`.
- Section 1 (Bullet 4 repaired, lines 183–193): `IsCColorable`, `cColorableClass`,
  `isIndepFunc_cColorableClass_repaired`, `isCliqueFunc_cColorableClass_repaired`,
  `cor_cColorable_weaklyDistinguishing`, `weaklyDistinguishing_propPoly_cColorableClass`.

## Formalization notes

1. In `DP3polFinal.tex` (Section 1, Bullet 4, lines 183–189), it is stated that if a graph
   property $\mathcal{C}$ has an independence (or clique) function $g(n)$, then the class of
   $\mathcal{C}$-colorable graphs with $k$ colors has an independence (or clique) function
   $f(n) = \lceil g(n) / k \rceil$. Without a linear lower bound (or an additional
   concavity/subadditivity hypothesis) on $g$, this claim fails in general (for example, on
   4-vertex `K_4`/`I_4`-based counterexamples with $k = 2$, recorded in
   `Papers.arxiv_1810_13300.Errata`). Under the linear lower bound $g(m) \ge m / a$ for a
   fixed positive integer $a$ (which is already assumed in Theorem 3), any
   $k$-$\mathcal{C}$-colorable graph of order $n$ has a color class of size at least $n / k$,
   yielding an independent set (or clique) of size $\lceil n / (k a) \rceil$
   (`isIndepFunc_cColorableClass_repaired`, `isCliqueFunc_cColorableClass_repaired`) and therefore
   weak distinguishability of the induced-subgraph generating polynomial
   (`cor_cColorable_weaklyDistinguishing`).
-/

public section

namespace Papers.arxiv_1810_13300

open SimpleGraph

/-! ### 1. Clique and Independence Polynomials (`Section 5.1` and `Section 1`) -/

section CliqueAndIndepPolynomials

/-- The graph class $\mathcal{C}$ of complete graphs (cliques). -/
@[expose]
def cliqueClass : GraphClass := fun ⦃_⦄ G ↦ G = ⊤

/-- Definitional unfolding lemma for `cliqueClass`. -/
theorem cliqueClass_def : cliqueClass = fun ⦃_⦄ G ↦ G = ⊤ := rfl

@[simp, grind =]
theorem cliqueClass_apply {V : Type} (G : SimpleGraph V) : cliqueClass G ↔ G = ⊤ := Iff.rfl

/-- The graph class `cliqueClass` of complete graphs is hereditary. -/
theorem isHereditaryGraphClass_cliqueClass : IsHereditaryGraphClass cliqueClass := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ G H e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [cliqueClass_apply] at hG ⊢
    subst hG
    ext u v
    simp only [top_adj, ne_eq]
    exact ⟨H.ne_of_adj, fun huv ↦ by
      simpa [e.apply_symm_apply] using e.map_rel_iff.mpr (show (⊤ : SimpleGraph _).Adj
        (e.symm u) (e.symm v) from fun h ↦ huv (e.symm.injective h))⟩
  · rw [cliqueClass_apply] at hG ⊢
    subst hG
    ext ⟨u, _⟩ ⟨v, _⟩
    simp [Subtype.ext_iff]

/-- The graph class `cliqueClass` of complete graphs is closed under graph isomorphism. -/
theorem isGraphClass_cliqueClass : IsGraphClass cliqueClass :=
  isHereditaryGraphClass_cliqueClass.isGraphClass

/-- The graph class $\mathcal{E}$ of edgeless graphs (independent sets). -/
@[expose]
def indepClass : GraphClass := fun ⦃_⦄ G ↦ G = ⊥

/-- Definitional unfolding lemma for `indepClass`. -/
theorem indepClass_def : indepClass = fun ⦃_⦄ G ↦ G = ⊥ := rfl

@[simp, grind =]
theorem indepClass_apply {V : Type} (G : SimpleGraph V) : indepClass G ↔ G = ⊥ := Iff.rfl

/-- The graph class `indepClass` of edgeless graphs is hereditary. -/
theorem isHereditaryGraphClass_indepClass : IsHereditaryGraphClass indepClass := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ G H e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [indepClass_apply] at hG ⊢
    subst hG
    ext u v
    simp only [bot_adj, iff_false]
    exact fun hadj ↦ absurd (e.symm.map_rel_iff.mpr hadj) (by simp)
  · rw [indepClass_apply] at hG ⊢
    subst hG
    ext ⟨u, _⟩ ⟨v, _⟩
    simp

/-- The graph class `indepClass` of edgeless graphs is closed under graph isomorphism. -/
theorem isGraphClass_indepClass : IsGraphClass indepClass :=
  isHereditaryGraphClass_indepClass.isGraphClass

/-- The complement graph class of complete graphs is the class of edgeless graphs. -/
@[simp]
theorem graphComplClass_cliqueClass : graphComplClass cliqueClass = indepClass := by
  funext V G
  rw [graphComplClass_apply, cliqueClass_apply, indepClass_apply]
  exact propext ⟨fun h ↦ by simpa only [compl_compl, compl_top] using congrArg Compl.compl h,
    fun h ↦ by simp [h]⟩

/-- The complement graph class of edgeless graphs is the class of complete graphs. -/
@[simp]
theorem graphComplClass_indepClass : graphComplClass indepClass = cliqueClass := by
  rw [← graphComplClass_cliqueClass, graphComplClass_graphComplClass]

/-- The **clique polynomial** $\mathrm{Cl}(G; X) = \sum_{A \subseteq V(G) : G[A] = \top} X^{|A|}$
of a finite simple graph `G`. -/
@[expose]
noncomputable def cliquePoly {V : Type} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  propPoly cliqueClass G

/-- Definitional unfolding lemma for `cliquePoly`. -/
theorem cliquePoly_def {V : Type} [Fintype V] (G : SimpleGraph V) :
    cliquePoly G = propPoly cliqueClass G := rfl

/-- The `k`-th coefficient of `cliquePoly G` is the number of `k`-cliques in `G`. -/
theorem cliquePoly_coeff {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (cliquePoly G).coeff k = (Nat.card {A : Finset V // G.IsNClique k A} : ℤ) := by
  rw [cliquePoly_def, propPoly_coeff]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ ?_)
  rw [cliqueClass_apply, induce_eq_top, isNClique_iff, and_comm]

/-- The constant term of `cliquePoly G` is `1` (counting the empty clique). -/
@[simp]
theorem cliquePoly_coeff_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    (cliquePoly G).coeff 0 = 1 := by
  rw [cliquePoly_coeff, @Nat.card_unique _ ⟨⟨∅, isNClique_zero.mpr rfl⟩⟩
    ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦
      Subtype.ext ((isNClique_zero.mp hA).trans (isNClique_zero.mp hB).symm)⟩,
    Int.natCast_one]

/-- The clique polynomial of any finite simple graph is nonzero. -/
theorem cliquePoly_ne_zero {V : Type} [Fintype V] (G : SimpleGraph V) : cliquePoly G ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h0
  simp at h1

/-- Expansion $\mathrm{Cl}(G; X) = 1 + \sum_{i = 1}^{|V|} c_i(G) X^i$. -/
theorem cliquePoly_eq_one_add_sum {V : Type} [Fintype V] (G : SimpleGraph V) :
    cliquePoly G =
      1 + ∑ i ∈ Finset.Icc 1 (Fintype.card V),
        Polynomial.C ((cliquePoly G).coeff i) * Polynomial.X ^ i := by
  have hdeg : (cliquePoly G).natDegree < Fintype.card V + 1 :=
    Nat.lt_succ_of_le (propPoly_natDegree_le cliqueClass G)
  have hsum := (cliquePoly G).as_sum_range_C_mul_X_pow' hdeg
  have hIco : Finset.Ico 1 (Fintype.card V + 1) = Finset.Icc 1 (Fintype.card V) := by
    ext x
    simp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), hIco] at hsum
  simpa [cliquePoly_coeff_zero] using hsum

/-- The degree of `cliquePoly G` equals the clique number `G.cliqueNum`. -/
theorem cliquePoly_natDegree_eq_cliqueNum {V : Type} [Fintype V] (G : SimpleGraph V) :
    (cliquePoly G).natDegree = G.cliqueNum := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [cliquePoly_coeff]
    have hempty : IsEmpty {A : Finset V // G.IsNClique k A} := ⟨fun ⟨A, hA⟩ ↦ by
      have hle : A.card ≤ G.cliqueNum := hA.isClique.card_le_cliqueNum
      rw [hA.card_eq] at hle
      omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Int.natCast_zero]
  · rw [cliquePoly_coeff]
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hpos : 0 < Nat.card {A : Finset V // G.IsNClique G.cliqueNum A} :=
      Nat.card_pos_iff.mpr ⟨⟨s, hs⟩, Subtype.finite⟩
    exact Int.natCast_ne_zero.mpr hpos.ne'

/-- The clique polynomial is a graph polynomial on `SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_cliquePoly :
    IsGraphPolynomial (fun {n} ↦ cliquePoly (V := Fin n)) :=
  fun ⟨e⟩ ↦ propPoly_congr isGraphClass_cliqueClass e

/-- The **independence polynomial**
$\mathrm{Ind}(G; X) = \sum_{A \subseteq V(G) : G[A] = \bot} X^{|A|}$ of a finite
simple graph `G`. -/
@[expose]
noncomputable def indepPoly {V : Type} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  propPoly indepClass G

/-- Definitional unfolding lemma for `indepPoly`. -/
theorem indepPoly_def {V : Type} [Fintype V] (G : SimpleGraph V) :
    indepPoly G = propPoly indepClass G := rfl

/-- The independence polynomial of `G` equals the clique polynomial of its complement `Gᶜ`. -/
theorem indepPoly_eq_cliquePoly_compl {V : Type} [Fintype V] (G : SimpleGraph V) :
    indepPoly G = cliquePoly Gᶜ := by
  rw [indepPoly_def, cliquePoly_def, ← graphComplClass_cliqueClass, propPoly_compl]

/-- The `k`-th coefficient of `indepPoly G` is the number of `k`-element independent sets in `G`. -/
theorem indepPoly_coeff {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (indepPoly G).coeff k = (Nat.card {A : Finset V // G.IsNIndepSet k A} : ℤ) := by
  rw [indepPoly_eq_cliquePoly_compl, cliquePoly_coeff]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isNClique_compl G)

/-- The constant term of `indepPoly G` is `1` (counting the empty independent set). -/
@[simp]
theorem indepPoly_coeff_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).coeff 0 = 1 := by
  rw [indepPoly_eq_cliquePoly_compl, cliquePoly_coeff_zero]

/-- The independence polynomial of any finite simple graph is nonzero. -/
theorem indepPoly_ne_zero {V : Type} [Fintype V] (G : SimpleGraph V) : indepPoly G ≠ 0 := by
  rw [indepPoly_eq_cliquePoly_compl]
  exact cliquePoly_ne_zero Gᶜ

/-- Expansion $\mathrm{Ind}(G; X) = 1 + \sum_{i = 1}^{|V|} s_i(G) X^i$. -/
theorem indepPoly_eq_one_add_sum {V : Type} [Fintype V] (G : SimpleGraph V) :
    indepPoly G =
      1 + ∑ i ∈ Finset.Icc 1 (Fintype.card V),
        Polynomial.C ((indepPoly G).coeff i) * Polynomial.X ^ i := by
  have h := cliquePoly_eq_one_add_sum Gᶜ
  rwa [← indepPoly_eq_cliquePoly_compl] at h

/-- The degree of `indepPoly G` equals the independence number `G.indepNum`. -/
theorem indepPoly_natDegree_eq_indepNum {V : Type} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).natDegree = G.indepNum := by
  rw [indepPoly_eq_cliquePoly_compl, cliquePoly_natDegree_eq_cliqueNum, cliqueNum_compl]

/-- The independence polynomial is a graph polynomial on `SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_indepPoly :
    IsGraphPolynomial (fun {n} ↦ indepPoly (V := Fin n)) :=
  fun ⟨e⟩ ↦ propPoly_congr isGraphClass_indepClass e

/-- The identity function `id` is a clique function for `cliqueClass`. -/
theorem isCliqueFunc_cliqueClass : IsCliqueFunc cliqueClass id := by
  rw [isCliqueFunc_iff]
  intro V _ G hG
  rw [cliqueClass_apply] at hG
  subst hG
  exact ⟨Finset.univ, by simp [isClique_iff], by simp⟩

/-- The identity function `id` is an independence function for `indepClass`. -/
theorem isIndepFunc_indepClass : IsIndepFunc indepClass id := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  rw [indepClass_apply] at hG
  subst hG
  exact ⟨Finset.univ, fun _ _ _ _ _ ↦ by simp, by simp⟩

/-- The independence polynomial is weakly distinguishing. -/
theorem theorem_indep_weaklyDistinguishing :
    WeaklyDistinguishing (fun {n} ↦ indepPoly (V := Fin n)) := by
  change WeaklyDistinguishing (fun {n} ↦ propPoly indepClass (V := Fin n))
  refine theorem_classes isGraphClass_indepClass (Or.inl isIndepFunc_indepClass)
    (a := 1) one_pos fun n ↦ by simp

/-- The clique polynomial is weakly distinguishing. -/
theorem theorem_clique_weaklyDistinguishing :
    WeaklyDistinguishing (fun {n} ↦ cliquePoly (V := Fin n)) := by
  change WeaklyDistinguishing (fun {n} ↦ propPoly cliqueClass (V := Fin n))
  refine theorem_classes isGraphClass_cliqueClass (Or.inr isCliqueFunc_cliqueClass)
    (a := 1) one_pos fun n ↦ by simp

/-- Both the independence polynomial and the clique polynomial are weakly distinguishing. -/
theorem theorem_clique_ind :
    WeaklyDistinguishing (fun {n} ↦ indepPoly (V := Fin n)) ∧
      WeaklyDistinguishing (fun {n} ↦ cliquePoly (V := Fin n)) :=
  ⟨theorem_indep_weaklyDistinguishing, theorem_clique_weaklyDistinguishing⟩

/-- Almost all labeled simple graphs have an `indepPoly`-mate. -/
theorem theorem_indep_almostAll :
    AlmostAll (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G H) :=
  (weaklyDistinguishing_iff_almostAll_hasPMate isGraphPolynomial_indepPoly).mp
    theorem_indep_weaklyDistinguishing

/-- Almost all unlabeled simple graphs have an `indepPoly`-mate. -/
theorem theorem_indep_almostAllUnlabeled :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G H)) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate isGraphPolynomial_indepPoly).mp
    theorem_indep_weaklyDistinguishing

/-- Almost all labeled simple graphs have a `cliquePoly`-mate. -/
theorem theorem_clique_almostAll :
    AlmostAll (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G H) :=
  (weaklyDistinguishing_iff_almostAll_hasPMate isGraphPolynomial_cliquePoly).mp
    theorem_clique_weaklyDistinguishing

/-- Almost all unlabeled simple graphs have a `cliquePoly`-mate. -/
theorem theorem_clique_almostAllUnlabeled :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G H)) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate isGraphPolynomial_cliquePoly).mp
    theorem_clique_weaklyDistinguishing

/-- Almost all labeled simple graphs have both an `indepPoly`-mate and a `cliquePoly`-mate. -/
theorem theorem_clique_ind_almostAll :
    AlmostAll (fun G ↦
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G H) ∧
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G H)) :=
  almostAll_inter theorem_indep_almostAll theorem_clique_almostAll

/-- Almost all unlabeled simple graphs have both an `indepPoly`-mate and a `cliquePoly`-mate. -/
theorem theorem_clique_ind_almostAllUnlabeled :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G H) ∧
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G H))) := by
  have hIso : ∀ {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}, G₁ ≃g G₂ →
      (((∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G₁ H) ∧
        (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G₁ H)) ↔
       ((∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ indepPoly K) G₂ H) ∧
        (∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ cliquePoly K) G₂ H))) := by
    intro n G₁ G₂ e
    have hI := isGraphPolynomial_indepPoly.eq_of_iso e
    have hC := isGraphPolynomial_cliquePoly.eq_of_iso e
    refine and_congr ?_ ?_
    · refine exists₂_congr fun m H ↦ ?_
      simp only [isPMate_iff, hI]
      exact and_congr_right fun _ ↦
        ⟨fun h ⟨f⟩ ↦ h ⟨e.trans f⟩, fun h ⟨f⟩ ↦ h ⟨e.symm.trans f⟩⟩
    · refine exists₂_congr fun m H ↦ ?_
      simp only [isPMate_iff, hC]
      exact and_congr_right fun _ ↦
        ⟨fun h ⟨f⟩ ↦ h ⟨e.trans f⟩, fun h ⟨f⟩ ↦ h ⟨e.symm.trans f⟩⟩
  exact almostAllUnlabeled_of_almostAll hIso theorem_clique_ind_almostAll

private lemma card_nClique_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nat.card {A : Finset V // G.IsNClique k A} =
      (Finset.univ.filter (fun A : Finset V ↦ G.IsNClique k A)).card := by
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]

private lemma card_nIndepSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nat.card {A : Finset V // G.IsNIndepSet k A} =
      (Finset.univ.filter (fun A : Finset V ↦ G.IsNIndepSet k A)).card := by
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]

/-- Concrete witness: `cliquePoly (completeGraph (Fin 3)) = 1 + 3 X + 3 X² + X³`. -/
theorem cliquePoly_completeGraph_fin_three :
    cliquePoly (completeGraph (Fin 3)) =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  classical
  rw [cliquePoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cliquePoly_coeff, card_nClique_eq_card_filter]
  have hc1 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNClique 1 A)).card = 3 := by decide
  have hc2 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNClique 2 A)).card = 3 := by decide
  have hc3 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNClique 3 A)).card = 1 := by decide
  rw [hc1, hc2, hc3]
  norm_num
  ring

/-- Concrete witness: `indepPoly (completeGraph (Fin 3)) = 1 + 3 X`. -/
theorem indepPoly_completeGraph_fin_three :
    indepPoly (completeGraph (Fin 3)) = 1 + 3 * Polynomial.X := by
  classical
  rw [indepPoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [indepPoly_coeff, card_nIndepSet_eq_card_filter]
  have hs1 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNIndepSet 1 A)).card = 3 := by decide
  have hs2 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNIndepSet 2 A)).card = 0 := by decide
  have hs3 : (Finset.univ.filter (fun A : Finset (Fin 3) ↦
      (completeGraph (Fin 3)).IsNIndepSet 3 A)).card = 0 := by decide
  rw [hs1, hs2, hs3]
  norm_num

/-- Concrete witness: `cliquePoly (cycleGraph 4) = 1 + 4 X + 4 X²`. -/
theorem cliquePoly_cycleGraph_four :
    cliquePoly (cycleGraph 4) = 1 + 4 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  classical
  rw [cliquePoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cliquePoly_coeff, card_nClique_eq_card_filter]
  have hc1 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNClique 1 A)).card = 4 := by decide
  have hc2 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNClique 2 A)).card = 4 := by decide
  have hc3 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNClique 3 A)).card = 0 := by decide
  have hc4 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNClique 4 A)).card = 0 := by decide
  rw [hc1, hc2, hc3, hc4]
  norm_num
  ring

/-- Concrete witness: `indepPoly (cycleGraph 4) = 1 + 4 X + 2 X²`. -/
theorem indepPoly_cycleGraph_four :
    indepPoly (cycleGraph 4) = 1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  classical
  rw [indepPoly_eq_one_add_sum, Fintype.card_fin]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [indepPoly_coeff, card_nIndepSet_eq_card_filter]
  have hs1 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNIndepSet 1 A)).card = 4 := by decide
  have hs2 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNIndepSet 2 A)).card = 2 := by decide
  have hs3 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNIndepSet 3 A)).card = 0 := by decide
  have hs4 : (Finset.univ.filter (fun A : Finset (Fin 4) ↦
      (cycleGraph 4).IsNIndepSet 4 A)).card = 0 := by decide
  rw [hs1, hs2, hs3, hs4]
  norm_num
  ring

end CliqueAndIndepPolynomials

/-! ### 2. Degeneracy, Treewidth, and Generating Functions (`Section 5.2`) -/

section DegeneracyAndTreewidth

/-- **Forward-deletion characterization of `k`-degeneracy (`isDegenerate` form)**: a finite graph
`G` is `k`-degenerate if and only if its vertices can be enumerated `v₀, ..., v_{n-1}` so that each
`v_i` has at most `k` neighbors among `{v_j | i ≤ j}` (equivalently `V \ {v₀, ..., v_{i-1}}`). -/
theorem proposition_10_isDegenerate {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.IsDegenerate k ↔
      ∃ ord : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
        ({j : Fin (Fintype.card V) | i ≤ j ∧ G.Adj (ord i) (ord j)} :
          Set (Fin (Fintype.card V))).ncard ≤ k := by
  constructor
  · intro hdeg
    rw [isDegenerate_iff] at hdeg
    obtain ⟨ord₀, hord₀⟩ := hdeg
    have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    let ord₁ : Fin (Fintype.card V) ≃ V := (Fin.castOrderIso hcard.symm).toEquiv.trans ord₀
    let ord : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans ord₁
    refine ⟨ord, fun i ↦ ?_⟩
    have himg :
        (fun j : Fin (Fintype.card V) ↦ Fin.castOrderIso hcard.symm j.rev) ''
          ({j : Fin (Fintype.card V) | i ≤ j ∧ G.Adj (ord i) (ord j)} :
            Set (Fin (Fintype.card V))) =
        ({j' : Fin (Nat.card V) | j' < Fin.castOrderIso hcard.symm i.rev ∧
          G.Adj (ord₀ j') (ord₀ (Fin.castOrderIso hcard.symm i.rev))} :
          Set (Fin (Nat.card V))) := by
      ext j'
      constructor
      · rintro ⟨j, ⟨hij, hadj⟩, rfl⟩
        have hne : i ≠ j := fun heq ↦ by subst heq; exact G.loopless.irrefl _ hadj
        have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr (lt_of_le_of_ne hij hne)
        exact ⟨(Fin.castOrderIso hcard.symm).lt_iff_lt.mpr hlt, hadj.symm⟩
      · rintro ⟨hjlt, hadj⟩
        let j : Fin (Fintype.card V) := ((Fin.castOrderIso hcard.symm).symm j').rev
        have hj' : Fin.castOrderIso hcard.symm j.rev = j' := by simp [j]
        refine ⟨j, ⟨?_, ?_⟩, hj'⟩
        · have hjrev : j.rev < i.rev := by
            rw [← (Fin.castOrderIso hcard.symm).lt_iff_lt, hj']
            exact hjlt
          exact (Fin.rev_lt_rev.mp hjrev).le
        · simpa [ord, ord₁, ← hj'] using hadj.symm
    have hinj : Function.Injective
        (fun j : Fin (Fintype.card V) ↦ Fin.castOrderIso hcard.symm j.rev) :=
      (Fin.castOrderIso hcard.symm).injective.comp Fin.rev_injective
    rw [← Set.ncard_image_of_injective _ hinj, himg]
    exact (isDegeneracyOrdering_iff.mp hord₀) (Fin.castOrderIso hcard.symm i.rev)
  · rintro ⟨ord, hord⟩
    rw [isDegenerate_iff_exists_equiv_fin]
    let ord' : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans ord
    refine ⟨Fintype.card V, ord', ?_⟩
    rw [isDegeneracyOrdering_iff]
    intro i'
    have himg :
        Fin.rev '' ({j : Fin (Fintype.card V) | j < i' ∧ G.Adj (ord' j) (ord' i')} :
          Set (Fin (Fintype.card V))) =
        ({j : Fin (Fintype.card V) | i'.rev ≤ j ∧ G.Adj (ord i'.rev) (ord j)} :
          Set (Fin (Fintype.card V))) := by
      ext j
      constructor
      · rintro ⟨j', ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨(Fin.rev_lt_rev.mpr hjlt).le, hadj.symm⟩
      · rintro ⟨hle, hadj⟩
        have hne : i'.rev ≠ j := fun heq ↦ by
          rw [heq] at hadj
          exact G.loopless.irrefl _ hadj
        have hlt : j.rev < i' := by
          rw [← Fin.rev_rev i']
          exact Fin.rev_lt_rev.mpr (lt_of_le_of_ne hle hne)
        refine ⟨j.rev, ⟨hlt, ?_⟩, Fin.rev_rev j⟩
        simpa [ord'] using hadj.symm
    rw [← Set.ncard_image_of_injective _ Fin.rev_injective, himg]
    exact hord i'.rev

/-- **Forward-deletion characterization of `k`-degeneracy**: a finite graph `G` is
`k`-subgraph-degenerate if and only if its vertices admit an enumeration `v₀, ..., v_{n-1}` such
that each `v_i` has at most `k` neighbors among `{v_j | i ≤ j}` (i.e. in
`G[V \ {v₀, ..., v_{i-1}}]`). -/
theorem proposition_10 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.IsSubgraphDegenerate k ↔
      ∃ ord : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
        ({j : Fin (Fintype.card V) | i ≤ j ∧ G.Adj (ord i) (ord j)} :
          Set (Fin (Fintype.card V))).ncard ≤ k :=
  isSubgraphDegenerate_iff_isDegenerate.trans proposition_10_isDegenerate

/-- Every nonempty finite simple graph of treewidth at most `k` has a vertex of degree at most
`k`. -/
theorem lemma_11 {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (htw : G.HasTreewidthLe k) : ∃ v : V, G.degree v ≤ k :=
  htw.exists_degree_le

/-- Neighborhood-cardinality form of `lemma_11` (without requiring
`G.LocallyFinite`). -/
theorem lemma_11_ncard {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (htw : G.HasTreewidthLe k) : ∃ v : V, (G.neighborSet v).ncard ≤ k :=
  htw.exists_ncard_neighborSet_le

/-- Every simple graph of treewidth at most `k` is `k`-subgraph-degenerate. -/
theorem proposition_12 {V : Type*} {G : SimpleGraph V} {k : ℕ} (htw : G.HasTreewidthLe k) :
    G.IsSubgraphDegenerate k :=
  htw.isSubgraphDegenerate

/-- Every finite simple graph of treewidth at most `k` is `k`-degenerate. -/
theorem proposition_12_isDegenerate {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (htw : G.HasTreewidthLe k) : G.IsDegenerate k :=
  htw.isDegenerate

/-- Every finite `k`-subgraph-degenerate graph has an independent set of size
`⌈|V(G)| / (k + 1)⌉`. -/
theorem prop_degenerate_indep {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hdeg : G.IsSubgraphDegenerate k) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) :=
  hdeg.exists_isIndepSet_card_ge_ceil_div

/-- Independence-number lower bound for finite `k`-subgraph-degenerate graphs:
`⌈|V(G)| / (k + 1)⌉ ≤ α(G)`. -/
theorem prop_degenerate_indep_le_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hdeg : G.IsSubgraphDegenerate k) :
    Nat.ceil ((Fintype.card V : ℝ) / (k + 1 : ℕ)) ≤ G.indepNum :=
  le_indepNum_of_isSubgraphDegenerate hdeg

/-- The graph class of `k`-subgraph-degenerate graphs. -/
@[expose]
def degenerateClass (k : ℕ) : GraphClass := fun ⦃_⦄ G ↦ G.IsSubgraphDegenerate k

/-- Definitional unfolding lemma for `degenerateClass`. -/
theorem degenerateClass_def (k : ℕ) :
    degenerateClass k = fun ⦃_⦄ G ↦ G.IsSubgraphDegenerate k := rfl

@[simp, grind =]
theorem degenerateClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    degenerateClass k G ↔ G.IsSubgraphDegenerate k := Iff.rfl

/-- The class `degenerateClass k` of `k`-subgraph-degenerate graphs is hereditary. -/
theorem isHereditaryGraphClass_degenerateClass (k : ℕ) :
    IsHereditaryGraphClass (degenerateClass k) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ _ _ e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [degenerateClass_apply] at hG ⊢
    exact (e.isSubgraphDegenerate_iff).mp hG
  · rw [degenerateClass_apply] at hG ⊢
    exact hG.induce s

/-- The class `degenerateClass k` is closed under graph isomorphism. -/
theorem isGraphClass_degenerateClass (k : ℕ) : IsGraphClass (degenerateClass k) :=
  (isHereditaryGraphClass_degenerateClass k).isGraphClass

/-- If every finite graph in `Q` is `k`-subgraph-degenerate, then
`n ↦ ⌈n / (k + 1)⌉` is an independence function for `Q`. -/
theorem isIndepFunc_of_forall_isSubgraphDegenerate {Q : GraphClass} {k : ℕ}
    (hdeg : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.IsSubgraphDegenerate k) :
    IsIndepFunc Q (fun n ↦ Nat.ceil ((n : ℝ) / (k + 1 : ℕ))) := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  exact prop_degenerate_indep (hdeg G hG)

/-- If `Q` is an isomorphism-closed class of `k`-subgraph-degenerate graphs, then `propPoly Q` is
weakly distinguishing. -/
theorem cor_degenerate_weaklyDistinguishing {Q : GraphClass} (hQ : IsGraphClass Q) {k : ℕ}
    (hdeg : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.IsSubgraphDegenerate k) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) :=
  theorem_classes hQ (Or.inl (isIndepFunc_of_forall_isSubgraphDegenerate hdeg))
    (a := k + 1) (Nat.succ_pos k) fun _ ↦ Nat.le_ceil _

/-- The induced-subgraph polynomial of the class `degenerateClass k` of `k`-degenerate graphs is
weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_degenerateClass (k : ℕ) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (degenerateClass k) (V := Fin n)) :=
  cor_degenerate_weaklyDistinguishing (isGraphClass_degenerateClass k) fun _ _ _ hG ↦ hG

/-- The graph class of graphs of treewidth at most `k`. -/
@[expose]
def treewidthClass (k : ℕ) : GraphClass := fun ⦃_⦄ G ↦ G.HasTreewidthLe k

/-- Definitional unfolding lemma for `treewidthClass`. -/
theorem treewidthClass_def (k : ℕ) :
    treewidthClass k = fun ⦃_⦄ G ↦ G.HasTreewidthLe k := rfl

@[simp, grind =]
theorem treewidthClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    treewidthClass k G ↔ G.HasTreewidthLe k := Iff.rfl

/-- The class `treewidthClass k` of graphs of treewidth at most `k` is hereditary. -/
theorem isHereditaryGraphClass_treewidthClass (k : ℕ) :
    IsHereditaryGraphClass (treewidthClass k) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ _ _ e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [treewidthClass_apply] at hG ⊢
    exact (e.hasTreewidthLe_iff).mp hG
  · rw [treewidthClass_apply] at hG ⊢
    exact hG.induce s

/-- The class `treewidthClass k` is closed under graph isomorphism. -/
theorem isGraphClass_treewidthClass (k : ℕ) : IsGraphClass (treewidthClass k) :=
  (isHereditaryGraphClass_treewidthClass k).isGraphClass

/-- If every finite graph in `Q` has treewidth at most `k`, then `n ↦ ⌈n / (k + 1)⌉` is an
independence function for `Q`. -/
theorem isIndepFunc_of_forall_hasTreewidthLe {Q : GraphClass} {k : ℕ}
    (htw : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.HasTreewidthLe k) :
    IsIndepFunc Q (fun n ↦ Nat.ceil ((n : ℝ) / (k + 1 : ℕ))) :=
  isIndepFunc_of_forall_isSubgraphDegenerate fun _ _ G hG ↦ proposition_12 (htw G hG)

/-- If `Q` is an isomorphism-closed class of graphs of treewidth at most `k`, then `propPoly Q` is
weakly distinguishing. -/
theorem cor_treewidth_weaklyDistinguishing {Q : GraphClass} (hQ : IsGraphClass Q) {k : ℕ}
    (htw : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.HasTreewidthLe k) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) :=
  cor_degenerate_weaklyDistinguishing hQ fun _ _ G hG ↦ proposition_12 (htw G hG)

/-- The induced-subgraph polynomial of the class `treewidthClass k` of graphs of treewidth at most
`k` is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_treewidthClass (k : ℕ) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (treewidthClass k) (V := Fin n)) :=
  cor_treewidth_weaklyDistinguishing (isGraphClass_treewidthClass k) fun _ _ _ hG ↦ hG

end DegeneracyAndTreewidth

/-! ### 3. Bounded Degree, Planar, `k`-Colorable, and $\mathcal{C}$-Colorable Classes
(`Section 1` Bullets) -/

section SectionOneApplications

/-- The graph class of graphs in which every vertex has finite neighborhood of cardinality at most
`k`. On finite graphs, this coincides with `G.maxDegree ≤ k`. -/
@[expose]
def boundedDegreeClass (k : ℕ) : GraphClass :=
  fun ⦃V⦄ G ↦ ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ k

/-- Definitional unfolding lemma for `boundedDegreeClass`. -/
theorem boundedDegreeClass_def (k : ℕ) :
    boundedDegreeClass k =
      fun ⦃V⦄ G ↦ ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ k := rfl

@[simp, grind =]
theorem boundedDegreeClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    boundedDegreeClass k G ↔
      ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ k := Iff.rfl

/-- On finite graphs, `boundedDegreeClass k G` is equivalent to `G.maxDegree ≤ k`. -/
theorem boundedDegreeClass_iff_maxDegree_le {k : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    boundedDegreeClass k G ↔ G.maxDegree ≤ k := by
  rw [boundedDegreeClass_apply]
  constructor
  · intro h
    refine G.maxDegree_le_of_forall_degree_le k fun v ↦ ?_
    rw [← ncard_neighborSet]
    exact (h v).2
  · intro hmax v
    refine ⟨Set.toFinite _, ?_⟩
    rw [ncard_neighborSet]
    exact (G.degree_le_maxDegree v).trans hmax

/-- The class `boundedDegreeClass k` of graphs of maximum degree at most `k` is hereditary. -/
theorem isHereditaryGraphClass_boundedDegreeClass (k : ℕ) :
    IsHereditaryGraphClass (boundedDegreeClass k) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun V W G H e hG ↦ ?_, fun V G s hG ↦ ?_⟩
  · rw [boundedDegreeClass_apply] at hG ⊢
    intro w
    have himg : e '' G.neighborSet (e.symm w) = H.neighborSet w := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [mem_neighborSet, e.apply_symm_apply] using e.map_rel_iff.mpr hx
      · intro hu
        refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
        simpa [mem_neighborSet] using e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hu)
    obtain ⟨hfin, hcard⟩ := hG (e.symm w)
    rw [← himg]
    exact ⟨hfin.image e, by simpa [Set.ncard_image_of_injective _ e.injective] using hcard⟩
  · rw [boundedDegreeClass_apply] at hG ⊢
    intro ⟨v, hv⟩
    obtain ⟨hfin, hcard⟩ := hG v
    have hsub : Subtype.val '' (G.induce s).neighborSet ⟨v, hv⟩ ⊆ G.neighborSet v := by
      rintro u ⟨⟨w, _⟩, hw, rfl⟩
      exact hw
    have hfin' : ((G.induce s).neighborSet ⟨v, hv⟩).Finite :=
      Set.Finite.of_finite_image (hfin.subset hsub) Subtype.val_injective.injOn
    refine ⟨hfin', ?_⟩
    calc ((G.induce s).neighborSet ⟨v, hv⟩).ncard
        = (Subtype.val '' (G.induce s).neighborSet ⟨v, hv⟩).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ k := hcard

/-- The class `boundedDegreeClass k` is closed under graph isomorphism. -/
theorem isGraphClass_boundedDegreeClass (k : ℕ) : IsGraphClass (boundedDegreeClass k) :=
  (isHereditaryGraphClass_boundedDegreeClass k).isGraphClass

/-- If every finite graph in `Q` has maximum degree at most `k`, then `n ↦ ⌈n / (k + 1)⌉` is an
independence function for `Q`. -/
theorem isIndepFunc_of_forall_maxDegree_le {Q : GraphClass} {k : ℕ}
    (hmax : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Q G → G.maxDegree ≤ k) :
    IsIndepFunc Q (fun n ↦ Nat.ceil ((n : ℝ) / (k + 1 : ℕ))) := by
  refine isIndepFunc_of_forall_isSubgraphDegenerate fun V _ G hG ↦ ?_
  classical
  exact G.isSubgraphDegenerate_maxDegree.mono (hmax G hG)

/-- If `Q` is an isomorphism-closed class of graphs with maximum degree at most `k`, then
`propPoly Q` is weakly distinguishing. -/
theorem cor_maxDegree_weaklyDistinguishing {Q : GraphClass} (hQ : IsGraphClass Q) {k : ℕ}
    (hmax : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Q G → G.maxDegree ≤ k) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) :=
  theorem_classes hQ (Or.inl (isIndepFunc_of_forall_maxDegree_le hmax))
    (a := k + 1) (Nat.succ_pos k) fun _ ↦ Nat.le_ceil _

/-- The induced-subgraph polynomial of the class `boundedDegreeClass k` of graphs of maximum degree
at most `k` is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_boundedDegreeClass (k : ℕ) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (boundedDegreeClass k) (V := Fin n)) :=
  cor_maxDegree_weaklyDistinguishing (isGraphClass_boundedDegreeClass k)
    fun _ _ G _ hG ↦ (boundedDegreeClass_iff_maxDegree_le G).mp hG

/-- The graph class of topologically planar simple graphs. -/
@[expose]
def planarClass : GraphClass := fun ⦃_⦄ G ↦ G.IsTopologicallyPlanar

/-- Definitional unfolding lemma for `planarClass`. -/
theorem planarClass_def : planarClass = fun ⦃_⦄ G ↦ G.IsTopologicallyPlanar := rfl

@[simp, grind =]
theorem planarClass_apply {V : Type} (G : SimpleGraph V) :
    planarClass G ↔ G.IsTopologicallyPlanar := Iff.rfl

/-- The class `planarClass` of topologically planar graphs is hereditary. -/
theorem isHereditaryGraphClass_planarClass : IsHereditaryGraphClass planarClass := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ _ _ e hG ↦ ?_, fun _ G s hG ↦ ?_⟩
  · rw [planarClass_apply] at hG ⊢
    exact (e.isTopologicallyPlanar_iff).mp hG
  · rw [planarClass_apply] at hG ⊢
    exact hG.induce s

/-- The class `planarClass` is closed under graph isomorphism. -/
theorem isGraphClass_planarClass : IsGraphClass planarClass :=
  isHereditaryGraphClass_planarClass.isGraphClass

/-- If every finite graph in `Q` is topologically planar, then `n ↦ ⌈n / 6⌉` is an independence
function for `Q` (via Euler's 5-degeneracy bound, proved under standard Lean axioms). -/
theorem isIndepFunc_of_forall_isTopologicallyPlanar {Q : GraphClass}
    (hpl : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.IsTopologicallyPlanar) :
    IsIndepFunc Q (fun n ↦ Nat.ceil ((n : ℝ) / (6 : ℕ))) := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  simpa using (hpl G hG).exists_isIndepSet_card_ge_ceil_div

/-- If `Q` is an isomorphism-closed class of topologically planar graphs, then `propPoly Q` is
weakly distinguishing. -/
theorem cor_planar_weaklyDistinguishing {Q : GraphClass} (hQ : IsGraphClass Q)
    (hpl : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.IsTopologicallyPlanar) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) :=
  theorem_classes hQ (Or.inl (isIndepFunc_of_forall_isTopologicallyPlanar hpl))
    (a := 6) (by decide) fun _ ↦ Nat.le_ceil _

/-- The induced-subgraph polynomial of the class `planarClass` of topologically planar graphs is
weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_planarClass :
    WeaklyDistinguishing (fun {n} ↦ propPoly planarClass (V := Fin n)) :=
  cor_planar_weaklyDistinguishing isGraphClass_planarClass fun _ _ _ hG ↦ hG

/-- The graph class of `k`-colorable simple graphs. -/
@[expose]
def colorableClass (k : ℕ) : GraphClass := fun ⦃_⦄ G ↦ G.Colorable k

/-- Definitional unfolding lemma for `colorableClass`. -/
theorem colorableClass_def (k : ℕ) : colorableClass k = fun ⦃_⦄ G ↦ G.Colorable k := rfl

@[simp, grind =]
theorem colorableClass_apply (k : ℕ) {V : Type} (G : SimpleGraph V) :
    colorableClass k G ↔ G.Colorable k := Iff.rfl

/-- The class `colorableClass k` of `k`-colorable graphs is hereditary. -/
theorem isHereditaryGraphClass_colorableClass (k : ℕ) :
    IsHereditaryGraphClass (colorableClass k) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨fun _ _ _ _ e ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩,
    fun _ G s ⟨c⟩ ↦ ⟨c.comp (Embedding.induce s).toHom⟩⟩

/-- The class `colorableClass k` is closed under graph isomorphism. -/
theorem isGraphClass_colorableClass (k : ℕ) : IsGraphClass (colorableClass k) :=
  (isHereditaryGraphClass_colorableClass k).isGraphClass

/-- If every finite graph in `Q` is `k`-colorable (`0 < k`), then `n ↦ ⌈n / k⌉` is an
independence function for `Q`. -/
theorem isIndepFunc_of_forall_colorable {Q : GraphClass} {k : ℕ} (hk : 0 < k)
    (hcol : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.Colorable k) :
    IsIndepFunc Q (fun n ↦ Nat.ceil ((n : ℝ) / (k : ℕ))) := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  exact (hcol G hG).exists_isIndepSet_card_ge_ceil_div hk

/-- If `Q` is an isomorphism-closed class of `k`-colorable graphs (`0 < k`), then `propPoly Q` is
weakly distinguishing. -/
theorem cor_colorable_weaklyDistinguishing {Q : GraphClass} (hQ : IsGraphClass Q) {k : ℕ}
    (hk : 0 < k) (hcol : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → G.Colorable k) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) :=
  theorem_classes hQ (Or.inl (isIndepFunc_of_forall_colorable hk hcol))
    (a := k) hk fun _ ↦ Nat.le_ceil _

/-- The induced-subgraph polynomial of the class `colorableClass k` of `k`-colorable graphs
(`0 < k`) is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_colorableClass {k : ℕ} (hk : 0 < k) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (colorableClass k) (V := Fin n)) :=
  cor_colorable_weaklyDistinguishing (isGraphClass_colorableClass k) hk fun _ _ _ hG ↦ hG

/-- A simple graph `G` is **`C`-colorable with `k` colors** if there exists a vertex partition
`γ : V → Fin k` such that every color class induces a graph in `C`. -/
@[expose]
def IsCColorable (C : GraphClass) (k : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ γ : V → Fin k, ∀ i : Fin k, C (G.induce {v : V | γ v = i})

/-- Definitional unfolding lemma for `IsCColorable`. -/
theorem isCColorable_def (C : GraphClass) (k : ℕ) {V : Type} (G : SimpleGraph V) :
    IsCColorable C k G = ∃ γ : V → Fin k, ∀ i : Fin k, C (G.induce {v : V | γ v = i}) := rfl

@[simp, grind =]
theorem isCColorable_iff (C : GraphClass) (k : ℕ) {V : Type} (G : SimpleGraph V) :
    IsCColorable C k G ↔ ∃ γ : V → Fin k, ∀ i : Fin k, C (G.induce {v : V | γ v = i}) :=
  Iff.rfl

/-- If `C` is isomorphism-closed, then `IsCColorable C k` is preserved under graph isomorphism. -/
theorem IsGraphClass.isCColorable {C : GraphClass} (hC : IsGraphClass C) {k : ℕ}
    {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsCColorable C k G) : IsCColorable C k H := by
  rw [isCColorable_iff] at hG ⊢
  obtain ⟨γ, hγ⟩ := hG
  refine ⟨γ ∘ e.symm, fun i ↦ ?_⟩
  let eInd : G.induce {v : V | γ v = i} ≃g H.induce {w : W | (γ ∘ e.symm) w = i} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by simpa using hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  exact hC eInd (hγ i)

/-- The graph class of `C`-colorable graphs with `k` colors. -/
@[expose]
def cColorableClass (C : GraphClass) (k : ℕ) : GraphClass :=
  fun ⦃_⦄ G ↦ IsCColorable C k G

/-- Definitional unfolding lemma for `cColorableClass`. -/
theorem cColorableClass_def (C : GraphClass) (k : ℕ) :
    cColorableClass C k = fun ⦃_⦄ G ↦ IsCColorable C k G := rfl

@[simp, grind =]
theorem cColorableClass_apply (C : GraphClass) (k : ℕ) {V : Type} (G : SimpleGraph V) :
    cColorableClass C k G ↔ IsCColorable C k G := Iff.rfl

/-- If `C` is closed under graph isomorphism, then `cColorableClass C k` is a graph class. -/
theorem isGraphClass_cColorableClass {C : GraphClass} (hC : IsGraphClass C) (k : ℕ) :
    IsGraphClass (cColorableClass C k) :=
  fun _ _ _ _ e hG ↦ IsGraphClass.isCColorable hC e hG

/-- If `C` is hereditary, then `cColorableClass C k` is hereditary. -/
theorem isHereditaryGraphClass_cColorableClass {C : GraphClass} (hC : IsHereditaryGraphClass C)
    (k : ℕ) : IsHereditaryGraphClass (cColorableClass C k) := by
  rw [isHereditaryGraphClass_def]
  refine ⟨isGraphClass_cColorableClass hC.isGraphClass k, fun V G s hG ↦ ?_⟩
  rw [cColorableClass_apply, isCColorable_iff] at hG ⊢
  obtain ⟨γ, hγ⟩ := hG
  refine ⟨fun x ↦ γ x.1, fun i ↦ ?_⟩
  let f : (G.induce s).induce {x : s | γ x.1 = i} ↪g G.induce {v : V | γ v = i} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      inj' := fun a b h ↦ by
        rcases a with ⟨⟨_, _⟩, _⟩
        rcases b with ⟨⟨_, _⟩, _⟩
        simpa using h
      map_rel_iff' := Iff.rfl }
  exact hC.of_embedding f (hγ i)

/-- Complementing commutes with taking `C`-colorable graphs: `(cColorableClass C k)`'s
complement class equals `cColorableClass (graphComplClass C) k`. -/
theorem graphComplClass_cColorableClass (C : GraphClass) (k : ℕ) :
    graphComplClass (cColorableClass C k) = cColorableClass (graphComplClass C) k := by
  funext V G
  simp only [graphComplClass_apply, cColorableClass_apply, isCColorable_iff, compl_induce]

/-- **Repaired Bullet 4 (independence version)**: if `0 < k`, `0 < a`, and `C` has an
independence function `g` satisfying `m / a ≤ g m` for all `m`, then `cColorableClass C k` has
the linear-rate independence function `n ↦ ⌈n / (k * a)⌉`. -/
theorem isIndepFunc_cColorableClass_repaired {C : GraphClass} {k a : ℕ} (hk : 0 < k) (ha : 0 < a)
    {g : ℕ → ℕ} (hg : IsIndepFunc C g) (hbound : ∀ m : ℕ, (m : ℝ) / (a : ℝ) ≤ (g m : ℝ)) :
    IsIndepFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((n : ℝ) / ((k * a : ℕ) : ℝ))) := by
  rw [isIndepFunc_iff]
  intro V _ G hG
  classical
  rw [cColorableClass_apply, isCColorable_iff] at hG
  obtain ⟨γ, hγ⟩ := hG
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j ↦ (Finset.univ.filter fun v : V ↦ γ v = j).card) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let F : Finset V := Finset.univ.filter fun v : V ↦ γ v = i
  have hsum : Fintype.card V = ∑ j : Fin k, (Finset.univ.filter fun v : V ↦ γ v = j).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := γ) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
  have hcard_le : Fintype.card V ≤ k * F.card := calc
    Fintype.card V = ∑ j : Fin k, (Finset.univ.filter fun v : V ↦ γ v = j).card := hsum
    _ ≤ ∑ _j : Fin k, F.card := Finset.sum_le_sum fun j _ ↦ hi j (Finset.mem_univ j)
    _ = k * F.card := by simp [Finset.sum_const, smul_eq_mul, F]
  obtain ⟨S₀, hS₀_ind, hS₀_card⟩ := hg (G.induce {v : V | γ v = i}) (hγ i)
  let S : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_ind : G.IsIndepSet (S : Set V) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact hS₀_ind hu hv (fun h ↦ hxy (congrArg Subtype.val h))
  have hFcard : Fintype.card {v : V | γ v = i} = F.card := by
    rw [Fintype.card_subtype]
    simp [F]
  have hS_card : S.card = g F.card := by
    simpa [S, hFcard] using hS₀_card
  have hceil_le : Nat.ceil ((Fintype.card V : ℝ) / ((k * a : ℕ) : ℝ)) ≤ S.card := by
    rw [hS_card, Nat.ceil_le]
    have hka_pos : (0 : ℝ) < ((k * a : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hka_pos]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have h1 : (F.card : ℝ) ≤ (g F.card : ℝ) * (a : ℝ) := (div_le_iff₀ ha_pos).mp (hbound F.card)
    have h2 : (Fintype.card V : ℝ) ≤ (k : ℝ) * (F.card : ℝ) := by exact_mod_cast hcard_le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (Fintype.card V : ℝ) ≤ (k : ℝ) * (F.card : ℝ) := h2
      _ ≤ (k : ℝ) * ((g F.card : ℝ) * (a : ℝ)) := mul_le_mul_of_nonneg_left h1 hk_nn
      _ = (g F.card : ℝ) * ((k * a : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hceil_le
  exact ⟨T, hS_ind.mono (Finset.coe_subset.mpr hTS), hTcard⟩

/-- **Repaired Bullet 4 (clique version)**: if `0 < k`, `0 < a`, and `C` has a clique function `g`
satisfying `m / a ≤ g m` for all `m`, then `cColorableClass C k` has the linear-rate clique
function `n ↦ ⌈n / (k * a)⌉`. -/
theorem isCliqueFunc_cColorableClass_repaired {C : GraphClass} {k a : ℕ} (hk : 0 < k) (ha : 0 < a)
    {g : ℕ → ℕ} (hg : IsCliqueFunc C g) (hbound : ∀ m : ℕ, (m : ℝ) / (a : ℝ) ≤ (g m : ℝ)) :
    IsCliqueFunc (cColorableClass C k) (fun n ↦ Nat.ceil ((n : ℝ) / ((k * a : ℕ) : ℝ))) := by
  rw [← isIndepFunc_graphComplClass_iff, graphComplClass_cColorableClass]
  exact isIndepFunc_cColorableClass_repaired hk ha
    ((isIndepFunc_graphComplClass_iff C g).mpr hg) hbound

/-- **Repaired Bullet 4 (`WeaklyDistinguishing` corollary)**: if `C` is an isomorphism-closed
graph class admitting an independence or clique function `g` satisfying `m / a ≤ g m` (`0 < a`),
then for every `0 < k`, the generating polynomial `propPoly (cColorableClass C k)` is weakly
distinguishing. -/
theorem cor_cColorable_weaklyDistinguishing {C : GraphClass} (hC : IsGraphClass C) {k : ℕ}
    (hk : 0 < k) {g : ℕ → ℕ} (hfun : IsIndepFunc C g ∨ IsCliqueFunc C g) {a : ℕ} (ha : 0 < a)
    (hbound : ∀ m : ℕ, (m : ℝ) / (a : ℝ) ≤ (g m : ℝ)) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (cColorableClass C k) (V := Fin n)) := by
  have hCC : IsGraphClass (cColorableClass C k) := isGraphClass_cColorableClass hC k
  have hka : 0 < k * a := Nat.mul_pos hk ha
  rcases hfun with hind | hcl
  · exact theorem_classes hCC
      (Or.inl (isIndepFunc_cColorableClass_repaired hk ha hind hbound))
      (a := k * a) hka fun n ↦ Nat.le_ceil _
  · exact theorem_classes hCC
      (Or.inr (isCliqueFunc_cColorableClass_repaired hk ha hcl hbound))
      (a := k * a) hka fun n ↦ Nat.le_ceil _

/-- Concrete instantiation of `cor_cColorable_weaklyDistinguishing`: the
induced-subgraph generating polynomial of `2`-clique-colorable (co-bipartite) graphs
`cColorableClass cliqueClass 2` is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_cColorableClass :
    WeaklyDistinguishing (fun {n} ↦ propPoly (cColorableClass cliqueClass 2) (V := Fin n)) :=
  cor_cColorable_weaklyDistinguishing isGraphClass_cliqueClass (k := 2) (by decide)
    (Or.inr isCliqueFunc_cliqueClass) (a := 1) one_pos fun m ↦ by simp

/-- Concrete instantiation of `cor_cColorable_weaklyDistinguishing` for
`2`-forest-colorable graphs (`cColorableClass (degenerateClass 1) 2`, vertex arboricity at most
`2`): its induced-subgraph generating polynomial is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_cColorableClass_degenerate :
    WeaklyDistinguishing
      (fun {n} ↦ propPoly (cColorableClass (degenerateClass 1) 2) (V := Fin n)) :=
  cor_cColorable_weaklyDistinguishing (isGraphClass_degenerateClass 1) (k := 2) (by decide)
    (Or.inl (isIndepFunc_of_forall_isSubgraphDegenerate fun _ _ G hG ↦ hG))
    (a := 2) (by decide) fun m ↦ Nat.le_ceil _

end SectionOneApplications

end Papers.arxiv_1810_13300
