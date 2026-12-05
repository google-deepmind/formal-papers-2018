module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Graph Polynomials, Weakly Distinguishing Polynomials, and Induced-Subgraph Generating Functions

Foundational definitions, counting inequalities, and basic properties from Sections 1 and 2 of
Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
Discrete Mathematics & Theoretical Computer Science 21(1) (2019), arXiv:1810.13300
(`DP3polFinal.tex`; source distributed under CC0 1.0,
`https://creativecommons.org/publicdomain/zero/1.0/`).

## Main declarations

- **Graph polynomials, `P`-uniqueness, and `P`-mates**:
  - `IsGraphPolynomial`, `IsGraphPolynomial.eq_of_iso`,
    `IsPMate`, `IsPUnique` and API
  - `unlabeledEval`, `unlabeledEval_mk`
  - `uniqueGraphCount`, `uniqueGraphInCount`,
    `polyImageCount`, `polyImageCountIn`
  - `uniqueGraphCount_le_polyImageCount`,
    `uniqueGraphInCount_le_polyImageCountIn`
- **Weakly distinguishing polynomials & Harary–Palmer asymptotic**:
  - `WeaklyDistinguishing`, `WeaklyDistinguishingOn` and API
  - `weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate`,
    `weaklyDistinguishing_iff_almostAll_hasPMate`
  - `weaklyDistinguishing_of_tendsto_polyImageCount_div`
  - `fact_harary_palmer`
- **Complement graph classes and induced-subgraph generating polynomials $P_Q$**:
  - `graphComplClass`, `IsGraphClass.graphComplClass`,
    `graphComplClass_graphComplClass`
  - `propPoly`, `propPoly_eq_sum_filter`, `propPoly_coeff`,
    `propPoly_coeff_nonneg`, `propPoly_coeff_le_choose`,
    `propPoly_natDegree_le`, `propPoly_congr`,
    `isGraphPolynomial_propPoly`, `propPoly_compl`,
    `weaklyDistinguishing_propPoly_compl_iff`
- **Concrete witnesses**:
  - `isGraphPolynomial_const_one`, `isPMate_const_one_top_bot_two`,
    `isPMate_const_one_bot_zero_one`, `weaklyDistinguishing_const_one`
  - `isGraphPolynomial_X_pow`, `isPMate_X_pow_top_bot_two`,
    `weaklyDistinguishing_X_pow`
  - `weaklyDistinguishingOn_const_one_univ`,
    `not_weaklyDistinguishingOn_false`,
    `not_weaklyDistinguishingOn_le_three`

## Source correspondence

Formalizes Sections 1–2 of `DP3polFinal.tex` (all declarations in
`namespace Papers.arxiv_1810_13300`):
- Section 1 (lines 93–96) & Section 2 (lines 217–228): `IsGraphPolynomial`, `IsPMate`,
  `IsPUnique`, `unlabeledEval`, `uniqueGraphCount`, `uniqueGraphInCount`, `polyImageCount`,
  `polyImageCountIn`, `uniqueGraphCount_le_polyImageCount`,
  `uniqueGraphInCount_le_polyImageCountIn`.
- Section 1 (lines 101–107) & Section 2 (Fact 5 and Definition 2, lines 213–234):
  `fact_harary_palmer`, `WeaklyDistinguishing`, `WeaklyDistinguishingOn`,
  `weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate`,
  `weaklyDistinguishing_iff_almostAll_hasPMate`,
  `weaklyDistinguishing_of_tendsto_polyImageCount_div`.
- Section 1 (lines 161–163) & Section 2 (Definition 3, lines 236–238): `graphComplClass`,
  `propPoly`, `propPoly_compl`, `weaklyDistinguishing_propPoly_compl_iff`.
- Section 1 (line 110): `weaklyDistinguishing_const_one`, `weaklyDistinguishing_X_pow`.
-/

public section

namespace Papers.arxiv_1810_13300

open SimpleGraph

open Filter Asymptotics
open scoped Topology

/-! ### 1. Graph Polynomials, `P`-Uniqueness, and `P`-Mates -/

/-- A function `P` assigning integer polynomials to labeled simple graphs on `Fin n` is a
**graph polynomial** if it is invariant under graph isomorphism. -/
@[expose]
def IsGraphPolynomial (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) : Prop :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → P G = P H

/-- Definitional unfolding lemma for `IsGraphPolynomial`. -/
theorem isGraphPolynomial_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) :
    IsGraphPolynomial P =
      (∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → P G = P H) := rfl

/-- Characterization of `IsGraphPolynomial`. -/
theorem isGraphPolynomial_iff {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} :
    IsGraphPolynomial P ↔
      ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, Nonempty (G ≃g H) → P G = P H := Iff.rfl

/-- A graph polynomial assigns equal polynomials to isomorphic graphs. -/
theorem IsGraphPolynomial.eq_of_iso {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    (hP : IsGraphPolynomial P) {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    P G = P H :=
  hP ⟨e⟩

/-- Two simple graphs `G` and `H` are **`P`-mates** if `P G = P H` and `G` is not isomorphic
to `H`. -/
@[expose]
def IsPMate (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) : Prop :=
  P G = P H ∧ ¬ Nonempty (G ≃g H)

/-- Definitional unfolding lemma for `IsPMate`. -/
theorem isPMate_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    IsPMate P G H = (P G = P H ∧ ¬ Nonempty (G ≃g H)) := rfl

@[simp, grind =]
theorem isPMate_iff (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    IsPMate P G H ↔ P G = P H ∧ ¬ Nonempty (G ≃g H) := Iff.rfl

/-- Symmetry of the `P`-mate relation. -/
theorem IsPMate.symm {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} {n m : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (h : IsPMate P G H) :
    IsPMate P H G :=
  ⟨h.1.symm, fun ⟨e⟩ ↦ h.2 ⟨e.symm⟩⟩

/-- A simple graph `G` is **`P`-unique** if every finite simple graph `H` with `P G = P H` is
isomorphic to `G`. -/
@[expose]
def IsPUnique (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n : ℕ}
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), P G = P H → Nonempty (G ≃g H)

/-- Definitional unfolding lemma for `IsPUnique`. -/
theorem isPUnique_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    IsPUnique P G = (∀ (m : ℕ) (H : SimpleGraph (Fin m)), P G = P H → Nonempty (G ≃g H)) := rfl

@[simp, grind =]
theorem isPUnique_iff (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    IsPUnique P G ↔ ∀ (m : ℕ) (H : SimpleGraph (Fin m)), P G = P H → Nonempty (G ≃g H) := Iff.rfl

/-- A simple graph `G` is `P`-unique if and only if no finite simple graph is a `P`-mate of
`G`. -/
theorem isPUnique_iff_not_exists_isPMate
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    IsPUnique P G ↔ ¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H := by
  simp only [isPUnique_iff, isPMate_iff, not_exists, not_and, not_not]

/-- For a graph polynomial `P`, `P`-uniqueness is invariant under graph isomorphism. -/
theorem Iso.isPUnique_iff {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    (hP : IsGraphPolynomial P) {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ≃g H) :
    IsPUnique P G ↔ IsPUnique P H := by
  have hnm : n = m := by simpa using Fintype.card_congr e.toEquiv
  subst hnm
  have hPGH : P G = P H := hP ⟨e⟩
  rw [arxiv_1810_13300.isPUnique_iff, arxiv_1810_13300.isPUnique_iff]
  constructor <;> intro hU k G' hG'
  · exact let ⟨f⟩ := hU k G' (hPGH.trans hG'); ⟨e.symm.trans f⟩
  · exact let ⟨f⟩ := hU k G' (hPGH.symm.trans hG'); ⟨e.trans f⟩

/-- Evaluation of a graph polynomial `P` on an unlabeled simple graph `C : UnlabeledGraph n`. -/
@[expose]
def unlabeledEval (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (hP : IsGraphPolynomial P) {n : ℕ} (C : UnlabeledGraph n) : Polynomial ℤ :=
  Quotient.lift (P (n := n)) (fun _ _ h ↦ hP h) C

/-- Definitional unfolding lemma for `unlabeledEval`. -/
theorem unlabeledEval_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (hP : IsGraphPolynomial P) {n : ℕ} (C : UnlabeledGraph n) :
    unlabeledEval P hP C = Quotient.lift (P (n := n)) (fun _ _ h ↦ hP h) C := rfl

@[simp, grind =]
theorem unlabeledEval_mk (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (hP : IsGraphPolynomial P) {n : ℕ} (G : SimpleGraph (Fin n)) :
    unlabeledEval P hP (Quotient.mk (isoSetoid (Fin n)) G) = P G := rfl

/-- The number $|U_P(n)|$ of `P`-unique unlabeled simple graphs on `n` vertices. -/
@[expose]
noncomputable def uniqueGraphCount (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (n : ℕ) : ℕ :=
  unlabeledCount (liftUnlabeled (fun G ↦ IsPUnique P G)) n

/-- Definitional unfolding lemma for `uniqueGraphCount`. -/
theorem uniqueGraphCount_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) (n : ℕ) :
    uniqueGraphCount P n = unlabeledCount (liftUnlabeled (fun G ↦ IsPUnique P G)) n := rfl

/-- The number $|U_P(n) \cap \mathcal{C}|$ of `P`-unique unlabeled simple graphs on `n` vertices
belonging to the graph property `C`. -/
@[expose]
noncomputable def uniqueGraphInCount (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ :=
  unlabeledCount (fun x ↦ liftUnlabeled (fun G ↦ IsPUnique P G) x ∧ liftUnlabeled C x) n

/-- Definitional unfolding lemma for `uniqueGraphInCount`. -/
theorem uniqueGraphInCount_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    uniqueGraphInCount P C n =
      unlabeledCount (fun x ↦ liftUnlabeled (fun G ↦ IsPUnique P G) x ∧ liftUnlabeled C x) n :=
  rfl

/-- The number $\beta_P(n)$ of integer polynomials attained by `P` on at least one simple graph
of order at most `n`. -/
@[expose]
noncomputable def polyImageCount (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (n : ℕ) : ℕ :=
  Nat.card {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p}

/-- Definitional unfolding lemma for `polyImageCount`. -/
theorem polyImageCount_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) (n : ℕ) :
    polyImageCount P n =
      Nat.card {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} := rfl

/-- The number $\beta_{P,\mathcal{C}}(n)$ of integer polynomials attained by `P` on at least one
simple graph of order at most `n` satisfying `C`. -/
@[expose]
noncomputable def polyImageCountIn (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ :=
  Nat.card {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ P G = p}

/-- Definitional unfolding lemma for `polyImageCountIn`. -/
theorem polyImageCountIn_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    polyImageCountIn P C n =
      Nat.card {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ P G = p} := rfl

private lemma finite_polyImage (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) (n : ℕ) :
    Finite {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} := by
  have : ∀ m : Fin (n + 1), Finite (SimpleGraph (Fin m.1)) := fun m ↦
    Finite.of_injective (fun G : SimpleGraph (Fin m.1) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let f : (Σ m : Fin (n + 1), SimpleGraph (Fin m.1)) →
      {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} :=
    fun ⟨m, G⟩ ↦ ⟨P G, m.1, Nat.lt_succ_iff.mp m.2, G, rfl⟩
  refine Finite.of_surjective f fun ⟨p, m, hm, G, hp⟩ ↦ ?_
  exact ⟨⟨⟨m, Nat.lt_succ_of_le hm⟩, G⟩, Subtype.ext hp⟩

private lemma finite_polyImageIn (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    Finite {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ P G = p} := by
  have := finite_polyImage P n
  let f : {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ P G = p} →
      {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} :=
    fun p ↦ ⟨p.1, let ⟨m, hm, G, _, hp⟩ := p.2; ⟨m, hm, G, hp⟩⟩
  exact Finite.of_injective f fun _ _ h ↦
    Subtype.ext (congrArg (fun p : {p : Polynomial ℤ //
        ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} ↦ p.1) h)

/-- For a graph polynomial `P`, the number of `P`-unique unlabeled simple graphs on `n` vertices
is at most the number of polynomials attained by `P` on graphs of order at most `n`. -/
theorem uniqueGraphCount_le_polyImageCount
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    (hP : IsGraphPolynomial P) (n : ℕ) :
    uniqueGraphCount P n ≤ polyImageCount P n := by
  have := finite_polyImage P n
  rw [uniqueGraphCount_def, unlabeledCount_def, polyImageCount_def]
  let f : {x : UnlabeledGraph n // liftUnlabeled (fun G ↦ IsPUnique P G) x} →
      {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), P G = p} :=
    fun x ↦ ⟨unlabeledEval P hP x.1, n, le_rfl, x.1.out, by
      rw [← unlabeledEval_mk P hP x.1.out, Quotient.out_eq]⟩
  refine Nat.card_le_card_of_injective f fun x₁ x₂ h ↦ Subtype.ext ?_
  have heq : unlabeledEval P hP x₁.1 = unlabeledEval P hP x₂.1 := congrArg Subtype.val h
  rcases x₁ with ⟨c₁, hc₁⟩
  rcases x₂ with ⟨c₂, _⟩
  induction c₁ using Quotient.inductionOn with
  | _ G₁ =>
    induction c₂ using Quotient.inductionOn with
    | _ G₂ =>
      have hU₁ : IsPUnique P G₁ := (liftUnlabeled_mk (fun e ↦ Iso.isPUnique_iff hP e) G₁).mp hc₁
      simp only [unlabeledEval_mk] at heq
      exact Quotient.sound ((isoSetoid_iff G₁ G₂).mpr (hU₁ n G₂ heq))

/-- For a graph polynomial `P` and an isomorphism-invariant property `C`, the number of `P`-unique
unlabeled simple graphs on `n` vertices in `C` is at most the number of polynomials attained by
`P` on graphs of order at most `n` satisfying `C`. -/
theorem uniqueGraphInCount_le_polyImageCountIn
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    (hP : IsGraphPolynomial P)
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hC : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (C G ↔ C H)) (n : ℕ) :
    uniqueGraphInCount P C n ≤ polyImageCountIn P C n := by
  have := finite_polyImageIn P C n
  rw [uniqueGraphInCount_def, unlabeledCount_def, polyImageCountIn_def]
  let f : {x : UnlabeledGraph n //
        liftUnlabeled (fun G ↦ IsPUnique P G) x ∧ liftUnlabeled C x} →
      {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ P G = p} :=
    fun x ↦ ⟨unlabeledEval P hP x.1, n, le_rfl, x.1.out,
      (liftUnlabeled_mk hC x.1.out).mp (by rw [Quotient.out_eq]; exact x.2.2),
      by rw [← unlabeledEval_mk P hP x.1.out, Quotient.out_eq]⟩
  refine Nat.card_le_card_of_injective f fun x₁ x₂ h ↦ Subtype.ext ?_
  have heq : unlabeledEval P hP x₁.1 = unlabeledEval P hP x₂.1 := congrArg Subtype.val h
  rcases x₁ with ⟨c₁, hc₁, _⟩
  rcases x₂ with ⟨c₂, _, _⟩
  induction c₁ using Quotient.inductionOn with
  | _ G₁ =>
    induction c₂ using Quotient.inductionOn with
    | _ G₂ =>
      have hU₁ : IsPUnique P G₁ := (liftUnlabeled_mk (fun e ↦ Iso.isPUnique_iff hP e) G₁).mp hc₁
      simp only [unlabeledEval_mk] at heq
      exact Quotient.sound ((isoSetoid_iff G₁ G₂).mpr (hU₁ n G₂ heq))

/-! ### 2. Weakly Distinguishing Polynomials and Harary–Palmer Asymptotic -/

/-- A graph polynomial `P` is **weakly distinguishing** if the proportion of `P`-unique
unlabeled simple graphs on `n` vertices tends to `0` as `n → ∞`. -/
@[expose]
def WeaklyDistinguishing (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) : Prop :=
  Filter.Tendsto (fun n ↦ (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ))
    Filter.atTop (nhds 0)

/-- Definitional unfolding lemma for `WeaklyDistinguishing`. -/
theorem weaklyDistinguishing_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) :
    WeaklyDistinguishing P =
      Filter.Tendsto (fun n ↦ (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ))
        Filter.atTop (nhds 0) := rfl

/-- Characterization of `WeaklyDistinguishing` as a limit of ratios. -/
theorem weaklyDistinguishing_iff {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} :
    WeaklyDistinguishing P ↔
      Filter.Tendsto (fun n ↦ (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ))
        Filter.atTop (nhds 0) := Iff.rfl

/-- A graph polynomial `P` is **weakly distinguishing on `C`** if `C` is eventually nonempty
on `UnlabeledGraph n` and the proportion of `P`-unique unlabeled graphs in `C` among all
unlabeled graphs in `C` on `n` vertices tends to `0` as `n → ∞`. -/
@[expose]
def WeaklyDistinguishingOn (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop :=
  (∀ᶠ n in Filter.atTop, 0 < unlabeledCount (liftUnlabeled C) n) ∧
    Filter.Tendsto
      (fun n ↦ (uniqueGraphInCount P C n : ℝ) / (unlabeledCount (liftUnlabeled C) n : ℝ))
      Filter.atTop (nhds 0)

/-- Definitional unfolding lemma for `WeaklyDistinguishingOn`. -/
theorem weaklyDistinguishingOn_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ)
    (C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    WeaklyDistinguishingOn P C =
      ((∀ᶠ n in Filter.atTop, 0 < unlabeledCount (liftUnlabeled C) n) ∧
        Filter.Tendsto
          (fun n ↦ (uniqueGraphInCount P C n : ℝ) / (unlabeledCount (liftUnlabeled C) n : ℝ))
          Filter.atTop (nhds 0)) := rfl

/-- Characterization of `WeaklyDistinguishingOn`. -/
theorem weaklyDistinguishingOn_iff {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} :
    WeaklyDistinguishingOn P C ↔
      (∀ᶠ n in Filter.atTop, 0 < unlabeledCount (liftUnlabeled C) n) ∧
        Filter.Tendsto
          (fun n ↦ (uniqueGraphInCount P C n : ℝ) / (unlabeledCount (liftUnlabeled C) n : ℝ))
          Filter.atTop (nhds 0) := Iff.rfl

/-- If `P` is weakly distinguishing on `C`, then `C` contains at least one unlabeled graph for
all sufficiently large `n`. -/
theorem WeaklyDistinguishingOn.eventually_pos
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} (h : WeaklyDistinguishingOn P C) :
    ∀ᶠ n in Filter.atTop, 0 < unlabeledCount (liftUnlabeled C) n :=
  h.1

private lemma Iso.exists_isPMate_iff {P : ∀ {k : ℕ}, SimpleGraph (Fin k) → Polynomial ℤ}
    (hP : IsGraphPolynomial P) {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂) :
    (∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G₁ H) ↔
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G₂ H) := by
  rw [← not_iff_not, ← isPUnique_iff_not_exists_isPMate, ← isPUnique_iff_not_exists_isPMate]
  exact Iso.isPUnique_iff hP e

/-- A graph polynomial `P` is weakly distinguishing if and only if almost all unlabeled simple
graphs have a `P`-mate. -/
theorem weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} (hP : IsGraphPolynomial P) :
    WeaklyDistinguishing P ↔
      AlmostAllUnlabeled
        (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)) := by
  rw [weaklyDistinguishing_iff, almostAllUnlabeled_iff]
  have hsum : ∀ n : ℕ,
      (unlabeledCount
          (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)) n : ℝ) +
        (uniqueGraphCount P n : ℝ) = (unlabeledGraphCount n : ℝ) := fun n ↦ by
    have hcongr1 :
        unlabeledCount
            (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)) n =
          unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ IsPUnique P G) C) n := by
      refine unlabeledCount_congr fun C ↦ ?_
      rw [← liftUnlabeled_not (fun e ↦ Iso.isPUnique_iff hP e)]
      exact liftUnlabeled_congr (fun G ↦ by rw [isPUnique_iff_not_exists_isPMate, not_not]) C
    rw [hcongr1, uniqueGraphCount_def]
    exact_mod_cast (add_comm _ _).trans (unlabeledCount_add_not _ n)
  have h1 : ∀ n : ℕ,
      (unlabeledCount
          (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)) n : ℝ) /
        (unlabeledGraphCount n : ℝ) =
        1 - (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ) := fun n ↦ by
    have hpos : (unlabeledGraphCount n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (unlabeledGraphCount_pos n).ne'
    field_simp [hpos]
    linarith [hsum n]
  have h2 : ∀ n : ℕ,
      (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ) =
        1 - (unlabeledCount
          (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)) n : ℝ) /
          (unlabeledGraphCount n : ℝ) := fun n ↦ by
    linarith [h1 n]
  constructor
  · intro hWD
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hWD
    rw [sub_zero] at ht
    exact ht.congr fun n ↦ (h1 n).symm
  · intro hAA
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hAA
    rw [sub_self] at ht
    exact ht.congr fun n ↦ (h2 n).symm

/-- A graph polynomial `P` is weakly distinguishing if and only if almost all labeled simple
graphs have a `P`-mate. -/
theorem weaklyDistinguishing_iff_almostAll_hasPMate
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} (hP : IsGraphPolynomial P) :
    WeaklyDistinguishing P ↔
      AlmostAll (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate hP).trans
    (almostAll_iff_almostAllUnlabeled
      (P := fun {n} (G : SimpleGraph (Fin n)) ↦
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsPMate P G H)
      fun e ↦ Iso.exists_isPMate_iff hP e).symm

/-- If `P` is a graph polynomial and the number of attained polynomials `polyImageCount P n`
grows sublinearly compared to `unlabeledGraphCount n`, then `P` is weakly distinguishing. -/
theorem weaklyDistinguishing_of_tendsto_polyImageCount_div
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} (hP : IsGraphPolynomial P)
    (htend : Filter.Tendsto (fun n ↦ (polyImageCount P n : ℝ) / (unlabeledGraphCount n : ℝ))
      Filter.atTop (nhds 0)) :
    WeaklyDistinguishing P := by
  rw [weaklyDistinguishing_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  gcongr
  exact uniqueGraphCount_le_polyImageCount hP n

/-- Harary–Palmer asymptotic for unlabeled simple graphs:
$|\mathcal{G}(n)| \sim 2^{\binom{n}{2}} / n!$ as $n \to \infty$. -/
theorem fact_harary_palmer :
    (fun n ↦ (unlabeledGraphCount n : ℝ)) ~[Filter.atTop]
      fun n ↦ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) :=
  isEquivalent_unlabeledGraphCount

/-! ### 3. Complement Graph Classes and Induced-Subgraph Generating Polynomials -/

/-- The **complement graph class** $\hat{\mathcal{C}}$ of a graph property `Q`: a graph `G`
belongs to `graphComplClass Q` iff its complement `Gᶜ` belongs to `Q`. -/
@[expose]
def graphComplClass (Q : GraphClass) : GraphClass :=
  fun ⦃_⦄ G ↦ Q Gᶜ

/-- Definitional unfolding lemma for `graphComplClass`. -/
theorem graphComplClass_def (Q : GraphClass) :
    graphComplClass Q = fun ⦃_⦄ G ↦ Q Gᶜ := rfl

@[simp, grind =]
theorem graphComplClass_apply (Q : GraphClass) {V : Type} (G : SimpleGraph V) :
    graphComplClass Q G ↔ Q Gᶜ := Iff.rfl

/-- Taking the complement graph class preserves isomorphism closure. -/
theorem IsGraphClass.graphComplClass {Q : GraphClass} (hQ : IsGraphClass Q) :
    IsGraphClass (graphComplClass Q) :=
  fun _ _ _ _ e hG ↦ hQ e.compl hG

/-- Taking the complement graph class is an involution. -/
@[simp]
theorem graphComplClass_graphComplClass (Q : GraphClass) :
    graphComplClass (graphComplClass Q) = Q := by
  funext V G
  simp only [graphComplClass, compl_compl]

/-- The **induced-subgraph generating polynomial**
$P_Q(G; X) = \sum_{A \subseteq V(G) : G[A] \in Q} X^{|A|}$ of a graph property `Q`. -/
@[expose]
noncomputable def propPoly (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V) :
    Polynomial ℤ :=
  let _ : DecidablePred (fun A : Finset V ↦ Q (G.induce (A : Set V))) := Classical.decPred _
  ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A : Finset V ↦ Q (G.induce (A : Set V))),
    Polynomial.X ^ A.card

/-- Definitional unfolding lemma for `propPoly`. -/
theorem propPoly_def (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V) :
    propPoly Q G =
      (let _ : DecidablePred (fun A : Finset V ↦ Q (G.induce (A : Set V))) :=
          Classical.decPred _
       ∑ A ∈ (Finset.univ : Finset (Finset V)).filter
           (fun A : Finset V ↦ Q (G.induce (A : Set V))),
         Polynomial.X ^ A.card) := rfl

/-- Expression for `propPoly` using an arbitrary `DecidablePred` instance. -/
theorem propPoly_eq_sum_filter (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidablePred (fun A : Finset V ↦ Q (G.induce (A : Set V)))] :
    propPoly Q G =
      ∑ A ∈ (Finset.univ : Finset (Finset V)).filter
          (fun A : Finset V ↦ Q (G.induce (A : Set V))),
        Polynomial.X ^ A.card := by
  rw [propPoly_def]
  dsimp only
  cases Subsingleton.elim (Classical.decPred _) ‹_›
  rfl

/-- The `k`-th coefficient of `propPoly Q G` is the number of `k`-element vertex subsets `A` of
`G` whose induced subgraph `G[A]` satisfies `Q`. -/
theorem propPoly_coeff (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (propPoly Q G).coeff k =
      (Nat.card {A : Finset V // Q (G.induce (A : Set V)) ∧ A.card = k} : ℤ) := by
  classical
  rw [propPoly_eq_sum_filter, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  have hsum :
      (∑ A ∈ (Finset.univ : Finset (Finset V)).filter
          (fun A : Finset V ↦ Q (G.induce (A : Set V))),
        if k = A.card then (1 : ℤ) else 0) =
        (((Finset.univ : Finset (Finset V)).filter
          (fun A : Finset V ↦ Q (G.induce (A : Set V)) ∧ A.card = k)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    congr 2
    ext A
    simp [eq_comm]
  rw [hsum, ← Fintype.card_eq_nat_card, Fintype.card_subtype]

/-- Every coefficient of `propPoly Q G` is non-negative. -/
theorem propPoly_coeff_nonneg (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    0 ≤ (propPoly Q G).coeff k := by
  rw [propPoly_coeff]
  exact Int.natCast_nonneg _

/-- The `k`-th coefficient of `propPoly Q G` is at most `(Fintype.card V).choose k`. -/
theorem propPoly_coeff_le_choose (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    (propPoly Q G).coeff k ≤ ((Fintype.card V).choose k : ℤ) := by
  rw [propPoly_coeff]
  let f : {A : Finset V // Q (G.induce (A : Set V)) ∧ A.card = k} →
      ((Finset.univ : Finset V).powersetCard k) := fun A ↦
    ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2.2⟩⟩
  exact_mod_cast (Nat.card_le_card_of_injective f fun _ _ h ↦ Subtype.ext <|
    congrArg (fun x : ((Finset.univ : Finset V).powersetCard k) ↦ x.1) h).trans_eq <| by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- The degree of `propPoly Q G` is at most the order `Fintype.card V` of `G`. -/
theorem propPoly_natDegree_le (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V) :
    (propPoly Q G).natDegree ≤ Fintype.card V := by
  classical
  rw [propPoly_eq_sum_filter]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
  exact (Polynomial.natDegree_X_pow_le A.card).trans (Finset.card_le_univ A)

/-- If `Q` is an isomorphism-closed graph class, then `propPoly Q` is invariant under graph
isomorphism. -/
theorem propPoly_congr {Q : GraphClass} (hQ : IsGraphClass Q) {V W : Type} [Fintype V]
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    propPoly Q G = propPoly Q H := by
  classical
  rw [propPoly_eq_sum_filter, propPoly_eq_sum_filter]
  let φ : Finset V ≃ Finset W := Equiv.finsetCongr e.toEquiv
  refine Finset.sum_bij (fun A _ ↦ φ A) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have eInd : G.induce (A : Set V) ≃g H.induce (φ A : Set W) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by simpa [φ] using hv⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
          simpa using hv⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
        map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
    exact hQ eInd hA.2
  · intro A₁ _ A₂ _ h
    exact φ.injective h
  · intro B hB
    rw [Finset.mem_filter] at hB
    refine ⟨φ.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply B⟩
    have eInd : H.induce (B : Set W) ≃g G.induce ((φ.symm B : Finset V) : Set V) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
          rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
          change e (e.symm w) ∈ B
          rw [e.apply_symm_apply]
          exact hw⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
        map_rel_iff' := fun {a b} ↦ e.symm.map_rel_iff }
    exact hQ eInd hB.2
  · intro A _
    simp [φ, Equiv.finsetCongr_apply]

/-- If `Q` is a graph class, then `propPoly Q` defines a graph polynomial on
`SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_propPoly {Q : GraphClass} (hQ : IsGraphClass Q) :
    IsGraphPolynomial (fun {n} ↦ propPoly Q (V := Fin n)) :=
  fun ⟨e⟩ ↦ propPoly_congr hQ e

/-- The induced-subgraph polynomial of the complement class `graphComplClass Q` on `G` equals the
induced-subgraph polynomial of `Q` on `Gᶜ`. -/
theorem propPoly_compl (Q : GraphClass) {V : Type} [Fintype V] (G : SimpleGraph V) :
    propPoly (graphComplClass Q) G = propPoly Q Gᶜ := by
  classical
  simp only [propPoly_eq_sum_filter, graphComplClass_apply, compl_induce]

private lemma isPUnique_propPoly_compl_iff (Q : GraphClass) {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsPUnique (fun {k} (H : SimpleGraph (Fin k)) ↦ propPoly (graphComplClass Q) H) G ↔
      IsPUnique (fun {k} (H : SimpleGraph (Fin k)) ↦ propPoly Q H) Gᶜ := by
  simp only [isPUnique_iff, propPoly_compl]
  constructor
  · intro hU m H hEq
    have hEq' : propPoly Q Gᶜ = propPoly Q Hᶜᶜ := by simpa only [compl_compl] using hEq
    obtain ⟨e⟩ := hU m Hᶜ hEq'
    have e' : Gᶜ ≃g H := by simpa only [compl_compl] using e.compl
    exact ⟨e'⟩
  · intro hU m H hEq
    obtain ⟨e⟩ := hU m Hᶜ hEq
    have e' : Gᶜᶜ ≃g Hᶜᶜ := e.compl
    rw [compl_compl, compl_compl] at e'
    exact ⟨e'⟩

/-- A property's induced-subgraph polynomial `propPoly Q` is weakly distinguishing if and only if
`propPoly (graphComplClass Q)` is weakly distinguishing. -/
theorem weaklyDistinguishing_propPoly_compl_iff (Q : GraphClass) :
    WeaklyDistinguishing (fun {n} ↦ propPoly (graphComplClass Q) (V := Fin n)) ↔
      WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) := by
  rw [weaklyDistinguishing_iff, weaklyDistinguishing_iff]
  have hcnt : ∀ n : ℕ,
      uniqueGraphCount (fun {k} G ↦ propPoly (graphComplClass Q) G) n =
        uniqueGraphCount (fun {k} G ↦ propPoly Q G) n := fun n ↦ by
    rw [uniqueGraphCount_def, uniqueGraphCount_def, unlabeledCount_def, unlabeledCount_def]
    let φ : UnlabeledGraph n ≃ UnlabeledGraph n :=
      { toFun := Quotient.map Compl.compl fun _ _ ⟨e⟩ ↦ ⟨e.compl⟩
        invFun := Quotient.map Compl.compl fun _ _ ⟨e⟩ ↦ ⟨e.compl⟩
        left_inv := Quotient.ind fun G ↦ by simp [compl_compl]
        right_inv := Quotient.ind fun G ↦ by simp [compl_compl] }
    refine Nat.card_congr (Equiv.subtypeEquiv φ fun C ↦ ?_)
    induction C using Quotient.inductionOn with
    | _ G =>
      change liftUnlabeled (fun H ↦ IsPUnique (fun {k} K ↦ propPoly (graphComplClass Q) K) H)
          (Quotient.mk (isoSetoid (Fin n)) G) ↔
        liftUnlabeled (fun H ↦ IsPUnique (fun {k} K ↦ propPoly Q K) H)
          (Quotient.mk (isoSetoid (Fin n)) Gᶜ)
      constructor
      · rintro ⟨G', hG', hU'⟩
        obtain ⟨e⟩ := (isoSetoid_iff G' G).mp (Quotient.exact hG')
        refine ⟨G'ᶜ, Quotient.sound ((isoSetoid_iff G'ᶜ Gᶜ).mpr ⟨e.compl⟩), ?_⟩
        exact (isPUnique_propPoly_compl_iff Q G').mp hU'
      · rintro ⟨H', hH', hU'⟩
        obtain ⟨e⟩ := (isoSetoid_iff H' Gᶜ).mp (Quotient.exact hH')
        have e' : H'ᶜ ≃g G := by simpa only [compl_compl] using e.compl
        refine ⟨H'ᶜ, Quotient.sound ((isoSetoid_iff H'ᶜ G).mpr ⟨e'⟩), ?_⟩
        refine (isPUnique_propPoly_compl_iff Q H'ᶜ).mpr ?_
        simpa only [compl_compl] using hU'
  simp_rw [hcnt]

/-! ### 4. Concrete Sanity Checks -/

private lemma not_nonempty_iso_top_bot_fin {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n))) := by
  rintro ⟨e⟩
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp
  have hadj' := e.map_rel_iff.mpr hadj
  simp at hadj'

private lemma weaklyDistinguishing_of_orderInvariant
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    (hconst : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), P G = P H) :
    WeaklyDistinguishing P := by
  rw [weaklyDistinguishing_iff]
  have hzero : ∀ n : ℕ, 2 ≤ n → uniqueGraphCount P n = 0 := fun n hn ↦ by
    rw [uniqueGraphCount_def, unlabeledCount_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨C, hC⟩ ↦ ?_⟩
    rcases hC with ⟨G, _, hU⟩
    have htop : Nonempty (G ≃g (⊤ : SimpleGraph (Fin n))) := hU n ⊤ (hconst n G ⊤)
    have hbot : Nonempty (G ≃g (⊥ : SimpleGraph (Fin n))) := hU n ⊥ (hconst n G ⊥)
    exact not_nonempty_iso_top_bot_fin hn ⟨htop.some.symm.trans hbot.some⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [hzero n hn]

/-- The constant polynomial `1` is a graph polynomial. -/
theorem isGraphPolynomial_const_one :
    IsGraphPolynomial (fun {n} (_ : SimpleGraph (Fin n)) ↦ (1 : Polynomial ℤ)) :=
  fun _ ↦ rfl

/-- The complete graph $K_2$ and edgeless graph $I_2$ are mates for the constant
polynomial `1`. -/
theorem isPMate_const_one_top_bot_two :
    IsPMate (fun {n} (_ : SimpleGraph (Fin n)) ↦ (1 : Polynomial ℤ))
      (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) :=
  ⟨rfl, not_nonempty_iso_top_bot_fin le_rfl⟩

/-- The edgeless graphs $I_0$ and $I_1$ are cross-order mates for the constant polynomial `1`. -/
theorem isPMate_const_one_bot_zero_one :
    IsPMate (fun {n} (_ : SimpleGraph (Fin n)) ↦ (1 : Polynomial ℤ))
      (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 1)) :=
  ⟨rfl, fun ⟨e⟩ ↦ by simpa using Fintype.card_congr e.toEquiv⟩

/-- The constant polynomial `1` is weakly distinguishing. -/
theorem weaklyDistinguishing_const_one :
    WeaklyDistinguishing (fun {n} (_ : SimpleGraph (Fin n)) ↦ (1 : Polynomial ℤ)) :=
  weaklyDistinguishing_of_orderInvariant fun _ _ _ ↦ rfl

/-- The vertex-order polynomial $X^{|V(G)|}$ is a graph polynomial. -/
theorem isGraphPolynomial_X_pow :
    IsGraphPolynomial (fun {n} (_ : SimpleGraph (Fin n)) ↦ (Polynomial.X : Polynomial ℤ) ^ n) :=
  fun _ ↦ rfl

/-- The complete graph $K_2$ and edgeless graph $I_2$ are mates for $X^{|V(G)|}$. -/
theorem isPMate_X_pow_top_bot_two :
    IsPMate (fun {n} (_ : SimpleGraph (Fin n)) ↦ (Polynomial.X : Polynomial ℤ) ^ n)
      (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) :=
  ⟨rfl, not_nonempty_iso_top_bot_fin le_rfl⟩

/-- The vertex-order polynomial $X^{|V(G)|}$ is weakly distinguishing. -/
theorem weaklyDistinguishing_X_pow :
    WeaklyDistinguishing
      (fun {n} (_ : SimpleGraph (Fin n)) ↦ (Polynomial.X : Polynomial ℤ) ^ n) :=
  weaklyDistinguishing_of_orderInvariant fun _ _ _ ↦ rfl

/-- On the universal class `fun _ ↦ True`, `WeaklyDistinguishingOn` coincides with
`WeaklyDistinguishing` (positive witness on `1`). -/
theorem weaklyDistinguishingOn_const_one_univ :
    WeaklyDistinguishingOn (fun {n} (_ : SimpleGraph (Fin n)) ↦ (1 : Polynomial ℤ))
      (fun _ ↦ True) := by
  rw [weaklyDistinguishingOn_iff]
  refine ⟨Filter.Eventually.of_forall fun n ↦ ?_, ?_⟩
  · rw [unlabeledCount_congr (Q := fun _ ↦ True) (fun C ↦ liftUnlabeled_true C),
      unlabeledCount_true]
    exact unlabeledGraphCount_pos n
  · have hcongr : ∀ n : ℕ,
        (uniqueGraphInCount (fun {k} (_ : SimpleGraph (Fin k)) ↦ (1 : Polynomial ℤ))
          (fun _ ↦ True) n : ℝ) /
          (unlabeledCount (liftUnlabeled (fun _ ↦ True)) n : ℝ) =
        (uniqueGraphCount (fun {k} (_ : SimpleGraph (Fin k)) ↦ (1 : Polynomial ℤ)) n : ℝ) /
          (unlabeledGraphCount n : ℝ) := fun n ↦ by
      rw [uniqueGraphInCount_def, uniqueGraphCount_def,
        unlabeledCount_congr
          (Q := liftUnlabeled (fun G ↦
            IsPUnique (fun {k} (_ : SimpleGraph (Fin k)) ↦ (1 : Polynomial ℤ)) G))
          (fun C ↦ by simp [liftUnlabeled_true]),
        unlabeledCount_congr (Q := fun _ ↦ True) (fun C ↦ liftUnlabeled_true C),
        unlabeledCount_true]
    simpa only [hcongr] using weaklyDistinguishing_iff.mp weaklyDistinguishing_const_one

/-- Negative witness: no graph polynomial is weakly distinguishing on the empty class
`fun _ ↦ False`. -/
theorem not_weaklyDistinguishingOn_false (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) :
    ¬ WeaklyDistinguishingOn P (fun _ ↦ False) := by
  intro h
  obtain ⟨n, hn⟩ := h.eventually_pos.exists
  have hzero : unlabeledCount (liftUnlabeled (fun _ ↦ False)) n = 0 := by
    rw [unlabeledCount_congr (Q := fun _ ↦ False) (fun C ↦ liftUnlabeled_false C),
      unlabeledCount_false]
  omega

/-- Negative witness: no graph polynomial is weakly distinguishing on a finite-order-bounded
class `fun {n} _ ↦ n ≤ 3`. -/
theorem not_weaklyDistinguishingOn_le_three
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ) :
    ¬ WeaklyDistinguishingOn P (fun {n} _ ↦ n ≤ 3) := by
  intro h
  obtain ⟨n, hn4, hpos⟩ := (h.eventually_pos.and (Filter.eventually_ge_atTop 4)).exists
  have hzero : unlabeledCount (liftUnlabeled (fun {m} (_ : SimpleGraph (Fin m)) ↦ m ≤ 3)) n =
      0 := by
    have hempty : ∀ C : UnlabeledGraph n,
        ¬ liftUnlabeled (fun {m} (_ : SimpleGraph (Fin m)) ↦ m ≤ 3) C := fun C ⟨_, _, hle⟩ ↦ by
      omega
    rw [unlabeledCount_congr (Q := fun _ ↦ False) (fun C ↦ iff_false_intro (hempty C)),
      unlabeledCount_false]
  omega

end Papers.arxiv_1810_13300
