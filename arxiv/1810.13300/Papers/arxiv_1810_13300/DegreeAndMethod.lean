module

public import Mathlib.Analysis.Real.Pi.Wallis
public import Papers.arxiv_1810_13300.Defs

import PaperLib.Combinatorics.SimpleGraph.RandomGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Degree Polynomial, General Method, and Graph-Class Generating Functions

Formalization of Sections 3, 4, and the corresponding statements from Section 1 of
Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
Discrete Mathematics & Theoretical Computer Science 21(1) (2019), arXiv:1810.13300
(`DP3polFinal.tex`; source distributed under CC0 1.0,
`https://creativecommons.org/publicdomain/zero/1.0/`).

## Main declarations

- **The degree polynomial (`Section 3` and `Section 1`)**:
  - `degPoly`, `degPoly_def`, `degPoly_eq_sum`,
    `degPoly_of_isEmpty`, `degPoly_coeff`,
    `degPoly_coeff_nonneg`, `degPoly_coeff_le`,
    `degPoly_coeff_eq_zero_of_le`, `degPoly_natDegree_lt`,
    `degPoly_natDegree_le`, `degPoly_congr`,
    `isGraphPolynomial_degPoly`
  - `polyImageCount_degPoly_le`
  - `disjointTriangleEdge`, `isPMate_degPoly_pathGraph_five`
  - `theorem_deg`, `theorem_deg_almostAll`,
    `theorem_deg_almostAllUnlabeled`
- **General counting method (`Section 4`)**:
  - `lemma_1`, `lemma_1_of_polyImageCountIn`
  - `lemma_2`, `lemma_2_nat`
- **Independence/clique functions and `theorem_classes` (`Sections 1 and 4`)**:
  - `IsIndepFunc`, `isIndepFunc_def`, `isIndepFunc_iff`,
    `isIndepFunc_iff_le_indepNum`, `IsIndepFunc.le_indepNum`
  - `IsCliqueFunc`, `isCliqueFunc_def`, `isCliqueFunc_iff`,
    `isCliqueFunc_iff_le_cliqueNum`, `IsCliqueFunc.le_cliqueNum`,
    `isIndepFunc_graphComplClass_iff`,
    `isCliqueFunc_graphComplClass_iff`
  - `theorem_bollobas_cliques`, `theorem_bollobas_cliques_unlabeled`,
    `theorem_frieze_repaired`, `theorem_frieze_repaired_unlabeled`,
    `almostAll_indepNum_le_four_log_half`,
    `not_almostAll_four_log_half_le_indepNum`
  - `theorem_classes`, `weaklyDistinguishing_propPoly_colorable_two`

## Source correspondence

Formalizes Sections 3–4 and Section 1 (Theorem 1, Definition 1, Theorem 3) of `DP3polFinal.tex`
(all declarations in `namespace Papers.arxiv_1810_13300`):
- Section 1 (Theorem 1, lines 118–131) & Section 3 (Definition 4, lines 241–265): `degPoly` and
  API, `polyImageCount_degPoly_le`, `isPMate_degPoly_pathGraph_five`, `theorem_deg`,
  `theorem_deg_almostAll`, `theorem_deg_almostAllUnlabeled`.
- Section 4 (Lemma 6, lines 273–292): `lemma_1`, `lemma_1_of_polyImageCountIn`.
- Section 4 (Lemma 7, lines 295–323): `lemma_2`, `lemma_2_nat`.
- Section 1 (Definition 1 and Theorem 3, lines 152–172) & Section 4 (Theorem 8, Theorem 9, and
  Theorem 3, lines 334–372): `IsIndepFunc`, `IsCliqueFunc`, `theorem_bollobas_cliques`,
  `theorem_frieze_repaired`, `almostAll_indepNum_le_four_log_half`, `theorem_classes`, and
  `weaklyDistinguishing_propPoly_colorable_two`.

## Formalization notes

1. In `DP3polFinal.tex` (Section 4, Theorem 8, lines 342–346), Frieze's bound is cited for
   $G(n, 1/2)$ as $\alpha(G) \approx 4 \log(n/2)$. By complement symmetry of $G(n, 1/2)$,
   $\alpha(G)$ has the same distribution as $\omega(G)$ and instead concentrates around
   $(2 / \log 2) \log n$ (`theorem_frieze_repaired`). Because $2 / \log 2 < 4$, the upper bound
   $\alpha(G) \le 4 \log(n/2) + 1/10$ used downstream still holds asymptotically almost surely
   (`almostAll_indepNum_le_four_log_half`), while the asymptotic lower bound around
   $4 \log(n/2)$ fails (`not_almostAll_four_log_half_le_indepNum`).
2. In Section 4 (Lemma 7, lines 295–323), the statement omits a lower bound `1 ≤ f n` and writes
   $\binom{n}{f(n)}$ without floor brackets for real-valued $f$. We state both `lemma_2` (using
   $\lfloor f(n) \rfloor_+$) and `lemma_2_nat` with explicit `∀ᶠ n in Filter.atTop, 1 ≤ f n`.
3. In Section 4 (proof of Theorem 3, lines 364–368), the bound
   $|V(H)| \le 4 \log(n/2) + \epsilon$ omits the factor $a$ from $f(|V(H)|) \ge |V(H)| / a$;
   restoring $a$ gives $|V(H)| \le a \cdot \alpha(G) = O(\log n)$, so Lemma 7 still applies and
   Theorem 3 remains valid (`theorem_classes`).
-/

public section

namespace Papers.arxiv_1810_13300

open SimpleGraph

open Filter Asymptotics
open scoped Topology

/-! ### 1. The Degree Polynomial (`Section 3`) -/

section DegreePolynomial

/-- The **degree polynomial** $\mathrm{Deg}(G; X) = \sum_{v \in V(G)} X^{\deg_G(v)}$ of a finite
simple graph `G`. -/
@[expose]
noncomputable def degPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∑ v : V, Polynomial.X ^ G.degree v

/-- Definitional unfolding lemma for `degPoly`. -/
theorem degPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    degPoly G =
      (let _ : DecidableRel G.Adj := Classical.decRel G.Adj
       ∑ v : V, Polynomial.X ^ G.degree v) := rfl

/-- Expression for `degPoly` using an arbitrary `DecidableRel G.Adj` instance. -/
theorem degPoly_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degPoly G = ∑ v : V, Polynomial.X ^ G.degree v := by
  rw [degPoly_def]
  dsimp only
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  congr 1
  exact Subsingleton.elim _ _

/-- The degree polynomial of a graph on an empty vertex type is `0`. -/
@[simp]
theorem degPoly_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    degPoly G = 0 := by
  classical
  rw [degPoly_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]

/-- The `k`-th coefficient of `degPoly G` is the number of vertices of `G` of degree `k`. -/
theorem degPoly_coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (degPoly G).coeff k = (Nat.card {v : V // (G.neighborSet v).ncard = k} : ℤ) := by
  classical
  rw [degPoly_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, ← G.ncard_neighborSet]
  have hsum :
      (∑ v : V, if k = (G.neighborSet v).ncard then (1 : ℤ) else 0) =
        (((Finset.univ : Finset V).filter (fun v : V ↦ (G.neighborSet v).ncard = k)).card :
          ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext v
    simp [eq_comm]
  rw [hsum, ← Fintype.card_eq_nat_card, Fintype.card_subtype]

/-- Every coefficient of `degPoly G` is non-negative. -/
theorem degPoly_coeff_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ (degPoly G).coeff k := by
  rw [degPoly_coeff]
  exact Int.natCast_nonneg _

/-- Every coefficient of `degPoly G` is at most the number of vertices `Fintype.card V`. -/
theorem degPoly_coeff_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (degPoly G).coeff k ≤ (Fintype.card V : ℤ) := by
  rw [degPoly_coeff]
  exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans_eq
    (Nat.card_eq_fintype_card (α := V))

/-- The `k`-th coefficient of `degPoly G` vanishes whenever `Fintype.card V ≤ k`. -/
theorem degPoly_coeff_eq_zero_of_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : (degPoly G).coeff k = 0 := by
  classical
  rw [degPoly_coeff]
  have hempty : IsEmpty {v : V // (G.neighborSet v).ncard = k} := ⟨fun ⟨v, hv⟩ ↦ by
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    rw [← G.ncard_neighborSet, hv] at hlt
    omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), Int.natCast_zero]

/-- The degree of `degPoly G` is at most `Fintype.card V - 1`. -/
theorem degPoly_natDegree_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degPoly G).natDegree ≤ Fintype.card V - 1 := by
  classical
  rw [degPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ ↦ ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v))

/-- On a nonempty vertex set, the degree of `degPoly G` is strictly less than `Fintype.card V`. -/
theorem degPoly_natDegree_lt {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (degPoly G).natDegree < Fintype.card V :=
  (degPoly_natDegree_le G).trans_lt (Nat.sub_lt Fintype.card_pos one_pos)

/-- Isomorphic finite simple graphs have equal degree polynomials. -/
theorem degPoly_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : degPoly G = degPoly H := by
  classical
  rw [degPoly_eq_sum, degPoly_eq_sum]
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq v]

/-- The degree polynomial is a graph polynomial on `SimpleGraph (Fin n)`. -/
theorem isGraphPolynomial_degPoly :
    IsGraphPolynomial (fun {n} (G : SimpleGraph (Fin n)) ↦ degPoly G) :=
  fun ⟨e⟩ ↦ degPoly_congr e

/-- Counting bound $\beta_{\mathrm{Deg}}(n) \le (n + 1)^n$ on the number of degree polynomials
attained by graphs of order at most `n`. -/
theorem polyImageCount_degPoly_le (n : ℕ) :
    polyImageCount (fun {k} (G : SimpleGraph (Fin k)) ↦ degPoly G) n ≤ (n + 1) ^ n := by
  rw [polyImageCount_def]
  let S := {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), degPoly G = p}
  let φ : S → (Fin n → Fin (n + 1)) := fun p i ↦ ⟨(p.1.coeff i.1).toNat, by
    rcases p.2 with ⟨m, hm, G, hp⟩
    rw [← hp]
    have hnn : 0 ≤ (degPoly G).coeff i.1 := degPoly_coeff_nonneg G i.1
    have hle : (degPoly G).coeff i.1 ≤ (m : ℤ) := by
      simpa using degPoly_coeff_le G i.1
    omega⟩
  have hφ : Function.Injective φ := fun p₁ p₂ h ↦ Subtype.ext <|
      AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
    change p₁.1.coeff k = p₂.1.coeff k
    rcases lt_or_ge k n with hk | hk
    · have hk_eq := congrArg Fin.val (congrFun h ⟨k, hk⟩)
      dsimp only [φ] at hk_eq
      rcases p₁.2 with ⟨m₁, _, G₁, hp₁⟩
      rcases p₂.2 with ⟨m₂, _, G₂, hp₂⟩
      rw [← hp₁, ← hp₂] at hk_eq ⊢
      have h1 := degPoly_coeff_nonneg G₁ k
      have h2 := degPoly_coeff_nonneg G₂ k
      omega
    · rcases p₁.2 with ⟨m₁, hm₁, G₁, hp₁⟩
      rcases p₂.2 with ⟨m₂, hm₂, G₂, hp₂⟩
      rw [← hp₁, ← hp₂, degPoly_coeff_eq_zero_of_le G₁ (by simpa using hm₁.trans hk),
        degPoly_coeff_eq_zero_of_le G₂ (by simpa using hm₂.trans hk)]
  exact (Nat.card_le_card_of_injective φ hφ).trans_eq (by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin])

/-- The disjoint union $K_3 \sqcup K_2$ realized on `Fin 5` (triangle on `{0, 1, 2}` and single
edge `{3, 4}`). -/
@[expose]
def disjointTriangleEdge : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact hne rfl⟩

/-- Definitional unfolding lemma for `disjointTriangleEdge`. -/
theorem disjointTriangleEdge_def :
    disjointTriangleEdge =
      { Adj := fun u v : Fin 5 ↦
          (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
          (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact hne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `disjointTriangleEdge`. -/
@[simp, grind =]
theorem disjointTriangleEdge_adj (u v : Fin 5) :
    disjointTriangleEdge.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) := Iff.rfl

/-- Decidable adjacency instance for `disjointTriangleEdge`. -/
instance instDecidableRelDisjointTriangleEdgeAdj : DecidableRel disjointTriangleEdge.Adj :=
  fun u v ↦ decidable_of_iff' _ (disjointTriangleEdge_adj u v)

private lemma degPoly_pathGraph_five :
    degPoly (pathGraph 5) = 2 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [degPoly_eq_sum, Fin.sum_univ_five]
  have hd : ∀ v : Fin 5, (pathGraph 5).degree v =
      (Finset.univ.filter ((pathGraph 5).Adj v)).card := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp_rw [hd]
  have h0 : (Finset.univ.filter ((pathGraph 5).Adj 0)).card = 1 := by decide
  have h1 : (Finset.univ.filter ((pathGraph 5).Adj 1)).card = 2 := by decide
  have h2 : (Finset.univ.filter ((pathGraph 5).Adj 2)).card = 2 := by decide
  have h3 : (Finset.univ.filter ((pathGraph 5).Adj 3)).card = 2 := by decide
  have h4 : (Finset.univ.filter ((pathGraph 5).Adj 4)).card = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  ring

private lemma degPoly_disjointTriangleEdge :
    degPoly disjointTriangleEdge = 2 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [degPoly_eq_sum, Fin.sum_univ_five]
  have hd : ∀ v : Fin 5, disjointTriangleEdge.degree v =
      (Finset.univ.filter (disjointTriangleEdge.Adj v)).card := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp_rw [hd]
  have h0 : (Finset.univ.filter (disjointTriangleEdge.Adj 0)).card = 2 := by decide
  have h1 : (Finset.univ.filter (disjointTriangleEdge.Adj 1)).card = 2 := by decide
  have h2 : (Finset.univ.filter (disjointTriangleEdge.Adj 2)).card = 2 := by decide
  have h3 : (Finset.univ.filter (disjointTriangleEdge.Adj 3)).card = 1 := by decide
  have h4 : (Finset.univ.filter (disjointTriangleEdge.Adj 4)).card = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  ring

private lemma not_connected_disjointTriangleEdge : ¬ disjointTriangleEdge.Connected := by
  intro hc
  obtain ⟨w⟩ := hc.preconnected 0 3
  have hstay : ∀ {u v : Fin 5} (p : disjointTriangleEdge.Walk u v), u.val < 3 → v.val < 3 := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons a b c hab _ ih =>
      apply ih
      rcases (disjointTriangleEdge_adj a b).mp hab with ⟨_, hb, _⟩ | ⟨ha, _, _⟩
      · exact hb
      · omega
  have h3 := hstay w (by decide)
  omega

/-- Concrete `degPoly`-mate witness on `Fin 5`: the path graph `P₅` and the disjoint union
`K₃ ⊔ K₂` (`disjointTriangleEdge`) have identical degree polynomial `2 X + 3 X²` while being
non-isomorphic (`P₅` is connected and `K₃ ⊔ K₂` is disconnected). -/
theorem isPMate_degPoly_pathGraph_five :
    IsPMate (fun {k} (G : SimpleGraph (Fin k)) ↦ degPoly G) (pathGraph 5) disjointTriangleEdge := by
  rw [isPMate_iff]
  refine ⟨degPoly_pathGraph_five.trans degPoly_disjointTriangleEdge.symm, fun ⟨e⟩ ↦ ?_⟩
  have hc5 : (pathGraph 5).Connected := connected_pathGraph.mpr (by decide)
  exact not_connected_disjointTriangleEdge (e.connected_iff.mp hc5)

private lemma tendsto_add_one_pow_two_mul_div_two_pow_choose_two :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ n.choose 2) atTop (nhds 0) := by
  let r : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) / (2 : ℝ) ^ ((n - 1) / 4)
  have hr4_le : ∀ n ≥ 4, r n ^ 4 ≤ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := fun n hn ↦ by
    have h4 : n - 4 ≤ ((n - 1) / 4) * 4 := by omega
    have hpow : (2 : ℝ) ^ (n - 4) ≤ ((2 : ℝ) ^ ((n - 1) / 4)) ^ 4 := by
      rw [← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) h4
    have h2n : (2 : ℝ) ^ n = 16 * (2 : ℝ) ^ (n - 4) := by
      have : n = 4 + (n - 4) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hn1 : (n + 1 : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
      have hn1' : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      calc (n + 1 : ℝ) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hn1' 4
        _ = 16 * (n : ℝ) ^ 4 := by ring
    have hpos4 : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
    calc r n ^ 4 = (n + 1 : ℝ) ^ 4 / ((2 : ℝ) ^ ((n - 1) / 4)) ^ 4 := by dsimp [r]; rw [div_pow]
      _ ≤ (n + 1 : ℝ) ^ 4 / (2 : ℝ) ^ (n - 4) :=
          div_le_div_of_nonneg_left (by positivity) hpos4 hpow
      _ ≤ (16 * (n : ℝ) ^ 4) / (2 : ℝ) ^ (n - 4) :=
          div_le_div_of_nonneg_right hn1 hpos4.le
      _ = 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := by rw [h2n]; field_simp [hpos4.ne']; ring
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have hlim4 : Tendsto (fun n : ℕ ↦ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_div_two_pow 4).const_mul (256 : ℝ)
    rw [Metric.tendsto_atTop] at hlim4 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim4 (ε ^ 4) (pow_pos hε 4)
    refine ⟨max N 4, fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := le_of_max_le_right hn
    have hdist : 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) < ε ^ 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 256 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n))] using hN n (le_of_max_le_left hn)
    have hr_lt : r n ^ 4 < ε ^ 4 := (hr4_le n hn4).trans_lt hdist
    have hr_nn : 0 ≤ r n := by dsimp [r]; positivity
    simpa [Real.dist_eq, abs_of_nonneg hr_nn] using lt_of_pow_lt_pow_left₀ 4 hε.le hr_lt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hr_tendsto
  filter_upwards [eventually_ge_atTop 1, hr_tendsto.eventually (Iic_mem_nhds zero_lt_one)]
    with n hn1 hr1
  have hexp : 2 * n * ((n - 1) / 4) ≤ n.choose 2 := by
    have h1 : 4 * ((n - 1) / 4) ≤ n - 1 := Nat.mul_div_le (n - 1) 4
    have h2 : 2 * (2 * n * ((n - 1) / 4)) = n * (4 * ((n - 1) / 4)) := by ring
    have h3 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have h4 : n * (4 * ((n - 1) / 4)) ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
    omega
  have hpow_le : (((2 : ℝ) ^ ((n - 1) / 4)) ^ (2 * n)) ≤ (2 : ℝ) ^ n.choose 2 := by
    rw [← pow_mul, mul_comm ((n - 1) / 4) (2 * n)]
    exact pow_le_pow_right₀ (by norm_num) hexp
  calc ((n + 1 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ n.choose 2
      ≤ ((n + 1 : ℝ) ^ (2 * n)) / ((2 : ℝ) ^ ((n - 1) / 4)) ^ (2 * n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = r n ^ (2 * n) := by dsimp [r]; rw [div_pow]
    _ ≤ r n ^ 1 := pow_le_pow_of_le_one (by dsimp [r]; positivity) hr1 (by omega)
    _ = r n := pow_one _

/-- **Weak distinguishability of the degree polynomial**: `degPoly` is weakly distinguishing. -/
theorem theorem_deg :
    WeaklyDistinguishing (fun {n} (G : SimpleGraph (Fin n)) ↦ degPoly G) := by
  refine weaklyDistinguishing_of_tendsto_polyImageCount_div isGraphPolynomial_degPoly ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    tendsto_add_one_pow_two_mul_div_two_pow_choose_two
  filter_upwards with n
  have hpoly : (polyImageCount (fun {k} (G : SimpleGraph (Fin k)) ↦ degPoly G) n : ℝ) ≤
      ((n + 1 : ℝ) ^ n) := by
    exact_mod_cast polyImageCount_degPoly_le n
  have hfac : (n.factorial : ℝ) ≤ (n + 1 : ℝ) ^ n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans
      (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have hunlab : (2 : ℝ) ^ n.choose 2 ≤ (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) := by
    exact_mod_cast two_pow_choose_two_le_factorial_mul_unlabeledGraphCount n
  have hu_pos : (0 : ℝ) < (unlabeledGraphCount n : ℝ) :=
    Nat.cast_pos.mpr (unlabeledGraphCount_pos n)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n.choose 2 := by positivity
  calc (polyImageCount (fun {k} (G : SimpleGraph (Fin k)) ↦ degPoly G) n : ℝ) /
        (unlabeledGraphCount n : ℝ)
      ≤ ((n + 1 : ℝ) ^ n) / (unlabeledGraphCount n : ℝ) :=
        div_le_div_of_nonneg_right hpoly hu_pos.le
    _ ≤ ((n + 1 : ℝ) ^ n * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2 := by
        rw [div_le_div_iff₀ hu_pos h2_pos]
        calc (n + 1 : ℝ) ^ n * (2 : ℝ) ^ n.choose 2
            ≤ (n + 1 : ℝ) ^ n * ((n.factorial : ℝ) * (unlabeledGraphCount n : ℝ)) :=
              mul_le_mul_of_nonneg_left hunlab (by positivity)
          _ = (n + 1 : ℝ) ^ n * (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) := by ring
    _ ≤ ((n + 1 : ℝ) ^ n * (n + 1 : ℝ) ^ n) / (2 : ℝ) ^ n.choose 2 := by
        gcongr
    _ = ((n + 1 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ n.choose 2 := by rw [← pow_add, two_mul]

/-- Almost all labeled simple graphs have a `degPoly`-mate. -/
theorem theorem_deg_almostAll :
    AlmostAll (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ degPoly K) G H) :=
  (weaklyDistinguishing_iff_almostAll_hasPMate isGraphPolynomial_degPoly).mp theorem_deg

/-- Almost all unlabeled simple graphs have a `degPoly`-mate. -/
theorem theorem_deg_almostAllUnlabeled :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦ ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      IsPMate (fun {k} (K : SimpleGraph (Fin k)) ↦ degPoly K) G H)) :=
  (weaklyDistinguishing_iff_almostAllUnlabeled_hasPMate isGraphPolynomial_degPoly).mp theorem_deg

end DegreePolynomial

/-! ### 2. General Counting Method (`Section 4`, Lemmas 6 and 7) -/

section GeneralMethod

/-- **General method reduction (Lemma 6)**: if almost all unlabeled graphs lie in `C` and the
proportion of `P`-unique graphs in `C` tends to `0`, then `P` is weakly distinguishing. -/
theorem lemma_1
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ}
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hC_ae : AlmostAllUnlabeled (liftUnlabeled C))
    (hU : Tendsto (fun n ↦ (uniqueGraphInCount P C n : ℝ) / (unlabeledGraphCount n : ℝ))
      atTop (nhds 0)) :
    WeaklyDistinguishing P := by
  rw [weaklyDistinguishing_iff]
  have hcomp : Tendsto
      (fun n ↦ 1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ))
      atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (almostAllUnlabeled_iff.mp hC_ae)
  have hsum_lim : Tendsto
      (fun n ↦ (uniqueGraphInCount P C n : ℝ) / (unlabeledGraphCount n : ℝ) +
        (1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ)))
      atTop (nhds 0) := by
    simpa only [add_zero] using hU.add hcomp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum_lim
  filter_upwards with n
  have hpart := unlabeledCount_inter_add_sdiff
    (liftUnlabeled (fun G ↦ IsPUnique P G)) (liftUnlabeled C) n
  have hsdiff : unlabeledCount (fun x ↦ liftUnlabeled (fun G ↦ IsPUnique P G) x ∧
      ¬ liftUnlabeled C x) n ≤ unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n :=
    unlabeledCount_mono fun _ hx ↦ hx.2
  have hnot := unlabeledCount_add_not (liftUnlabeled C) n
  have hu_pos : (0 : ℝ) < (unlabeledGraphCount n : ℝ) :=
    Nat.cast_pos.mpr (unlabeledGraphCount_pos n)
  have hle_nat : uniqueGraphCount P n ≤
      uniqueGraphInCount P C n + unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n := by
    rw [uniqueGraphCount_def, uniqueGraphInCount_def]
    omega
  have hleR : (uniqueGraphCount P n : ℝ) ≤ (uniqueGraphInCount P C n : ℝ) +
      ((unlabeledGraphCount n : ℝ) - (unlabeledCount (liftUnlabeled C) n : ℝ)) := by
    have h1 : (uniqueGraphCount P n : ℝ) ≤ (uniqueGraphInCount P C n : ℝ) +
        (unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n : ℝ) := by
      exact_mod_cast hle_nat
    have h2 : (unlabeledCount (liftUnlabeled C) n : ℝ) +
        (unlabeledCount (fun x ↦ ¬ liftUnlabeled C x) n : ℝ) = (unlabeledGraphCount n : ℝ) := by
      exact_mod_cast hnot
    linarith
  calc (uniqueGraphCount P n : ℝ) / (unlabeledGraphCount n : ℝ)
      ≤ ((uniqueGraphInCount P C n : ℝ) +
          ((unlabeledGraphCount n : ℝ) - (unlabeledCount (liftUnlabeled C) n : ℝ))) /
          (unlabeledGraphCount n : ℝ) := div_le_div_of_nonneg_right hleR hu_pos.le
    _ = (uniqueGraphInCount P C n : ℝ) / (unlabeledGraphCount n : ℝ) +
          (1 - (unlabeledCount (liftUnlabeled C) n : ℝ) / (unlabeledGraphCount n : ℝ)) := by
        field_simp [hu_pos.ne']

/-- **General method image-count reduction**: if `P` is a graph polynomial, `C` is isomorphism-
invariant and holds for almost all unlabeled graphs, and `polyImageCountIn P C n = o(u_n)`, then
`P` is weakly distinguishing. -/
theorem lemma_1_of_polyImageCountIn
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Polynomial ℤ} (hP : IsGraphPolynomial P)
    {C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hC_iso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (C G ↔ C H))
    (hC_ae : AlmostAllUnlabeled (liftUnlabeled C))
    (hI : Tendsto (fun n ↦ (polyImageCountIn P C n : ℝ) / (unlabeledGraphCount n : ℝ))
      atTop (nhds 0)) :
    WeaklyDistinguishing P := by
  refine lemma_1 hC_ae ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hI
  filter_upwards with n
  gcongr
  exact uniqueGraphInCount_le_polyImageCountIn hP hC_iso n

private lemma tendsto_log_pow_div_nat (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ d / (n : ℝ)) atTop (nhds 0) := by
  have h1 : 0 < (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by positivity
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop h1).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop h1).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log n / (n : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ d *
        (n : ℝ) ^ (-((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using hrem
    · simpa [zero_pow hd.ne'] using (hdiv.pow d).mul hrem
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : -(((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * (d : ℝ)) +
      -((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) = -1 := by
    field_simp [hd1]; push_cast; ring
  calc (Real.log n / (n : ℝ) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ d *
        (n : ℝ) ^ (-((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))
      = (Real.log n) ^ d *
          ((n : ℝ) ^ (-(((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * (d : ℝ))) *
            (n : ℝ) ^ (-((1 : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((n : ℝ) ^ _) d,
            ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le, mul_assoc]
    _ = (Real.log n) ^ d / (n : ℝ) := by
          rw [← Real.rpow_add hn, hexp, Real.rpow_neg_one, div_eq_mul_inv]

/-- **Binomial-power asymptotic bound (Lemma 7, real-valued `f`)**: if `1 ≤ f n` eventually and
`f n ≤ C * (Real.log n) ^ d` eventually, then
`(n.choose ⌊f n⌋₊) ^ (f n) ≤ (n / f n) ^ (f n + n * f n) / ((2π) ^ (f n / 2) * n ^ (f n / 2))`
eventually. -/
theorem lemma_2 {f : ℕ → ℝ} (hf_pos : ∀ᶠ n in atTop, 1 ≤ f n)
    (hf_log : ∃ (C : ℝ) (d : ℕ), ∀ᶠ n in atTop, f n ≤ C * (Real.log n) ^ d) :
    ∀ᶠ n in atTop,
      ((n.choose ⌊f n⌋₊ : ℝ) ^ (f n)) ≤
        ((n : ℝ) / f n) ^ (f n + n * f n) /
          ((2 * Real.pi) ^ (f n / 2) * (n : ℝ) ^ (f n / 2)) := by
  obtain ⟨C, d, hC_log⟩ := hf_log
  have hlim : Tendsto (fun n : ℕ ↦ C * (Real.log n) ^ d / (n : ℝ)) atTop (nhds 0) := by
    simpa [mul_div_assoc] using (tendsto_log_pow_div_nat d).const_mul C
  have he_pos : (0 : ℝ) < 1 / (2 * Real.exp 1) := by positivity
  filter_upwards [hf_pos, hC_log, eventually_ge_atTop 2,
    hlim.eventually (Iic_mem_nhds he_pos)] with n hf1 hfn_log hn2 hratio
  set k : ℕ := ⌊f n⌋₊
  set r : ℝ := (n : ℝ) / f n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hf_pos_n : 0 < f n := by linarith
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hf1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le_f : (k : ℝ) ≤ f n := Nat.floor_le hf_pos_n.le
  have hf_le_2k : f n ≤ 2 * (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (f n)
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hfn_div_n : f n / (n : ℝ) ≤ 1 / (2 * Real.exp 1) :=
    (div_le_div_of_nonneg_right hfn_log hn_pos.le).trans hratio
  have hr_ge_2e : 2 * Real.exp 1 ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ hf_pos_n]
    have h1 : f n ≤ 1 / (2 * Real.exp 1) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hfn_div_n
    calc (2 * Real.exp 1) * f n
        ≤ (2 * Real.exp 1) * (1 / (2 * Real.exp 1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) := by field_simp [(Real.exp_pos 1).ne']
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hr_ge_2 : 2 ≤ r := le_trans (by linarith) hr_ge_2e
  have hr_ge_1 : 1 ≤ r := le_trans one_le_two hr_ge_2
  have h2k_le_n : 2 * k ≤ n := by
    have h2fn : 2 * f n ≤ (n : ℝ) := by
      have h1 : 2 * f n ≤ (2 * Real.exp 1) * f n :=
        mul_le_mul_of_nonneg_right (by linarith) hf_pos_n.le
      have h2 : (2 * Real.exp 1) * f n ≤ (n : ℝ) := (le_div_iff₀ hf_pos_n).mp hr_ge_2e
      linarith
    exact_mod_cast (by linarith : (2 * k : ℝ) ≤ (n : ℝ))
  have hk_le_n : k ≤ n := by omega
  have hroot : (n.choose k : ℝ) ≤ r ^ (1 + n) / Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
      Nat.choose_le_pow_div k n
    have hstirl : Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≤
        (k.factorial : ℝ) := Stirling.le_factorial_stirling k
    have hst_pos : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
      positivity
    have hdiv_st : (n : ℝ) ^ k / (k.factorial : ℝ) ≤
        (n : ℝ) ^ k / (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
      div_le_div_of_nonneg_left (by positivity) hst_pos hstirl
    have hsqrt_id : Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt ((n : ℝ) / (k : ℝ)) =
        Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hk_pos.ne']
    have hsqrt_le_r : Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ r := by
      have hnk_le : (n : ℝ) / (k : ℝ) ≤ 2 * r := by
        have hf_div_k : f n / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr hf_le_2k
        calc (n : ℝ) / (k : ℝ) = ((n : ℝ) / f n) * (f n / (k : ℝ)) := by
              field_simp [hf_pos_n.ne', hk_pos.ne']
          _ = r * (f n / (k : ℝ)) := rfl
          _ ≤ r * 2 := mul_le_mul_of_nonneg_left hf_div_k (by positivity)
          _ = 2 * r := by ring
      have hsq : Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ Real.sqrt (r ^ 2) := by
        refine Real.sqrt_le_sqrt (hnk_le.trans ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hr_ge_2 (by positivity)
      simpa [Real.sqrt_sq (by positivity : 0 ≤ r)] using hsq
    have hpow_fk : ((f n / (k : ℝ)) * Real.exp 1) ^ k ≤ r ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hf_div_k : f n / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr hf_le_2k
      calc (f n / (k : ℝ)) * Real.exp 1 ≤ 2 * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hf_div_k (by positivity)
        _ ≤ r := hr_ge_2e
    have hrew : (n : ℝ) ^ k / (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) =
        (r ^ k * ((f n / (k : ℝ)) * Real.exp 1) ^ k * Real.sqrt ((n : ℝ) / (k : ℝ))) /
          Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      have h1 : Real.sqrt (2 * Real.pi * (k : ℝ)) ≠ 0 := by positivity
      have h2 : Real.sqrt ((n : ℝ) / (k : ℝ)) ≠ 0 := by positivity
      have h3 : Real.sqrt (2 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
      rw [← hsqrt_id]
      dsimp only [r]
      simp_rw [mul_pow, div_pow]
      field_simp [hf_pos_n.ne', hk_pos.ne', h1, h2, Real.exp_ne_zero 1]
    have hnum_le :
        r ^ k * ((f n / (k : ℝ)) * Real.exp 1) ^ k * Real.sqrt ((n : ℝ) / (k : ℝ)) ≤
          r ^ (1 + n) := calc
      r ^ k * ((f n / (k : ℝ)) * Real.exp 1) ^ k * Real.sqrt ((n : ℝ) / (k : ℝ))
        ≤ r ^ k * r ^ k * r := by
            gcongr
      _ = r ^ (2 * k + 1) := by rw [← pow_add, ← pow_succ]; ring
      _ ≤ r ^ (1 + n) := pow_le_pow_right₀ hr_ge_1 (by omega)
    calc (n.choose k : ℝ)
        ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := hchoose
      _ ≤ (n : ℝ) ^ k / (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
          hdiv_st
      _ = (r ^ k * ((f n / (k : ℝ)) * Real.exp 1) ^ k * Real.sqrt ((n : ℝ) / (k : ℝ))) /
            Real.sqrt (2 * Real.pi * (n : ℝ)) := hrew
      _ ≤ r ^ (1 + n) / Real.sqrt (2 * Real.pi * (n : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hroot hf_pos_n.le
  refine hrpow.trans_eq ?_
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast r (1 + n), ← Real.rpow_mul (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by positivity) hn_pos.le]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1 <;> ring_nf

/-- **Binomial-power asymptotic bound (Lemma 7, `ℕ`-valued `f`)**: if `1 ≤ f n` eventually and
`f n ≤ C * (Real.log n) ^ d` eventually, then
`(n.choose (f n)) ^ (f n) ≤ (n / f n) ^ (f n + n * f n) / ((2π) ^ (f n / 2) * n ^ (f n / 2))`
eventually. -/
theorem lemma_2_nat {f : ℕ → ℕ} (hf_pos : ∀ᶠ n in atTop, 1 ≤ f n)
    (hf_log : ∃ (C : ℝ) (d : ℕ), ∀ᶠ n in atTop, (f n : ℝ) ≤ C * (Real.log n) ^ d) :
    ∀ᶠ n in atTop,
      ((n.choose (f n) : ℝ) ^ (f n)) ≤
        ((n : ℝ) / (f n : ℝ)) ^ (f n + n * f n) /
          ((2 * Real.pi) ^ ((f n : ℝ) / 2) * (n : ℝ) ^ ((f n : ℝ) / 2)) := by
  have hreal := lemma_2 (f := fun n ↦ (f n : ℝ))
    (hf_pos.mono fun n hn ↦ by exact_mod_cast hn) hf_log
  refine hreal.mono fun n hn ↦ ?_
  have hfloor : ⌊(f n : ℝ)⌋₊ = f n := Nat.floor_natCast (f n)
  rw [hfloor, Real.rpow_natCast] at hn
  have hrpow_nat : ((n : ℝ) / (f n : ℝ)) ^ ((f n : ℝ) + (n : ℝ) * (f n : ℝ)) =
      ((n : ℝ) / (f n : ℝ)) ^ (f n + n * f n) := by
    rw [← Real.rpow_natCast ((n : ℝ) / (f n : ℝ)) (f n + n * f n)]
    congr 1
    push_cast
    rfl
  rwa [hrpow_nat] at hn

end GeneralMethod

/-! ### 3. Independence/Clique Functions, Random Graph Bounds, and `theorem_classes` -/

section ClassesTheorem

/-- A function `f : ℕ → ℕ` is an **independence function** for a graph property `Q` if every finite
graph `G` in `Q` contains an independent set of size `f |V(G)|`. -/
@[expose]
def IsIndepFunc (Q : GraphClass) (f : ℕ → ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = f (Fintype.card V)

/-- Definitional unfolding lemma for `IsIndepFunc`. -/
theorem isIndepFunc_def (Q : GraphClass) (f : ℕ → ℕ) :
    IsIndepFunc Q f =
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
        ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = f (Fintype.card V)) := rfl

/-- Characterization of `IsIndepFunc`. -/
theorem isIndepFunc_iff {Q : GraphClass} {f : ℕ → ℕ} :
    IsIndepFunc Q f ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
        ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = f (Fintype.card V) := Iff.rfl

/-- An independence function `f` for `Q` lower-bounds the independence number `G.indepNum` of
every finite graph `G` in `Q`. -/
theorem IsIndepFunc.le_indepNum {Q : GraphClass} {f : ℕ → ℕ} (hf : IsIndepFunc Q f)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : Q G) :
    f (Fintype.card V) ≤ G.indepNum := by
  obtain ⟨S, hS, hcard⟩ := hf G hG
  exact hcard ▸ hS.card_le_indepNum

/-- Characterization of `IsIndepFunc` via the independence number `G.indepNum`. -/
theorem isIndepFunc_iff_le_indepNum {Q : GraphClass} {f : ℕ → ℕ} :
    IsIndepFunc Q f ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → f (Fintype.card V) ≤ G.indepNum := by
  refine ⟨fun hf _ _ G hG ↦ hf.le_indepNum G hG, fun h V _ G hG ↦ ?_⟩
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq ((h G hG).trans hT.card_eq.symm.le)
  have hS : G.IsIndepSet (S : Set V) := hT.isIndepSet.mono (Finset.coe_subset.mpr hST)
  exact ⟨S, hS, hScard⟩

/-- A function `f : ℕ → ℕ` is a **clique function** for a graph property `Q` if every finite
graph `G` in `Q` contains a clique of size `f |V(G)|`. -/
@[expose]
def IsCliqueFunc (Q : GraphClass) (f : ℕ → ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
    ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = f (Fintype.card V)

/-- Definitional unfolding lemma for `IsCliqueFunc`. -/
theorem isCliqueFunc_def (Q : GraphClass) (f : ℕ → ℕ) :
    IsCliqueFunc Q f =
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
        ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = f (Fintype.card V)) := rfl

/-- Characterization of `IsCliqueFunc`. -/
theorem isCliqueFunc_iff {Q : GraphClass} {f : ℕ → ℕ} :
    IsCliqueFunc Q f ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G →
        ∃ S : Finset V, G.IsClique (S : Set V) ∧ S.card = f (Fintype.card V) := Iff.rfl

/-- A clique function `f` for `Q` lower-bounds the clique number `G.cliqueNum` of every finite
graph `G` in `Q`. -/
theorem IsCliqueFunc.le_cliqueNum {Q : GraphClass} {f : ℕ → ℕ} (hf : IsCliqueFunc Q f)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : Q G) :
    f (Fintype.card V) ≤ G.cliqueNum := by
  obtain ⟨S, hS, hcard⟩ := hf G hG
  exact hcard ▸ hS.card_le_cliqueNum

/-- Characterization of `IsCliqueFunc` via the clique number `G.cliqueNum`. -/
theorem isCliqueFunc_iff_le_cliqueNum {Q : GraphClass} {f : ℕ → ℕ} :
    IsCliqueFunc Q f ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), Q G → f (Fintype.card V) ≤ G.cliqueNum := by
  refine ⟨fun hf _ _ G hG ↦ hf.le_cliqueNum G hG, fun h _ _ G hG ↦ ?_⟩
  obtain ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq ((h G hG).trans hT.card_eq.symm.le)
  exact ⟨S, hT.isClique.subset hST, hScard⟩

/-- An independence function for the complement class `graphComplClass Q` is equivalently a clique
function for `Q`. -/
@[simp, grind =]
theorem isIndepFunc_graphComplClass_iff (Q : GraphClass) (f : ℕ → ℕ) :
    IsIndepFunc (graphComplClass Q) f ↔ IsCliqueFunc Q f := by
  simp only [isIndepFunc_iff, isCliqueFunc_iff, graphComplClass_apply]
  constructor
  · intro h V _ G hG
    have hGc : Q Gᶜᶜ := by simpa only [compl_compl] using hG
    obtain ⟨S, hS, hcard⟩ := h Gᶜ hGc
    exact ⟨S, (isIndepSet_compl (G := G) (s := (S : Set V))).mp hS, hcard⟩
  · intro h V _ G hG
    obtain ⟨S, hS, hcard⟩ := h Gᶜ hG
    exact ⟨S, (isClique_compl (G := G) (s := (S : Set V))).mp hS, hcard⟩

/-- A clique function for the complement class `graphComplClass Q` is equivalently an independence
function for `Q`. -/
@[simp, grind =]
theorem isCliqueFunc_graphComplClass_iff (Q : GraphClass) (f : ℕ → ℕ) :
    IsCliqueFunc (graphComplClass Q) f ↔ IsIndepFunc Q f := by
  simp only [isIndepFunc_iff, isCliqueFunc_iff, graphComplClass_apply]
  constructor
  · intro h V _ G hG
    have hGc : Q Gᶜᶜ := by simpa only [compl_compl] using hG
    obtain ⟨S, hS, hcard⟩ := h Gᶜ hGc
    exact ⟨S, (isClique_compl (G := G) (s := (S : Set V))).mp hS, hcard⟩
  · intro h V _ G hG
    obtain ⟨S, hS, hcard⟩ := h Gᶜ hG
    exact ⟨S, (isIndepSet_compl (G := G) (s := (S : Set V))).mp hS, hcard⟩

/-- **Bollobás–Erdős clique number asymptotic (labeled)**: for every `ε > 0`, almost all labeled
simple graphs on `n` vertices satisfy `(1 - ε) * L n ≤ G.cliqueNum ≤ (1 + ε) * L n`, where
`L n = 2 / Real.log 2 * Real.log n`. -/
theorem theorem_bollobas_cliques (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.cliqueNum : ℝ) ∧
      (G.cliqueNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) :=
  almostAll_cliqueNum_asymptotic ε hε

/-- **Bollobás–Erdős clique number asymptotic (unlabeled)**: for every `ε > 0`, almost all unlabeled
simple graphs on `n` vertices satisfy `(1 - ε) * L n ≤ G.cliqueNum ≤ (1 + ε) * L n`, where
`L n = 2 / Real.log 2 * Real.log n`. -/
theorem theorem_bollobas_cliques_unlabeled (ε : ℝ) (hε : 0 < ε) :
    AlmostAllUnlabeled (liftUnlabeled (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.cliqueNum : ℝ) ∧
      (G.cliqueNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n))) :=
  almostAllUnlabeled_of_almostAll
    (fun e ↦ by simp only [cliqueNum_congr e]) (theorem_bollobas_cliques ε hε)

/-- **Repaired Frieze independence number asymptotic (labeled)**: for every `ε > 0`, almost all
labeled simple graphs on `n` vertices satisfy `(1 - ε) * L n ≤ G.indepNum ≤ (1 + ε) * L n`, where
`L n = 2 / Real.log 2 * Real.log n` (not `4 * Real.log (n / 2)`). -/
theorem theorem_frieze_repaired (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) :=
  almostAll_indepNum_asymptotic ε hε

/-- **Repaired Frieze independence number asymptotic (unlabeled)**: for every `ε > 0`, almost all
unlabeled simple graphs on `n` vertices satisfy `(1 - ε) * L n ≤ G.indepNum ≤ (1 + ε) * L n`,
where `L n = 2 / Real.log 2 * Real.log n`. -/
theorem theorem_frieze_repaired_unlabeled (ε : ℝ) (hε : 0 < ε) :
    AlmostAllUnlabeled (liftUnlabeled (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n))) :=
  almostAllUnlabeled_of_almostAll
    (fun e ↦ by simp only [indepNum_congr e]) (theorem_frieze_repaired ε hε)

private lemma almostAll_mono_eventually {H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAll H₁) (himp : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), H₁ G → H₂ G) :
    AlmostAll H₂ := by
  rw [almostAll_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (himp.mono fun n hn ↦ by gcongr; exact labeledGraphCount_mono (hn ·))
    (Eventually.of_forall fun n ↦ by
      rw [div_le_one (by positivity)]
      exact_mod_cast labeledGraphCount_le_two_pow_choose_two H₂ n)

/-- Since `2 / Real.log 2 < 4`, the upper bound `G.indepNum ≤ 4 * Real.log (n / 2) + 1 / 10`
holds for almost all labeled simple graphs. -/
theorem almostAll_indepNum_le_four_log_half :
    AlmostAll (fun {n} G ↦ (G.indepNum : ℝ) ≤ 4 * Real.log ((n : ℝ) / 2) + 1 / 10) := by
  refine almostAll_mono_eventually (almostAll_indepNum_le (1 / 6) (by norm_num)) ?_
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hcoeff : (1 + 1 / 6 : ℝ) * (2 / Real.log 2) < 7 / 2 := by
    have hdiv : 2 / Real.log 2 < 3 := (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
    linarith
  filter_upwards [eventually_ge_atTop 1,
    hlog_atTop.eventually_ge_atTop (8 * Real.log 2)] with n hn1 hlog_ge G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h1 : (1 + 1 / 6 : ℝ) * (2 / Real.log 2 * Real.log n) ≤ (7 / 2) * Real.log n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff.le hlog_nn
  have hlog_half : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
    Real.log_div hn_pos.ne' two_ne_zero
  rw [hlog_half]
  linarith

/-- Witness to the Frieze constant erratum in `DP3polFinal.tex`: the asymptotic lower bound
`3.6 * Real.log (n / 2) ≤ G.indepNum` fails to hold for almost all graphs (because `α(G)`
concentrates around `2 / Real.log 2 * Real.log n ≈ 2.885 * Real.log n`). -/
theorem not_almostAll_four_log_half_le_indepNum :
    ¬ AlmostAll (fun {n} G ↦
      (1 - 1 / 10 : ℝ) * (4 * Real.log ((n : ℝ) / 2)) ≤ (G.indepNum : ℝ)) := by
  intro hbad
  have hinter := almostAll_inter hbad (almostAll_indepNum_le (1 / 10) (by norm_num))
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hcoeff : (1 + 1 / 10 : ℝ) * (2 / Real.log 2) < 33 / 10 := by
    have hdiv : 2 / Real.log 2 < 3 := (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
    linarith
  have hbot : AlmostAll (fun _ ↦ False) := by
    refine almostAll_mono_eventually hinter ?_
    filter_upwards [eventually_ge_atTop 2,
      hlog_atTop.eventually_ge_atTop (20 * Real.log 2)] with n hn2 hlog_ge G ⟨hlo, hhi⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hupper : (G.indepNum : ℝ) ≤ (33 / 10) * Real.log n :=
      hhi.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff.le hlog_nn)
    have hlog_half : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
      Real.log_div hn_pos.ne' two_ne_zero
    rw [hlog_half] at hlo
    linarith
  exact not_almostAll_false hbot

private lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_add_one_le_choose_of_two_le {n K k : ℕ} (hK2 : 2 ≤ K) (h2K : 2 * K ≤ n)
    (hk : k < K) : n.choose k + 1 ≤ n.choose K := by
  have hk_le : n.choose k ≤ n.choose (K - 1) :=
    choose_mono_le_half (by omega) (by omega)
  have hstep : n.choose (K - 1) + 1 ≤ n.choose K := by
    have hK_eq : (K - 1) + 1 = K := by omega
    have hmul := Nat.choose_succ_right_eq n (K - 1)
    rw [hK_eq] at hmul
    have hge_K : K ≤ n.choose (K - 1) := by
      have h1 : n.choose 1 ≤ n.choose (K - 1) := choose_mono_le_half (by omega) (by omega)
      rw [Nat.choose_one_right] at h1
      omega
    have hsub_ge : K + 1 ≤ n - (K - 1) := by omega
    nlinarith
  omega

private lemma theorem_classes_indep {Q : GraphClass} (hQ : IsGraphClass Q) {f : ℕ → ℕ}
    (hfun : IsIndepFunc Q f) {a : ℕ} (ha : 0 < a)
    (hbound : ∀ n : ℕ, (n : ℝ) / (a : ℝ) ≤ (f n : ℝ)) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) := by
  let L : ℕ → ℝ := fun n ↦ (1 + 1 : ℝ) * (2 / Real.log 2 * Real.log n)
  let C : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop := fun {n} G ↦ (G.indepNum : ℝ) ≤ L n
  have hC_iso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (C G ↔ C H) :=
    fun e ↦ by simp only [C, indepNum_congr e]
  have hC_ae : AlmostAllUnlabeled (liftUnlabeled C) :=
    almostAllUnlabeled_of_almostAll hC_iso (almostAll_indepNum_le 1 one_pos)
  let g : ℕ → ℝ := fun n ↦ (a : ℝ) * L n + 1
  have hg_pos : ∀ᶠ n in atTop, 1 ≤ g n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_nn : 0 ≤ L n := by dsimp only [L]; positivity
    dsimp only [g]
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    nlinarith
  have hg_log : ∃ (c : ℝ) (d : ℕ), ∀ᶠ n in atTop, g n ≤ c * (Real.log n) ^ d := by
    refine ⟨(a : ℝ) * (4 / Real.log 2) + 1, 1, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have h1_log : 1 ≤ Real.log (n : ℝ) := by
      have hexp3 : Real.exp 1 ≤ (n : ℝ) := by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        exact hlt.le.trans (by exact_mod_cast hn3)
      exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hexp3
    have hLeq : (a : ℝ) * L n = (a : ℝ) * (4 / Real.log 2) * Real.log n := by
      dsimp only [L]; ring
    dsimp only [g]
    rw [pow_one, hLeq]
    linarith
  have hL_atTop : Tendsto L atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < (1 + 1 : ℝ) * (2 / Real.log 2))).congr
      (fun n ↦ by dsimp only [L]; simp only [Function.comp_apply]; ring)
  have hg_atTop : Tendsto g atTop atTop :=
    ((hL_atTop.const_mul_atTop (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ))).atTop_add
      tendsto_const_nhds).congr (fun _ ↦ rfl)
  have hK_ev : ∀ᶠ n in atTop, 2 ≤ ⌊g n⌋₊ :=
    (tendsto_nat_floor_atTop.comp hg_atTop).eventually_ge_atTop 2
  have hg_div_n : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0) := by
    obtain ⟨c, d, hcd⟩ := hg_log
    have hlim : Tendsto (fun n : ℕ ↦ c * (Real.log n) ^ d / (n : ℝ)) atTop (nhds 0) := by
      simpa [mul_div_assoc] using (tendsto_log_pow_div_nat d).const_mul c
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hlim
    · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp
      · have hL_nn : 0 ≤ L n := by
          have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          dsimp only [L]; positivity
        dsimp only [g]; positivity
    · filter_upwards [eventually_ge_atTop 1, hcd] with n hn1 hgn
      exact div_le_div_of_nonneg_right hgn (by positivity)
  have h2K_ev : ∀ᶠ n in atTop, 2 * ⌊g n⌋₊ ≤ n := by
    filter_upwards [eventually_ge_atTop 1, hg_pos,
      hg_div_n.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hg1 hdiv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2g : 2 * g n ≤ (n : ℝ) := by
      have := (div_le_iff₀ hn_pos).mp hdiv
      linarith
    have hk_le : (⌊g n⌋₊ : ℝ) ≤ g n := Nat.floor_le (by linarith)
    exact_mod_cast (by linarith : (2 * ⌊g n⌋₊ : ℝ) ≤ (n : ℝ))
  have hpoly_bound : ∀ᶠ n in atTop,
      (polyImageCountIn (fun {m} ↦ propPoly Q (V := Fin m)) C n : ℝ) ≤
        ((n.choose ⌊g n⌋₊ : ℝ) ^ (g n)) := by
    filter_upwards [eventually_ge_atTop 1, hg_pos, hK_ev, h2K_ev] with n hn1 hg1 hK2 h2K
    set K : ℕ := ⌊g n⌋₊
    have hL_mono : ∀ {m : ℕ}, m ≤ n → L m ≤ L n := fun {m} hm ↦ by
      have hlog_mn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by exact_mod_cast hn1)
        · exact Real.log_le_log (by positivity) (by exact_mod_cast hm)
      have hc_nn : 0 ≤ (1 + 1 : ℝ) * (2 / Real.log 2) := by
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        positivity
      dsimp only [L]
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog_mn hc_nn
    have hcoeff_zero : ∀ {m : ℕ} (G : SimpleGraph (Fin m)), m ≤ n → C G →
        ∀ k ≥ K, (propPoly Q G).coeff k = 0 := fun {m} G hm hCG k hkK ↦ by
      rw [propPoly_coeff]
      have hempty : IsEmpty {A : Finset (Fin m) // Q (G.induce (A : Set (Fin m))) ∧ A.card = k} :=
        ⟨fun ⟨A, hQA, hAcard⟩ ↦ by
          obtain ⟨S, hS_ind, hS_card⟩ := hfun (G.induce (A : Set (Fin m))) hQA
          have hS'_ind :
              G.IsIndepSet (S.map ⟨Subtype.val, Subtype.val_injective⟩ : Set (Fin m)) := by
            rintro x hx y hy hxy
            simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
              Finset.mem_coe] at hx hy
            obtain ⟨u, hu, rfl⟩ := hx
            obtain ⟨v, hv, rfl⟩ := hy
            exact hS_ind hu hv (fun h ↦ hxy (congrArg Subtype.val h))
          have hle_indep : (f A.card : ℝ) ≤ L n := by
            have h1 : f A.card ≤ G.indepNum := by
              simpa [Fintype.card_coe, hS_card] using hS'_ind.card_le_indepNum
            have h2 : (G.indepNum : ℝ) ≤ L m := hCG
            exact (Nat.cast_le.mpr h1).trans (h2.trans (hL_mono hm))
          have hbound_k : (k : ℝ) / (a : ℝ) ≤ L n := by
            rw [← hAcard]
            exact (hbound A.card).trans hle_indep
          have hk_lt_K : (k : ℝ) < (K : ℝ) := by
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
            have hka : (k : ℝ) ≤ (a : ℝ) * L n := by
              have := (div_le_iff₀ ha_pos).mp hbound_k
              linarith
            have hsub_lt : g n - 1 < (K : ℝ) := Nat.sub_one_lt_floor (g n)
            have hka' : (k : ℝ) ≤ g n - 1 := by dsimp only [g]; linarith
            exact hka'.trans_lt hsub_lt
          have hk_lt_nat : k < K := by exact_mod_cast hk_lt_K
          omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), Int.natCast_zero]
    let S := {p : Polynomial ℤ // ∃ m ≤ n, ∃ G : SimpleGraph (Fin m), C G ∧ propPoly Q G = p}
    let φ : S → (Fin K → Fin (n.choose K)) := fun p i ↦
      ⟨(p.1.coeff i.1).toNat, by
        rcases p.2 with ⟨m, hm, G, _, hp⟩
        rw [← hp]
        have h1 : (propPoly Q G).coeff i.1 ≤ (m.choose i.1 : ℤ) := by
          simpa using propPoly_coeff_le_choose Q G i.1
        have h2 : m.choose i.1 ≤ n.choose i.1 := Nat.choose_le_choose i.1 hm
        have h3 : n.choose i.1 + 1 ≤ n.choose K := choose_add_one_le_choose_of_two_le hK2 h2K i.2
        omega⟩
    have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦ Subtype.ext <|
        AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun k ↦ by
      change p₁.1.coeff k = p₂.1.coeff k
      rcases lt_or_ge k K with hk | hk
      · have hk_eq := congrArg Fin.val (congrFun h ⟨k, hk⟩)
        dsimp only [φ] at hk_eq
        rcases p₁.2 with ⟨m₁, _, G₁, _, hp₁⟩
        rcases p₂.2 with ⟨m₂, _, G₂, _, hp₂⟩
        rw [← hp₁, ← hp₂] at hk_eq ⊢
        have h1 := propPoly_coeff_nonneg Q G₁ k
        have h2 := propPoly_coeff_nonneg Q G₂ k
        omega
      · rcases p₁.2 with ⟨m₁, hm₁, G₁, hCG₁, hp₁⟩
        rcases p₂.2 with ⟨m₂, hm₂, G₂, hCG₂, hp₂⟩
        rw [← hp₁, ← hp₂, hcoeff_zero G₁ hm₁ hCG₁ k hk, hcoeff_zero G₂ hm₂ hCG₂ k hk]
    have hcard_nat :
        polyImageCountIn (fun {m} ↦ propPoly Q (V := Fin m)) C n ≤ (n.choose K) ^ K := by
      rw [polyImageCountIn_def]
      exact (Nat.card_le_card_of_injective φ hφ_inj).trans_eq (by
        rw [Nat.card_fun, Nat.card_fin, Nat.card_fin])
    have hcardR : (polyImageCountIn (fun {m} ↦ propPoly Q (V := Fin m)) C n : ℝ) ≤
        ((n.choose K : ℝ) ^ (K : ℝ)) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hcard_nat
    have hch_ge1 : (1 : ℝ) ≤ (n.choose K : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : K ≤ n)
    have hK_le_g : (K : ℝ) ≤ g n := Nat.floor_le (by linarith)
    exact hcardR.trans (Real.rpow_le_rpow_of_exponent_le hch_ge1 hK_le_g)
  have hlem2 := lemma_2 hg_pos hg_log
  obtain ⟨c, d, hcd⟩ := hg_log
  have htail_lim : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (g n + (n : ℝ) * g n + (n : ℝ)) / (2 : ℝ) ^ n.choose 2)
      atTop (nhds 0) := by
    have hlog_div1 : Tendsto (fun n : ℕ ↦ (Real.log n) ^ (d + 1) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_log_pow_div_nat (d + 1)
    have hlog_div2 : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (nhds 0) := by
      simpa using tendsto_log_pow_div_nat 1
    have hlog_comb : Tendsto (fun n : ℕ ↦
        2 * c * ((Real.log n) ^ (d + 1) / (n : ℝ)) + Real.log n / (n : ℝ)) atTop (nhds 0) := by
      simpa using (hlog_div1.const_mul (2 * c)).add hlog_div2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (-(Real.log 2 / 8 * (n : ℝ)))) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 / 8 * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      exact tendsto_neg_atTop_atBot.comp h1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hexp_lim
    filter_upwards [eventually_ge_atTop 2, hg_pos, hcd,
      hlog_comb.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < Real.log 2 / 8))]
      with n hn2 hg1 hgn hcomb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hexp_rewrite :
        (n : ℝ) ^ (g n + (n : ℝ) * g n + (n : ℝ)) / (2 : ℝ) ^ n.choose 2 =
          Real.exp ((g n + (n : ℝ) * g n + (n : ℝ)) * Real.log n -
            (n.choose 2 : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.rpow_natCast 2, Real.rpow_def_of_pos (by norm_num),
        Real.exp_sub]
      congr 2 <;> ring
    rw [hexp_rewrite, Real.exp_le_exp]
    have hch_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      have h2 : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hq : n ^ 2 ≤ 2 * (n * (n - 1)) := by
        have : 1 ≤ n := by omega
        zify [this]; nlinarith
      have h4 : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
        exact_mod_cast (by omega : n ^ 2 ≤ 4 * n.choose 2)
      linarith
    have hbound_g : g n + (n : ℝ) * g n + (n : ℝ) ≤ (n : ℝ) * (2 * c * (Real.log n) ^ d + 1) := by
      have hgn_le : g n ≤ (n : ℝ) * g n :=
        le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ n))
      calc g n + (n : ℝ) * g n + (n : ℝ)
          ≤ (n : ℝ) * g n + (n : ℝ) * g n + (n : ℝ) := by linarith
        _ = (n : ℝ) * (2 * g n + 1) := by ring
        _ ≤ (n : ℝ) * (2 * (c * (Real.log n) ^ d) + 1) := by gcongr
        _ = (n : ℝ) * (2 * c * (Real.log n) ^ d + 1) := by ring
    have hnum_le : (g n + (n : ℝ) * g n + (n : ℝ)) * Real.log n ≤
        (n : ℝ) * (2 * c * (Real.log n) ^ (d + 1) + Real.log n) := by
      calc (g n + (n : ℝ) * g n + (n : ℝ)) * Real.log n
          ≤ (n : ℝ) * (2 * c * (Real.log n) ^ d + 1) * Real.log n :=
            mul_le_mul_of_nonneg_right hbound_g hlog_nn
        _ = (n : ℝ) * (2 * c * (Real.log n) ^ (d + 1) + Real.log n) := by
            rw [pow_succ]; ring
    have hcomb_mul : 2 * c * (Real.log n) ^ (d + 1) + Real.log n ≤ Real.log 2 / 8 * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcomb hn_pos.le
      have h2 : (2 * c * ((Real.log n) ^ (d + 1) / (n : ℝ)) + Real.log n / (n : ℝ)) * (n : ℝ) =
          2 * c * (Real.log n) ^ (d + 1) + Real.log n := by
        field_simp [hn_pos.ne']
      linarith
    have hn_sq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    calc (g n + (n : ℝ) * g n + (n : ℝ)) * Real.log n - (n.choose 2 : ℝ) * Real.log 2
        ≤ (n : ℝ) * (2 * c * (Real.log n) ^ (d + 1) + Real.log n) -
            ((n : ℝ) ^ 2 / 4) * Real.log 2 := by gcongr
      _ ≤ (n : ℝ) * (Real.log 2 / 8 * (n : ℝ)) - ((n : ℝ) ^ 2 / 4) * Real.log 2 := by gcongr
      _ = -(Real.log 2 / 8 * (n : ℝ) ^ 2) := by ring
      _ ≤ -(Real.log 2 / 8 * (n : ℝ)) := by gcongr
  refine lemma_1_of_polyImageCountIn (isGraphPolynomial_propPoly hQ) hC_iso hC_ae ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htail_lim
  filter_upwards [eventually_ge_atTop 1, hg_pos, hpoly_bound, hlem2]
    with n hn1 hg1 hpb hl2
  have hu_pos : (0 : ℝ) < (unlabeledGraphCount n : ℝ) :=
    Nat.cast_pos.mpr (unlabeledGraphCount_pos n)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n.choose 2 := by positivity
  have hunlab : (2 : ℝ) ^ n.choose 2 ≤ (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) := by
    exact_mod_cast two_pow_choose_two_le_factorial_mul_unlabeledGraphCount n
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.factorial_le_pow n
  have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (g n / 2) := by
    refine Real.one_le_rpow ?_ (by linarith)
    linarith [Real.two_le_pi]
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pow1 : (1 : ℝ) ≤ (n : ℝ) ^ (g n / 2) := Real.one_le_rpow hn1R (by linarith)
  have hden_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (g n / 2) * (n : ℝ) ^ (g n / 2) := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (2 * Real.pi) ^ (g n / 2) * (n : ℝ) ^ (g n / 2) :=
          mul_le_mul hpi1 hn_pow1 zero_le_one (by positivity)
  have hdiv_le_n : (n : ℝ) / g n ≤ (n : ℝ) := div_le_self (by positivity) hg1
  have hrpow_le : ((n : ℝ) / g n) ^ (g n + (n : ℝ) * g n) ≤ (n : ℝ) ^ (g n + (n : ℝ) * g n) :=
    Real.rpow_le_rpow (by positivity) hdiv_le_n (by positivity)
  have hrhs_le : ((n : ℝ) / g n) ^ (g n + (n : ℝ) * g n) /
      ((2 * Real.pi) ^ (g n / 2) * (n : ℝ) ^ (g n / 2)) ≤
      (n : ℝ) ^ (g n + (n : ℝ) * g n) :=
    (div_le_self (by positivity) hden_ge1).trans hrpow_le
  have hpoly_le_n : (polyImageCountIn (fun {m} ↦ propPoly Q (V := Fin m)) C n : ℝ) ≤
      (n : ℝ) ^ (g n + (n : ℝ) * g n) :=
    hpb.trans (hl2.trans hrhs_le)
  calc (polyImageCountIn (fun {m} ↦ propPoly Q (V := Fin m)) C n : ℝ) /
        (unlabeledGraphCount n : ℝ)
      ≤ ((n : ℝ) ^ (g n + (n : ℝ) * g n)) / (unlabeledGraphCount n : ℝ) :=
        div_le_div_of_nonneg_right hpoly_le_n hu_pos.le
    _ ≤ ((n : ℝ) ^ (g n + (n : ℝ) * g n) * (n.factorial : ℝ)) / (2 : ℝ) ^ n.choose 2 := by
        rw [div_le_div_iff₀ hu_pos h2_pos]
        calc (n : ℝ) ^ (g n + (n : ℝ) * g n) * (2 : ℝ) ^ n.choose 2
            ≤ (n : ℝ) ^ (g n + (n : ℝ) * g n) *
                ((n.factorial : ℝ) * (unlabeledGraphCount n : ℝ)) :=
              mul_le_mul_of_nonneg_left hunlab (by positivity)
          _ = (n : ℝ) ^ (g n + (n : ℝ) * g n) * (n.factorial : ℝ) *
                (unlabeledGraphCount n : ℝ) := by ring
    _ ≤ ((n : ℝ) ^ (g n + (n : ℝ) * g n) * (n : ℝ) ^ (n : ℝ)) / (2 : ℝ) ^ n.choose 2 := by
        gcongr
    _ = (n : ℝ) ^ (g n + (n : ℝ) * g n + (n : ℝ)) / (2 : ℝ) ^ n.choose 2 := by
        rw [← Real.rpow_add (by positivity)]

/-- **Main method theorem (`theorem classes`)**: if `Q` is an isomorphism-closed graph class
admitting an independence function or a clique function `f` satisfying `f n ≥ n / a` for some
positive natural number `a`, then the induced-subgraph generating polynomial `propPoly Q` is weakly
distinguishing. -/
theorem theorem_classes {Q : GraphClass} (hQ : IsGraphClass Q) {f : ℕ → ℕ}
    (hfun : IsIndepFunc Q f ∨ IsCliqueFunc Q f) {a : ℕ} (ha : 0 < a)
    (hbound : ∀ n : ℕ, (n : ℝ) / (a : ℝ) ≤ (f n : ℝ)) :
    WeaklyDistinguishing (fun {n} ↦ propPoly Q (V := Fin n)) := by
  rcases hfun with hind | hcl
  · exact theorem_classes_indep hQ hind ha hbound
  · rw [← weaklyDistinguishing_propPoly_compl_iff]
    exact theorem_classes_indep (IsGraphClass.graphComplClass hQ)
      ((isIndepFunc_graphComplClass_iff Q f).mpr hcl) ha hbound

private lemma colorable_two_isIndepFunc :
    IsIndepFunc (fun ⦃_⦄ G ↦ G.Colorable 2) (fun n ↦ (n + 1) / 2) := by
  intro V _ G ⟨c⟩
  classical
  let S := (Finset.univ : Finset V).filter fun v ↦ c v = 0
  let T := (Finset.univ : Finset V).filter fun v ↦ c v = 1
  have hst : Fintype.card V ≤ S.card + T.card := by
    rw [← Finset.card_univ]
    refine (Finset.card_le_card fun v _ ↦ ?_).trans (Finset.card_union_le S T)
    have hcv : c v = 0 ∨ c v = 1 := match c v with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    simpa [S, T] using hcv
  have hU : ∃ U : Finset V, G.IsIndepSet (U : Set V) ∧ (Fintype.card V + 1) / 2 ≤ U.card := by
    by_cases h : (Fintype.card V + 1) / 2 ≤ S.card
    · refine ⟨S, fun u hu v hv _ hadj ↦ ?_, h⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hu hv
      exact c.valid hadj (hu.trans hv.symm)
    · refine ⟨T, fun u hu v hv _ hadj ↦ ?_, by omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T] at hu hv
      exact c.valid hadj (hu.trans hv.symm)
  obtain ⟨U, hUind, hUcard⟩ := hU
  obtain ⟨W, hWU, hWcard⟩ := Finset.exists_subset_card_eq hUcard
  exact ⟨W, hUind.mono (Finset.coe_subset.mpr hWU), hWcard⟩

/-- Joint non-vacuity application of `theorem_classes` to the nontrivial hereditary
class of `2`-colorable (bipartite) graphs (`a = 2`, `f n = (n + 1) / 2`). -/
theorem weaklyDistinguishing_propPoly_colorable_two :
    WeaklyDistinguishing
      (fun {n} ↦ propPoly (fun ⦃_⦄ G ↦ G.Colorable 2) (V := Fin n)) :=
  theorem_classes (fun _ _ _ _ e ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩)
    (Or.inl colorable_two_isIndepFunc) (a := 2) (by decide) fun n ↦ by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : n ≤ ((n + 1) / 2) * 2)

end ClassesTheorem

end Papers.arxiv_1810_13300
