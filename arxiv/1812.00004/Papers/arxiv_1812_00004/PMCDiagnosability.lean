module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1812_00004.DiagnosisModels
public import Papers.arxiv_1812_00004.HCNGraph
import Papers.arxiv_1812_00004.RgConnectivity
import Papers.arxiv_1812_00004.SubcubeNeighborhood

/-!
# The $g$-Good-Neighbor Diagnosability of $\mathrm{HCN}_n$ under the `PMC` Model

This module formalizes the exact $g$-good-neighbor diagnosability of the $n$-dimensional
hierarchical cubic network $\mathrm{HCN}_n$ (`hcnGraph n`) under the Preparata–Metze–Chien (`PMC`)
diagnosis model:
$$t_g(\mathrm{HCN}_n) = 2^g (n + 2 - g) - 1$$
for $2 \le n$ and $1 \le g \le n - 1$, from Section 3 of Shu-Li Zhao and Rong-Xia Hao, *"The
$g$-good neighbour diagnosability of hierarchical cubic networks"* (`arXiv:1812.00004v1`), under
standard Lean axioms:

1. **Sharp upper bound (`goodNeighborDiagnosabilityPMC_hcnGraph_le`)**:
   Constructing the canonical $g$-subcube witness pair $(N_{\mathrm{HCN}_n}(X),
   N_{\mathrm{HCN}_n}[X])$ establishes that `hcnGraph n` is not $g$-good-neighbor
   $2^g(n + 2 - g)$-diagnosable (`not_isGoodNeighborDiagnosablePMC_hcnGraph`), yielding
   $t_g(\mathrm{HCN}_n) \le 2^g(n + 2 - g) - 1$.
2. **Sharp lower bound (`le_goodNeighborDiagnosabilityPMC_hcnGraph`)**:
   For any two distinct $g$-good-neighbor faulty sets $F_1, F_2$ of size at most
   $2^g(n + 2 - g) - 1$ with no `PMC` distinguishing edge between $(F_1 \cup F_2)^c$ and
   $F_1 \triangle F_2$, the complement $(F_1 \cup F_2)^c$ is nonempty, $F_1 \cap F_2$ is an
   $R^g$-vertex-cut of size at least $2^g(n + 1 - g)$, and a nonempty difference $F_i \setminus F_j$
   induces minimum degree at least $g$ and hence has size at least $2^g$, contradicting
   $|F_i| \le 2^g(n + 2 - g) - 1$ (`isGoodNeighborDiagnosablePMC_hcnGraph`).
3. **Exact `PMC` diagnosability and concrete witnesses**:
   Combining both bounds yields `isGreatest_isGoodNeighborDiagnosablePMC_hcnGraph` and
   `goodNeighborDiagnosabilityPMC_hcnGraph`, instantiated on concrete networks $\mathrm{HCN}_2$,
   $\mathrm{HCN}_3$, and $\mathrm{HCN}_4$.

## Main declarations

* `Papers.arxiv_1812_00004.not_isGoodNeighborDiagnosablePMC_hcnGraph`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph_le`.
* `Papers.arxiv_1812_00004.isGoodNeighborDiagnosablePMC_hcnGraph`,
  `Papers.arxiv_1812_00004.le_goodNeighborDiagnosabilityPMC_hcnGraph`.
* `Papers.arxiv_1812_00004.isGreatest_isGoodNeighborDiagnosablePMC_hcnGraph`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph`.
* `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph_two_one`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph_three_one`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph_three_two`,
  `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityPMC_hcnGraph_four_three`,
  `Papers.arxiv_1812_00004.sharp_isGoodNeighborDiagnosablePMC_hcnGraph_three_two`.

## Source correspondence

* `diagnosability.tex`:
  * Section 3, Theorem 1 (, lines 219–236):
    `not_isGoodNeighborDiagnosablePMC_hcnGraph`, `goodNeighborDiagnosabilityPMC_hcnGraph_le`.
  * Section 3, Theorem 2 (, lines 238–291):
    `isGoodNeighborDiagnosablePMC_hcnGraph`, `le_goodNeighborDiagnosabilityPMC_hcnGraph`.
  * Section 3, Theorem 3 (duplicate , lines 297–299):
    `isGreatest_isGoodNeighborDiagnosablePMC_hcnGraph`, `goodNeighborDiagnosabilityPMC_hcnGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1812_00004

/-! ### 1. Arithmetic and set-difference helpers -/

/-- For `2 ≤ n` and `g ≤ n - 1`, `2 ^ g * (n + 2 - g)` is positive, so subtracting `1` and adding
`1` recovers `2 ^ g * (n + 2 - g)`. -/
private lemma pred_add_one_two_pow_mul {n g : ℕ} (hn : 2 ≤ n) (hg₂ : g ≤ n - 1) :
    2 ^ g * (n + 2 - g) - 1 + 1 = 2 ^ g * (n + 2 - g) := by
  have hg_lt : g < n := Nat.lt_of_le_of_lt hg₂ (Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos)
  have hpos : 0 < 2 ^ g * (n + 2 - g) :=
    Nat.mul_pos (Nat.two_pow_pos g) (Nat.sub_pos_of_lt (Nat.lt_add_right 2 hg_lt))
  exact Nat.sub_add_cancel hpos

/-- If `A` is a `g`-good-neighbor faulty set of `hcnGraph n` (`1 ≤ g`), `B \ A` is nonempty, and
no edge of `hcnGraph n` joins `(A ∪ B)ᶜ` to `B \ A`, then every vertex of `B \ A` has at least `g`
neighbors inside `B \ A`, forcing `2 ^ g ≤ (B \ A).ncard`. -/
private lemma two_pow_le_ncard_sdiff_of_no_cross_edge {n g : ℕ} (hg₁ : 1 ≤ g)
    {A B : Set ((Fin n → Bool) × (Fin n → Bool))}
    (hgoodA : IsGoodNeighborFaultSet (hcnGraph n) g A)
    (hdiff : (B \ A).Nonempty)
    (hno : ∀ u ∈ (A ∪ B)ᶜ, ∀ v ∈ B \ A, ¬ (hcnGraph n).Adj u v) :
    2 ^ g ≤ (B \ A).ncard := by
  refine two_pow_le_ncard_of_degree_hcnGraph hg₁ hdiff fun v hv ↦ ?_
  have hv_deg : g ≤ ((hcnGraph n).neighborSet v \ A).ncard :=
    isGoodNeighborFaultSet_iff.mp hgoodA v hv.2
  have hsub : (hcnGraph n).neighborSet v \ A ⊆ (hcnGraph n).neighborSet v ∩ (B \ A) := by
    rintro u ⟨hadj, huA⟩
    refine ⟨hadj, ?_, huA⟩
    by_contra huB
    have hu_compl : u ∈ (A ∪ B)ᶜ := fun hmem ↦ hmem.elim huA huB
    exact hno u hu_compl v hv hadj.symm
  exact hv_deg.trans (Set.ncard_le_ncard hsub)

/-- Symmetric cardinality contradiction for the `PMC` lower bound: if `B \ A` is nonempty with no
edge from `(A ∪ B)ᶜ` to `B \ A`, `A` is a `g`-good-neighbor faulty set (`1 ≤ g ≤ n - 1`), and
`2 ^ g * (n + 1 - g) ≤ (A ∩ B).ncard`, then `B.ncard ≤ 2 ^ g * (n + 2 - g) - 1` is impossible. -/
private lemma false_of_sdiff_nonempty_of_no_cross_edge {n g : ℕ} (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1)
    {A B : Set ((Fin n → Bool) × (Fin n → Bool))}
    (hgoodA : IsGoodNeighborFaultSet (hcnGraph n) g A)
    (hdiff : (B \ A).Nonempty)
    (hinter : 2 ^ g * (n + 1 - g) ≤ (A ∩ B).ncard)
    (hB_le : B.ncard ≤ 2 ^ g * (n + 2 - g) - 1)
    (hno : ∀ u ∈ (A ∪ B)ᶜ, ∀ v ∈ B \ A, ¬ (hcnGraph n).Adj u v) :
    False := by
  have hsdiff : 2 ^ g ≤ (B \ A).ncard :=
    two_pow_le_ncard_sdiff_of_no_cross_edge hg₁ hgoodA hdiff hno
  have hB_split : B.ncard = (B \ A).ncard + (A ∩ B).ncard := by
    have hdisj : Disjoint (B \ A) (B ∩ A) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.2
    conv_lhs => rw [← Set.sdiff_union_inter B A]
    rw [Set.ncard_union_eq hdisj, Set.inter_comm]
  have hsum : 2 ^ g + 2 ^ g * (n + 1 - g) = 2 ^ g * (n + 2 - g) := by
    have hsub : 1 + (n + 1 - g) = n + 2 - g := by omega
    calc
      2 ^ g + 2 ^ g * (n + 1 - g) = 2 ^ g * (1 + (n + 1 - g)) := by ring
      _ = 2 ^ g * (n + 2 - g) := by rw [hsub]
  have hpos : 0 < 2 ^ g * (n + 2 - g) :=
    Nat.mul_pos (Nat.two_pow_pos g) (by omega)
  omega

/-! ### 2. Non-diagnosability at $2^g(n + 2 - g)$ and sharp upper bound -/

/-- For `2 ≤ n` and `1 ≤ g ≤ n - 1`, the hierarchical cubic network `hcnGraph n` is not
`g`-good-neighbor `(2 ^ g * (n + 2 - g))`-diagnosable under the `PMC` model. -/
theorem not_isGoodNeighborDiagnosablePMC_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    ¬ IsGoodNeighborDiagnosablePMC (hcnGraph n) g (2 ^ g * (n + 2 - g)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨F₁, F₂, hne, hgood₁, hgood₂, hc₁, hc₂, hind⟩ :=
    exists_indistinguishable_goodNeighborFaultSets_hcnGraph hg₁ hg₂
  exact not_isGoodNeighborDiagnosablePMC_of_indistinguishable
    hne F₁.toFinite F₂.toFinite hgood₁ hgood₂ hc₁ hc₂ hind

private lemma not_isGoodNeighborDiagnosablePMC_pred_add_one_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    ¬ IsGoodNeighborDiagnosablePMC (hcnGraph n) g (2 ^ g * (n + 2 - g) - 1 + 1) := by
  rw [pred_add_one_two_pow_mul hn hg₂]
  exact not_isGoodNeighborDiagnosablePMC_hcnGraph hn hg₁ hg₂

/-- Upper bound on the `g`-good-neighbor diagnosability of `hcnGraph n` under the `PMC` model:
for `2 ≤ n` and `1 ≤ g ≤ n - 1`,
`goodNeighborDiagnosabilityPMC (hcnGraph n) g ≤ 2 ^ g * (n + 2 - g) - 1`. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph_le {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    goodNeighborDiagnosabilityPMC (hcnGraph n) g ≤ 2 ^ g * (n + 2 - g) - 1 :=
  goodNeighborDiagnosabilityPMC_le_of_not
    (not_isGoodNeighborDiagnosablePMC_pred_add_one_hcnGraph hn hg₁ hg₂)

/-! ### 3. Diagnosability at $2^g(n + 2 - g) - 1$ and sharp lower bound -/

/-- For `2 ≤ n` and `1 ≤ g ≤ n - 1`, the hierarchical cubic network `hcnGraph n` is
`g`-good-neighbor `(2 ^ g * (n + 2 - g) - 1)`-diagnosable under the `PMC` model. -/
theorem isGoodNeighborDiagnosablePMC_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    IsGoodNeighborDiagnosablePMC (hcnGraph n) g (2 ^ g * (n + 2 - g) - 1) := by
  rw [isGoodNeighborDiagnosablePMC_iff_of_finite]
  intro F₁ F₂ hne hgood₁ hgood₂ hc₁ hc₂
  by_contra hnot_dist
  have hind : IsIndistinguishablePMC (hcnGraph n) F₁ F₂ :=
    not_isDistinguishablePMC_iff_isIndistinguishablePMC.mp hnot_dist
  have hno_cross : ∀ u ∈ (F₁ ∪ F₂)ᶜ, ∀ v ∈ symmDiff F₁ F₂, ¬ (hcnGraph n).Adj u v :=
    isIndistinguishablePMC_iff.mp hind
  have hcompl : (F₁ ∪ F₂)ᶜ.Nonempty :=
    compl_union_nonempty_of_ncard_le_hcnGraph hg₁ hg₂ hc₁ hc₂
  have hcut : IsRgVertexCut (hcnGraph n) g (F₁ ∩ F₂) :=
    isRgVertexCut_inter_of_no_cross_edge hne hcompl hgood₁ hgood₂ hno_cross
  have hinter_ge : 2 ^ g * (n + 1 - g) ≤ (F₁ ∩ F₂).ncard :=
    two_pow_mul_le_ncard_of_isRgVertexCut_hcnGraph (Nat.one_le_of_lt hn) hg₂ hcut
  have hsdiff_ne : (F₂ \ F₁).Nonempty ∨ (F₁ \ F₂).Nonempty := by
    by_contra hboth
    push Not at hboth
    exact hne (Set.Subset.antisymm
      (Set.sdiff_eq_empty.mp hboth.2) (Set.sdiff_eq_empty.mp hboth.1))
  rcases hsdiff_ne with h₂₁ | h₁₂
  · exact false_of_sdiff_nonempty_of_no_cross_edge hg₁ hg₂ hgood₁ h₂₁ hinter_ge hc₂
      fun u hu v hv ↦ hno_cross u hu v (Set.mem_symmDiff.mpr (Or.inr hv))
  · have hinter_ge' : 2 ^ g * (n + 1 - g) ≤ (F₂ ∩ F₁).ncard := by
      rwa [Set.inter_comm]
    exact false_of_sdiff_nonempty_of_no_cross_edge hg₁ hg₂ hgood₂ h₁₂ hinter_ge' hc₁
      fun u hu v hv ↦ hno_cross u (Set.union_comm F₂ F₁ ▸ hu) v (Set.mem_symmDiff.mpr (Or.inl hv))

/-- Lower bound on the `g`-good-neighbor diagnosability of `hcnGraph n` under the `PMC` model:
for `2 ≤ n` and `1 ≤ g ≤ n - 1`,
`2 ^ g * (n + 2 - g) - 1 ≤ goodNeighborDiagnosabilityPMC (hcnGraph n) g`. -/
theorem le_goodNeighborDiagnosabilityPMC_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    2 ^ g * (n + 2 - g) - 1 ≤ goodNeighborDiagnosabilityPMC (hcnGraph n) g :=
  le_goodNeighborDiagnosabilityPMC_of_not
    (isGoodNeighborDiagnosablePMC_hcnGraph hn hg₁ hg₂)
    (not_isGoodNeighborDiagnosablePMC_pred_add_one_hcnGraph hn hg₁ hg₂)

/-! ### 4. Exact `PMC` diagnosability and intended-domain evaluations -/

/-- For `2 ≤ n` and `1 ≤ g ≤ n - 1`, `2 ^ g * (n + 2 - g) - 1` is the greatest `t : ℕ` for which
`hcnGraph n` is `g`-good-neighbor `t`-diagnosable under the `PMC` model. -/
theorem isGreatest_isGoodNeighborDiagnosablePMC_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    IsGreatest {t : ℕ | IsGoodNeighborDiagnosablePMC (hcnGraph n) g t}
      (2 ^ g * (n + 2 - g) - 1) :=
  (isGreatest_isGoodNeighborDiagnosablePMC
    (isGoodNeighborDiagnosablePMC_hcnGraph hn hg₁ hg₂)
    (not_isGoodNeighborDiagnosablePMC_pred_add_one_hcnGraph hn hg₁ hg₂)).1

/-- Exact `g`-good-neighbor diagnosability of the $n$-dimensional hierarchical cubic network
`hcnGraph n` under the `PMC` model: for `2 ≤ n` and `1 ≤ g ≤ n - 1`,
`goodNeighborDiagnosabilityPMC (hcnGraph n) g = 2 ^ g * (n + 2 - g) - 1`. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph {n g : ℕ} (hn : 2 ≤ n)
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n - 1) :
    goodNeighborDiagnosabilityPMC (hcnGraph n) g = 2 ^ g * (n + 2 - g) - 1 :=
  (isGreatest_isGoodNeighborDiagnosablePMC
    (isGoodNeighborDiagnosablePMC_hcnGraph hn hg₁ hg₂)
    (not_isGoodNeighborDiagnosablePMC_pred_add_one_hcnGraph hn hg₁ hg₂)).2

/-- On `hcnGraph 2` ($16$ vertices, $3$-regular), the `1`-good-neighbor `PMC` diagnosability is
$2^1 (2 + 2 - 1) - 1 = 5$. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph_two_one :
    goodNeighborDiagnosabilityPMC (hcnGraph 2) 1 = 5 := by
  simpa using goodNeighborDiagnosabilityPMC_hcnGraph (n := 2) (g := 1)
    (by decide) (by decide) (by decide)

/-- On `hcnGraph 3` ($64$ vertices, $4$-regular), the `1`-good-neighbor `PMC` diagnosability is
$2^1 (3 + 2 - 1) - 1 = 7$. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph_three_one :
    goodNeighborDiagnosabilityPMC (hcnGraph 3) 1 = 7 := by
  simpa using goodNeighborDiagnosabilityPMC_hcnGraph (n := 3) (g := 1)
    (by decide) (by decide) (by decide)

/-- On `hcnGraph 3` ($64$ vertices, $4$-regular), the `2`-good-neighbor `PMC` diagnosability is
$2^2 (3 + 2 - 2) - 1 = 11$. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph_three_two :
    goodNeighborDiagnosabilityPMC (hcnGraph 3) 2 = 11 := by
  simpa using goodNeighborDiagnosabilityPMC_hcnGraph (n := 3) (g := 2)
    (by decide) (by decide) (by decide)

/-- On `hcnGraph 4` ($256$ vertices, $5$-regular), the `3`-good-neighbor `PMC` diagnosability is
$2^3 (4 + 2 - 3) - 1 = 23$. -/
theorem goodNeighborDiagnosabilityPMC_hcnGraph_four_three :
    goodNeighborDiagnosabilityPMC (hcnGraph 4) 3 = 23 := by
  simpa using goodNeighborDiagnosabilityPMC_hcnGraph (n := 4) (g := 3)
    (by decide) (by decide) (by decide)

/-- Sharpness witness on `hcnGraph 3` with `g = 2`: `hcnGraph 3` is `2`-good-neighbor
`11`-diagnosable under the `PMC` model, but not `2`-good-neighbor `12`-diagnosable. -/
theorem sharp_isGoodNeighborDiagnosablePMC_hcnGraph_three_two :
    IsGoodNeighborDiagnosablePMC (hcnGraph 3) 2 11 ∧
      ¬ IsGoodNeighborDiagnosablePMC (hcnGraph 3) 2 12 := by
  refine ⟨?_, ?_⟩
  · simpa using isGoodNeighborDiagnosablePMC_hcnGraph (n := 3) (g := 2)
      (by decide) (by decide) (by decide)
  · simpa using not_isGoodNeighborDiagnosablePMC_hcnGraph (n := 3) (g := 2)
      (by decide) (by decide) (by decide)

end Papers.arxiv_1812_00004

end
