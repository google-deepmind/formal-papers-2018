module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hales, "Walter Talbot's thesis",
   arXiv:1805.06890 (v1), https://arxiv.org/abs/1805.06890. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_06890.HermitianForms
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Talbot Chambers, Walls, and the Weyl Chamber Correspondence

This module formalizes the geometric chamber decomposition in Section 1 of Thomas Hales's
synopsis of Walter Talbot's 1934 thesis (`arXiv:1805.06890v1`, `talbot.tex:73-109`):

* `hermitianZeroSet`, `hermitianNonnegRegion`, `hermitianNonposRegion`, and `hermitianGeRegion`:
  the zero set $Z(h) = \{u \in V \mid h(u, u) = 0\}$, the positive and negative regions
  $h \ge 0$ and $h \le 0$ partitioning $V$, and the relative positivity regions $h_1 \ge h_2$
  bounded by $Z(h_1 - h_2)$.
* `talbotForm`: the permutation basis $h_1, \ldots, h_n \in \mathrm{Herm}(V)$ given by
  $h_i(z, z') = \overline{z_i} z'_i$ on $V = \{z \in \mathbb{C}^n \mid z_1 + \cdots + z_n = 0\}$,
  its $S_n$-action $g \cdot h_i = h_{g(i)}$, linear independence for $n \ge 3$, and the
  equivariant direct sum decomposition $\mathrm{span}_{\mathbb{R}}\{h_i\} = 1 \oplus V_{\mathbb{R}}$
  with explicit $S_n$-isomorphism $V_{\mathbb{R}} \cong \mathrm{span}_{\mathbb{R}}\{h_i - h_j\}$.
* `talbotChamber` and `talbotOpenChamber`: Talbot's chambers
  $T(g) = \{z \in V \mid |z_{g(1)}|^2 \ge \cdots \ge |z_{g(n)}|^2\}$, proving that they cover $V$,
  carry a transitive $S_n$-action $w \cdot T(g) = T(wg)$, intersect only along the wall
  hyperplanes $Z(h_i - h_j)$, and have pairwise disjoint nonempty open interiors for $n \ge 3$.
* `weylChamber` and `radialNormSqMap`: the $S_n$-equivariant correspondence between Talbot
  chambers in $V$ and Weyl chambers in $V_{\mathbb{R}}$ via the centered norm-square map
  $z \mapsto (|z_i|^2 - \frac{1}{n}\sum_j |z_j|^2)_i$.

## Main declarations

* `Papers.arxiv_1805_06890.hermitianZeroSet`, `hermitianNonnegRegion`,
  `hermitianNonposRegion`, and `hermitianGeRegion`: zero sets and positivity regions.
* `Papers.arxiv_1805_06890.talbotForm` and `linearIndependent_talbotForm`: the diagonal
  Hermitian forms $h_i(z, z') = \overline{z_i} z'_i$ and their linear independence for $n \ge 3$.
* `Papers.arxiv_1805_06890.talbotSpan`, `talbotTrivialSubmodule`, `talbotStdSubmodule`,
  and `stdRealRepEquivTalbotStdRep`: the subrepresentation $1 \oplus V_{\mathbb{R}} \subset
  \mathrm{Herm}(V)$ and $S_n$-equivariant equivalence
  $V_{\mathbb{R}} \simeq \mathrm{span}(h_i - h_j)$.
* `Papers.arxiv_1805_06890.talbotChamber`, `iUnion_talbotChamber_eq_univ`,
  `stdComplexRep_image_talbotChamber`, `inter_talbotChamber_subset_wall`, and `talbotOpenChamber`:
  Talbot chambers, covering, $S_n$-transitivity, wall intersections, and open chambers.
* `Papers.arxiv_1805_06890.weylChamber` and `radialNormSqMap`: Weyl chambers on $V_{\mathbb{R}}$
  and the $S_n$-equivariant radial norm-square correspondence.

## Source correspondence

* `talbot.tex:73-80`: `hermitianZeroSet`, `hermitianNonnegRegion`, `hermitianNonposRegion`,
  `hermitianGeRegion`, `hermitianNonnegRegion_union_nonposRegion`,
  `hermitianNonnegRegion_inter_nonposRegion`, `mem_hermitianGeRegion_iff`.
* `talbot.tex:81-96`: `talbotForm`, `talbotForm_self_re`,
  `hermitianRepresentation_stdComplex_talbotForm`, `linearIndependent_talbotForm`, `talbotSpan`,
  `talbotTrivialSubmodule`, `talbotStdSubmodule`, `talbotSpan_eq_sup`,
  `disjoint_talbotTrivial_talbotStd`, `stdRealRepEquivTalbotStdRep`.
* `talbot.tex:86-109`: `talbotChamber`, `mem_talbotChamber_iff_normSq`,
  `iUnion_talbotChamber_eq_univ`, `stdComplexRep_image_talbotChamber`,
  `inter_talbotChamber_subset_wall`, `talbotOpenChamber`, `disjoint_talbotOpenChamber`,
  `nonempty_talbotOpenChamber`, `weylChamber`, `radialNormSqMap`,
  `radialNormSqMap_stdComplexRep`, `radialNormSqMap_preimage_weylChamber`.
-/

public section

noncomputable section

namespace Papers.arxiv_1805_06890

/-! ### Zero Sets and Positivity Regions of Hermitian Forms -/

section PositivityRegions

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The zero set $Z(h) = \{u \in V \mid h(u, u) = 0\}$ of a Hermitian form `h`. -/
def hermitianZeroSet (h : hermitianForms V) : Set V :=
  {u : V | h.1 u u = 0}

/-- Membership in `hermitianZeroSet h`. -/
@[simp]
theorem mem_hermitianZeroSet_iff (h : hermitianForms V) (u : V) :
    u ∈ hermitianZeroSet h ↔ h.1 u u = 0 :=
  Iff.rfl

/-- The positive (nonnegative) region $\{u \in V \mid \mathrm{Re}\,h(u, u) \ge 0\}$ of `h`. -/
def hermitianNonnegRegion (h : hermitianForms V) : Set V :=
  {u : V | 0 ≤ (h.1 u u).re}

/-- Membership in `hermitianNonnegRegion h`. -/
@[simp]
theorem mem_hermitianNonnegRegion_iff (h : hermitianForms V) (u : V) :
    u ∈ hermitianNonnegRegion h ↔ 0 ≤ (h.1 u u).re :=
  Iff.rfl

/-- The negative (nonpositive) region $\{u \in V \mid \mathrm{Re}\,h(u, u) \le 0\}$ of `h`. -/
def hermitianNonposRegion (h : hermitianForms V) : Set V :=
  {u : V | (h.1 u u).re ≤ 0}

/-- Membership in `hermitianNonposRegion h`. -/
@[simp]
theorem mem_hermitianNonposRegion_iff (h : hermitianForms V) (u : V) :
    u ∈ hermitianNonposRegion h ↔ (h.1 u u).re ≤ 0 :=
  Iff.rfl

/-- The relative positivity region $h_1 \ge h_2$, defined as the nonnegative region of
$h_1 - h_2$ bounded by the zero set $Z(h_1 - h_2)$. -/
def hermitianGeRegion (h₁ h₂ : hermitianForms V) : Set V :=
  hermitianNonnegRegion (h₁ - h₂)

/-- Membership in `hermitianGeRegion h₁ h₂` holds iff `h₂(u, u).re ≤ h₁(u, u).re`. -/
@[simp]
theorem mem_hermitianGeRegion_iff (h₁ h₂ : hermitianForms V) (u : V) :
    u ∈ hermitianGeRegion h₁ h₂ ↔ (h₂.1 u u).re ≤ (h₁.1 u u).re := by
  simp [hermitianGeRegion, sub_nonneg]

/-- The positive and negative regions of a Hermitian form cover `V`. -/
theorem hermitianNonnegRegion_union_nonposRegion (h : hermitianForms V) :
    hermitianNonnegRegion h ∪ hermitianNonposRegion h = Set.univ := by
  ext u
  simp only [Set.mem_union, mem_hermitianNonnegRegion_iff, mem_hermitianNonposRegion_iff,
    Set.mem_univ, iff_true]
  exact le_total 0 (h.1 u u).re

/-- The intersection of the positive and negative regions of `h` is its zero set $Z(h)$. -/
theorem hermitianNonnegRegion_inter_nonposRegion (h : hermitianForms V) :
    hermitianNonnegRegion h ∩ hermitianNonposRegion h = hermitianZeroSet h := by
  ext u
  simp only [Set.mem_inter_iff, mem_hermitianNonnegRegion_iff, mem_hermitianNonposRegion_iff,
    mem_hermitianZeroSet_iff]
  constructor
  · rintro ⟨hnonneg, hnonpos⟩
    apply Complex.ext
    · exact le_antisymm hnonpos hnonneg
    · simp
  · intro hz
    simp [hz]

/-- Relative positivity regions $h_1 \ge h_2$ and $h_2 \ge h_1$ cover `V`. -/
theorem hermitianGeRegion_union_swap (h₁ h₂ : hermitianForms V) :
    hermitianGeRegion h₁ h₂ ∪ hermitianGeRegion h₂ h₁ = Set.univ := by
  ext u
  simp only [Set.mem_union, mem_hermitianGeRegion_iff, Set.mem_univ, iff_true]
  exact le_total (h₂.1 u u).re (h₁.1 u u).re

/-- The intersection of $h_1 \ge h_2$ and $h_2 \ge h_1$ is the wall $Z(h_1 - h_2)$. -/
theorem hermitianGeRegion_inter_swap (h₁ h₂ : hermitianForms V) :
    hermitianGeRegion h₁ h₂ ∩ hermitianGeRegion h₂ h₁ = hermitianZeroSet (h₁ - h₂) := by
  rw [hermitianGeRegion, ← hermitianNonnegRegion_inter_nonposRegion (h₁ - h₂)]
  ext u
  simp [hermitianGeRegion]

end PositivityRegions

/-! ### Permutation Basis and $1 \oplus V_{\mathbb{R}} \subset \mathrm{Herm}(V)$ -/

section PermutationBasis

/-- Raw sesquilinear form $h_i(z, z') = \overline{z_i} z'_i$ on `stdComplexSubmodule n`. -/
private def talbotSesq (n : ℕ) (i : Fin n) : SesqFormC (stdComplexSubmodule n) where
  toFun z :=
    { toFun := fun z' ↦ starRingEnd ℂ (z.1 i) * z'.1 i
      map_add' := fun z₁ z₂ ↦ by simp [mul_add]
      map_smul' := fun μ z' ↦ by simp; ring }
  map_add' z₁ z₂ := by ext z'; simp [add_mul]
  map_smul' μ z := by ext z'; simp; ring

/-- The `i`-th diagonal Hermitian form $h_i(z, z') = \overline{z_i} z'_i$ on
$V = \{z \in \mathbb{C}^n \mid z_1 + \cdots + z_n = 0\}$. -/
def talbotForm (n : ℕ) (i : Fin n) : hermitianForms (stdComplexSubmodule n) :=
  ⟨talbotSesq n i, by
    rw [mem_hermitianForms_iff, LinearMap.isSymm_def]
    intro z z'
    simp [talbotSesq, mul_comm]⟩

/-- Evaluation of `talbotForm n i` at `(z, z')`. -/
@[simp]
theorem talbotForm_apply (n : ℕ) (i : Fin n) (z z' : stdComplexSubmodule n) :
    (talbotForm n i).1 z z' = starRingEnd ℂ (z.1 i) * z'.1 i := by
  simp [talbotForm, talbotSesq]

/-- Diagonal evaluation of `talbotForm n i` equals `Complex.normSq (z.1 i)`. -/
theorem talbotForm_self_re (n : ℕ) (i : Fin n) (z : stdComplexSubmodule n) :
    ((talbotForm n i).1 z z).re = Complex.normSq (z.1 i) := by
  simp [Complex.normSq_apply]

/-- Diagonal evaluation of `talbotForm n i` equals `‖z.1 i‖ ^ 2`. -/
theorem talbotForm_self_re_eq_norm_sq (n : ℕ) (i : Fin n) (z : stdComplexSubmodule n) :
    ((talbotForm n i).1 z z).re = ‖z.1 i‖ ^ 2 := by
  rw [talbotForm_self_re, Complex.normSq_eq_norm_sq]

/-- The symmetric group $S_n$ permutes the forms $h_i$ by $g \cdot h_i = h_{g(i)}$. -/
@[simp]
theorem hermitianRepresentation_stdComplex_talbotForm (n : ℕ) (g : Equiv.Perm (Fin n))
    (i : Fin n) :
    hermitianRepresentation (stdComplexRep n) g (talbotForm n i) = talbotForm n (g i) := by
  ext z z'
  simp

/-- Test vector $e_i - e_j \in V$ with coordinates `1` at `i`, `-1` at `j`, and `0` elsewhere. -/
private def pairDiffVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) : stdComplexSubmodule n :=
  ⟨fun k ↦ if k = i then 1 else if k = j then -1 else 0, by
    rw [mem_stdComplexSubmodule_iff]
    have hsum : ∑ k : Fin n, (if k = i then (1 : ℂ) else if k = j then -1 else 0) =
        (∑ k : Fin n, if k = i then (1 : ℂ) else 0) +
          ∑ k : Fin n, if k = j then (-1 : ℂ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · simp [hki]
    simp [hsum]⟩

/-- For `n ≥ 3`, the diagonal Hermitian forms $h_1, \ldots, h_n$ are linearly independent
over $\mathbb{R}$ on $V = \{z \in \mathbb{C}^n \mid \sum_i z_i = 0\}$. -/
theorem linearIndependent_talbotForm {n : ℕ} (hn : 3 ≤ n) :
    LinearIndependent ℝ (talbotForm n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hpair : ∀ {a b : Fin n}, a ≠ b → c a + c b = 0 := by
    intro a b hab
    let z := pairDiffVec hab
    have hval : ∑ k : Fin n, c k * ‖z.1 k‖ ^ 2 = 0 := by
      have h0 := congrArg (fun h : hermitianForms (stdComplexSubmodule n) ↦ (h.1 z z).re) hc
      simp only [Submodule.coe_sum, LinearMap.sum_apply, Complex.re_sum, Submodule.coe_smul,
        LinearMap.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, talbotForm_self_re_eq_norm_sq,
        Submodule.coe_zero, LinearMap.zero_apply, Complex.zero_re] at h0
      exact h0
    have hnorm : ∀ k : Fin n, ‖z.1 k‖ ^ 2 = if k = a then 1 else if k = b then 1 else 0 := by
      intro k
      by_cases hka : k = a
      · subst hka
        simp [z, pairDiffVec]
      · by_cases hkb : k = b
        · subst hkb
          simp [z, pairDiffVec, hka]
        · simp [z, pairDiffVec, hka, hkb]
    simp_rw [hnorm] at hval
    have hsplit : ∑ k : Fin n, c k * (if k = a then (1 : ℝ) else if k = b then 1 else 0) =
        (∑ k : Fin n, if k = a then c a else 0) + ∑ k : Fin n, if k = b then c b else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hka : k = a
      · subst hka
        simp [hab]
      · by_cases hkb : k = b
        · subst hkb
          simp [hka]
        · simp [hka, hkb]
    simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  have hcard : 1 < ({i}ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    omega
  obtain ⟨j, k, hj, hk, hjk⟩ := Finset.one_lt_card_iff.mp hcard
  rw [Finset.mem_compl, Finset.mem_singleton] at hj hk
  have hij : c i + c j = 0 := hpair (Ne.symm hj)
  have hik : c i + c k = 0 := hpair (Ne.symm hk)
  have hjk_eq : c j + c k = 0 := hpair hjk
  linarith

/-- The $n$-dimensional $\mathbb{R}$-subspace $1 \oplus V_{\mathbb{R}} \subset \mathrm{Herm}(V)$
spanned by the permutation basis $h_1, \ldots, h_n$. -/
def talbotSpan (n : ℕ) : Submodule ℝ (hermitianForms (stdComplexSubmodule n)) :=
  Submodule.span ℝ (Set.range (talbotForm n))

/-- The $1$-dimensional trivial $S_n$-subrepresentation inside `talbotSpan n` spanned by
$h_1 + \cdots + h_n$. -/
def talbotTrivialSubmodule (n : ℕ) : Submodule ℝ (hermitianForms (stdComplexSubmodule n)) :=
  Submodule.span ℝ {∑ i : Fin n, talbotForm n i}

/-- The $(n - 1)$-dimensional standard $S_n$-subrepresentation inside `talbotSpan n` spanned by
the differences $h_i - h_j$. -/
def talbotStdSubmodule (n : ℕ) : Submodule ℝ (hermitianForms (stdComplexSubmodule n)) :=
  Submodule.span ℝ {h | ∃ i j : Fin n, h = talbotForm n i - talbotForm n j}

/-- For `n ≥ 1`, `talbotSpan n` splits as the join of `talbotTrivialSubmodule n` and
`talbotStdSubmodule n`. -/
theorem talbotSpan_eq_sup {n : ℕ} (hn : 1 ≤ n) :
    talbotSpan n = talbotTrivialSubmodule n ⊔ talbotStdSubmodule n := by
  apply le_antisymm
  · rw [talbotSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdecomp : (n : ℝ) • talbotForm n i =
        (∑ j : Fin n, talbotForm n j) + ∑ j : Fin n, (talbotForm n i - talbotForm n j) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin n,
          talbotForm n j + (talbotForm n i - talbotForm n j) = talbotForm n i :=
        fun j ↦ by abel
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ]
    have hmem_triv : (∑ j : Fin n, talbotForm n j) ∈
        talbotTrivialSubmodule n ⊔ talbotStdSubmodule n :=
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    have hmem_std : (∑ j : Fin n, (talbotForm n i - talbotForm n j)) ∈
        talbotTrivialSubmodule n ⊔ talbotStdSubmodule n :=
      Submodule.mem_sup_right <| Submodule.sum_mem _ fun j _ ↦
        Submodule.subset_span ⟨i, j, rfl⟩
    have hsmul : (n : ℝ)⁻¹ • ((n : ℝ) • talbotForm n i) ∈
        talbotTrivialSubmodule n ⊔ talbotStdSubmodule n :=
      Submodule.smul_mem _ _ (hdecomp ▸ Submodule.add_mem _ hmem_triv hmem_std)
    rwa [inv_smul_smul₀ hn_ne] at hsmul
  · refine sup_le ?_ ?_
    · rw [talbotTrivialSubmodule, Submodule.span_le]
      rintro _ rfl
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
    · rw [talbotStdSubmodule, Submodule.span_le]
      rintro _ ⟨i, j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.subset_span ⟨j, rfl⟩)

/-- $\mathbb{R}$-linear combination map $c \mapsto \sum_i c_i h_i$. -/
private def talbotLinComb (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] hermitianForms (stdComplexSubmodule n) where
  toFun c := ∑ i : Fin n, c i • talbotForm n i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

/-- `talbotLinComb n` intertwines the coordinate permutation action with
`hermitianRepresentation`. -/
private theorem talbotLinComb_perm (n : ℕ) (g : Equiv.Perm (Fin n)) (c : Fin n → ℝ) :
    hermitianRepresentation (stdComplexRep n) g (talbotLinComb n c) =
      talbotLinComb n (fun i ↦ c (g⁻¹ i)) := by
  simp only [talbotLinComb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    hermitianRepresentation_stdComplex_talbotForm]
  refine Fintype.sum_equiv g (fun i ↦ c i • talbotForm n (g i))
    (fun i ↦ c (g⁻¹ i) • talbotForm n i) fun i ↦ ?_
  simp

/-- For $x \in V_{\mathbb{R}}$, the linear combination $\sum_i x_i h_i$ lies in
`talbotStdSubmodule n`. -/
private theorem talbotLinComb_mem_talbotStdSubmodule (n : ℕ) (x : stdRealSubmodule n) :
    talbotLinComb n x.1 ∈ talbotStdSubmodule n := by
  by_cases hn : n = 0
  · subst hn
    simp [talbotLinComb]
  · let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hx0 : ∑ i : Fin n, x.1 i = 0 := mem_stdRealSubmodule_iff.mp x.2
    have heq : talbotLinComb n x.1 =
        ∑ i : Fin n, x.1 i • (talbotForm n i - talbotForm n j₀) := by
      simp only [talbotLinComb, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hx0, zero_smul, sub_zero]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j₀, rfl⟩)

/-- Every element of `talbotStdSubmodule n` is of the form $\sum_i x_i h_i$ for some
$x \in V_{\mathbb{R}}$. -/
private theorem exists_stdReal_of_mem_talbotStdSubmodule (n : ℕ)
    {h : hermitianForms (stdComplexSubmodule n)} (hh : h ∈ talbotStdSubmodule n) :
    ∃ x : stdRealSubmodule n, talbotLinComb n x.1 = h := by
  have hle : talbotStdSubmodule n ≤
      Submodule.map (talbotLinComb n) (stdRealSubmodule n) := by
    rw [talbotStdSubmodule, Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
    refine ⟨v, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_stdRealSubmodule_iff]
      simp [v, Finset.sum_sub_distrib]
    · simp [v, talbotLinComb, map_sub]
  rcases hle hh with ⟨c, hc, rfl⟩
  exact ⟨⟨c, hc⟩, rfl⟩

/-- For `n ≥ 3`, `talbotTrivialSubmodule n` and `talbotStdSubmodule n` are disjoint, giving the
direct sum decomposition $\mathrm{span}\{h_1, \ldots, h_n\} = 1 \oplus V_{\mathbb{R}}$. -/
theorem disjoint_talbotTrivial_talbotStd {n : ℕ} (hn : 3 ≤ n) :
    Disjoint (talbotTrivialSubmodule n) (talbotStdSubmodule n) := by
  rw [Submodule.disjoint_def]
  intro h htriv hstd
  rw [talbotTrivialSubmodule, Submodule.mem_span_singleton] at htriv
  rcases htriv with ⟨a, rfl⟩
  rcases exists_stdReal_of_mem_talbotStdSubmodule n hstd with ⟨x, hx⟩
  have hsum_eq : ∑ i : Fin n, x.1 i • talbotForm n i = ∑ i : Fin n, a • talbotForm n i := by
    simpa [talbotLinComb, Finset.smul_sum] using hx
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_talbotForm hn)
    (fun i ↦ x.1 i - a) (by simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hsum_eq)
  have hxa : ∀ i : Fin n, x.1 i = a := fun i ↦ sub_eq_zero.mp (hcoeff i)
  have hna : (n : ℝ) * a = 0 := by
    have hsum : ∑ i : Fin n, x.1 i = 0 := mem_stdRealSubmodule_iff.mp x.2
    simp_rw [hxa, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have ha0 : a = 0 := (mul_eq_zero.mp hna).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [ha0, zero_smul]

/-- `talbotSpan n` is invariant under the $S_n$-action on $\mathrm{Herm}(V)$. -/
theorem talbotSpan_invariant (n : ℕ) (g : Equiv.Perm (Fin n))
    {h : hermitianForms (stdComplexSubmodule n)} (hh : h ∈ talbotSpan n) :
    hermitianRepresentation (stdComplexRep n) g h ∈ talbotSpan n := by
  have hle : talbotSpan n ≤
      Submodule.comap (hermitianRepresentation (stdComplexRep n) g) (talbotSpan n) := by
    rw [talbotSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hermitianRepresentation_stdComplex_talbotForm]
    exact Submodule.subset_span ⟨g i, rfl⟩
  exact hle hh

/-- `talbotTrivialSubmodule n` is invariant under the $S_n$-action on $\mathrm{Herm}(V)$. -/
theorem talbotTrivialSubmodule_invariant (n : ℕ) (g : Equiv.Perm (Fin n))
    {h : hermitianForms (stdComplexSubmodule n)} (hh : h ∈ talbotTrivialSubmodule n) :
    hermitianRepresentation (stdComplexRep n) g h ∈ talbotTrivialSubmodule n := by
  rw [talbotTrivialSubmodule, Submodule.mem_span_singleton] at hh ⊢
  rcases hh with ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  simp only [map_smul, map_sum, hermitianRepresentation_stdComplex_talbotForm]
  congr 1
  exact (Equiv.sum_comp g (talbotForm n)).symm

/-- `talbotStdSubmodule n` is invariant under the $S_n$-action on $\mathrm{Herm}(V)$. -/
theorem talbotStdSubmodule_invariant (n : ℕ) (g : Equiv.Perm (Fin n))
    {h : hermitianForms (stdComplexSubmodule n)} (hh : h ∈ talbotStdSubmodule n) :
    hermitianRepresentation (stdComplexRep n) g h ∈ talbotStdSubmodule n := by
  have hle : talbotStdSubmodule n ≤
      Submodule.comap (hermitianRepresentation (stdComplexRep n) g) (talbotStdSubmodule n) := by
    rw [talbotStdSubmodule, Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub,
      hermitianRepresentation_stdComplex_talbotForm]
    exact Submodule.subset_span ⟨g i, g j, rfl⟩
  exact hle hh

/-- The $S_n$-subrepresentation on `talbotStdSubmodule n` induced by `hermitianRepresentation`. -/
def talbotStdRep (n : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n)) (talbotStdSubmodule n) where
  toFun g :=
    { toFun := fun h ↦
        ⟨hermitianRepresentation (stdComplexRep n) g h.1,
          talbotStdSubmodule_invariant n g h.2⟩
      map_add' := fun h₁ h₂ ↦ by ext; simp
      map_smul' := fun r h ↦ by ext; simp }
  map_one' := by ext h; simp
  map_mul' g₁ g₂ := by ext h; simp

/-- Coercion evaluation of `talbotStdRep n`. -/
@[simp]
theorem talbotStdRep_apply_coe (n : ℕ) (g : Equiv.Perm (Fin n)) (h : talbotStdSubmodule n) :
    (talbotStdRep n g h).1 = hermitianRepresentation (stdComplexRep n) g h.1 := by
  simp [talbotStdRep]

/-- Linear map $x \mapsto \sum_i x_i h_i$ from `stdRealSubmodule n` to `talbotStdSubmodule n`. -/
private def stdRealToTalbotStdLinear (n : ℕ) :
    stdRealSubmodule n →ₗ[ℝ] talbotStdSubmodule n where
  toFun x := ⟨talbotLinComb n x.1, talbotLinComb_mem_talbotStdSubmodule n x⟩
  map_add' x₁ x₂ := by ext; simp
  map_smul' r x := by ext; simp

/-- Explicit $S_n$-equivariant isomorphism `(stdRealRep n).Equiv (talbotStdRep n)` for `n ≥ 3`,
sending $x \in V_{\mathbb{R}}$ to $\sum_i x_i h_i \in \mathrm{span}\{h_i - h_j\}$. -/
def stdRealRepEquivTalbotStdRep {n : ℕ} (hn : 3 ≤ n) :
    (stdRealRep n).Equiv (talbotStdRep n) where
  toLinearEquiv :=
    LinearEquiv.ofBijective (stdRealToTalbotStdLinear n)
      ⟨fun x₁ x₂ h ↦ by
        have heq : ∑ i : Fin n, (x₁.1 i - x₂.1 i) • talbotForm n i = 0 := by
          have h1 := congrArg Subtype.val h
          simp only [stdRealToTalbotStdLinear, LinearMap.coe_mk, AddHom.coe_mk,
            talbotLinComb] at h1
          simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h1
        have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_talbotForm hn)
          (fun i ↦ x₁.1 i - x₂.1 i) heq
        ext i
        exact sub_eq_zero.mp (hcoeff i),
      fun y ↦ by
        rcases exists_stdReal_of_mem_talbotStdSubmodule n y.2 with ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩⟩
  isIntertwining' g := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hsub : (stdRealRep n g x).1 = fun i ↦ x.1 (g⁻¹ i) := funext (stdRealRep_apply_coe g x)
    change talbotLinComb n (stdRealRep n g x).1 =
      hermitianRepresentation (stdComplexRep n) g (talbotLinComb n x.1)
    rw [hsub]
    exact (talbotLinComb_perm n g x.1).symm

/-- Underlying Hermitian form of `stdRealRepEquivTalbotStdRep hn x`. -/
@[simp]
theorem stdRealRepEquivTalbotStdRep_apply {n : ℕ} (hn : 3 ≤ n) (x : stdRealSubmodule n) :
    (stdRealRepEquivTalbotStdRep hn x).1 = ∑ i : Fin n, x.1 i • talbotForm n i := by
  change (stdRealToTalbotStdLinear n x).1 = _
  simp [stdRealToTalbotStdLinear, talbotLinComb]

end PermutationBasis

/-! ### Talbot Chambers, Walls, Open Chambers, and Weyl Chamber Correspondence -/

section Chambers

/-- Every tuple `f : Fin n → ℝ` can be sorted into antitone order by some permutation
`g : Equiv.Perm (Fin n)`. -/
private theorem exists_perm_antitone (n : ℕ) (f : Fin n → ℝ) :
    ∃ g : Equiv.Perm (Fin n), Antitone (f ∘ g) := by
  let φ : Fin n → OrderDual ℝ ×ₗ Fin n := fun i ↦ toLex (OrderDual.toDual (f i), i)
  have hφ : Function.Injective φ := by
    intro i j hij
    exact congrArg (fun p : OrderDual ℝ ×ₗ Fin n ↦ (ofLex p).2) hij
  let S : Finset (OrderDual ℝ ×ₗ Fin n) := Finset.univ.image φ
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o S := S.orderIsoOfFin hcard
  let eRange : S ≃ Set.range φ :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
        exact hx⟩
      invFun := fun y ↦ ⟨y.1, by
        rcases y with ⟨_, i, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let g : Equiv.Perm (Fin n) :=
    (e.toEquiv.trans eRange).trans (Equiv.ofInjective φ hφ).symm
  refine ⟨g, fun k₁ k₂ hk ↦ ?_⟩
  have he : e k₁ ≤ e k₂ := e.monotone hk
  have hφg : ∀ k : Fin n, φ (g k) = (e k).1 := fun k ↦
    Equiv.apply_ofInjective_symm hφ (eRange (e k))
  have hlex : φ (g k₁) ≤ φ (g k₂) := by
    rw [hφg k₁, hφg k₂]
    exact he
  rcases Prod.lex_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

/-- Talbot's closed chamber $T(g) \subset V$ for $g \in S_n$, defined by the inequalities
$h_{g(1)} \ge \cdots \ge h_{g(n)}$. -/
def talbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) : Set (stdComplexSubmodule n) :=
  {z | Antitone fun k : Fin n ↦ ((talbotForm n (g k)).1 z z).re}

/-- Membership in `talbotChamber n g`. -/
@[simp]
theorem mem_talbotChamber_iff (n : ℕ) (g : Equiv.Perm (Fin n)) (z : stdComplexSubmodule n) :
    z ∈ talbotChamber n g ↔ Antitone fun k : Fin n ↦ ((talbotForm n (g k)).1 z z).re :=
  Iff.rfl

/-- Characterization of `talbotChamber n g` in terms of the relative positivity regions
`hermitianGeRegion (talbotForm n (g k₁)) (talbotForm n (g k₂))`. -/
theorem mem_talbotChamber_iff_geRegion (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    z ∈ talbotChamber n g ↔
      ∀ ⦃k₁ k₂ : Fin n⦄, k₁ ≤ k₂ →
        z ∈ hermitianGeRegion (talbotForm n (g k₁)) (talbotForm n (g k₂)) := by
  simp [Antitone]

/-- Characterization of `talbotChamber n g` via `Complex.normSq`:
$|z_{g(1)}|^2 \ge \cdots \ge |z_{g(n)}|^2$. -/
theorem mem_talbotChamber_iff_normSq (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    z ∈ talbotChamber n g ↔ Antitone fun k : Fin n ↦ Complex.normSq (z.1 (g k)) := by
  simp [Complex.normSq_apply]

/-- Characterization of `talbotChamber n g` via `‖z.1 (g k)‖ ^ 2`. -/
theorem mem_talbotChamber_iff_norm_sq (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    z ∈ talbotChamber n g ↔ Antitone fun k : Fin n ↦ ‖z.1 (g k)‖ ^ 2 := by
  rw [mem_talbotChamber_iff_normSq]
  simp_rw [Complex.normSq_eq_norm_sq]

/-- Each Talbot chamber `talbotChamber n g` is closed in `stdComplexSubmodule n`. -/
theorem isClosed_talbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    IsClosed (talbotChamber n g) := by
  have heq : talbotChamber n g =
      ⋂ (k₁ : Fin n) (k₂ : Fin n) (_ : k₁ ≤ k₂),
        {z : stdComplexSubmodule n | ‖z.1 (g k₂)‖ ^ 2 ≤ ‖z.1 (g k₁)‖ ^ 2} := by
    ext z
    rw [mem_talbotChamber_iff_norm_sq]
    simp [Antitone]
  rw [heq]
  refine isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le
    ((continuous_norm.comp ((continuous_apply (g k₂)).comp continuous_subtype_val)).pow 2)
    ((continuous_norm.comp ((continuous_apply (g k₁)).comp continuous_subtype_val)).pow 2)

/-- Talbot's chambers $T(g)$ ($g \in S_n$) cover $V$. -/
theorem iUnion_talbotChamber_eq_univ (n : ℕ) :
    (⋃ g : Equiv.Perm (Fin n), talbotChamber n g) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_talbotChamber_iff, talbotForm_self_re, Set.mem_univ, iff_true]
  exact exists_perm_antitone n (fun i ↦ Complex.normSq (z.1 i))

/-- Equivariance of membership in Talbot chambers under `stdComplexRep n w`. -/
theorem stdComplexRep_mem_talbotChamber_iff (n : ℕ) (w g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    stdComplexRep n w z ∈ talbotChamber n (w * g) ↔ z ∈ talbotChamber n g := by
  simp

/-- The symmetric group $S_n$ acts transitively on Talbot's chambers via
$w \cdot T(g) = T(wg)$. -/
theorem stdComplexRep_image_talbotChamber (n : ℕ) (w g : Equiv.Perm (Fin n)) :
    stdComplexRep n w '' talbotChamber n g = talbotChamber n (w * g) := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    exact (stdComplexRep_mem_talbotChamber_iff n w g z₀).mpr hz₀
  · intro hz
    refine ⟨stdComplexRep n w⁻¹ z, ?_, ?_⟩
    · have h1 := (stdComplexRep_mem_talbotChamber_iff n w g (stdComplexRep n w⁻¹ z)).mp
      have hid : stdComplexRep n w (stdComplexRep n w⁻¹ z) = z := by
        ext i
        simp
      rw [hid] at h1
      exact h1 hz
    · ext i
      simp

/-- Auxiliary wall-intersection lemma when `g₁⁻¹ i < g₂⁻¹ i` for some coordinate `i`. -/
private theorem inter_talbotChamber_subset_wall_of_lt {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)}
    {z : stdComplexSubmodule n} (hz₁ : z ∈ talbotChamber n g₁) (hz₂ : z ∈ talbotChamber n g₂)
    {i : Fin n} (hlt : g₁⁻¹ i < g₂⁻¹ i) :
    ∃ a b : Fin n, a ≠ b ∧ z ∈ hermitianZeroSet (talbotForm n a - talbotForm n b) := by
  let k₁ : Fin n := g₁⁻¹ i
  let k₂ : Fin n := g₂⁻¹ i
  let S : Finset (Fin n) := Finset.univ.filter (fun a : Fin n ↦ g₁⁻¹ a ≤ k₁)
  let T : Finset (Fin n) := Finset.univ.filter (fun a : Fin n ↦ g₂⁻¹ a ≤ k₂)
  have hScard : S.card = k₁.1 + 1 := by
    have hmap : S = (Finset.Iic k₁).map g₁.toEmbedding := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_Iic, Equiv.coe_toEmbedding]
      exact ⟨fun ha ↦ ⟨g₁⁻¹ a, ha, g₁.apply_symm_apply a⟩,
        fun ⟨m, hm, hma⟩ ↦ by subst hma; simpa using hm⟩
    rw [hmap, Finset.card_map, Fin.card_Iic]
  have hTcard : T.card = k₂.1 + 1 := by
    have hmap : T = (Finset.Iic k₂).map g₂.toEmbedding := by
      ext a
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_Iic, Equiv.coe_toEmbedding]
      exact ⟨fun ha ↦ ⟨g₂⁻¹ a, ha, g₂.apply_symm_apply a⟩,
        fun ⟨m, hm, hma⟩ ↦ by subst hma; simpa using hm⟩
    rw [hmap, Finset.card_map, Fin.card_Iic]
  have hcard_lt : S.card < T.card := by
    rw [hScard, hTcard]
    exact Nat.add_lt_add_right hlt 1
  obtain ⟨j, hjT, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjT
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjS
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl k₁ hjS
  have hle1 : ((talbotForm n j).1 z z).re ≤ ((talbotForm n i).1 z z).re := by
    have h := hz₁ (le_of_lt hjS)
    simpa [k₁] using h
  have hle2 : ((talbotForm n i).1 z z).re ≤ ((talbotForm n j).1 z z).re := by
    have h := hz₂ hjT
    simpa [k₂] using h
  refine ⟨i, j, hij, ?_⟩
  rw [mem_hermitianZeroSet_iff]
  apply Complex.ext
  · rw [Submodule.coe_sub, LinearMap.sub_apply, LinearMap.sub_apply, Complex.sub_re,
      le_antisymm hle2 hle1, sub_self, Complex.zero_re]
  · rw [Submodule.coe_sub, LinearMap.sub_apply, LinearMap.sub_apply, Complex.sub_im,
      hermitianForms_self_im, hermitianForms_self_im, sub_self, Complex.zero_im]

/-- Distinct Talbot chambers $T(g_1)$ and $T(g_2)$ ($g_1 \ne g_2$) intersect only along the
walls $Z(h_i - h_j)$ ($i \ne j$). -/
theorem inter_talbotChamber_subset_wall {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)} (hne : g₁ ≠ g₂)
    {z : stdComplexSubmodule n} (hz : z ∈ talbotChamber n g₁ ∩ talbotChamber n g₂) :
    ∃ i j : Fin n, i ≠ j ∧ z ∈ hermitianZeroSet (talbotForm n i - talbotForm n j) := by
  have hinv_ne : g₁⁻¹ ≠ g₂⁻¹ := fun h ↦ hne (inv_injective h)
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hinv_ne
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact inter_talbotChamber_subset_wall_of_lt hz.1 hz.2 hlt
  · exact inter_talbotChamber_subset_wall_of_lt hz.2 hz.1 hgt

/-- Talbot's open chamber $T^\circ(g) \subset V$ defined by strict inequalities
$|z_{g(1)}|^2 > \cdots > |z_{g(n)}|^2$. -/
def talbotOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) : Set (stdComplexSubmodule n) :=
  {z | StrictAnti fun k : Fin n ↦ ((talbotForm n (g k)).1 z z).re}

/-- Membership in `talbotOpenChamber n g`. -/
@[simp]
theorem mem_talbotOpenChamber_iff (n : ℕ) (g : Equiv.Perm (Fin n)) (z : stdComplexSubmodule n) :
    z ∈ talbotOpenChamber n g ↔ StrictAnti fun k : Fin n ↦ ((talbotForm n (g k)).1 z z).re :=
  Iff.rfl

/-- Characterization of `talbotOpenChamber n g` via `‖z.1 (g k)‖ ^ 2`. -/
theorem mem_talbotOpenChamber_iff_norm_sq (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    z ∈ talbotOpenChamber n g ↔ StrictAnti fun k : Fin n ↦ ‖z.1 (g k)‖ ^ 2 := by
  simp_rw [mem_talbotOpenChamber_iff, talbotForm_self_re_eq_norm_sq]

/-- Every open chamber `talbotOpenChamber n g` is contained in `talbotChamber n g`. -/
theorem talbotOpenChamber_subset_talbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    talbotOpenChamber n g ⊆ talbotChamber n g :=
  fun _ hz ↦ hz.antitone

/-- Each open chamber `talbotOpenChamber n g` is open in `stdComplexSubmodule n`. -/
theorem isOpen_talbotOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    IsOpen (talbotOpenChamber n g) := by
  have heq : talbotOpenChamber n g =
      ⋂ (k₁ : Fin n) (k₂ ∈ Finset.univ.filter (fun k₂ : Fin n ↦ k₁ < k₂)),
        {z : stdComplexSubmodule n | ‖z.1 (g k₂)‖ ^ 2 < ‖z.1 (g k₁)‖ ^ 2} := by
    ext z
    rw [mem_talbotOpenChamber_iff_norm_sq]
    simp [StrictAnti]
  rw [heq]
  refine isOpen_iInter_of_finite fun k₁ ↦ isOpen_biInter_finset fun k₂ _ ↦ ?_
  exact isOpen_lt
    ((continuous_norm.comp ((continuous_apply (g k₂)).comp continuous_subtype_val)).pow 2)
    ((continuous_norm.comp ((continuous_apply (g k₁)).comp continuous_subtype_val)).pow 2)

/-- The symmetric group $S_n$ acts transitively on open chambers via
$w \cdot T^\circ(g) = T^\circ(wg)$. -/
theorem stdComplexRep_image_talbotOpenChamber (n : ℕ) (w g : Equiv.Perm (Fin n)) :
    stdComplexRep n w '' talbotOpenChamber n g = talbotOpenChamber n (w * g) := by
  ext z
  simp only [Set.mem_image, mem_talbotOpenChamber_iff]
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩ k₁ k₂ hk
    simpa using hz₀ hk
  · intro hz
    refine ⟨stdComplexRep n w⁻¹ z, fun k₁ k₂ hk ↦ ?_, ?_⟩
    · simpa using hz hk
    · ext i
      simp

/-- Distinct open Talbot chambers $T^\circ(g_1)$ and $T^\circ(g_2)$ ($g_1 \ne g_2$) are
pairwise disjoint. -/
theorem disjoint_talbotOpenChamber {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)} (hne : g₁ ≠ g₂) :
    Disjoint (talbotOpenChamber n g₁) (talbotOpenChamber n g₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨i, j, hij, hwall⟩ := inter_talbotChamber_subset_wall hne
    ⟨talbotOpenChamber_subset_talbotChamber n g₁ hz₁,
     talbotOpenChamber_subset_talbotChamber n g₂ hz₂⟩
  rw [mem_hermitianZeroSet_iff] at hwall
  have hre : ((talbotForm n i).1 z z).re = ((talbotForm n j).1 z z).re := by
    have h := congrArg Complex.re hwall
    simpa [sub_eq_zero] using h
  have hinj : Function.Injective fun k : Fin n ↦ ((talbotForm n (g₁ k)).1 z z).re :=
    hz₁.injective
  have hidx : g₁⁻¹ i = g₁⁻¹ j := hinj (by simpa using hre)
  exact hij (g₁.symm.injective hidx)

/-- Witness vector in `talbotOpenChamber n 1` for `n ≥ 3`, with $z_0 = \sum_{j=1}^{n-1} (n - j)$
and $z_k = -(n - k)$ for $k \ge 1$. -/
private def openChamberWitness {n : ℕ} (hn : 3 ≤ n) : stdComplexSubmodule n :=
  let k₀ : Fin n := ⟨0, by omega⟩
  let realCoord : Fin n → ℝ := fun k ↦
    if k.1 = 0 then ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ)
    else -((n - k.1 : ℕ) : ℝ)
  ⟨fun k ↦ (realCoord k : ℂ), by
    rw [mem_stdComplexSubmodule_iff, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀ : realCoord k₀ = ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ) := by
      simp [realCoord, k₀]
    have herase : ∑ j ∈ Finset.univ.erase k₀, realCoord j =
        -(∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h0)
      simp [realCoord, hj0]
    rw [hk₀, herase, add_neg_cancel]⟩

/-- For `n ≥ 3`, every open Talbot chamber `talbotOpenChamber n g` is nonempty. -/
theorem nonempty_talbotOpenChamber {n : ℕ} (hn : 3 ≤ n) (g : Equiv.Perm (Fin n)) :
    (talbotOpenChamber n g).Nonempty := by
  have h1 : openChamberWitness hn ∈ talbotOpenChamber n 1 := by
    rw [mem_talbotOpenChamber_iff_norm_sq]
    intro k₁ k₂ hk
    simp only [Equiv.Perm.coe_one, id_eq]
    let k₀ : Fin n := ⟨0, by omega⟩
    have hcoord : ∀ k : Fin n, ‖(openChamberWitness hn).1 k‖ =
        if k.1 = 0 then ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ)
        else ((n - k.1 : ℕ) : ℝ) := by
      intro k
      dsimp only [openChamberWitness]
      rw [Complex.norm_real, Real.norm_eq_abs]
      split_ifs with hk0
      · exact abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)
      · rw [abs_neg]
        exact abs_of_nonneg (Nat.cast_nonneg _)
    by_cases hk₁0 : k₁.1 = 0
    · have hk₂0 : k₂.1 ≠ 0 := by
        intro h0
        exact ne_of_lt hk (Fin.ext (hk₁0.trans h0.symm))
      simp only [hcoord k₁, hcoord k₂, hk₁0, hk₂0, ↓reduceIte]
      have hlt_n : ((n - k₂.1 : ℕ) : ℝ) < ((n : ℕ) : ℝ) := by
        exact_mod_cast (show n - k₂.1 < n by omega)
      have hn_le : ((n : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ) := by
        let m₁ : Fin n := ⟨1, by omega⟩
        let m₂ : Fin n := ⟨2, by omega⟩
        have hm₁ : m₁ ∈ Finset.univ.erase k₀ :=
          Finset.mem_erase.mpr ⟨by simp [m₁, k₀, Fin.ext_iff], Finset.mem_univ m₁⟩
        have hm₂ : m₂ ∈ (Finset.univ.erase k₀).erase m₁ :=
          Finset.mem_erase.mpr ⟨by simp [m₁, m₂, Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [m₂, k₀, Fin.ext_iff], Finset.mem_univ m₂⟩⟩
        have hsingle := Finset.single_le_sum (f := fun j : Fin n ↦ ((n - j.1 : ℕ) : ℝ))
          (fun j _ ↦ Nat.cast_nonneg _) hm₂
        have hsum2 : ((n - m₁.1 : ℕ) : ℝ) + ((n - m₂.1 : ℕ) : ℝ) ≤
            ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ) := by
          rw [← Finset.add_sum_erase _ _ hm₁]
          exact add_le_add_right hsingle _
        have hcast : ((n : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show n ≤ (n - 1) + (n - 2) by omega)
        simpa [m₁, m₂] using le_trans hcast hsum2
      have hlt_abs : ((n - k₂.1 : ℕ) : ℝ) <
          ∑ j ∈ Finset.univ.erase k₀, ((n - j.1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hlt_n hn_le
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)]
        exact hlt_abs)
    · have hk₂0 : k₂.1 ≠ 0 := by omega
      simp only [hcoord k₁, hcoord k₂, hk₁0, hk₂0, ↓reduceIte]
      have hlt_abs : ((n - k₂.1 : ℕ) : ℝ) < ((n - k₁.1 : ℕ) : ℝ) := by
        exact_mod_cast (show n - k₂.1 < n - k₁.1 by omega)
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        exact hlt_abs)
  refine ⟨stdComplexRep n g (openChamberWitness hn), ?_⟩
  have himg := stdComplexRep_image_talbotOpenChamber n g 1
  rw [mul_one] at himg
  rw [← himg]
  exact ⟨openChamberWitness hn, h1, rfl⟩

/-- For `n = 2`, the relation $z_0 + z_1 = 0$ forces $|z_0|^2 = |z_1|^2$, so the open Talbot
chambers are empty. -/
theorem talbotOpenChamber_two_eq_empty (g : Equiv.Perm (Fin 2)) :
    talbotOpenChamber 2 g = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false, mem_talbotOpenChamber_iff_norm_sq]
  intro hstrict
  have hz01 : z.1 0 + z.1 1 = 0 := by
    have hz := z.2
    rw [mem_stdComplexSubmodule_iff, Fin.sum_univ_two] at hz
    exact hz
  have hnorm_eq : ‖z.1 0‖ ^ 2 = ‖z.1 1‖ ^ 2 := by
    have hz1 : z.1 1 = -z.1 0 := eq_neg_of_add_eq_zero_right hz01
    rw [hz1, norm_neg]
  have hg0 : g 0 = 0 ∨ g 0 = 1 := by simp only [Fin.ext_iff]; omega
  have hg1 : g 1 = 0 ∨ g 1 = 1 := by simp only [Fin.ext_iff]; omega
  have hsame : ‖z.1 (g 0)‖ ^ 2 = ‖z.1 (g 1)‖ ^ 2 := by
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> simp [h0, h1, hnorm_eq]
  exact ne_of_gt (hstrict (show (0 : Fin 2) < 1 by decide)) hsame

/-- Closed Weyl chamber $\{x \in V_{\mathbb{R}} \mid x_{g(1)} \ge \cdots \ge x_{g(n)}\}$
for the action of $S_n$ on $V_{\mathbb{R}}$. -/
def weylChamber (n : ℕ) (g : Equiv.Perm (Fin n)) : Set (stdRealSubmodule n) :=
  {x | Antitone fun k : Fin n ↦ x.1 (g k)}

/-- Membership in `weylChamber n g`. -/
@[simp]
theorem mem_weylChamber_iff (n : ℕ) (g : Equiv.Perm (Fin n)) (x : stdRealSubmodule n) :
    x ∈ weylChamber n g ↔ Antitone fun k : Fin n ↦ x.1 (g k) :=
  Iff.rfl

/-- Each Weyl chamber `weylChamber n g` is closed in `stdRealSubmodule n`. -/
theorem isClosed_weylChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    IsClosed (weylChamber n g) := by
  have heq : weylChamber n g =
      ⋂ (k₁ : Fin n) (k₂ : Fin n) (_ : k₁ ≤ k₂),
        {x : stdRealSubmodule n | x.1 (g k₂) ≤ x.1 (g k₁)} := by
    ext x
    simp [Antitone]
  rw [heq]
  refine isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le
    ((continuous_apply (g k₂)).comp continuous_subtype_val)
    ((continuous_apply (g k₁)).comp continuous_subtype_val)

/-- The Weyl chambers cover $V_{\mathbb{R}}$. -/
theorem iUnion_weylChamber_eq_univ (n : ℕ) :
    (⋃ g : Equiv.Perm (Fin n), weylChamber n g) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_weylChamber_iff, Set.mem_univ, iff_true]
  exact exists_perm_antitone n x.1

/-- The symmetric group $S_n$ acts transitively on Weyl chambers via
$w \cdot C(g) = C(wg)$. -/
theorem stdRealRep_image_weylChamber (n : ℕ) (w g : Equiv.Perm (Fin n)) :
    stdRealRep n w '' weylChamber n g = weylChamber n (w * g) := by
  ext x
  simp only [Set.mem_image, mem_weylChamber_iff]
  constructor
  · rintro ⟨x₀, hx₀, rfl⟩ k₁ k₂ hk
    simpa using hx₀ hk
  · intro hx
    refine ⟨stdRealRep n w⁻¹ x, fun k₁ k₂ hk ↦ ?_, ?_⟩
    · simpa using hx hk
    · ext i
      simp

/-- Open Weyl chamber $\{x \in V_{\mathbb{R}} \mid x_{g(1)} > \cdots > x_{g(n)}\}$. -/
def weylOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) : Set (stdRealSubmodule n) :=
  {x | StrictAnti fun k : Fin n ↦ x.1 (g k)}

/-- Membership in `weylOpenChamber n g`. -/
@[simp]
theorem mem_weylOpenChamber_iff (n : ℕ) (g : Equiv.Perm (Fin n)) (x : stdRealSubmodule n) :
    x ∈ weylOpenChamber n g ↔ StrictAnti fun k : Fin n ↦ x.1 (g k) :=
  Iff.rfl

/-- Each open Weyl chamber `weylOpenChamber n g` is open in `stdRealSubmodule n`. -/
theorem isOpen_weylOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    IsOpen (weylOpenChamber n g) := by
  have heq : weylOpenChamber n g =
      ⋂ (k₁ : Fin n) (k₂ ∈ Finset.univ.filter (fun k₂ : Fin n ↦ k₁ < k₂)),
        {x : stdRealSubmodule n | x.1 (g k₂) < x.1 (g k₁)} := by
    ext x
    simp [StrictAnti]
  rw [heq]
  refine isOpen_iInter_of_finite fun k₁ ↦ isOpen_biInter_finset fun k₂ _ ↦ ?_
  exact isOpen_lt
    ((continuous_apply (g k₂)).comp continuous_subtype_val)
    ((continuous_apply (g k₁)).comp continuous_subtype_val)

/-- The radial norm-square projection $V \to V_{\mathbb{R}}$ sending $z$ to
$\bigl(|z_i|^2 - \frac{1}{n}\sum_{j=1}^n |z_j|^2\bigr)_{i=1}^n$. -/
def radialNormSqMap (n : ℕ) (z : stdComplexSubmodule n) : stdRealSubmodule n :=
  ⟨fun i ↦ Complex.normSq (z.1 i) - (1 / (n : ℝ)) * ∑ j : Fin n, Complex.normSq (z.1 j), by
    rw [mem_stdRealSubmodule_iff]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_div]
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]⟩

/-- Coordinate evaluation of `radialNormSqMap n z`. -/
@[simp]
theorem radialNormSqMap_apply_coe (n : ℕ) (z : stdComplexSubmodule n) (i : Fin n) :
    (radialNormSqMap n z).1 i =
      Complex.normSq (z.1 i) - (1 / (n : ℝ)) * ∑ j : Fin n, Complex.normSq (z.1 j) := by
  simp [radialNormSqMap]

/-- `radialNormSqMap n` is $S_n$-equivariant between `stdComplexRep n` and `stdRealRep n`. -/
theorem radialNormSqMap_stdComplexRep (n : ℕ) (w : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) :
    radialNormSqMap n (stdComplexRep n w z) = stdRealRep n w (radialNormSqMap n z) := by
  ext i
  simp only [radialNormSqMap_apply_coe, stdComplexRep_apply_coe, stdRealRep_apply_coe]
  congr 2
  exact Equiv.sum_comp w⁻¹ (fun j ↦ Complex.normSq (z.1 j))

/-- The preimage of the Weyl chamber `weylChamber n g` under `radialNormSqMap n` is the
Talbot chamber `talbotChamber n g`. -/
theorem radialNormSqMap_preimage_weylChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    radialNormSqMap n ⁻¹' weylChamber n g = talbotChamber n g := by
  ext z
  simp only [Set.mem_preimage, mem_weylChamber_iff, radialNormSqMap_apply_coe,
    mem_talbotChamber_iff_normSq, Antitone, sub_le_sub_iff_right]

/-- `radialNormSqMap n` maps each Talbot chamber `talbotChamber n g` into the corresponding
Weyl chamber `weylChamber n g`. -/
theorem mapsTo_radialNormSqMap_talbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    Set.MapsTo (radialNormSqMap n) (talbotChamber n g) (weylChamber n g) := by
  intro z hz
  rwa [← Set.mem_preimage, radialNormSqMap_preimage_weylChamber]

/-- The preimage of the open Weyl chamber `weylOpenChamber n g` under `radialNormSqMap n` is
the open Talbot chamber `talbotOpenChamber n g`. -/
theorem radialNormSqMap_preimage_weylOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    radialNormSqMap n ⁻¹' weylOpenChamber n g = talbotOpenChamber n g := by
  ext z
  simp only [Set.mem_preimage, mem_weylOpenChamber_iff, radialNormSqMap_apply_coe,
    mem_talbotOpenChamber_iff, talbotForm_self_re, StrictAnti, sub_lt_sub_iff_right]

/-- `radialNormSqMap n` maps each open Talbot chamber `talbotOpenChamber n g` into the
corresponding open Weyl chamber `weylOpenChamber n g`. -/
theorem mapsTo_radialNormSqMap_talbotOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    Set.MapsTo (radialNormSqMap n) (talbotOpenChamber n g) (weylOpenChamber n g) := by
  intro z hz
  rwa [← Set.mem_preimage, radialNormSqMap_preimage_weylOpenChamber]

end Chambers

end Papers.arxiv_1805_06890
