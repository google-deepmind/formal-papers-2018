module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Deb Ray, Atanu Mondal, "On Rings of
   Baire one functions", arXiv:1811.07606, https://arxiv.org/abs/1811.07606, DOI:
   https://doi.org/10.4995/agt.2019.10776. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_07606.ZeroSets

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# $B_1$-Embedded and $B_1^*$-Embedded Subspaces

This module formalizes Section 5 ("$B_1$-embedded and $B_1^*$-embedded", lines 262–322) of
A. Deb Ray and Atanu Mondal, *On Rings of Baire one functions* (`arXiv:1811.07606`), under standard
Lean axioms.

Given a topological space `X` and a subspace `Y : Set X`, we define the restriction ring
homomorphisms `BaireOneMap.restrictRingHom Y : BaireOneMap X →+* BaireOneMap Y` and
`BaireOneMap.restrictBoundedSubring Y :
  BaireOneMap.boundedSubring X →+* BaireOneMap.boundedSubring Y`,
introduce the predicates `IsBaireOneEmbedded Y` ($B_1$-embedding) and
`IsBoundedBaireOneEmbedded Y` ($B_1^*$-embedding), prove that every $B_1$-embedded subset is
$B_1^*$-embedded, establish closure of Baire class one functions under uniform limits on arbitrary
topological spaces via telescoping Weierstrass $M$-test series, prove the Urysohn-type extension
characterization of $B_1^*$-embedding via complete separation by $B_1(X)$, show that
$B_1$-embedded subspaces are completely separated from every disjoint zero set in $Z(B_1(X))$,
characterize $B_1$-embedding among $B_1^*$-embedded subspaces, and deduce that every zero set
`Z ∈ BaireOneMap.zeroSets X` is $B_1$-embedded if and only if it is $B_1^*$-embedded.

## Main declarations

- `Papers.arxiv_1811_07606.BaireOneMap.restrict`,
  `Papers.arxiv_1811_07606.BaireOneMap.restrictRingHom`,
  `Papers.arxiv_1811_07606.BaireOneMap.restrictBoundedSubring`: subspace restriction of Baire
  class one functions and bounded Baire class one functions.
- `Papers.arxiv_1811_07606.IsBaireOneEmbedded`,
  `Papers.arxiv_1811_07606.IsBoundedBaireOneEmbedded`: predicates characterizing $B_1$-embedded
  and $B_1^*$-embedded subsets of a topological space.
- `Papers.arxiv_1811_07606.IsBaireOneEmbedded.isBoundedBaireOneEmbedded`: every $B_1$-embedded
  subset is $B_1^*$-embedded.
- `Papers.arxiv_1811_07606.isBaireClassOne_of_tendstoUniformly`,
  `Papers.arxiv_1811_07606.BaireOneMap.ofTendstoUniformly`: closure of Baire class one functions
  under uniform convergence on an arbitrary topological space.
- `Papers.arxiv_1811_07606.isBoundedBaireOneEmbedded_iff_areBaireOneCompletelySeparated`:
  Urysohn-type extension characterization of $B_1^*$-embedding via complete separation by $B_1$.
- `Papers.arxiv_1811_07606`
  `.IsBaireOneEmbedded.areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint`: complete
  separation of any $B_1$-embedded subspace from every disjoint zero set in $Z(B_1(X))$.
- `Papers.arxiv_1811_07606.isBaireOneEmbedded_iff_of_isBoundedBaireOneEmbedded`: characterization
  of $B_1$-embedding among $B_1^*$-embedded subsets via separation from disjoint zero sets.
- `Papers.arxiv_1811_07606.isBaireOneEmbedded_iff_isBoundedBaireOneEmbedded_of_mem_zeroSets`:
  equivalence of $B_1$-embedding and $B_1^*$-embedding for zero sets in $Z(B_1(X))$.
- `Papers.arxiv_1811_07606.isBaireOneEmbedded_of_retract`,
  `Papers.arxiv_1811_07606.isBaireOneEmbedded_Icc_zero_one`,
  `Papers.arxiv_1811_07606.isBaireOneEmbedded_singleton_zero_real`: non-degenerate retract
  and zero-set witnesses on `ℝ`.

## Source correspondence

- `main.tex`, Section 5 ("$B_1$-embedded and $B_1^*$-embedded",
  lines 262–322):
  - Lines 264–267 (Definition 5.1): `BaireOneMap.restrict`, `BaireOneMap.restrictRingHom`,
    `BaireOneMap.restrictBoundedSubring`, `IsBaireOneEmbedded`, `IsBoundedBaireOneEmbedded`,
    `isBaireOneEmbedded_iff_surjective_restrictRingHom`,
    `isBoundedBaireOneEmbedded_iff_surjective_restrictBoundedSubring`,
    `isBoundedBaireOneEmbedded_iff_forall_mem_exists_unbounded`.
  - Lines 268–273 (Theorem 5.2, ):
    `IsBaireOneEmbedded.isBoundedBaireOneEmbedded`.
  - Lines 275–286 (Lemma 5.3, ): `isBaireClassOne_of_tendstoUniformly`,
    `BaireOneMap.ofTendstoUniformly`.
  - Lines 287–304 (Theorem 5.4, ):
    `isBoundedBaireOneEmbedded_iff_areBaireOneCompletelySeparated`,
    `isBoundedBaireOneEmbedded_iff_forall_subset_areBaireOneCompletelySeparated`.
  - Lines 305–311 (Theorem 5.5, ):
    `IsBaireOneEmbedded.areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint`.
  - Lines 312–319 (Theorem 5.6, ):
    `isBaireOneEmbedded_iff_of_isBoundedBaireOneEmbedded`.
  - Lines 320–322 (Corollary 5.7):
    `isBaireOneEmbedded_iff_isBoundedBaireOneEmbedded_of_mem_zeroSets`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_1811_07606

/-! ### Subspace Restriction of $B_1(X)$ and $B_1^*(X)$ -/

namespace BaireOneMap

section Restriction

variable {X : Type*} [TopologicalSpace X]

/-- Restriction of a Baire class one function `f : BaireOneMap X` to a subspace `Y : Set X`. -/
def restrict (Y : Set X) (f : BaireOneMap X) : BaireOneMap Y where
  toFun y := f y
  isBaireClassOne_toFun := by exact f.isBaireClassOne.comp_continuous continuous_subtype_val

/-- Unfolds `BaireOneMap.restrict` on the underlying function. -/
theorem restrict_def (Y : Set X) (f : BaireOneMap X) : ⇑(f.restrict Y) = ⇑f ∘ Subtype.val := rfl

@[simp, grind =]
theorem restrict_apply (Y : Set X) (f : BaireOneMap X) (y : Y) : f.restrict Y y = f y := rfl

@[simp] theorem restrict_zero (Y : Set X) : (0 : BaireOneMap X).restrict Y = 0 := rfl
@[simp] theorem restrict_one (Y : Set X) : (1 : BaireOneMap X).restrict Y = 1 := rfl
@[simp] theorem restrict_const (Y : Set X) (c : ℝ) : (const X c).restrict Y = const Y c := rfl
@[simp] theorem restrict_natCast (Y : Set X) (n : ℕ) : (n : BaireOneMap X).restrict Y = n := rfl
@[simp] theorem restrict_intCast (Y : Set X) (z : ℤ) : (z : BaireOneMap X).restrict Y = z := rfl
@[simp] theorem restrict_add (Y : Set X) (f g : BaireOneMap X) :
    (f + g).restrict Y = f.restrict Y + g.restrict Y := rfl
@[simp] theorem restrict_neg (Y : Set X) (f : BaireOneMap X) : (-f).restrict Y = -f.restrict Y :=
  rfl
@[simp] theorem restrict_sub (Y : Set X) (f g : BaireOneMap X) :
    (f - g).restrict Y = f.restrict Y - g.restrict Y := rfl
@[simp] theorem restrict_mul (Y : Set X) (f g : BaireOneMap X) :
    (f * g).restrict Y = f.restrict Y * g.restrict Y := rfl
@[simp] theorem restrict_abs (Y : Set X) (f : BaireOneMap X) : |f|.restrict Y = |f.restrict Y| :=
  rfl
@[simp] theorem restrict_sup (Y : Set X) (f g : BaireOneMap X) :
    (f ⊔ g).restrict Y = f.restrict Y ⊔ g.restrict Y := rfl
@[simp] theorem restrict_inf (Y : Set X) (f g : BaireOneMap X) :
    (f ⊓ g).restrict Y = f.restrict Y ⊓ g.restrict Y := rfl

variable (Y : Set X) in
/-- Ring homomorphism restricting `BaireOneMap X` to `BaireOneMap Y` for a subspace `Y : Set X`. -/
def restrictRingHom : BaireOneMap X →+* BaireOneMap Y where
  toFun := restrict Y
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Unfolds `BaireOneMap.restrictRingHom` on the underlying function. -/
theorem restrictRingHom_def (Y : Set X) : ⇑(restrictRingHom Y) = restrict Y := rfl

@[simp, grind =]
theorem restrictRingHom_apply (Y : Set X) (f : BaireOneMap X) :
    restrictRingHom Y f = f.restrict Y := rfl

/-- Restricting a bounded Baire class one function to `Y : Set X` preserves boundedness. -/
theorem restrict_mem_boundedSubring (Y : Set X) {f : BaireOneMap X} (hf : f ∈ boundedSubring X) :
    f.restrict Y ∈ boundedSubring Y := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun y ↦ hM y⟩

variable (Y : Set X) in
/-- Ring homomorphism restricting `BaireOneMap.boundedSubring X` to `BaireOneMap.boundedSubring Y`.
-/
def restrictBoundedSubring : boundedSubring X →+* boundedSubring Y where
  toFun f := ⟨(f : BaireOneMap X).restrict Y, restrict_mem_boundedSubring Y f.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Unfolds `BaireOneMap.restrictBoundedSubring` after coercion to `BaireOneMap Y`. -/
theorem restrictBoundedSubring_def (Y : Set X) (f : boundedSubring X) :
    (restrictBoundedSubring Y f : BaireOneMap Y) = (f : BaireOneMap X).restrict Y := rfl

@[simp, grind =]
theorem coe_restrictBoundedSubring_apply (Y : Set X) (f : boundedSubring X) :
    (restrictBoundedSubring Y f : BaireOneMap Y) = (f : BaireOneMap X).restrict Y := rfl

/-- The zero set of `f.restrict Y` is the preimage `Subtype.val ⁻¹' f.zeroSet`. -/
theorem zeroSet_restrict (Y : Set X) (f : BaireOneMap X) :
    (f.restrict Y).zeroSet = Subtype.val ⁻¹' f.zeroSet := rfl

/-- Preimages of zero sets in `BaireOneMap.zeroSets X` belong to `BaireOneMap.zeroSets Y`. -/
theorem preimage_mem_zeroSets_of_mem_zeroSets (Y : Set X) {Z : Set X} (hZ : Z ∈ zeroSets X) :
    (Subtype.val ⁻¹' Z : Set Y) ∈ zeroSets Y := by
  rcases hZ with ⟨f, rfl⟩
  exact ⟨f.restrict Y, zeroSet_restrict Y f⟩

end Restriction

end BaireOneMap

/-! ### Definitions of $B_1$-Embedding and $B_1^*$-Embedding -/

section Embeddings

variable {X : Type*} [TopologicalSpace X]

/-- A subset `Y` of a topological space `X` is **$B_1$-embedded** in `X` (`IsBaireOneEmbedded Y`)
if every `f : BaireOneMap Y` extends to some `g : BaireOneMap X` with `g.restrict Y = f`. -/
def IsBaireOneEmbedded (Y : Set X) : Prop :=
  ∀ f : BaireOneMap Y, ∃ g : BaireOneMap X, g.restrict Y = f

/-- Unfolds `IsBaireOneEmbedded`. -/
theorem isBaireOneEmbedded_def (Y : Set X) :
    IsBaireOneEmbedded Y = (∀ f : BaireOneMap Y, ∃ g : BaireOneMap X, g.restrict Y = f) := rfl

/-- `IsBaireOneEmbedded Y` holds if and only if `BaireOneMap.restrictRingHom Y` is surjective. -/
theorem isBaireOneEmbedded_iff_surjective_restrictRingHom {Y : Set X} :
    IsBaireOneEmbedded Y ↔ Function.Surjective (BaireOneMap.restrictRingHom Y) := Iff.rfl

/-- Pointwise extension characterization of `IsBaireOneEmbedded`. -/
theorem isBaireOneEmbedded_iff_forall_exists_eqOn {Y : Set X} :
    IsBaireOneEmbedded Y ↔ ∀ f : BaireOneMap Y, ∃ g : BaireOneMap X, ∀ y : Y, g y = f y := by
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h f
    exact ⟨g, fun y ↦ DFunLike.congr_fun hg y⟩
  · obtain ⟨g, hg⟩ := h f
    exact ⟨g, BaireOneMap.ext hg⟩

/-- A subset `Y` of a topological space `X` is **$B_1^*$-embedded** in `X`
(`IsBoundedBaireOneEmbedded Y`) if every `f ∈ BaireOneMap.boundedSubring Y` extends to some
`g ∈ BaireOneMap.boundedSubring X` with `g.restrict Y = f`. -/
def IsBoundedBaireOneEmbedded (Y : Set X) : Prop :=
  ∀ f ∈ BaireOneMap.boundedSubring Y, ∃ g ∈ BaireOneMap.boundedSubring X, g.restrict Y = f

/-- Unfolds `IsBoundedBaireOneEmbedded`. -/
theorem isBoundedBaireOneEmbedded_def (Y : Set X) :
    IsBoundedBaireOneEmbedded Y =
      (∀ f ∈ BaireOneMap.boundedSubring Y, ∃ g ∈ BaireOneMap.boundedSubring X, g.restrict Y = f) :=
  rfl

/-- `IsBoundedBaireOneEmbedded Y` holds if and only if `BaireOneMap.restrictBoundedSubring Y` is
surjective. -/
theorem isBoundedBaireOneEmbedded_iff_surjective_restrictBoundedSubring {Y : Set X} :
    IsBoundedBaireOneEmbedded Y ↔ Function.Surjective (BaireOneMap.restrictBoundedSubring Y) := by
  refine ⟨fun h ⟨f, hf⟩ ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨g, hg_mem, hg_eq⟩ := h f hf
    exact ⟨⟨g, hg_mem⟩, Subtype.ext hg_eq⟩
  · obtain ⟨⟨g, hg_mem⟩, hg_eq⟩ := h ⟨f, hf⟩
    exact ⟨g, hg_mem, congrArg Subtype.val hg_eq⟩

/-- Clamping helper: if `f ∈ BaireOneMap.boundedSubring Y` admits any extension
`g : BaireOneMap X` (`g.restrict Y = f`), then clamping `g` between `-n` and `n` produces an
extension in `BaireOneMap.boundedSubring X`. -/
private lemma exists_mem_boundedSubring_restrict_eq_of_restrict_eq {Y : Set X}
    {f : BaireOneMap Y} (hf : f ∈ BaireOneMap.boundedSubring Y) {g : BaireOneMap X}
    (hg : g.restrict Y = f) :
    ∃ h ∈ BaireOneMap.boundedSubring X, h.restrict Y = f := by
  obtain ⟨M, hM⟩ := BaireOneMap.mem_boundedSubring_iff.mp hf
  obtain ⟨n, hn⟩ := exists_nat_ge M
  let h : BaireOneMap X := (-(n : BaireOneMap X) ⊔ g) ⊓ (n : BaireOneMap X)
  have hh_mem : h ∈ BaireOneMap.boundedSubring X := by
    refine BaireOneMap.mem_boundedSubring_of_le
      ((BaireOneMap.boundedSubring X).neg_mem (natCast_mem (BaireOneMap.boundedSubring X) n))
      (natCast_mem (BaireOneMap.boundedSubring X) n) ?_ inf_le_right
    refine le_inf le_sup_left fun x ↦ ?_
    change -(n : ℝ) ≤ (n : ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨h, hh_mem, ?_⟩
  have hf_lo : -(n : BaireOneMap Y) ≤ f := fun y ↦ by
    change -(n : ℝ) ≤ f y
    exact (abs_le.mp ((hM y).trans hn)).1
  have hf_hi : f ≤ (n : BaireOneMap Y) := fun y ↦ (le_abs_self (f y)).trans ((hM y).trans hn)
  calc h.restrict Y
    _ = ((-(n : BaireOneMap X) ⊔ g) ⊓ (n : BaireOneMap X)).restrict Y := rfl
    _ = (-(n : BaireOneMap Y) ⊔ g.restrict Y) ⊓ (n : BaireOneMap Y) := by
        rw [BaireOneMap.restrict_inf, BaireOneMap.restrict_sup, BaireOneMap.restrict_neg,
          BaireOneMap.restrict_natCast]
    _ = (-(n : BaireOneMap Y) ⊔ f) ⊓ (n : BaireOneMap Y) := by rw [hg]
    _ = f ⊓ (n : BaireOneMap Y) := by rw [sup_eq_right.mpr hf_lo]
    _ = f := inf_eq_left.mpr hf_hi

/-- A subset `Y` of `X` is $B_1^*$-embedded if and only if every bounded Baire class one function on
`Y` extends to some (not necessarily bounded) element of `BaireOneMap X`. -/
theorem isBoundedBaireOneEmbedded_iff_forall_mem_exists_unbounded {Y : Set X} :
    IsBoundedBaireOneEmbedded Y ↔
      ∀ f ∈ BaireOneMap.boundedSubring Y, ∃ g : BaireOneMap X, g.restrict Y = f :=
  ⟨fun h f hf ↦ let ⟨g, _, hg⟩ := h f hf; ⟨g, hg⟩,
    fun h f hf ↦ let ⟨_, hg⟩ := h f hf; exists_mem_boundedSubring_restrict_eq_of_restrict_eq hf hg⟩

/-- **Theorem 5.2**: Every $B_1$-embedded subset of a topological space `X` is $B_1^*$-embedded,
proved by clamping an arbitrary Baire class one extension `g : BaireOneMap X` between `-n` and
`n`. -/
theorem IsBaireOneEmbedded.isBoundedBaireOneEmbedded {Y : Set X} (hY : IsBaireOneEmbedded Y) :
    IsBoundedBaireOneEmbedded Y :=
  isBoundedBaireOneEmbedded_iff_forall_mem_exists_unbounded.mpr fun f _ ↦ hY f

end Embeddings

/-! ### Uniform Limits of Baire Class One Functions -/

section UniformLimit

variable {X : Type*} [TopologicalSpace X]

/-- **Lemma 5.3**: The uniform limit `p : X → ℝ` of a sequence `f : ℕ → X → ℝ` of Baire class one
functions on an arbitrary topological space `X` is a Baire class one function, proved via the
telescoping Weierstrass $M$-test series $\sum_{k=0}^\infty (f_{n_{k+1}} - f_{n_k})$ dominated by
$\frac{3}{2} \cdot 2^{-k}$. -/
theorem isBaireClassOne_of_tendstoUniformly {f : ℕ → X → ℝ} {p : X → ℝ}
    (hf : ∀ n, IsBaireClassOne (f n)) (hu : TendstoUniformly f p atTop) :
    IsBaireClassOne p := by
  have hunif : ∀ k : ℕ, ∃ N : ℕ, ∀ x : X, |f N x - p x| < (2⁻¹ : ℝ) ^ (k + 1) := by
    intro k
    have hε_tend := Metric.tendstoUniformly_iff.mp hu ((2⁻¹ : ℝ) ^ (k + 1)) (by positivity)
    obtain ⟨N, hN⟩ := hε_tend.exists_forall_of_atTop
    refine ⟨N, fun x ↦ ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hN N le_rfl x
  choose n hn using hunif
  let d : ℕ → X → ℝ := fun k x ↦ f (n (k + 1)) x - f (n k) x
  let M : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k
  have hd_b1 (k : ℕ) : IsBaireClassOne (d k) := (hf (n (k + 1))).sub (hf (n k))
  have hM_sum : Summable M :=
    Summable.mul_left (3 / 2 : ℝ) (by simpa only [one_div] using summable_geometric_two)
  have hd_bound (k : ℕ) (x : X) : |d k x| ≤ M k := by
    have htri : |f (n (k + 1)) x - f (n k) x| ≤
        |f (n (k + 1)) x - p x| + |p x - f (n k) x| := abs_sub_le _ _ _
    have h1 : |f (n (k + 1)) x - p x| ≤ (2⁻¹ : ℝ) ^ (k + 2) := (hn (k + 1) x).le
    have h2 : |p x - f (n k) x| ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
      rw [abs_sub_comm]
      exact (hn k x).le
    have hpow2 : (2⁻¹ : ℝ) ^ (k + 2) = (2⁻¹ : ℝ) ^ k * (1 / 4 : ℝ) := by
      rw [pow_add]
      norm_num
    have hpow1 : (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k * (1 / 2 : ℝ) := by
      rw [pow_add]
      norm_num
    have hgeom_le : (2⁻¹ : ℝ) ^ (k + 2) + (2⁻¹ : ℝ) ^ (k + 1) ≤ M k := by
      dsimp only [M]
      rw [hpow2, hpow1]
      have hnonneg : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := pow_nonneg (by norm_num) k
      nlinarith
    exact htri.trans ((_root_.add_le_add h1 h2).trans hgeom_le)
  have htsum_b1 : IsBaireClassOne (fun x ↦ ∑' k, d k x) :=
    isBaireClassOne_tsum_of_abs_le hd_b1 hM_sum hd_bound
  have htsum_eq (x : X) : ∑' k, d k x = p x - f (n 0) x := by
    have hpart (N : ℕ) : ∑ k ∈ Finset.range N, d k x = f (n N) x - f (n 0) x :=
      Finset.sum_range_sub (fun k ↦ f (n k) x) N
    have hfn_tend : Tendsto (fun N ↦ f (n N) x) atTop (𝓝 (p x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow_tend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow_tend ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hN₀' : (2⁻¹ : ℝ) ^ (N + 1) < ε := by
        simpa only [Real.dist_eq, sub_zero,
          abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _)] using hN₀ N hN
      rw [Real.dist_eq]
      exact (hn N x).trans hN₀'
    have hpart_tend :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, d k x) atTop (𝓝 (p x - f (n 0) x)) := by
      simp_rw [hpart]
      exact hfn_tend.sub tendsto_const_nhds
    have hsum_x : Summable (fun k ↦ d k x) := summable_apply_of_abs_le hM_sum hd_bound x
    exact tendsto_nhds_unique hsum_x.hasSum.tendsto_sum_nat hpart_tend
  have hp_eq : p = fun x ↦ (∑' k, d k x) + f (n 0) x := by
    ext x
    rw [htsum_eq x]
    ring
  rw [hp_eq]
  exact htsum_b1.add (hf (n 0))

/-- Bundled `BaireOneMap X` constructor for the uniform limit of a sequence `f : ℕ → BaireOneMap X`.
-/
def BaireOneMap.ofTendstoUniformly (f : ℕ → BaireOneMap X) (p : X → ℝ)
    (hu : TendstoUniformly (fun n x ↦ f n x) p atTop) : BaireOneMap X where
  toFun := p
  isBaireClassOne_toFun := by
    exact isBaireClassOne_of_tendstoUniformly (fun n ↦ (f n).isBaireClassOne) hu

/-- Unfolds `BaireOneMap.ofTendstoUniformly` on the underlying function. -/
theorem BaireOneMap.ofTendstoUniformly_def (f : ℕ → BaireOneMap X) (p : X → ℝ)
    (hu : TendstoUniformly (fun n x ↦ f n x) p atTop) :
    ⇑(BaireOneMap.ofTendstoUniformly f p hu) = p := rfl

@[simp, grind =]
theorem BaireOneMap.ofTendstoUniformly_apply (f : ℕ → BaireOneMap X) (p : X → ℝ)
    (hu : TendstoUniformly (fun n x ↦ f n x) p atTop) (x : X) :
    BaireOneMap.ofTendstoUniformly f p hu x = p x := rfl

end UniformLimit

/-! ### Urysohn's Extension Theorem Analogue for $B_1^*$-Embedding -/

section UrysohnExtension

variable {X : Type*} [TopologicalSpace X]

/-- Single inductive step in the Urysohn geometric-series extension proof (Theorem 5.4): given
`0 < c` and `h : BaireOneMap Y` with `|h y| ≤ 3 * c` on `Y`, construct `g : BaireOneMap X`
bounded by `c` everywhere on `X` such that `|h y - g y| ≤ 2 * c` on `Y`. -/
private lemma exists_extension_step {Y : Set X}
    (hsep : ∀ P Q : Set Y, AreBaireOneCompletelySeparated P Q →
      AreBaireOneCompletelySeparated (Subtype.val '' P) (Subtype.val '' Q))
    {c : ℝ} (hc : 0 < c) {h : BaireOneMap Y} (hh : ∀ y : Y, |h y| ≤ 3 * c) :
    ∃ g : BaireOneMap X,
      (∀ x : X, |g x| ≤ c) ∧
      (∀ y : Y, |h y - g y| ≤ 2 * c) := by
  let A : Set Y := {y : Y | h y ≤ -c}
  let B : Set Y := {y : Y | c ≤ h y}
  have hA_mem : A ∈ BaireOneMap.zeroSets Y := BaireOneMap.setOf_le_mem_zeroSets h (-c)
  have hB_mem : B ∈ BaireOneMap.zeroSets Y := BaireOneMap.setOf_ge_mem_zeroSets h c
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun y hyA hyB ↦ by
    simp only [A, B, mem_ofPred_eq] at hyA hyB
    linarith
  have hAB_sep : AreBaireOneCompletelySeparated (Subtype.val '' A) (Subtype.val '' B) :=
    hsep A B (areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint hA_mem hB_mem hAB_disj)
  obtain ⟨φ, _, a, b, hab, hφA, hφB, hφIcc⟩ := hAB_sep
  have hba : 0 < b - a := sub_pos.mpr hab
  let g : BaireOneMap X :=
    BaireOneMap.const X (-c) + ((2 * c) / (b - a)) • (φ - BaireOneMap.const X a)
  have hg_apply (x : X) : g x = -c + ((2 * c) / (b - a)) * (φ x - a) := rfl
  have hg_bound (x : X) : |g x| ≤ c := by
    have h0 : 0 ≤ (φ x - a) / (b - a) := div_nonneg (sub_nonneg.mpr (hφIcc x).1) hba.le
    have h1 : (φ x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right (hφIcc x).2 a)
    have hrew : ((2 * c) / (b - a)) * (φ x - a) = (2 * c) * ((φ x - a) / (b - a)) := by ring
    rw [hg_apply, hrew]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hgA {y : Y} (hy : y ∈ A) : g y = -c := by
    rw [hg_apply, hφA y ⟨y, hy, rfl⟩, sub_self, mul_zero, add_zero]
  have hgB {y : Y} (hy : y ∈ B) : g y = c := by
    rw [hg_apply, hφB y ⟨y, hy, rfl⟩]
    have hcancel : ((2 * c) / (b - a)) * (b - a) = 2 * c := div_mul_cancel₀ _ hba.ne'
    linarith
  refine ⟨g, hg_bound, fun y ↦ ?_⟩
  rcases le_or_gt (h y) (-c) with hle_neg | hgt_neg
  · have hgy : g y = -c := hgA hle_neg
    have hhy_lo : -3 * c ≤ h y := by linarith [(abs_le.mp (hh y)).1]
    rw [hgy]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rcases le_or_gt c (h y) with hge_pos | hlt_pos
    · have hgy : g y = c := hgB hge_pos
      have hhy_hi : h y ≤ 3 * c := (abs_le.mp (hh y)).2
      rw [hgy]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hgy_abs : -c ≤ g y ∧ g y ≤ c := abs_le.mp (hg_bound y)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 5.4 (Urysohn's Extension Theorem Analogue)**: a subset `Y` of a topological space
`X` is $B_1^*$-embedded in `X` if and only if every pair of subsets `P, Q : Set Y` completely
separated in `Y` by $B_1(Y)$ is completely separated in `X` by $B_1(X)$. -/
theorem isBoundedBaireOneEmbedded_iff_areBaireOneCompletelySeparated {Y : Set X} :
    IsBoundedBaireOneEmbedded Y ↔
      ∀ P Q : Set Y,
        AreBaireOneCompletelySeparated P Q →
          AreBaireOneCompletelySeparated (Subtype.val '' P) (Subtype.val '' Q) := by
  refine ⟨fun hY P Q hsep ↦ ?_, fun hsep ↦ ?_⟩
  · obtain ⟨f, hf, hP, hQ, _⟩ := areBaireOneCompletelySeparated_iff_exists_zero_one.mp hsep
    obtain ⟨g, _, hg_eq⟩ := hY f hf
    refine areBaireOneCompletelySeparated_iff_exists_le_ge.mpr
      ⟨g, 0, 1, zero_lt_one, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hgy : g y = f y := DFunLike.congr_fun hg_eq y
      rw [hgy, hP y hy]
    · rintro _ ⟨y, hy, rfl⟩
      have hgy : g y = f y := DFunLike.congr_fun hg_eq y
      rw [hgy, hQ y hy]
  · rw [isBoundedBaireOneEmbedded_iff_forall_mem_exists_unbounded]
    intro f₀ hf₀
    obtain ⟨M, hM⟩ := BaireOneMap.mem_boundedSubring_iff.mp hf₀
    obtain ⟨m, hm⟩ := exists_nat_ge (max M 1)
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) ((le_max_right M 1).trans hm)
    let r : ℕ → ℝ := fun n ↦ ((m : ℝ) / 2) * ((2 : ℝ) / 3) ^ (n + 1)
    have hr_pos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
    have hr_rec (n : ℕ) : 3 * r (n + 1) = 2 * r n := by
      dsimp only [r]
      rw [pow_succ]
      ring
    have hf₀_bound (y : Y) : |f₀ y| ≤ 3 * r 0 := by
      have h3r0 : 3 * r 0 = (m : ℝ) := by dsimp only [r]; ring
      rw [h3r0]
      exact (hM y).trans ((le_max_left M 1).trans hm)
    let State (n : ℕ) : Type _ :=
      {p : BaireOneMap Y × BaireOneMap X //
        (∀ y : Y, |p.1 y| ≤ 3 * r n) ∧
        (∀ x : X, |p.2 x| ≤ r n) ∧
        (∀ y : Y, |p.1 y - p.2 y| ≤ 2 * r n)}
    have hstep0 : ∃ g₀ : BaireOneMap X,
        (∀ x : X, |g₀ x| ≤ r 0) ∧ (∀ y : Y, |f₀ y - g₀ y| ≤ 2 * r 0) :=
      exists_extension_step hsep (hr_pos 0) hf₀_bound
    let state : ∀ n : ℕ, State n :=
      Nat.rec
        ⟨(f₀, Classical.choose hstep0), hf₀_bound, (Classical.choose_spec hstep0).1,
          (Classical.choose_spec hstep0).2⟩
        fun n prev ↦
          let fn1 : BaireOneMap Y := prev.1.1 - prev.1.2.restrict Y
          have hfn1 : ∀ y : Y, |fn1 y| ≤ 3 * r (n + 1) := fun y ↦ by
            rw [hr_rec n]
            exact prev.2.2.2 y
          have hstep : ∃ gn1 : BaireOneMap X,
              (∀ x : X, |gn1 x| ≤ r (n + 1)) ∧ (∀ y : Y, |fn1 y - gn1 y| ≤ 2 * r (n + 1)) :=
            exists_extension_step hsep (hr_pos (n + 1)) hfn1
          ⟨(fn1, Classical.choose hstep), hfn1, (Classical.choose_spec hstep).1,
            (Classical.choose_spec hstep).2⟩
    let f_seq : ℕ → BaireOneMap Y := fun n ↦ (state n).1.1
    let g_seq : ℕ → BaireOneMap X := fun n ↦ (state n).1.2
    have hf_seq_zero : f_seq 0 = f₀ := rfl
    have hf_seq_succ (n : ℕ) : f_seq (n + 1) = f_seq n - (g_seq n).restrict Y := rfl
    have hr_sum : Summable r := by
      have heq : r = fun n ↦ (((m : ℝ) / 2) * ((2 : ℝ) / 3)) * ((2 : ℝ) / 3) ^ n := by
        ext n
        dsimp only [r]
        rw [pow_succ']
        ring
      rw [heq]
      exact Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    let g : BaireOneMap X := BaireOneMap.tsumOfBound g_seq hr_sum fun n x ↦ (state n).2.2.1 x
    refine ⟨g, BaireOneMap.ext fun y ↦ ?_⟩
    have hpart (N : ℕ) : ∑ k ∈ Finset.range N, g_seq k y = f₀ y - f_seq N y := by
      have hg_diff (k : ℕ) : g_seq k y = f_seq k y - f_seq (k + 1) y := by
        have hstep_y := DFunLike.congr_fun (hf_seq_succ k) y
        change f_seq (k + 1) y = f_seq k y - g_seq k y at hstep_y
        linarith
      simp_rw [hg_diff]
      rw [Finset.sum_range_sub' (fun k ↦ f_seq k y) N, hf_seq_zero]
    have hfn_tend : Tendsto (fun N ↦ f_seq N y) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N ↦ 3 * r N) (fun N ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · simpa only [Real.norm_eq_abs] using (state N).2.1 y
      · simpa only [mul_zero] using tendsto_const_nhds.mul hr_sum.tendsto_atTop_zero
    have hpart_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g_seq k y) atTop (𝓝 (f₀ y)) := by
      simp_rw [hpart]
      simpa only [sub_zero] using tendsto_const_nhds.sub hfn_tend
    have hsum_y : Summable (fun k ↦ g_seq k y) :=
      summable_apply_of_abs_le hr_sum (fun n x ↦ (state n).2.2.1 x) y
    rw [BaireOneMap.restrict_apply, BaireOneMap.tsumOfBound_apply]
    exact tendsto_nhds_unique hsum_y.hasSum.tendsto_sum_nat hpart_tend

/-- Ambient-subset formulation of Theorem 5.4: `IsBoundedBaireOneEmbedded Y` holds if and only if
every pair of subsets `A, B ⊆ Y` whose preimages in `Y` are completely separated by $B_1(Y)$ is
completely separated in `X` by $B_1(X)$. -/
theorem isBoundedBaireOneEmbedded_iff_forall_subset_areBaireOneCompletelySeparated {Y : Set X} :
    IsBoundedBaireOneEmbedded Y ↔
      ∀ A B : Set X, A ⊆ Y → B ⊆ Y →
        AreBaireOneCompletelySeparated (Subtype.val ⁻¹' A : Set Y) (Subtype.val ⁻¹' B : Set Y) →
          AreBaireOneCompletelySeparated A B := by
  rw [isBoundedBaireOneEmbedded_iff_areBaireOneCompletelySeparated]
  refine ⟨fun h A B hAY hBY hsep ↦ ?_, fun h P Q hsep ↦ ?_⟩
  · have hA_eq : Subtype.val '' (Subtype.val ⁻¹' A : Set Y) = A :=
      Set.image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hAY)
    have hB_eq : Subtype.val '' (Subtype.val ⁻¹' B : Set Y) = B :=
      Set.image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hBY)
    rw [← hA_eq, ← hB_eq]
    exact h _ _ hsep
  · have hP_pre : (Subtype.val ⁻¹' (Subtype.val '' P) : Set Y) = P :=
      Set.preimage_image_eq P Subtype.val_injective
    have hQ_pre : (Subtype.val ⁻¹' (Subtype.val '' Q) : Set Y) = Q :=
      Set.preimage_image_eq Q Subtype.val_injective
    exact h (Subtype.val '' P) (Subtype.val '' Q)
      (Subtype.coe_image_subset Y P) (Subtype.coe_image_subset Y Q)
      (by rwa [hP_pre, hQ_pre])

end UrysohnExtension

/-! ### Separation of $B_1$-Embedded Subspaces from Disjoint Zero Sets -/

section ZeroSetSeparation

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 5.5**: If `Y` is a $B_1$-embedded subspace of a topological space `X`, then `Y` is
completely separated in `X` by $B_1(X)$ from every zero set `Z ∈ BaireOneMap.zeroSets X` disjoint
from `Y`, witnessed by `|f| * g` where `Z = Z(f)` and `g` extends `(|f|.restrict Y)⁻¹`. -/
theorem IsBaireOneEmbedded.areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint
    {Y Z : Set X} (hY : IsBaireOneEmbedded Y) (hZ : Z ∈ BaireOneMap.zeroSets X)
    (hdisj : Disjoint Y Z) : AreBaireOneCompletelySeparated Y Z := by
  rcases hZ with ⟨f, rfl⟩
  have hpos (y : Y) : 0 < (|f|.restrict Y) y := by
    have hy_not_mem : (y : X) ∉ f.zeroSet := Set.disjoint_left.mp hdisj y.2
    exact abs_pos.mpr hy_not_mem
  obtain ⟨h, hh_apply, _, _⟩ :=
    BaireOneMap.exists_inv_of_forall_pos_or_forall_neg (Or.inl hpos)
  obtain ⟨g, hg_eq⟩ := hY h
  let φ : BaireOneMap X := |f| * g
  refine (areBaireOneCompletelySeparated_iff_exists_le_ge.mpr
    ⟨φ, 0, 1, zero_lt_one, ?_, ?_⟩).symm
  · intro x hx
    have hfx : f x = 0 := hx
    change |f x| * g x ≤ 0
    rw [hfx, abs_zero, zero_mul]
  · intro x hx
    let y : Y := ⟨x, hx⟩
    have hgy : g x = h y := DFunLike.congr_fun hg_eq y
    have hne : |f x| ≠ 0 := (hpos y).ne'
    change 1 ≤ |f x| * g x
    rw [hgy, hh_apply y, BaireOneMap.restrict_apply, BaireOneMap.abs_apply, mul_inv_cancel₀ hne]

/-- **Theorem 5.6**: A $B_1^*$-embedded subset `Y` of a topological space `X` is $B_1$-embedded in
`X` if and only if `Y` is completely separated in `X` by $B_1(X)$ from every disjoint zero set in
`BaireOneMap.zeroSets X`, proved via `Real.arctan` and `Real.tan`. -/
theorem isBaireOneEmbedded_iff_of_isBoundedBaireOneEmbedded {Y : Set X}
    (hY : IsBoundedBaireOneEmbedded Y) :
    IsBaireOneEmbedded Y ↔
      ∀ Z ∈ BaireOneMap.zeroSets X, Disjoint Y Z → AreBaireOneCompletelySeparated Y Z := by
  refine ⟨fun hY_emb Z hZ hdisj ↦
    hY_emb.areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint hZ hdisj, fun hsep f ↦ ?_⟩
  let atanC : C(ℝ, ℝ) := ⟨Real.arctan, Real.continuous_arctan⟩
  let f₁ : BaireOneMap Y := BaireOneMap.compContinuous atanC f
  have hf₁_lt (y : Y) : |f₁ y| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (f y), Real.arctan_lt_pi_div_two (f y)⟩
  have hf₁_bdd : f₁ ∈ BaireOneMap.boundedSubring Y :=
    ⟨Real.pi / 2, fun y ↦ (hf₁_lt y).le⟩
  obtain ⟨g, _, hg_eq⟩ := hY f₁ hf₁_bdd
  let Z : Set X := {x : X | Real.pi / 2 ≤ |g| x}
  have hZ_mem : Z ∈ BaireOneMap.zeroSets X := BaireOneMap.setOf_ge_mem_zeroSets |g| (Real.pi / 2)
  have hYZ_disj : Disjoint Y Z := Set.disjoint_left.mpr fun x hxY hxZ ↦ by
    let y : Y := ⟨x, hxY⟩
    have hgy : g x = f₁ y := DFunLike.congr_fun hg_eq y
    simp only [Z, mem_ofPred_eq, BaireOneMap.abs_apply, hgy] at hxZ
    linarith [hf₁_lt y]
  obtain ⟨h, _, hhZ, hhY, hhIcc⟩ :=
    areBaireOneCompletelySeparated_iff_exists_zero_one.mp (hsep Z hZ_mem hYZ_disj).symm
  let gh : BaireOneMap X := g * h
  have hgh_mem (x : X) : gh x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo, ← abs_lt]
    by_cases hxZ : x ∈ Z
    · rw [BaireOneMap.mul_apply, hhZ x hxZ, mul_zero, abs_zero]
      exact Real.pi_div_two_pos
    · have hgx_lt : |g x| < Real.pi / 2 := not_le.mp hxZ
      have hhx_abs : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hhIcc x).1], (hhIcc x).2⟩
      rw [BaireOneMap.mul_apply, abs_mul]
      calc |g x| * |h x|
        _ ≤ |g x| * 1 := mul_le_mul_of_nonneg_left hhx_abs (abs_nonneg _)
        _ = |g x| := mul_one _
        _ < Real.pi / 2 := hgx_lt
  let u : BaireOneMap X := BaireOneMap.compContinuousOnIoo Real.continuousOn_tan_Ioo gh hgh_mem
  refine ⟨u, BaireOneMap.ext fun y ↦ ?_⟩
  have hgy : g y = f₁ y := DFunLike.congr_fun hg_eq y
  have hhy : h y = 1 := hhY y y.2
  change Real.tan (g y * h y) = f y
  rw [hgy, hhy, mul_one]
  exact Real.tan_arctan (f y)

/-- **Corollary 5.7**: For any topological space `X`, a zero set `Z ∈ BaireOneMap.zeroSets X` is
$B_1$-embedded in `X` if and only if it is $B_1^*$-embedded in `X`. -/
theorem isBaireOneEmbedded_iff_isBoundedBaireOneEmbedded_of_mem_zeroSets {Z : Set X}
    (hZ : Z ∈ BaireOneMap.zeroSets X) :
    IsBaireOneEmbedded Z ↔ IsBoundedBaireOneEmbedded Z :=
  ⟨IsBaireOneEmbedded.isBoundedBaireOneEmbedded, fun hZ_bdd ↦
    (isBaireOneEmbedded_iff_of_isBoundedBaireOneEmbedded hZ_bdd).mpr fun _ hZ' hdisj ↦
      areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint hZ hZ' hdisj⟩

end ZeroSetSeparation

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Every continuous retract `Y` of a topological space `X` is $B_1$-embedded in `X`. -/
theorem isBaireOneEmbedded_of_retract {X : Type*} [TopologicalSpace X] {Y : Set X}
    (r : C(X, Y)) (hr : ∀ y : Y, r y = y) : IsBaireOneEmbedded Y := by
  intro f
  refine ⟨⟨fun x ↦ f (r x), f.isBaireClassOne.comp_continuous r.continuous⟩, ?_⟩
  ext y
  simp [hr y]

/-- The compact unit interval `Set.Icc (0 : ℝ) 1` is $B_1$-embedded in `ℝ`, witnessed by the
continuous clamping retraction `x ↦ max 0 (min 1 x)`. -/
theorem isBaireOneEmbedded_Icc_zero_one : IsBaireOneEmbedded (Set.Icc (0 : ℝ) 1) := by
  let r : C(ℝ, Set.Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _⟩
  refine isBaireOneEmbedded_of_retract r fun y ↦ Subtype.ext ?_
  change max (0 : ℝ) (min 1 (y : ℝ)) = y
  rw [min_eq_right y.2.2, max_eq_right y.2.1]

/-- The singleton `{(0 : ℝ)}` is $B_1$-embedded in `ℝ`, witnessed by the constant retraction. -/
theorem isBaireOneEmbedded_singleton_zero_real : IsBaireOneEmbedded ({(0 : ℝ)} : Set ℝ) := by
  let r : C(ℝ, ({(0 : ℝ)} : Set ℝ)) := ⟨fun _ ↦ ⟨0, Set.mem_singleton 0⟩, continuous_const⟩
  refine isBaireOneEmbedded_of_retract r fun y ↦ Subtype.ext ?_
  exact (Set.mem_singleton_iff.mp y.2).symm

/-- The unit interval `Set.Icc (0 : ℝ) 1` belongs to `BaireOneMap.zeroSets ℝ`, witnessed by the
continuous tent-outside function `x ↦ max 0 (-x) + max 0 (x - 1)`. -/
theorem icc_zero_one_mem_zeroSets_real : Set.Icc (0 : ℝ) 1 ∈ BaireOneMap.zeroSets ℝ := by
  let f : C(ℝ, ℝ) :=
    ⟨fun x ↦ max 0 (-x) + max 0 (x - 1),
      (continuous_const.max continuous_neg).add
        (continuous_const.max (continuous_id.sub continuous_const))⟩
  refine ⟨BaireOneMap.ofContinuousMap f, ?_⟩
  ext x
  simp only [BaireOneMap.mem_zeroSet_iff, BaireOneMap.ofContinuousMap_apply, Set.mem_Icc, f,
    ContinuousMap.coe_mk]
  have h1 : 0 ≤ max (0 : ℝ) (-x) := le_max_left 0 (-x)
  have h2 : 0 ≤ max (0 : ℝ) (x - 1) := le_max_left 0 (x - 1)
  refine ⟨fun hsum ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · have hm1 : max (0 : ℝ) (-x) = 0 := by linarith
    have hm2 : max (0 : ℝ) (x - 1) = 0 := by linarith
    have hneg : -x ≤ 0 := (le_max_right 0 (-x)).trans_eq hm1
    have hsub : x - 1 ≤ 0 := (le_max_right 0 (x - 1)).trans_eq hm2
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left (by linarith : -x ≤ 0), max_eq_left (by linarith : x - 1 ≤ 0), add_zero]

/-- Joint non-vacuity witness for Theorems 5.2, 5.4, 5.5, 5.6, and Corollary 5.7 on `ℝ`: the
non-trivial compact zero set `Y = Set.Icc (0 : ℝ) 1` is simultaneously $B_1$-embedded,
$B_1^*$-embedded, and in `BaireOneMap.zeroSets ℝ`, while `Z = {(2 : ℝ)}` is a disjoint zero set
in `BaireOneMap.zeroSets ℝ`. -/
theorem exists_joint_embedding_zeroSet_witness :
    ∃ (Y Z : Set ℝ),
      Y.Infinite ∧
      Y ∈ BaireOneMap.zeroSets ℝ ∧
      Z ∈ BaireOneMap.zeroSets ℝ ∧
      Disjoint Y Z ∧
      IsBaireOneEmbedded Y ∧
      IsBoundedBaireOneEmbedded Y := by
  refine ⟨Set.Icc (0 : ℝ) 1, {(2 : ℝ)}, Set.Icc_infinite zero_lt_one,
    icc_zero_one_mem_zeroSets_real, BaireOneMap.singleton_mem_zeroSets_real 2, ?_,
    isBaireOneEmbedded_Icc_zero_one, isBaireOneEmbedded_Icc_zero_one.isBoundedBaireOneEmbedded⟩
  refine Set.disjoint_left.mpr fun x hxY hxZ ↦ ?_
  rw [Set.mem_singleton_iff] at hxZ
  linarith [hxY.2]

end Witnesses

end Papers.arxiv_1811_07606
