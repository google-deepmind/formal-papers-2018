module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setup: Cayley Tree, Uncountable-Spin Potential, DLR Specifications, and Hammerstein Operator

Core definitions and foundational API for Golibjon Botirov and Benedikt Jahnel,
*Phase transitions for a model with uncountable spin space on the Cayley tree: the general case*
(`arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `oddRoot`: the real odd $(2n+1)$-th root $\sqrt[2n+1]{x}$ on $\mathbb{R}$, with algebraic,
  monotonicity, continuity, and bound API.
- `CayleyVertex`, `cayleyTree`, `rootVertex`, `sphereSet`, `diskFinset`, `successorsFinset`:
  the Cayley tree $\Gamma^k$ of order $k$ (degree $k+1$), $n$-spheres $W_n$, $n$-disks $V_n$,
  and direct-successor sets $S(x)$.
- `Spin`, `Config`, `spinPrior`, `volPrior`: local spin space $[0,1]$, infinite-volume
  configuration space $[0,1]^V$, Lebesgue spin prior $\lambda$, and finite-volume product prior
  $\lambda_\Lambda$.
- `criticalTheta`, `interactionPotential`, `hammersteinKernel`, `hammersteinOp`,
  `IsPositiveHammersteinFixedPoint`, `reducedOp`: critical threshold
  $\theta_{\rm c} = (2n+3)/(k(2n+1))$, nearest-neighbor interaction potential $\xi_{u,v}$,
  kernel $K(t, u)$, nonlinear Hammerstein integral operator $H_k$ on $C([0,1], \mathbb{R})$, and
  2-dimensional reduced operator $V_{k,n}$.
- `finiteVolGibbsMeasure`, `IsDiskDLRGibbsMeasure`, `IsTreeTranslationInvariant`,
  `IsTranslationInvariantSplittingGibbsMeasure`: finite-volume Gibbs specification
  $\gamma_\Lambda$ and translation-invariant splitting Gibbs measures on $\Gamma^k$.

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (1.1): `interactionPotential`, `criticalTheta`.
- Section 2, Eq. (2.1), Eq. (2.2): `CayleyVertex`, `cayleyTree`, `rootVertex`,
  `sphereSet`, `diskFinset`, `successorsFinset`, `Spin`, `Config`, `spinPrior`, `volPrior`,
  `finiteVolGibbsMeasure`, `IsDiskDLRGibbsMeasure`, `IsTreeTranslationInvariant`,
  `IsTranslationInvariantSplittingGibbsMeasure`.
- Eq. (2.3): `hammersteinKernel`, `hammersteinOp`, `IsPositiveHammersteinFixedPoint`.
- Eq. (3.1): `reducedOp`.
- See `README.md#formalization-notes` for the fixed-point classification note on
  Proposition 3.3 / Table 1.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

/-! ### 1. Odd Real Roots $\sqrt[2n+1]{x}$ -/

section OddRoot

/-- The real odd $(2n+1)$-th root $\sqrt[2n+1]{x}$ on $\mathbb{R}$, taking the nonnegative root
for $x \ge 0$ and $-(-x)^{1/(2n+1)}$ for $x < 0$. -/
@[expose] noncomputable def oddRoot (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((2 * (n : ℝ) + 1)⁻¹) else -((-x) ^ ((2 * (n : ℝ) + 1)⁻¹))

/-- Definitional unfolding of `oddRoot`. -/
theorem oddRoot_def (n : ℕ) (x : ℝ) :
    oddRoot n x =
      if 0 ≤ x then x ^ ((2 * (n : ℝ) + 1)⁻¹) else -((-x) ^ ((2 * (n : ℝ) + 1)⁻¹)) := rfl

/-- Evaluation of `oddRoot` on nonnegative inputs $x \ge 0$. -/
theorem oddRoot_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    oddRoot n x = x ^ ((2 * (n : ℝ) + 1)⁻¹) := by
  simp [oddRoot_def, hx]

/-- Evaluation of `oddRoot` on negative inputs $x < 0$. -/
theorem oddRoot_of_neg (n : ℕ) {x : ℝ} (hx : x < 0) :
    oddRoot n x = -((-x) ^ ((2 * (n : ℝ) + 1)⁻¹)) := by
  simp [oddRoot_def, not_le.mpr hx]

/-- `oddRoot n 0 = 0`. -/
@[simp, grind =] theorem oddRoot_zero (n : ℕ) : oddRoot n 0 = 0 := by
  have hne : ((2 * (n : ℝ) + 1)⁻¹) ≠ 0 := by positivity
  simp [oddRoot_def, Real.zero_rpow hne]

/-- `oddRoot n 1 = 1`. -/
@[simp, grind =] theorem oddRoot_one (n : ℕ) : oddRoot n 1 = 1 := by
  simp [oddRoot_def]

/-- Odd symmetry $\sqrt[2n+1]{-x} = -\sqrt[2n+1]{x}$ for all $x \in \mathbb{R}$. -/
@[simp, grind =] theorem oddRoot_neg (n : ℕ) (x : ℝ) : oddRoot n (-x) = -oddRoot n x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 ≤ -x := by linarith
    rw [oddRoot_of_nonneg n hpos, oddRoot_of_neg n hx, neg_neg]
  · simp
  · have hneg : -x < 0 := by linarith
    rw [oddRoot_of_neg n hneg, oddRoot_of_nonneg n hx.le, neg_neg]

/-- Raising $\sqrt[2n+1]{x}$ to the $(2n+1)$-th power recovers $x$ for every $x \in \mathbb{R}$. -/
@[simp, grind =] theorem oddRoot_pow (n : ℕ) (x : ℝ) : (oddRoot n x) ^ (2 * n + 1) = x := by
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := hpos.ne'
  have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rcases le_or_gt 0 x with hx | hx
  · rw [oddRoot_of_nonneg n hx, ← Real.rpow_natCast, ← Real.rpow_mul hx, hcast,
      inv_mul_cancel₀ hne, Real.rpow_one]
  · have hnegx : 0 ≤ -x := by linarith
    rw [oddRoot_of_neg n hx, Odd.neg_pow ⟨n, rfl⟩, ← Real.rpow_natCast, ← Real.rpow_mul hnegx,
      hcast, inv_mul_cancel₀ hne, Real.rpow_one, neg_neg]

/-- Taking the odd $(2n+1)$-th root of $x^{2n+1}$ recovers $x$. -/
@[simp, grind =] theorem pow_oddRoot (n : ℕ) (x : ℝ) : oddRoot n (x ^ (2 * n + 1)) = x := by
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  exact hodd.strictMono_pow.injective (oddRoot_pow n (x ^ (2 * n + 1)))

/-- Strict monotonicity of $x \mapsto \sqrt[2n+1]{x}$ on $\mathbb{R}$. -/
theorem strictMono_oddRoot (n : ℕ) : StrictMono (oddRoot n) := by
  intro a b hab
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  by_contra hle
  push Not at hle
  have hpow := hodd.strictMono_pow.monotone hle
  rw [oddRoot_pow, oddRoot_pow] at hpow
  linarith

/-- Nonnegativity characterization `0 ≤ oddRoot n x ↔ 0 ≤ x`. -/
@[simp, grind =] theorem oddRoot_nonneg_iff (n : ℕ) (x : ℝ) : 0 ≤ oddRoot n x ↔ 0 ≤ x := by
  conv_lhs => rw [← oddRoot_zero n]
  exact (strictMono_oddRoot n).le_iff_le

/-- Positivity characterization `0 < oddRoot n x ↔ 0 < x`. -/
@[simp, grind =] theorem oddRoot_pos_iff (n : ℕ) (x : ℝ) : 0 < oddRoot n x ↔ 0 < x := by
  conv_lhs => rw [← oddRoot_zero n]
  exact (strictMono_oddRoot n).lt_iff_lt

/-- Multiplicativity $\sqrt[2n+1]{xy} = \sqrt[2n+1]{x}\sqrt[2n+1]{y}$ on $\mathbb{R}$. -/
theorem oddRoot_mul (n : ℕ) (x y : ℝ) : oddRoot n (x * y) = oddRoot n x * oddRoot n y := by
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  apply hodd.strictMono_pow.injective
  dsimp only
  rw [oddRoot_pow, mul_pow, oddRoot_pow, oddRoot_pow]

/-- Absolute value of $\sqrt[2n+1]{x}$ equals $|x|^{1/(2n+1)}$. -/
theorem abs_oddRoot (n : ℕ) (x : ℝ) : |oddRoot n x| = |x| ^ ((2 * (n : ℝ) + 1)⁻¹) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg ((oddRoot_nonneg_iff n x).mpr hx), abs_of_nonneg hx, oddRoot_of_nonneg n hx]
  · have hneg : oddRoot n x < 0 := by
      rw [← oddRoot_zero n]; exact strictMono_oddRoot n hx
    rw [abs_of_neg hneg, abs_of_neg hx, oddRoot_of_neg n hx, neg_neg]

/-- If $|x| \le M$, then $|\sqrt[2n+1]{x}| \le M^{1/(2n+1)}$. -/
theorem abs_oddRoot_le (n : ℕ) {x M : ℝ} (hx : |x| ≤ M) :
    |oddRoot n x| ≤ M ^ ((2 * (n : ℝ) + 1)⁻¹) := by
  rw [abs_oddRoot]
  exact Real.rpow_le_rpow (abs_nonneg x) hx (by positivity)

/-- Continuity of $x \mapsto \sqrt[2n+1]{x}$ on $\mathbb{R}$. -/
theorem continuous_oddRoot (n : ℕ) : Continuous (oddRoot n) := by
  have h1 : Continuous fun y : ℝ ↦ y ^ ((2 * (n : ℝ) + 1)⁻¹) :=
    Real.continuous_rpow_const (by positivity)
  have h2 : Continuous fun y : ℝ ↦ -((-y) ^ ((2 * (n : ℝ) + 1)⁻¹)) :=
    (h1.comp continuous_neg).neg
  have h_eq : oddRoot n = fun y ↦ if 0 ≤ y then y ^ ((2 * (n : ℝ) + 1)⁻¹)
      else -((-y) ^ ((2 * (n : ℝ) + 1)⁻¹)) := rfl
  rw [h_eq]
  refine Continuous.if (fun y hy ↦ ?_) h1 h2
  change y ∈ frontier (Set.Ici 0) at hy
  rw [frontier_Ici] at hy
  subst hy
  have hne : ((2 * (n : ℝ) + 1)⁻¹) ≠ 0 := by positivity
  simp [Real.zero_rpow hne]

end OddRoot

/-! ### 2. Cayley Tree $\Gamma^k$, Spheres $W_n$, Disks $V_n$, and Successors $S(x)$ -/

section CayleyTreeSetup

/-- Vertex type of the Cayley tree $\Gamma^k$ of order $k$ (where every vertex has degree $k+1$),
realized canonically via `Group.InvolutionFreeProduct (Fin (k + 1))`. -/
abbrev CayleyVertex (k : ℕ) : Type := Group.InvolutionFreeProduct (Fin (k + 1))

/-- The Cayley tree $\Gamma^k$ of order $k$ (regular tree of degree $k+1$). -/
@[expose] def cayleyTree (k : ℕ) : SimpleGraph (CayleyVertex k) :=
  SimpleGraph.involutionCayleyTree (Fin (k + 1))

/-- Definitional unfolding of `cayleyTree`. -/
theorem cayleyTree_def (k : ℕ) :
    cayleyTree k = SimpleGraph.involutionCayleyTree (Fin (k + 1)) := rfl

/-- $\Gamma^k$ is locally finite. -/
noncomputable instance instLocallyFiniteCayleyTree (k : ℕ) : (cayleyTree k).LocallyFinite :=
  SimpleGraph.instLocallyFiniteInvolutionCayleyTree

/-- $\Gamma^k$ is an acyclic connected combinatorial tree. -/
theorem isTree_cayleyTree (k : ℕ) : (cayleyTree k).IsTree :=
  SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))

/-- Every vertex in $\Gamma^k$ has degree $k + 1$. -/
theorem degree_cayleyTree (k : ℕ) (x : CayleyVertex k) : (cayleyTree k).degree x = k + 1 := by
  simpa [cayleyTree_def] using SimpleGraph.degree_involutionCayleyTree (α := Fin (k + 1)) x

/-- The designated root vertex $x^0 \in V$ of $\Gamma^k$. -/
@[expose] def rootVertex (k : ℕ) : CayleyVertex k := 1

/-- Definitional unfolding of `rootVertex`. -/
theorem rootVertex_def (k : ℕ) : rootVertex k = (1 : CayleyVertex k) := rfl

/-- Graph distance from the root $x^0$ in $\Gamma^k$ equals group word length. -/
theorem dist_rootVertex_eq_wordLen (k : ℕ) (x : CayleyVertex k) :
    (cayleyTree k).dist (rootVertex k) x = Monoid.CoprodI.wordLen x := by
  simpa [cayleyTree_def, rootVertex_def] using
    SimpleGraph.dist_involutionCayleyTree_eq_wordLen (α := Fin (k + 1)) 1 x

/-- The $n$-sphere $W_n = \{x \in V \mid d(x, x^0) = n\}$ in $\Gamma^k$. -/
def sphereSet (k n : ℕ) : Set (CayleyVertex k) :=
  {x | (cayleyTree k).dist (rootVertex k) x = n}

/-- Characterization of membership in $W_n$. -/
@[simp, grind =] theorem mem_sphereSet_iff (k n : ℕ) (x : CayleyVertex k) :
    x ∈ sphereSet k n ↔ (cayleyTree k).dist (rootVertex k) x = n := Iff.rfl

/-- Auxiliary enumeration of vertices at word length $\le n$ via generator lists of length $\le n$.
-/
private noncomputable def wordsLeList (k : ℕ) : ℕ → List (CayleyVertex k)
  | 0 => [1]
  | n + 1 =>
    wordsLeList k n ++
      (wordsLeList k n).flatMap fun u ↦
        (List.finRange (k + 1)).map fun i ↦ u * Group.involutionGen i

private lemma mem_wordsLeList_of_wordLen_le (k : ℕ) :
    ∀ (n : ℕ) (x : CayleyVertex k), Monoid.CoprodI.wordLen x ≤ n → x ∈ wordsLeList k n
  | 0, x, hx => by
    have hx0 : Monoid.CoprodI.wordLen x = 0 := Nat.eq_zero_of_le_zero hx
    have hnil : (Monoid.CoprodI.toWord x).toList = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [Monoid.CoprodI.wordLen_def] using hx0)
    have hw : Monoid.CoprodI.toWord x = Monoid.CoprodI.Word.empty := by
      ext i
      simp [hnil]
    have hx1 : x = 1 := by
      calc x = (Monoid.CoprodI.toWord x).prod := (Monoid.CoprodI.prod_toWord x).symm
        _ = Monoid.CoprodI.Word.empty.prod := by rw [hw]
        _ = 1 := Monoid.CoprodI.Word.prod_empty
    simp [wordsLeList, hx1]
  | n + 1, x, hx => by
    rcases eq_or_ne x 1 with rfl | hx1
    · simp only [wordsLeList, List.mem_append]
      exact Or.inl (mem_wordsLeList_of_wordLen_le k n 1 (by simp))
    · obtain ⟨v, ⟨hadj, hvlt⟩, _⟩ :=
        SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one (α := Fin (k + 1)) hx1
      obtain ⟨i, hxv⟩ := SimpleGraph.involutionCayleyTree_adj.mp hadj.symm
      have hvlen : Monoid.CoprodI.wordLen v ≤ n := by omega
      simp only [wordsLeList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨v, mem_wordsLeList_of_wordLen_le k n v hvlen, i, List.mem_finRange i, hxv.symm⟩

/-- The finite $n$-disk $V_n = \bigcup_{i=0}^n W_i = \{x \in V \mid d(x, x^0) \le n\}$ in
$\Gamma^k$. -/
noncomputable def diskFinset (k n : ℕ) : Finset (CayleyVertex k) := by
  classical
  exact (wordsLeList k n).toFinset.filter fun x ↦ (cayleyTree k).dist (rootVertex k) x ≤ n

/-- Membership characterization for the $n$-disk $V_n$: $x \in V_n \iff d(x^0, x) \le n$. -/
@[simp, grind =] theorem mem_diskFinset_iff (k n : ℕ) (x : CayleyVertex k) :
    x ∈ diskFinset k n ↔ (cayleyTree k).dist (rootVertex k) x ≤ n := by
  classical
  simp only [diskFinset, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro hdist
  rw [dist_rootVertex_eq_wordLen] at hdist
  exact mem_wordsLeList_of_wordLen_le k n x hdist

/-- $V_0 = \{x^0\}$. -/
@[simp] theorem diskFinset_zero (k : ℕ) : diskFinset k 0 = {rootVertex k} := by
  ext x
  simp only [mem_diskFinset_iff, Finset.mem_singleton, Nat.le_zero]
  rw [(isTree_cayleyTree k).connected.dist_eq_zero_iff, eq_comm]

/-- Nestedness $V_m \subseteq V_n$ for $m \le n$. -/
theorem diskFinset_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) : diskFinset k m ⊆ diskFinset k n := by
  intro x hx
  rw [mem_diskFinset_iff] at hx ⊢
  omega

/-- Direct successors $S(x) = \{y \in V \mid x \sim y \text{ and } d(x^0, y) = d(x^0, x) + 1\}$
of a vertex $x \in V$. -/
noncomputable def successorsFinset (k : ℕ) (x : CayleyVertex k) : Finset (CayleyVertex k) := by
  classical
  exact (cayleyTree k).neighborFinset x |>.filter fun y ↦
    (cayleyTree k).dist (rootVertex k) y = (cayleyTree k).dist (rootVertex k) x + 1

/-- Membership characterization for $S(x)$. -/
@[simp, grind =] theorem mem_successorsFinset_iff (k : ℕ) (x y : CayleyVertex k) :
    y ∈ successorsFinset k x ↔
      (cayleyTree k).Adj x y ∧
        (cayleyTree k).dist (rootVertex k) y = (cayleyTree k).dist (rootVertex k) x + 1 := by
  classical
  simp [successorsFinset]

/-- At the root $x^0$, all $k + 1$ neighbors are direct successors: $|S(x^0)| = k + 1$. -/
theorem card_successorsFinset_root (k : ℕ) :
    (successorsFinset k (rootVertex k)).card = k + 1 := by
  classical
  have heq : successorsFinset k (rootVertex k) = (cayleyTree k).neighborFinset (rootVertex k) := by
    ext y
    rw [mem_successorsFinset_iff, mem_neighborFinset, and_iff_left_iff_imp]
    intro hadj
    rw [SimpleGraph.dist_self, zero_add]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  rw [heq, card_neighborFinset_eq_degree, degree_cayleyTree]

/-- Every non-root vertex $x \neq x^0$ has exactly $k$ direct successors: $|S(x)| = k$. -/
theorem card_successorsFinset_of_ne_root (k : ℕ) {x : CayleyVertex k} (hx : x ≠ rootVertex k) :
    (successorsFinset k x).card = k := by
  classical
  obtain ⟨p, ⟨hadj_p, hp_lt⟩, hp_uniq⟩ :=
    SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one (α := Fin (k + 1)) hx
  have h_union :
      insert p (successorsFinset k x) = (cayleyTree k).neighborFinset x := by
    ext y
    simp only [Finset.mem_insert, mem_successorsFinset_iff, mem_neighborFinset]
    constructor
    · rintro (rfl | ⟨hadj, _⟩)
      · exact hadj_p
      · exact hadj
    · intro hadj
      rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hadj with
        hup | hdown
      · right
        refine ⟨hadj, ?_⟩
        rw [dist_rootVertex_eq_wordLen, dist_rootVertex_eq_wordLen]
        exact hup
      · left
        have hlt : Monoid.CoprodI.wordLen y < Monoid.CoprodI.wordLen x := by omega
        exact hp_uniq y ⟨hadj, hlt⟩
  have hp_not_mem : p ∉ successorsFinset k x := by
    rw [mem_successorsFinset_iff, dist_rootVertex_eq_wordLen, dist_rootVertex_eq_wordLen]
    omega
  have hcard := congrArg Finset.card h_union
  rw [Finset.card_insert_of_notMem hp_not_mem, card_neighborFinset_eq_degree, degree_cayleyTree]
    at hcard
  omega

/-- $V_{m+1}$ decomposes as the disjoint union of $V_m$ and the disjoint family
$\bigsqcup_{x \in W_m} S(x)$. -/
theorem diskFinset_succ_eq_union (k m : ℕ) :
    diskFinset k (m + 1) =
      diskFinset k m ∪
        ((diskFinset k m).filter fun x ↦ (cayleyTree k).dist (rootVertex k) x = m).biUnion
          (successorsFinset k) := by
  ext y
  simp only [mem_diskFinset_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    mem_successorsFinset_iff]
  constructor
  · intro hy
    rcases Nat.of_le_succ hy with hle | heq
    · exact Or.inl hle
    · right
      have hy_ne : y ≠ rootVertex k := by
        intro h0
        rw [h0, SimpleGraph.dist_self] at heq
        omega
      obtain ⟨x, ⟨hadj_yx, hx_lt⟩, _⟩ :=
        SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one (α := Fin (k + 1)) hy_ne
      rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hx_lt
      rcases SimpleGraph.adj_involutionCayleyTree_wordLen_cases (α := Fin (k + 1)) hadj_yx with
        hup | hdown
      · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hup
        omega
      · rw [← dist_rootVertex_eq_wordLen, ← dist_rootVertex_eq_wordLen] at hdown
        have hxm : (cayleyTree k).dist (rootVertex k) x = m := by omega
        exact ⟨x, ⟨by omega, hxm⟩, hadj_yx.symm, by omega⟩
  · rintro (hle | ⟨x, ⟨_, hxm⟩, _, hyd⟩)
    · omega
    · omega

/-- Distinct vertices in $W_m$ have disjoint successor sets $S(x)$. -/
theorem disjoint_successorsFinset_of_mem_sphere (k m : ℕ) {x₁ x₂ : CayleyVertex k}
    (hx₁ : (cayleyTree k).dist (rootVertex k) x₁ = m)
    (hx₂ : (cayleyTree k).dist (rootVertex k) x₂ = m)
    (hne : x₁ ≠ x₂) : Disjoint (successorsFinset k x₁) (successorsFinset k x₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_successorsFinset_iff, dist_rootVertex_eq_wordLen, dist_rootVertex_eq_wordLen] at hy₁ hy₂
  rw [dist_rootVertex_eq_wordLen] at hx₁ hx₂
  have hy_ne : y ≠ rootVertex k := by
    intro h0
    rw [h0, rootVertex_def, Monoid.CoprodI.wordLen_one] at hy₁
    omega
  obtain ⟨_, _, hp_uniq⟩ :=
    SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one (α := Fin (k + 1)) hy_ne
  have h1 := hp_uniq x₁ ⟨hy₁.1.symm, by omega⟩
  have h2 := hp_uniq x₂ ⟨hy₂.1.symm, by omega⟩
  exact hne (h1.trans h2.symm)

/-- $V_m$ is disjoint from $\bigsqcup_{x \in W_m} S(x)$. -/
theorem disjoint_diskFinset_successors (k m : ℕ) :
    Disjoint (diskFinset k m)
      (((diskFinset k m).filter fun x ↦ (cayleyTree k).dist (rootVertex k) x = m).biUnion
        (successorsFinset k)) := by
  rw [Finset.disjoint_left]
  intro y hym hys
  rw [mem_diskFinset_iff] at hym
  rw [Finset.mem_biUnion] at hys
  obtain ⟨x, hx, hyx⟩ := hys
  rw [Finset.mem_filter] at hx
  rw [mem_successorsFinset_iff] at hyx
  omega

end CayleyTreeSetup

/-! ### 3. Uncountable Spin Space $[0,1]$, Configurations, and Prior Measures -/

section SpinSetup

/-- Local uncountable spin space $[0, 1] \subset \mathbb{R}$. -/
abbrev Spin : Type := Set.Icc (0 : ℝ) 1

/-- Infinite-volume configuration space $\Omega = [0, 1]^V$ on $\Gamma^k$. -/
abbrev Config (k : ℕ) : Type := CayleyVertex k → Spin

/-- The Lebesgue a priori probability measure $\lambda$ on the local state space $[0, 1]$. -/
@[expose] noncomputable def spinPrior : Measure Spin :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `spinPrior`. -/
theorem spinPrior_def : spinPrior = Measure.comap Subtype.val volume := rfl

/-- `spinPrior` is a probability measure on $[0, 1]$. -/
instance instIsProbabilityMeasureSpinPrior : IsProbabilityMeasure spinPrior where
  measure_univ := by
    have hemb : MeasurableEmbedding (Subtype.val : Spin → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [spinPrior_def, hemb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num

/-- Bridge between integration over `Spin = Set.Icc (0 : ℝ) 1` against `spinPrior` and the
interval integral $\int_0^1 f(u)\, du$. -/
theorem integral_spinPrior_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ u : Spin, f u.1 ∂spinPrior = ∫ u in (0 : ℝ)..1, f u := by
  rw [spinPrior_def, MeasureTheory.integral_subtype_comap measurableSet_Icc f,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Finite-volume product a priori measure $\lambda_\Lambda = \bigotimes_{x \in \Lambda} \lambda$
on $[0, 1]^\Lambda$. -/
@[expose] noncomputable def volPrior (k : ℕ) (Λ : Finset (CayleyVertex k)) : Measure (Λ → Spin) :=
  Measure.pi fun _ : Λ ↦ spinPrior

/-- Definitional unfolding of `volPrior`. -/
theorem volPrior_def (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    volPrior k Λ = Measure.pi fun _ : Λ ↦ spinPrior := rfl

/-- `volPrior k Λ` is a probability measure on $[0, 1]^\Lambda$. -/
instance instIsProbabilityMeasureVolPrior (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    IsProbabilityMeasure (volPrior k Λ) := by
  rw [volPrior_def]
  infer_instance

end SpinSetup

/-! ### 4. Model Potential $\xi_{u,v}$, Hammerstein Operator $H_k$, and 2D Operator $V_{k,n}$ -/

section ModelDefinitions

/-- The critical parameter threshold $\theta_{\rm c} = \frac{2n + 3}{k(2n + 1)}$. -/
@[expose] noncomputable def criticalTheta (k n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 3) / ((k : ℝ) * (2 * (n : ℝ) + 1))

/-- Definitional unfolding of `criticalTheta`. -/
theorem criticalTheta_def (k n : ℕ) :
    criticalTheta k n = (2 * (n : ℝ) + 3) / ((k : ℝ) * (2 * (n : ℝ) + 1)) := rfl

/-- Positivity of $\theta_{\rm c}$ for $k \ge 1$. -/
theorem criticalTheta_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < criticalTheta k n := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [criticalTheta_def]
  positivity

/-- For $k \ge 3$ and any $n \ge 0$, $\theta_{\rm c} \le 1$. -/
theorem criticalTheta_le_one_of_three_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    criticalTheta k n ≤ 1 := by
  have hden : 0 < (k : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  rw [criticalTheta_def, div_le_one hden]
  have hnat : 2 * n + 3 ≤ k * (2 * n + 1) := by
    have : 3 * (2 * n + 1) ≤ k * (2 * n + 1) := Nat.mul_le_mul_right _ hk
    omega
  exact_mod_cast hnat

/-- For $k \ge 4$ and any $n \ge 0$, $\theta_{\rm c} < 1$. -/
theorem criticalTheta_lt_one_of_four_le {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    criticalTheta k n < 1 := by
  have hden : 0 < (k : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  rw [criticalTheta_def, div_lt_one hden]
  have hnat : 2 * n + 3 < k * (2 * n + 1) := by
    have : 4 * (2 * n + 1) ≤ k * (2 * n + 1) := Nat.mul_le_mul_right _ hk
    omega
  exact_mod_cast hnat

/-- For $k \ge 2$ and $n \ge 1$, $\theta_{\rm c} < 1$. -/
theorem criticalTheta_lt_one_of_one_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    criticalTheta k n < 1 := by
  have hden : 0 < (k : ℝ) * (2 * (n : ℝ) + 1) := by positivity
  rw [criticalTheta_def, div_lt_one hden]
  have hnat : 2 * n + 3 < k * (2 * n + 1) := by
    have : 2 * (2 * n + 1) ≤ k * (2 * n + 1) := Nat.mul_le_mul_right _ hk
    omega
  exact_mod_cast hnat

/-- The integral kernel $K(t, u) = 1 + \theta \sqrt[2n+1]{4(t - \tfrac{1}{2})(u - \tfrac{1}{2})}$
on $\mathbb{R} \times \mathbb{R}$ (which equals $\exp(\xi_{t,u})$ at inverse temperature
$\beta = 1$). -/
@[expose] noncomputable def hammersteinKernel (n : ℕ) (θ t u : ℝ) : ℝ :=
  1 + θ * oddRoot n (4 * (t - 1 / 2) * (u - 1 / 2))

/-- Definitional unfolding of `hammersteinKernel`. -/
theorem hammersteinKernel_def (n : ℕ) (θ t u : ℝ) :
    hammersteinKernel n θ t u = 1 + θ * oddRoot n (4 * (t - 1 / 2) * (u - 1 / 2)) := rfl

/-- Symmetry $K(t, u) = K(u, t)$. -/
theorem hammersteinKernel_symm (n : ℕ) (θ t u : ℝ) :
    hammersteinKernel n θ t u = hammersteinKernel n θ u t := by
  simp only [hammersteinKernel_def]
  ring_nf

/-- For $t, u \in [0, 1]$ and $\theta \ge 0$, the kernel satisfies
$1 - \theta \le K(t, u) \le 1 + \theta$. -/
theorem hammersteinKernel_bounds (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - θ ≤ hammersteinKernel n θ t u ∧ hammersteinKernel n θ t u ≤ 1 + θ := by
  have ht' : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu' : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hprod : |4 * (t - 1 / 2) * (u - 1 / 2)| ≤ 1 := by
    calc |4 * (t - 1 / 2) * (u - 1 / 2)|
      _ = 4 * |t - 1 / 2| * |u - 1 / 2| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * (1 / 2) * (1 / 2) := by gcongr
      _ = 1 := by norm_num
  have hroot : |oddRoot n (4 * (t - 1 / 2) * (u - 1 / 2))| ≤ 1 := by
    simpa using abs_oddRoot_le n hprod
  have habs := abs_le.mp hroot
  rw [hammersteinKernel_def]
  constructor <;> nlinarith

/-- Strict positivity $0 < K(t, u)$ for $t, u \in [0, 1]$ and $0 \le \theta < 1$. -/
theorem hammersteinKernel_pos (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < hammersteinKernel n θ t u := by
  linarith [(hammersteinKernel_bounds n hθ0 ht hu).1]

/-- Nearest-neighbor interaction potential
$\xi_{u,v} = \log(1 + \theta \sqrt[2n+1]{4(u - \tfrac{1}{2})(v - \tfrac{1}{2})})$
for $u, v \in [0, 1]$. -/
@[expose] noncomputable def interactionPotential (n : ℕ) (θ : ℝ) (u v : Spin) : ℝ :=
  Real.log (hammersteinKernel n θ u.1 v.1)

/-- Definitional unfolding of `interactionPotential`. -/
theorem interactionPotential_def (n : ℕ) (θ : ℝ) (u v : Spin) :
    interactionPotential n θ u v =
      Real.log (1 + θ * oddRoot n (4 * ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2))) := rfl

/-- At inverse temperature $\beta = 1$, $\exp(\xi_{u,v}) = K(u, v)$ for $0 \le \theta < 1$. -/
@[simp] theorem exp_interactionPotential (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (u v : Spin) :
    Real.exp (interactionPotential n θ u v) = hammersteinKernel n θ u.1 v.1 :=
  Real.exp_log (hammersteinKernel_pos n hθ0 hθ1 u.2 v.2)

/-- The nonlinear Hammerstein integral operator $(H_k f)(t) = \int_0^1 K(t, u) f(u)^k\, du$
acting on $C([0, 1], \mathbb{R})$. -/
@[expose] noncomputable def hammersteinOp (k n : ℕ) (θ : ℝ) (f : C(Spin, ℝ)) : C(Spin, ℝ) where
  toFun t := ∫ u : Spin, hammersteinKernel n θ t.1 u.1 * (f u) ^ k ∂spinPrior
  continuous_toFun := by
    let g : Spin × Spin → ℝ := fun p ↦ hammersteinKernel n θ p.1.1 p.2.1 * (f p.2) ^ k
    have h1 : Continuous fun p : Spin × Spin ↦
        (4 : ℝ) * ((p.1 : ℝ) - 1 / 2) * ((p.2 : ℝ) - 1 / 2) :=
      ((continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub
        continuous_const)).mul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
    have h2 : Continuous fun p : Spin × Spin ↦ hammersteinKernel n θ p.1.1 p.2.1 :=
      continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))
    have h3 : Continuous fun p : Spin × Spin ↦ (f p.2) ^ k :=
      (f.continuous.comp continuous_snd).pow k
    have hcont_joint : Continuous g := h2.mul h3
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_joint.continuousOn
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : Spin ↦ C)
      (fun t ↦ (hcont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun u ↦ by
        simpa [g, Real.norm_eq_abs] using hC (t, u) (Set.mem_univ _))
      (integrable_const C)
      (Eventually.of_forall fun u ↦ hcont_joint.comp (continuous_id.prodMk continuous_const))

/-- Pointwise evaluation of `(hammersteinOp k n θ f) t`. -/
@[simp, grind =] theorem hammersteinOp_apply (k n : ℕ) (θ : ℝ) (f : C(Spin, ℝ)) (t : Spin) :
    hammersteinOp k n θ f t =
      ∫ u : Spin, hammersteinKernel n θ t.1 u.1 * (f u) ^ k ∂spinPrior := rfl

/-- Predicate that $\varphi \in C([0,1], \mathbb{R})$ is a strictly positive fixed point of
$H_k$ ($\varphi(t) > 0$ for all $t \in [0,1]$ and $H_k \varphi = \varphi$). -/
def IsPositiveHammersteinFixedPoint (k n : ℕ) (θ : ℝ) (φ : C(Spin, ℝ)) : Prop :=
  (∀ t : Spin, 0 < φ t) ∧ hammersteinOp k n θ φ = φ

/-- Characterization of `IsPositiveHammersteinFixedPoint`. -/
@[simp, grind =] theorem isPositiveHammersteinFixedPoint_iff (k n : ℕ) (θ : ℝ)
    (φ : C(Spin, ℝ)) :
    IsPositiveHammersteinFixedPoint k n θ φ ↔
      (∀ t : Spin, 0 < φ t) ∧ hammersteinOp k n θ φ = φ := Iff.rfl

/-- The 2-dimensional reduced polynomial operator $V_{k,n} : \mathbb{R}^2 \to \mathbb{R}^2$,
$V_{k,n}(x, y) = (x', y')$. -/
@[expose] noncomputable def reducedOp (k n : ℕ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∑ j ∈ Finset.range (k / 2 + 1),
      (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * p.1 ^ (k - 2 * j) * (θ * p.2) ^ (2 * j),
   ∑ j ∈ Finset.range (k / 2 + 1),
      (Nat.choose k (2 * j + 1) : ℝ) *
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
        (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
        p.1 ^ (k - (2 * j + 1)) * (θ * p.2) ^ (2 * j + 1))

/-- First coordinate of `reducedOp k n θ (x, y)`. -/
theorem reducedOp_fst (k n : ℕ) (θ x y : ℝ) :
    (reducedOp k n θ (x, y)).1 =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j) : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1 + 2 * (j : ℝ))) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) * x ^ (k - 2 * j) * (θ * y) ^ (2 * j) := rfl

/-- Second coordinate of `reducedOp k n θ (x, y)`. -/
theorem reducedOp_snd (k n : ℕ) (θ x y : ℝ) :
    (reducedOp k n θ (x, y)).2 =
      ∑ j ∈ Finset.range (k / 2 + 1),
        (Nat.choose k (2 * j + 1) : ℝ) *
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + 2 * (j : ℝ) + 1)) *
          (2 : ℝ) ^ ((2 * (j : ℝ)) / (2 * (n : ℝ) + 1)) *
          x ^ (k - (2 * j + 1)) * (θ * y) ^ (2 * j + 1) := rfl

end ModelDefinitions

/-! ### 5. Finite-Volume Gibbs Specification and Translation-Invariant Splitting Gibbs Measures -/

section GibbsDefinitions

/-- Directed edge set inside a finite vertex set $\Lambda \subset V$ of $\Gamma^k$, represented
as ordered pairs `(x, y) ∈ Λ ×ˢ Λ` with `(cayleyTree k).Adj x y` (counted in both directions, so
a factor `1 / 2` gives the undirected edge sum). -/
noncomputable def internalEdgeFinset (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    Finset (CayleyVertex k × CayleyVertex k) := by
  classical
  exact (Λ ×ˢ Λ).filter fun e ↦ (cayleyTree k).Adj e.1 e.2

/-- Membership characterization for `internalEdgeFinset`. -/
@[simp, grind =] theorem mem_internalEdgeFinset_iff {k : ℕ} {Λ : Finset (CayleyVertex k)}
    {e : CayleyVertex k × CayleyVertex k} :
    e ∈ internalEdgeFinset k Λ ↔ e.1 ∈ Λ ∧ e.2 ∈ Λ ∧ (cayleyTree k).Adj e.1 e.2 := by
  classical
  simp [internalEdgeFinset, and_assoc]

/-- Boundary edge set between $\Lambda$ and $\Lambda^c$ for a finite volume
$\Lambda \subset V$ (ordered pairs `(x, y)` with `x ∈ Λ`, `y ∉ Λ`, and `(cayleyTree k).Adj x y`). -/
noncomputable def boundaryEdgeFinset (k : ℕ) (Λ : Finset (CayleyVertex k)) :
    Finset (CayleyVertex k × CayleyVertex k) := by
  classical
  exact Λ.biUnion fun x ↦ ((cayleyTree k).neighborFinset x).filter (· ∉ Λ) |>.image (x, ·)

/-- Membership characterization for `boundaryEdgeFinset`. -/
@[simp, grind =] theorem mem_boundaryEdgeFinset_iff {k : ℕ} {Λ : Finset (CayleyVertex k)}
    {e : CayleyVertex k × CayleyVertex k} :
    e ∈ boundaryEdgeFinset k Λ ↔ e.1 ∈ Λ ∧ e.2 ∉ Λ ∧ (cayleyTree k).Adj e.1 e.2 := by
  classical
  simp only [boundaryEdgeFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    mem_neighborFinset]
  constructor
  · rintro ⟨x, hx, y, ⟨hadj, hy⟩, rfl⟩
    exact ⟨hx, hy, hadj⟩
  · rintro ⟨hx, hy, hadj⟩
    exact ⟨e.1, hx, e.2, ⟨hadj, hy⟩, rfl⟩

/-- Unnormalized finite-volume Boltzmann weight on $\Lambda \subset V$ with boundary condition
$\sigma \in \Omega$ at inverse temperature $\beta = 1$:
$$\exp(-H_\Lambda(\tilde{\sigma}_\Lambda \mid \sigma_{\Lambda^c})) =
\left(\prod_{\{x,y\} \subset \Lambda} K(\tilde{\sigma}(x), \tilde{\sigma}(y))\right)
\left(\prod_{x \in \Lambda,\, y \notin \Lambda,\, x \sim y}
K(\tilde{\sigma}(x), \sigma(y))\right).$$ -/
@[expose] noncomputable def finiteVolBoltzmannWeight (k n : ℕ) (θ : ℝ) (Λ : Finset (CayleyVertex k))
    (σ_in : Λ → Spin) (σ_bc : Config k) : ℝ :=
  (∏ e ∈ (internalEdgeFinset k Λ).attach,
      Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
        (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
        (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) *
    (∏ e ∈ (boundaryEdgeFinset k Λ).attach,
      Real.exp (interactionPotential n θ
        (σ_in ⟨e.1.1, (mem_boundaryEdgeFinset_iff.mp e.2).1⟩)
        (σ_bc e.1.2)))

/-- Definitional unfolding of `finiteVolBoltzmannWeight`. -/
theorem finiteVolBoltzmannWeight_def (k n : ℕ) (θ : ℝ) (Λ : Finset (CayleyVertex k))
    (σ_in : Λ → Spin) (σ_bc : Config k) :
    finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc =
      (∏ e ∈ (internalEdgeFinset k Λ).attach,
          Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
            (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
            (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩))) *
        (∏ e ∈ (boundaryEdgeFinset k Λ).attach,
          Real.exp (interactionPotential n θ
            (σ_in ⟨e.1.1, (mem_boundaryEdgeFinset_iff.mp e.2).1⟩)
            (σ_bc e.1.2))) := rfl

/-- Finite-volume Gibbs probability distribution $\gamma_\Lambda(\cdot \mid \sigma)$ on
$[0, 1]^\Lambda$ obtained by tilting `volPrior k Λ` by the finite-volume Hamiltonian
$H_\Lambda(\cdot \mid \sigma)$ at $\beta = 1$. -/
@[expose] noncomputable def finiteVolGibbsMeasure (k n : ℕ) (θ : ℝ) (Λ : Finset (CayleyVertex k))
    (σ_bc : Config k) : Measure (Λ → Spin) :=
  MeasureTheory.gibbsMeasure (volPrior k Λ) 1
    (fun σ_in ↦ -Real.log (finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc))

/-- Definitional unfolding of `finiteVolGibbsMeasure`. -/
theorem finiteVolGibbsMeasure_def (k n : ℕ) (θ : ℝ) (Λ : Finset (CayleyVertex k))
    (σ_bc : Config k) :
    finiteVolGibbsMeasure k n θ Λ σ_bc =
      MeasureTheory.gibbsMeasure (volPrior k Λ) 1
        (fun σ_in ↦ -Real.log (finiteVolBoltzmannWeight k n θ Λ σ_in σ_bc)) := rfl

/-- A probability measure $\mu$ on $\Omega = [0, 1]^V$ satisfies the finite-volume DLR equation
on disks $V_m$ for the model $(\Gamma^k, \xi, \beta = 1)$. -/
@[expose] def IsDiskDLRGibbsMeasure (k n : ℕ) (θ : ℝ) (μ : Measure (Config k)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (m : ℕ) (g : Config k → ℝ), Measurable g → (∃ M, ∀ σ, |g σ| ≤ M) →
      ∫ σ, g σ ∂μ =
        ∫ σ, (∫ σ_in : diskFinset k m → Spin,
          g (ProbabilityTheory.spliceConfig (diskFinset k m)
            (fun x ↦ if hx : x ∈ diskFinset k m then σ_in ⟨x, hx⟩ else σ x) σ)
          ∂finiteVolGibbsMeasure k n θ (diskFinset k m) σ) ∂μ

/-- Characterization of `IsDiskDLRGibbsMeasure`. -/
@[simp, grind =] theorem isDiskDLRGibbsMeasure_iff (k n : ℕ) (θ : ℝ) (μ : Measure (Config k)) :
    IsDiskDLRGibbsMeasure k n θ μ ↔
      IsProbabilityMeasure μ ∧
        ∀ (m : ℕ) (g : Config k → ℝ), Measurable g → (∃ M, ∀ σ, |g σ| ≤ M) →
          ∫ σ, g σ ∂μ =
            ∫ σ, (∫ σ_in : diskFinset k m → Spin,
              g (ProbabilityTheory.spliceConfig (diskFinset k m)
                (fun x ↦ if hx : x ∈ diskFinset k m then σ_in ⟨x, hx⟩ else σ x) σ)
              ∂finiteVolGibbsMeasure k n θ (diskFinset k m) σ) ∂μ := Iff.rfl

/-- A probability measure $\mu$ on $\Omega = [0, 1]^V$ is translation-invariant on $\Gamma^k$
if it is preserved by every graph automorphism $\tau : \Gamma^k \simeq_g \Gamma^k$. -/
@[expose] def IsTreeTranslationInvariant (k : ℕ) (μ : Measure (Config k)) : Prop :=
  ∀ τ : (cayleyTree k) ≃g (cayleyTree k),
    μ.map (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x)) = μ

/-- Characterization of `IsTreeTranslationInvariant`. -/
@[simp, grind =] theorem isTreeTranslationInvariant_iff (k : ℕ) (μ : Measure (Config k)) :
    IsTreeTranslationInvariant k μ ↔
      ∀ τ : (cayleyTree k) ≃g (cayleyTree k),
        μ.map (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x)) = μ := Iff.rfl

/-- A probability measure $\mu$ on $\Omega = [0, 1]^V$ is a **translation-invariant splitting
Gibbs measure** (Markov chain / boundary-law Gibbs measure on $\Gamma^k$) if:
1. $\mu$ is a translation-invariant DLR Gibbs measure on $\Gamma^k$; and
2. $\mu$ admits a translation-invariant positive continuous boundary law $\varphi \in C^+[0,1]$
   ($\varphi(t) > 0$ for all $t \in [0,1]$) such that for every $m \in \mathbb{N}$, the
   finite-volume marginal $\mu_{V_m}$ has density with respect to $\lambda_{V_m}$ proportional to
   $$\left(\prod_{\{x,y\} \subset V_m} K(\sigma(x), \sigma(y))\right)
   \left(\prod_{x \in W_m} \varphi(\sigma(x))^{|S(x)|}\right).$$ -/
@[expose] def IsTranslationInvariantSplittingGibbsMeasure (k n : ℕ) (θ : ℝ)
    (μ : Measure (Config k)) : Prop :=
  IsDiskDLRGibbsMeasure k n θ μ ∧
    IsTreeTranslationInvariant k μ ∧
    ∃ φ : C(Spin, ℝ), (∀ t : Spin, 0 < φ t) ∧
      ∀ m : ℕ,
        μ.map (diskFinset k m).restrict =
          MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1
            (fun σ_in ↦
              -(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
                  (1 / 2 : ℝ) * interactionPotential n θ
                    (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                    (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
                ∑ x ∈ ((diskFinset k m).filter
                    (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
                  ((successorsFinset k x.1).card : ℝ) *
                    Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)))

/-- Characterization of `IsTranslationInvariantSplittingGibbsMeasure`. -/
@[simp, grind =] theorem isTranslationInvariantSplittingGibbsMeasure_iff (k n : ℕ) (θ : ℝ)
    (μ : Measure (Config k)) :
    IsTranslationInvariantSplittingGibbsMeasure k n θ μ ↔
      IsDiskDLRGibbsMeasure k n θ μ ∧
        IsTreeTranslationInvariant k μ ∧
        ∃ φ : C(Spin, ℝ), (∀ t : Spin, 0 < φ t) ∧
          ∀ m : ℕ,
            μ.map (diskFinset k m).restrict =
              MeasureTheory.gibbsMeasure (volPrior k (diskFinset k m)) 1
                (fun σ_in ↦
                  -(∑ e ∈ (internalEdgeFinset k (diskFinset k m)).attach,
                      (1 / 2 : ℝ) * interactionPotential n θ
                        (σ_in ⟨e.1.1, (mem_internalEdgeFinset_iff.mp e.2).1⟩)
                        (σ_in ⟨e.1.2, (mem_internalEdgeFinset_iff.mp e.2).2.1⟩)) -
                    ∑ x ∈ ((diskFinset k m).filter
                        (fun x ↦ (cayleyTree k).dist (rootVertex k) x = m)).attach,
                      ((successorsFinset k x.1).card : ℝ) *
                        Real.log (φ (σ_in ⟨x.1, (Finset.mem_filter.mp x.2).1⟩))) := Iff.rfl

end GibbsDefinitions

end Papers.arxiv_1803_02867
