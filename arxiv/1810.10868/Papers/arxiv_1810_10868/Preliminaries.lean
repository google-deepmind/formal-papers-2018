module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Azhar Hussain, Muhammad Ishfaq, Tanzeela Kanwal, Stojan Radenović, "Gerghaty type results via
simulation and \mathcal{C}-class functions with application", arXiv:1810.10868 (v1),
https://arxiv.org/abs/1810.10868. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.CClassFunction
public import PaperLib.Topology.FixedPoint.Geraghty

/-!
# Preliminaries: Geraghty Contractions, Simulation Functions, and $\alpha$-Admissibility

This module formalizes Section 2 ("Preliminaries") of Hussain, Ishfaq, Kanwal, and Radenović,
*Gerghaty type results via simulation and $\mathcal{C}$-class functions with application*
(`arXiv:1810.10868v1`). Building on `IsGeraghtyFunction` from
`PaperLib.Topology.FixedPoint.Geraghty` and `IsCClassFunction` from
`PaperLib.Topology.FixedPoint.CClassFunction`, we establish:

1. Junk-free `EReal` upper-limit characterizations (`ereal_limsup_lt_coe_iff`,
   `ereal_limsup_lt_zero_iff`) avoiding conditional-supremum defaults on unbounded-below real
   sequences.
2. Geraghty contractions (`IsGeraghtyContractionWith`, `IsGeraghtyContraction`) and Geraghty's
   fixed-point and global Picard convergence theorem.
3. Khojasteh–Shukla–Radenović simulation functions (`IsSimulationFunction`),
   Roldán-López-de-Hierro simulation functions (`IsRoldanSimulationFunction`), and
   $\mathcal{Z}$-contractions (`IsZContraction`), together with unique fixed-point and Picard
   convergence theorems (`IsRoldanSimulationFunction.existsUnique_fixedPt_of_isZContraction`,
   `IsSimulationFunction.existsUnique_fixedPt_of_isZContraction`), canonical linear,
   multiplicative-auxiliary, and subtractive simulation families, and a counterexample refuting
   the right-hand-only upper-limit hypothesis in the multiplicative example.
4. Ansari–Isik–Radenović threshold property $\mathcal{C}_{\mathcal{G}}$ (`HasCClassThreshold`),
   its canonical subtractive and rational $\mathcal{C}$-class models (`subRationalCClass`,
   `divLinearCClass`), and $\mathcal{C}_{\mathcal{G}}$-simulation functions
   (`IsCGSimulationFunction`) with rational and lower-semicontinuous examples
   (`divAddOneSimulation`, `isCGSimulationFunction_subLscSub`).
5. Samet $\alpha$-admissible and Karapınar–Kumari–Peyman triangular $\alpha$-admissible mappings
   (`IsAlphaAdmissible`, `IsTriangularAlphaAdmissible`), transitive Picard-orbit admissibility,
   five-sequence right-neighborhood extraction for non-Cauchy sequences with vanishing steps
   (`exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq`), and the
   Cho–Bae–Karapınar fixed-point theorem for continuous $\alpha$-Geraghty contractions
   (`IsAlphaGeraghtyContraction.exists_fixedPt_and_tendsto`).

Fixed-point existence theorems carry an explicit `[Nonempty X]` typeclass assumption where the
source text leaves nonemptiness of the metric space implicit.

## Main declarations

- `ereal_limsup_lt_coe_iff`, `ereal_limsup_lt_zero_iff`: `EReal`-valued `Filter.limsup` upper
  bounds characterized via eventual real bounds.
- `IsGeraghtyContractionWith`, `IsGeraghtyContraction`,
  `IsGeraghtyContraction.existsUnique_fixedPt`,
  `IsGeraghtyContraction.tendsto_iterate_of_isFixedPt`,
  `IsGeraghtyContraction.existsUnique_fixedPt_and_tendsto`: Geraghty contractions and fixed-point
  convergence.
- `IsSimulationFunction`, `IsRoldanSimulationFunction`, `IsZContraction`,
  `IsRoldanSimulationFunction.existsUnique_fixedPt_of_isZContraction`,
  `IsRoldanSimulationFunction.tendsto_iterate_of_isZContraction`,
  `IsSimulationFunction.existsUnique_fixedPt_of_isZContraction`,
  `IsSimulationFunction.tendsto_iterate_of_isZContraction`: Khojasteh and Roldán simulation
  functions, $\mathcal{Z}$-contractions, and fixed-point theorems.
- `isSimulationFunction_linearSub`, `isSimulationFunction_linearSub_iff`,
  `isSimulationFunction_mulAuxSub`, `rightLimsupCounterexamplePhi`,
  `not_isRoldanSimulationFunction_rightLimsupCounterexample`,
  `not_isSimulationFunction_rightLimsupCounterexample`, `isSimulationFunction_subAuxSub`:
  canonical simulation-function families and sharpness counterexample for one-sided upper limits.
- `HasCClassThreshold`, `not_forall_sub_le_of_nonneg`, `hasCClassThreshold_sub`,
  `subRationalCClass`, `isCClassFunction_subRationalCClass`,
  `hasCClassThreshold_subRationalCClass`, `divLinearCClass`, `isCClassFunction_divLinearCClass`,
  `hasCClassThreshold_divLinearCClass`: property $\mathcal{C}_{\mathcal{G}}$ and its canonical
  $\mathcal{C}$-class instances.
- `IsCGSimulationFunction`, `IsRoldanSimulationFunction.isCGSimulationFunction_sub`,
  `IsSimulationFunction.isCGSimulationFunction_sub`, `isCGSimulationFunction_linearSub`,
  `divAddOneSimulation`, `isSimulationFunction_divAddOneSimulation`,
  `isCGSimulationFunction_divAddOneSimulation`, `isSimulationFunction_subLscSub`,
  `isCGSimulationFunction_subLscSub`: $\mathcal{C}_{\mathcal{G}}$-simulation functions and
  examples.
- `IsAlphaAdmissible`, `IsTriangularAlphaAdmissible`,
  `IsTriangularAlphaAdmissible.one_le_iterate_of_lt`,
  `exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq`,
  `IsAlphaGeraghtyContractionWith`, `IsAlphaGeraghtyContraction`,
  `IsAlphaGeraghtyContraction.exists_fixedPt_and_tendsto`: $\alpha$-admissible mappings,
  five-distance non-Cauchy extraction, and the Cho–Bae–Karapınar theorem.

## Source correspondence

- Source file: `main.tex` (`arXiv:1810.10868v1`, Section 2, lines 50–193)
- Class $\mathcal{F}$ (lines 52–53): reused from `IsGeraghtyFunction` in
  `PaperLib.Topology.FixedPoint.Geraghty`
- Definition 2.1 and Theorem 2.1 on Geraghty contractions (lines 54–61):
  `IsGeraghtyContractionWith`, `IsGeraghtyContraction`,
  `IsGeraghtyContraction.existsUnique_fixedPt`,
  `IsGeraghtyContraction.tendsto_iterate_of_isFixedPt`,
  `IsGeraghtyContraction.existsUnique_fixedPt_and_tendsto`
- Simulation functions $(\zeta_1)$–$(\zeta_3)$ and $(\zeta'_3)$ (lines 62–67, 86–90):
  `IsSimulationFunction`, `IsRoldanSimulationFunction`,
  `IsSimulationFunction.isRoldanSimulationFunction`
- Definition 2.2 and Equation `(1)` (lines 68–73): `IsZContraction`
- Theorem 2.2 (lines 74–76):
  `IsRoldanSimulationFunction.existsUnique_fixedPt_of_isZContraction`,
  `IsRoldanSimulationFunction.fixedPoint`,
  `IsRoldanSimulationFunction.tendsto_iterate_of_isZContraction`,
  `IsSimulationFunction.existsUnique_fixedPt_of_isZContraction`,
  `IsSimulationFunction.fixedPoint`,
  `IsSimulationFunction.tendsto_iterate_of_isZContraction`
- Example 2.1, parts `(i)`–`(iii)` (lines 77–85):
  `isSimulationFunction_linearSub`, `isSimulationFunction_linearSub_iff`,
  `isSimulationFunction_mulAuxSub`, `rightLimsupCounterexamplePhi`,
  `rightLimsupCounterexamplePhi_mapsTo`, `rightLimsupCounterexamplePhi_right_limsup`,
  `not_isRoldanSimulationFunction_rightLimsupCounterexample`,
  `not_isSimulationFunction_rightLimsupCounterexample`, `isSimulationFunction_subAuxSub`
- Definition 2.3 (lines 92–101): reused from `IsCClassFunction` in
  `PaperLib.Topology.FixedPoint.CClassFunction`
- Definition 2.4 and examples `(a)`–`(c)` (lines 102–121): `HasCClassThreshold`,
  `not_forall_sub_le_of_nonneg`, `hasCClassThreshold_sub`, `subRationalCClass`,
  `isCClassFunction_subRationalCClass`, `hasCClassThreshold_subRationalCClass`,
  `divLinearCClass`, `isCClassFunction_divLinearCClass`, `hasCClassThreshold_divLinearCClass`
- Definition 2.5 and examples `(1)`–`(2)` (lines 124–148): `IsCGSimulationFunction`,
  `IsRoldanSimulationFunction.isCGSimulationFunction_sub`,
  `IsSimulationFunction.isCGSimulationFunction_sub`, `isCGSimulationFunction_linearSub`,
  `divAddOneSimulation`, `isSimulationFunction_divAddOneSimulation`,
  `isCGSimulationFunction_divAddOneSimulation`, `isSimulationFunction_subLscSub`,
  `isCGSimulationFunction_subLscSub`
- Definitions 2.6–2.8 and Theorem 2.3 on $\alpha$-admissible and $\alpha$-Geraghty maps
  (lines 150–172): `IsAlphaAdmissible`, `IsTriangularAlphaAdmissible`,
  `IsAlphaGeraghtyContractionWith`, `IsAlphaGeraghtyContraction`,
  `IsAlphaGeraghtyContraction.exists_fixedPt_and_tendsto`
- Lemma 2.1 (lines 173–178): `IsTriangularAlphaAdmissible.one_le_iterate_of_lt`
- Lemma 2.2 (lines 180–191):
  `exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq`

## Formalization notes

In `arXiv:1810.10868v1`, Section 2 has the following statement discrepancies:

1. **One-sided upper limit in Example 2.1(ii) (`main.tex`, line 81)**: Line 81
   writes $\limsup_{t \to r^+} \psi(t) < 1$ (taking only the right-hand limit $t \to r^+$). A
   right-hand-only upper limit does not imply $(\zeta_3)$ or Roldán's $(\zeta'_3)$:
   `rightLimsupCounterexamplePhi` ($\varphi(t) = t$ on $[0, 1)$ and $0$ otherwise) satisfies
   $\varphi([0, \infty)) \subseteq [0, 1)$ and $\limsup_{u \to r^+} \varphi(u) < 1$ for every
   $r > 0$, yet along $s_n = 1 - \frac{1}{n+2}$ and $t_n = s_n^2$ one has $\zeta_2(t_n, s_n) = 0$
   for all $n$ (`not_isRoldanSimulationFunction_rightLimsupCounterexample`,
   `not_isSimulationFunction_rightLimsupCounterexample`). Replacing it with the two-sided
   punctured neighborhood condition $\limsup_{u \to r, u \ne r} \varphi(u) < 1$ yields
   `isSimulationFunction_mulAuxSub`.
2. **Off-diagonal variable in Definition 2.4 (`main.tex`, line 108)**: Condition `(2)`
   writes $\mathcal{G}(s, t) \le \mathcal{C}_{\mathcal{G}}$ for all $t \in [0, +\infty)$ instead
   of the diagonal condition $\mathcal{G}(t, t) \le \mathcal{C}_{\mathcal{G}}$ of
   Ansari–Isik–Radenović (2017). Universal off-diagonal quantification over $s, t \ge 0$ fails on
   Example `(a)` $\mathcal{G}(s, t) = s - t$, $\mathcal{C}_{\mathcal{G}} = r \ge 0$ at
   $(s, t) = (r + 1, 0)$ (`not_forall_sub_le_of_nonneg`), whereas the diagonal formulation
   `HasCClassThreshold` validates Examples `(a)`–`(c)` (`hasCClassThreshold_sub`,
   `hasCClassThreshold_subRationalCClass`, `hasCClassThreshold_divLinearCClass`).
-/

@[expose] public section

namespace Papers.arxiv_1810_10868

section ERealLimsup

open Filter

/-- For any real sequence $u : \mathbb{N} \to \mathbb{R}$ and real threshold $c \in \mathbb{R}$,
the `EReal`-valued upper limit $\limsup_{n \to \infty} (u_n : \overline{\mathbb{R}})$ is strictly
less than $(c : \overline{\mathbb{R}})$ if and only if there exists $b < c$ eventually bounding
$u_n$ from above. -/
theorem ereal_limsup_lt_coe_iff {u : ℕ → ℝ} {c : ℝ} :
    limsup (fun n ↦ (u n : EReal)) atTop < (c : EReal) ↔
      ∃ b < c, ∀ᶠ n in atTop, u n ≤ b := by
  constructor
  · intro hlt
    generalize hL : limsup (fun n ↦ (u n : EReal)) atTop = L at hlt
    induction L using EReal.rec with
    | bot =>
      refine ⟨c - 1, by linarith, ?_⟩
      have hbot : limsup (fun n ↦ (u n : EReal)) atTop < ((c - 1 : ℝ) : EReal) := by
        rw [hL]
        exact EReal.bot_lt_coe (c - 1)
      exact (eventually_lt_of_limsup_lt hbot).mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
    | coe r =>
      have hrc : r < c := EReal.coe_lt_coe_iff.mp hlt
      refine ⟨(r + c) / 2, by linarith, ?_⟩
      have hmid : limsup (fun n ↦ (u n : EReal)) atTop < (((r + c) / 2 : ℝ) : EReal) := by
        rw [hL]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      exact (eventually_lt_of_limsup_lt hmid).mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
    | top => exact False.elim (not_top_lt hlt)
  · rintro ⟨b, hbc, hb⟩
    have hle : limsup (fun n ↦ (u n : EReal)) atTop ≤ (b : EReal) :=
      limsup_le_of_le (h := hb.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hbc)

/-- For any real sequence $u : \mathbb{N} \to \mathbb{R}$, the `EReal`-valued upper limit
$\limsup_{n \to \infty} (u_n : \overline{\mathbb{R}})$ is strictly negative if and only if there
exists $b < 0$ such that $u_n \le b$ eventually. -/
theorem ereal_limsup_lt_zero_iff {u : ℕ → ℝ} :
    limsup (fun n ↦ (u n : EReal)) atTop < 0 ↔ ∃ b < 0, ∀ᶠ n in atTop, u n ≤ b := by
  simpa using ereal_limsup_lt_coe_iff (u := u) (c := 0)

end ERealLimsup

section GeraghtyContraction

open Filter Function

/-- A self-map $T : X \to X$ on a pseudometric space is a *Geraghty contraction with auxiliary
function $\beta$* if $\beta$ belongs to Geraghty's class $\mathcal{F}$ (`IsGeraghtyFunction β`)
and $d(Tx, Ty) \le \beta(d(x, y)) \, d(x, y)$ for all $x, y \in X$. -/
def IsGeraghtyContractionWith {X : Type*} [PseudoMetricSpace X] (β : ℝ → ℝ) (T : X → X) : Prop :=
  IsGeraghtyFunction β ∧ ∀ x y : X, dist (T x) (T y) ≤ β (dist x y) * dist x y

/-- Unfolding identity for `IsGeraghtyContractionWith β T`. -/
lemma isGeraghtyContractionWith_def {X : Type*} [PseudoMetricSpace X] (β : ℝ → ℝ) (T : X → X) :
    IsGeraghtyContractionWith β T =
      (IsGeraghtyFunction β ∧ ∀ x y : X, dist (T x) (T y) ≤ β (dist x y) * dist x y) := rfl

/-- Unfolding characterization of `IsGeraghtyContractionWith β T`. -/
@[grind =]
lemma isGeraghtyContractionWith_iff {X : Type*} [PseudoMetricSpace X] {β : ℝ → ℝ} {T : X → X} :
    IsGeraghtyContractionWith β T ↔
      IsGeraghtyFunction β ∧ ∀ x y : X, dist (T x) (T y) ≤ β (dist x y) * dist x y := Iff.rfl

/-- A self-map $T : X \to X$ on a pseudometric space is a *Geraghty contraction* if there exists
$\beta \in \mathcal{F}$ such that `IsGeraghtyContractionWith β T` holds. -/
def IsGeraghtyContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ β : ℝ → ℝ, IsGeraghtyContractionWith β T

/-- Unfolding identity for `IsGeraghtyContraction T`. -/
lemma isGeraghtyContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsGeraghtyContraction T = ∃ β : ℝ → ℝ, IsGeraghtyContractionWith β T := rfl

/-- Unfolding characterization of `IsGeraghtyContraction T`. -/
@[grind =]
lemma isGeraghtyContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeraghtyContraction T ↔ ∃ β : ℝ → ℝ, IsGeraghtyContractionWith β T := Iff.rfl

/-- Every `IsGeraghtyContractionWith β T` witness certifies `IsGeraghtyContraction T`. -/
theorem IsGeraghtyContractionWith.isGeraghtyContraction {X : Type*} [PseudoMetricSpace X]
    {β : ℝ → ℝ} {T : X → X} (hT : IsGeraghtyContractionWith β T) :
    IsGeraghtyContraction T :=
  ⟨β, hT⟩

/-- Every Geraghty contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem IsGeraghtyContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (hT : IsGeraghtyContraction T) :
    ∃! x : X, IsFixedPt T x := by
  obtain ⟨β, hβ, hdist⟩ := hT
  exact hβ.existsUnique_fixedPt hdist

/-- For any Geraghty contraction on a metric space and any fixed point $x$ of $T$, every Picard
orbit $n \mapsto T^{[n]}(x_1)$ converges to $x$. -/
theorem IsGeraghtyContraction.tendsto_iterate_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X}
    (hT : IsGeraghtyContraction T) {x : X} (hx : IsFixedPt T x) (x₁ : X) :
    Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  obtain ⟨β, hβ, hdist⟩ := hT
  exact hβ.tendsto_iterate_of_isFixedPt hdist hx x₁

/-- Combined Geraghty fixed-point and global Picard convergence theorem on a nonempty complete
metric space. -/
theorem IsGeraghtyContraction.existsUnique_fixedPt_and_tendsto {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsGeraghtyContraction T) :
    ∃! x : X, IsFixedPt T x ∧ ∀ x₁ : X, Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  obtain ⟨x, hx, huniq⟩ := hT.existsUnique_fixedPt
  exact ⟨x, ⟨hx, hT.tendsto_iterate_of_isFixedPt hx⟩, fun y hy ↦ huniq y hy.1⟩

end GeraghtyContraction

section SimulationFunctions

open Set Filter Function

/-- A map $\zeta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a *Khojasteh–Shukla–Radenović
simulation function* on $[0, \infty)^2$ if $\zeta(0, 0) = 0$, $\zeta(t, s) < s - t$ for all
$t, s > 0$, and for all sequences $(t_n), (s_n)$ in $(0, \infty)$ converging to a common limit
$L > 0$ we have $\limsup_{n \to \infty} (\zeta(t_n, s_n) : \overline{\mathbb{R}}) < 0$. -/
def IsSimulationFunction (ζ : ℝ → ℝ → ℝ) : Prop :=
  ζ 0 0 = 0 ∧
    (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
    ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → ∀ L > 0,
      Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
      limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0

/-- Unfolding identity for `IsSimulationFunction ζ`. -/
lemma isSimulationFunction_def (ζ : ℝ → ℝ → ℝ) :
    IsSimulationFunction ζ =
      (ζ 0 0 = 0 ∧
        (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0) := rfl

/-- Unfolding characterization of `IsSimulationFunction ζ`. -/
@[grind =]
lemma isSimulationFunction_iff {ζ : ℝ → ℝ → ℝ} :
    IsSimulationFunction ζ ↔
      ζ 0 0 = 0 ∧
        (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0 := Iff.rfl

/-- Congruence of `IsSimulationFunction` under pointwise agreement on $[0, \infty)^2$. -/
theorem IsSimulationFunction.congr {ζ₁ ζ₂ : ℝ → ℝ → ℝ} (hζ : IsSimulationFunction ζ₁)
    (heq : EqOn (uncurry ζ₁) (uncurry ζ₂) (Ici 0 ×ˢ Ici 0)) : IsSimulationFunction ζ₂ := by
  have h : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ζ₁ t s = ζ₂ t s :=
    fun {t s} ht hs ↦ heq (x := (t, s)) ⟨ht, hs⟩
  refine ⟨(h le_rfl le_rfl).symm.trans hζ.1,
    fun t ht s hs ↦ h ht.le hs.le ▸ hζ.2.1 t ht s hs,
    fun t s ht hs L hL htt hst ↦ ?_⟩
  have hseq : (fun n ↦ (ζ₂ (t n) (s n) : EReal)) = fun n ↦ (ζ₁ (t n) (s n) : EReal) :=
    funext fun n ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (h (ht n).le (hs n).le).symm
  rw [hseq]
  exact hζ.2.2 t s ht hs L hL htt hst

/-- A map $\zeta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a *simulation function in the
sense of Roldán-López-de-Hierro et al.* if $\zeta(0, 0) = 0$, $\zeta(t, s) < s - t$ for all
$t, s > 0$, and for all sequences $(t_n), (s_n)$ in $(0, \infty)$ satisfying $t_n < s_n$ for all
$n$ and converging to a common limit $L > 0$ we have
$\limsup_{n \to \infty} (\zeta(t_n, s_n) : \overline{\mathbb{R}}) < 0$. -/
def IsRoldanSimulationFunction (ζ : ℝ → ℝ → ℝ) : Prop :=
  ζ 0 0 = 0 ∧
    (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
    ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
      Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
      limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0

/-- Unfolding identity for `IsRoldanSimulationFunction ζ`. -/
lemma isRoldanSimulationFunction_def (ζ : ℝ → ℝ → ℝ) :
    IsRoldanSimulationFunction ζ =
      (ζ 0 0 = 0 ∧
        (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0) := rfl

/-- Unfolding characterization of `IsRoldanSimulationFunction ζ`. -/
@[grind =]
lemma isRoldanSimulationFunction_iff {ζ : ℝ → ℝ → ℝ} :
    IsRoldanSimulationFunction ζ ↔
      ζ 0 0 = 0 ∧
        (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < 0 := Iff.rfl

/-- Congruence of `IsRoldanSimulationFunction` under pointwise agreement on $[0, \infty)^2$. -/
theorem IsRoldanSimulationFunction.congr {ζ₁ ζ₂ : ℝ → ℝ → ℝ} (hζ : IsRoldanSimulationFunction ζ₁)
    (heq : EqOn (uncurry ζ₁) (uncurry ζ₂) (Ici 0 ×ˢ Ici 0)) : IsRoldanSimulationFunction ζ₂ := by
  have h : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ζ₁ t s = ζ₂ t s :=
    fun {t s} ht hs ↦ heq (x := (t, s)) ⟨ht, hs⟩
  refine ⟨(h le_rfl le_rfl).symm.trans hζ.1,
    fun t ht s hs ↦ h ht.le hs.le ▸ hζ.2.1 t ht s hs,
    fun t s ht hs hts L hL htt hst ↦ ?_⟩
  have hseq : (fun n ↦ (ζ₂ (t n) (s n) : EReal)) = fun n ↦ (ζ₁ (t n) (s n) : EReal) :=
    funext fun n ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (h (ht n).le (hs n).le).symm
  rw [hseq]
  exact hζ.2.2 t s ht hs hts L hL htt hst

/-- Every Khojasteh–Shukla–Radenović simulation function is a simulation function in the sense of
Roldán-López-de-Hierro et al. -/
theorem IsSimulationFunction.isRoldanSimulationFunction {ζ : ℝ → ℝ → ℝ}
    (hζ : IsSimulationFunction ζ) : IsRoldanSimulationFunction ζ :=
  ⟨hζ.1, hζ.2.1, fun t s ht hs _ L hL htt hst ↦ hζ.2.2 t s ht hs L hL htt hst⟩

/-- A mapping $T : X \to X$ on a pseudometric space is a *$\mathcal{Z}$-contraction with respect
to $\zeta$* if $0 \le \zeta(d(Tu, Tv), d(u, v))$ for all $u, v \in X$. -/
def IsZContraction {X : Type*} [PseudoMetricSpace X] (ζ : ℝ → ℝ → ℝ) (T : X → X) : Prop :=
  ∀ u v : X, 0 ≤ ζ (dist (T u) (T v)) (dist u v)

/-- Unfolding identity for `IsZContraction ζ T`. -/
lemma isZContraction_def {X : Type*} [PseudoMetricSpace X] (ζ : ℝ → ℝ → ℝ) (T : X → X) :
    IsZContraction ζ T = ∀ u v : X, 0 ≤ ζ (dist (T u) (T v)) (dist u v) := rfl

/-- Unfolding characterization of `IsZContraction ζ T`. -/
@[grind =]
lemma isZContraction_iff {X : Type*} [PseudoMetricSpace X] {ζ : ℝ → ℝ → ℝ} {T : X → X} :
    IsZContraction ζ T ↔ ∀ u v : X, 0 ≤ ζ (dist (T u) (T v)) (dist u v) := Iff.rfl

/-- Every $\mathcal{Z}$-contraction with respect to a Roldán simulation function is strictly
contractive on distinct points. -/
theorem IsRoldanSimulationFunction.dist_lt_of_ne {X : Type*} [MetricSpace X] {ζ : ℝ → ℝ → ℝ}
    {T : X → X} (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) {u v : X}
    (huv : u ≠ v) : dist (T u) (T v) < dist u v := by
  have hs : 0 < dist u v := dist_pos.mpr huv
  rcases eq_or_lt_of_le (dist_nonneg (x := T u) (y := T v)) with h0 | ht
  · exact h0 ▸ hs
  · have hlt : ζ (dist (T u) (T v)) (dist u v) < dist u v - dist (T u) (T v) :=
      hζ.2.1 _ ht _ hs
    have hge : 0 ≤ ζ (dist (T u) (T v)) (dist u v) := hT u v
    linarith

/-- Every $\mathcal{Z}$-contraction with respect to a Roldán simulation function is nonexpansive
($1$-Lipschitz). -/
theorem IsRoldanSimulationFunction.dist_le {X : Type*} [MetricSpace X] {ζ : ℝ → ℝ → ℝ}
    {T : X → X} (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) (u v : X) :
    dist (T u) (T v) ≤ dist u v :=
  (eq_or_ne u v).elim (fun h ↦ by simp [h]) fun h ↦ (hζ.dist_lt_of_ne hT h).le

private lemma IsRoldanSimulationFunction.tendsto_zero_of_antitone_step {ζ : ℝ → ℝ → ℝ}
    (hζ : IsRoldanSimulationFunction ζ) {d : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_anti : Antitone d)
    (hd_lt : ∀ n, 0 < d n → d (n + 1) < d n)
    (hd_sim : ∀ n, 0 ≤ ζ (d (n + 1)) (d n)) : Tendsto d atTop (nhds 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nn n⟩
  let r := ⨅ n, d n
  have htend : Tendsto d atTop (nhds r) := tendsto_atTop_ciInf hd_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hd_nn
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0] at htend
  · exfalso
    have hd_pos : ∀ n, 0 < d n := fun n ↦ lt_of_lt_of_le hr_pos (ciInf_le hbdd n)
    have hlim : limsup (fun n ↦ (ζ (d (n + 1)) (d n) : EReal)) atTop < 0 :=
      hζ.2.2 (fun n ↦ d (n + 1)) d (fun n ↦ hd_pos (n + 1)) hd_pos
        (fun n ↦ hd_lt n (hd_pos n)) r hr_pos ((tendsto_add_atTop_iff_nat 1).mpr htend) htend
    obtain ⟨b, hb0, hb⟩ := ereal_limsup_lt_zero_iff.mp hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    linarith [hd_sim N, hN N le_rfl]

/-- Every Picard orbit of a $\mathcal{Z}$-contraction with respect to a Roldán simulation function
on a metric space is a Cauchy sequence. -/
theorem IsRoldanSimulationFunction.cauchySeq_iterate {X : Type*} [MetricSpace X] {ζ : ℝ → ℝ → ℝ}
    {T : X → X} (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have hstep : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) :=
    hζ.tendsto_zero_of_antitone_step (fun _ ↦ dist_nonneg)
      (antitone_nat_of_succ_le fun n ↦ by
        simp only [iterate_succ_apply']
        exact hζ.dist_le hT _ _)
      (fun n hpos ↦ by
        simp only [iterate_succ_apply'] at hpos ⊢
        exact hζ.dist_lt_of_ne hT (dist_pos.mp hpos))
      (fun n ↦ by
        simp only [iterate_succ_apply']
        exact hT _ _)
  by_contra hnot
  obtain ⟨ε, hε, m, n, hge, ht1, ht2⟩ := exists_subseq_dist_tendsto_of_not_cauchySeq hstep hnot
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht2.eventually (isOpen_Ioi.mem_nhds (half_lt_self hε)))
  let t : ℕ → ℝ := fun j ↦ dist (T^[m (j + K) + 1] x₀) (T^[n (j + K) + 1] x₀)
  let s : ℕ → ℝ := fun j ↦ dist (T^[m (j + K)] x₀) (T^[n (j + K)] x₀)
  have ht_pos : ∀ j, 0 < t j := fun j ↦
    lt_trans (half_pos hε) (hK (j + K) (Nat.le_add_left K j))
  have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_of_lt_of_le hε (hge (j + K))
  have hts : ∀ j, t j < s j := fun j ↦ by
    simpa only [t, s, iterate_succ_apply'] using
      hζ.dist_lt_of_ne hT (dist_pos.mp (hs_pos j))
  have hlim : limsup (fun j ↦ (ζ (t j) (s j) : EReal)) atTop < 0 :=
    hζ.2.2 t s ht_pos hs_pos hts ε hε
      ((tendsto_add_atTop_iff_nat K).mpr ht2) ((tendsto_add_atTop_iff_nat K).mpr ht1)
  obtain ⟨b, hb0, hb⟩ := ereal_limsup_lt_zero_iff.mp hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hge0 : 0 ≤ ζ (t N) (s N) := by
    simpa only [t, s, iterate_succ_apply'] using hT (T^[m (N + K)] x₀) (T^[n (N + K)] x₀)
  linarith [hN N le_rfl]

/-- **Khojasteh–Shukla–Radenović / Roldán Fixed-Point Theorem**: on a nonempty complete metric
space, every $\mathcal{Z}$-contraction with respect to a Roldán simulation function admits a
unique fixed point. -/
theorem IsRoldanSimulationFunction.existsUnique_fixedPt_of_isZContraction {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X}
    (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) :
    ∃! u : X, IsFixedPt T u := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (hζ.cauchySeq_iterate hT x₀)
  have hcont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using hζ.dist_le hT x y).continuous
  have hfp : IsFixedPt T u := by
    have hc : Tendsto (fun n ↦ T (T^[n] x₀)) atTop (nhds (T u)) := (hcont.tendsto u).comp hu
    have hc' : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds (T u)) := by
      simpa only [iterate_succ_apply'] using hc
    exact tendsto_nhds_unique hc' ((tendsto_add_atTop_iff_nat 1).mpr hu)
  refine ⟨u, hfp, fun v hv ↦ ?_⟩
  by_contra hne
  have hlt := hζ.dist_lt_of_ne hT hne
  rw [hv.eq, hfp.eq] at hlt
  exact lt_irrefl _ hlt

/-- Distinguished fixed point of a $\mathcal{Z}$-contraction with respect to a Roldán simulation
function on a nonempty complete metric space. -/
noncomputable def IsRoldanSimulationFunction.fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X}
    (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) : X :=
  (hζ.existsUnique_fixedPt_of_isZContraction hT).choose

/-- Unfolding identity for `IsRoldanSimulationFunction.fixedPoint`. -/
lemma IsRoldanSimulationFunction.fixedPoint_def {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsRoldanSimulationFunction ζ)
    (hT : IsZContraction ζ T) :
    hζ.fixedPoint hT = (hζ.existsUnique_fixedPt_of_isZContraction hT).choose := rfl

/-- `IsRoldanSimulationFunction.fixedPoint` is fixed by $T$. -/
theorem IsRoldanSimulationFunction.isFixedPt_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X}
    (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) :
    IsFixedPt T (hζ.fixedPoint hT) :=
  (hζ.existsUnique_fixedPt_of_isZContraction hT).choose_spec.1

/-- Uniqueness characterization of `IsRoldanSimulationFunction.fixedPoint`. -/
theorem IsRoldanSimulationFunction.eq_fixedPoint_of_isFixedPt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X}
    (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) {v : X} (hv : IsFixedPt T v) :
    v = hζ.fixedPoint hT :=
  (hζ.existsUnique_fixedPt_of_isZContraction hT).choose_spec.2 v hv

/-- Global Picard convergence to any fixed point for a $\mathcal{Z}$-contraction with respect to a
Roldán simulation function on a metric space. -/
theorem IsRoldanSimulationFunction.tendsto_iterate_of_isFixedPt {X : Type*} [MetricSpace X]
    {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T)
    {u : X} (hu : IsFixedPt T u) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds u) := by
  have hstep_eq : ∀ n, dist (T^[n + 1] x₀) u = dist (T (T^[n] x₀)) (T u) := fun n ↦ by
    rw [iterate_succ_apply', hu.eq]
  rw [tendsto_iff_dist_tendsto_zero]
  refine hζ.tendsto_zero_of_antitone_step (fun _ ↦ dist_nonneg)
    (antitone_nat_of_succ_le fun n ↦ ?_) (fun n hpos ↦ ?_) (fun n ↦ ?_)
  · rw [hstep_eq n]
    exact hζ.dist_le hT _ _
  · rw [hstep_eq n]
    exact hζ.dist_lt_of_ne hT (dist_pos.mp hpos)
  · rw [hstep_eq n]
    exact hT _ _

/-- Every Picard orbit of a $\mathcal{Z}$-contraction with respect to a Roldán simulation function
on a nonempty complete metric space converges to `IsRoldanSimulationFunction.fixedPoint`. -/
theorem IsRoldanSimulationFunction.tendsto_iterate_of_isZContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X}
    (hζ : IsRoldanSimulationFunction ζ) (hT : IsZContraction ζ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds (hζ.fixedPoint hT)) :=
  hζ.tendsto_iterate_of_isFixedPt hT (hζ.isFixedPt_fixedPoint hT) x₀

/-- **Khojasteh–Shukla–Radenović Fixed-Point Theorem**: on a nonempty complete metric space, every
$\mathcal{Z}$-contraction with respect to a simulation function admits a unique fixed point. -/
theorem IsSimulationFunction.existsUnique_fixedPt_of_isZContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) :
    ∃! u : X, IsFixedPt T u :=
  hζ.isRoldanSimulationFunction.existsUnique_fixedPt_of_isZContraction hT

/-- Distinguished fixed point of a $\mathcal{Z}$-contraction with respect to a simulation function
on a nonempty complete metric space. -/
noncomputable def IsSimulationFunction.fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) : X :=
  hζ.isRoldanSimulationFunction.fixedPoint hT

/-- Unfolding identity for `IsSimulationFunction.fixedPoint`. -/
lemma IsSimulationFunction.fixedPoint_def {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) :
    hζ.fixedPoint hT = hζ.isRoldanSimulationFunction.fixedPoint hT := rfl

/-- `IsSimulationFunction.fixedPoint` is fixed by $T$. -/
theorem IsSimulationFunction.isFixedPt_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) :
    IsFixedPt T (hζ.fixedPoint hT) :=
  hζ.isRoldanSimulationFunction.isFixedPt_fixedPoint hT

/-- Uniqueness characterization of `IsSimulationFunction.fixedPoint`. -/
theorem IsSimulationFunction.eq_fixedPoint_of_isFixedPt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) {v : X} (hv : IsFixedPt T v) :
    v = hζ.fixedPoint hT :=
  hζ.isRoldanSimulationFunction.eq_fixedPoint_of_isFixedPt hT hv

/-- Global Picard convergence to any fixed point for a $\mathcal{Z}$-contraction with respect to a
simulation function on a metric space. -/
theorem IsSimulationFunction.tendsto_iterate_of_isFixedPt {X : Type*} [MetricSpace X]
    {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ) (hT : IsZContraction ζ T) {u : X}
    (hu : IsFixedPt T u) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds u) :=
  hζ.isRoldanSimulationFunction.tendsto_iterate_of_isFixedPt hT hu x₀

/-- Every Picard orbit of a $\mathcal{Z}$-contraction with respect to a simulation function on a
nonempty complete metric space converges to `IsSimulationFunction.fixedPoint`. -/
theorem IsSimulationFunction.tendsto_iterate_of_isZContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {T : X → X} (hζ : IsSimulationFunction ζ)
    (hT : IsZContraction ζ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds (hζ.fixedPoint hT)) :=
  hζ.isRoldanSimulationFunction.tendsto_iterate_of_isZContraction hT x₀

/-- Linear simulation function $\zeta_1(t, s) = q s - t$: valid for every $q < 1$ (covering
$q \in [0, 1)$ in Banach's contraction theorem). -/
theorem isSimulationFunction_linearSub {q : ℝ} (hq : q < 1) :
    IsSimulationFunction (fun t s ↦ q * s - t) := by
  refine ⟨by ring, fun t _ s hs ↦ by nlinarith, fun t s _ _ L hL htt hst ↦ ?_⟩
  rw [ereal_limsup_lt_zero_iff]
  have hlim : Tendsto (fun n ↦ q * s n - t n) atTop (nhds ((q - 1) * L)) := by
    have h := (hst.const_mul q).sub htt
    rwa [show q * L - L = (q - 1) * L by ring] at h
  have hneg : (q - 1) * L < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hq) hL
  refine ⟨(q - 1) * L / 2, by linarith, ?_⟩
  exact (hlim.eventually (Iio_mem_nhds (by linarith : (q - 1) * L < (q - 1) * L / 2))).mono
    fun _ hn ↦ hn.le

/-- Exact parameter classification of linear simulation functions: $(t, s) \mapsto q s - t$ is a
simulation function if and only if $q < 1$. -/
theorem isSimulationFunction_linearSub_iff {q : ℝ} :
    IsSimulationFunction (fun t s ↦ q * s - t) ↔ q < 1 := by
  refine ⟨fun h ↦ ?_, isSimulationFunction_linearSub⟩
  have hlt := h.2.1 1 zero_lt_one 1 zero_lt_one
  linarith

/-- Multiplicative-auxiliary simulation function $\zeta_2(t, s) = s \varphi(s) - t$: if
$\varphi([0, \infty)) \subseteq [0, 1)$ and at every $r > 0$ there is $c < 1$ bounding $\varphi$
on a punctured two-sided neighborhood of $r$, then $(t, s) \mapsto s \varphi(s) - t$ is a
simulation function. -/
theorem isSimulationFunction_mulAuxSub {φ : ℝ → ℝ} (hφ : ∀ s ≥ 0, 0 ≤ φ s ∧ φ s < 1)
    (hlim : ∀ r > 0, ∃ c < 1, ∀ᶠ u in nhdsWithin r {r}ᶜ, φ u ≤ c) :
    IsSimulationFunction (fun t s ↦ s * φ s - t) := by
  refine ⟨by ring, fun t _ s hs ↦ ?_, fun t s _ hs L hL htt hst ↦ ?_⟩
  · have hlt : φ s < 1 := (hφ s hs.le).2
    nlinarith
  · obtain ⟨c, hc1, hc⟩ := hlim L hL
    let c' : ℝ := max c (φ L)
    have hc'1 : c' < 1 := max_lt hc1 (hφ L hL.le).2
    have hnhds : ∀ᶠ u in nhds L, φ u ≤ c' :=
      (eventually_nhdsWithin_iff.mp hc).mono fun u hu ↦ by
        by_cases huL : u = L
        · exact huL ▸ le_max_right c (φ L)
        · exact (hu huL).trans (le_max_left c (φ L))
    have hφ_ev : ∀ᶠ n in atTop, φ (s n) ≤ c' := hst.eventually hnhds
    have hlin : Tendsto (fun n ↦ c' * s n - t n) atTop (nhds ((c' - 1) * L)) := by
      have h := (hst.const_mul c').sub htt
      rwa [show c' * L - L = (c' - 1) * L by ring] at h
    have hneg : (c' - 1) * L < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hc'1) hL
    rw [ereal_limsup_lt_zero_iff]
    refine ⟨(c' - 1) * L / 2, by linarith, ?_⟩
    filter_upwards [hφ_ev,
      hlin.eventually (Iio_mem_nhds (by linarith : (c' - 1) * L < (c' - 1) * L / 2))] with n hn1 hn2
    have hmul : s n * φ (s n) ≤ c' * s n := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hn1 (hs n).le
    linarith

/-- Witness $\varphi(t) = t$ on $[0, 1)$ and $0$ otherwise, separating the right-hand upper-limit
condition $\limsup_{u \to r^+} \varphi(u) < 1$ from the two-sided punctured condition in
`isSimulationFunction_mulAuxSub`. -/
noncomputable def rightLimsupCounterexamplePhi (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < 1 then t else 0

/-- Unfolding identity for `rightLimsupCounterexamplePhi`. -/
lemma rightLimsupCounterexamplePhi_def :
    rightLimsupCounterexamplePhi = fun t : ℝ ↦ if 0 ≤ t ∧ t < 1 then t else 0 := rfl

/-- Pointwise evaluation formula for `rightLimsupCounterexamplePhi t`. -/
lemma rightLimsupCounterexamplePhi_apply (t : ℝ) :
    rightLimsupCounterexamplePhi t = if 0 ≤ t ∧ t < 1 then t else 0 := rfl

/-- On $[0, 1)$, `rightLimsupCounterexamplePhi t` equals $t$. -/
@[simp, grind =]
lemma rightLimsupCounterexamplePhi_of_mem_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    rightLimsupCounterexamplePhi t = t := by
  simp [rightLimsupCounterexamplePhi, ht0, ht1]

/-- On $(-\infty, 0)$, `rightLimsupCounterexamplePhi t` equals $0$. -/
@[simp, grind =]
lemma rightLimsupCounterexamplePhi_of_neg {t : ℝ} (ht : t < 0) :
    rightLimsupCounterexamplePhi t = 0 := by
  simp [rightLimsupCounterexamplePhi, not_le.mpr ht]

/-- On $[1, \infty)$, `rightLimsupCounterexamplePhi t` equals $0$. -/
@[simp, grind =]
lemma rightLimsupCounterexamplePhi_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    rightLimsupCounterexamplePhi t = 0 := by
  simp [rightLimsupCounterexamplePhi, not_lt.mpr ht]

/-- `rightLimsupCounterexamplePhi` maps $[0, \infty)$ into $[0, 1)$. -/
theorem rightLimsupCounterexamplePhi_mapsTo :
    ∀ s ≥ 0, 0 ≤ rightLimsupCounterexamplePhi s ∧ rightLimsupCounterexamplePhi s < 1 := by
  intro s hs
  by_cases hs1 : s < 1
  · simp [hs, hs1]
  · simp [le_of_not_gt hs1]

/-- For every $r > 0$, `rightLimsupCounterexamplePhi` is bounded strictly below $1$ on a
right-hand neighborhood $(r, r + \delta)$. -/
theorem rightLimsupCounterexamplePhi_right_limsup :
    ∀ r > 0, ∃ c < 1, ∀ᶠ u in nhdsWithin r (Ioi r), rightLimsupCounterexamplePhi u ≤ c := by
  intro r hr
  by_cases hr1 : r < 1
  · refine ⟨(r + 1) / 2, by linarith, ?_⟩
    have hlt_mem : Iio ((r + 1) / 2) ∈ nhdsWithin r (Ioi r) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : r < (r + 1) / 2))
    filter_upwards [self_mem_nhdsWithin, hlt_mem] with u hu_gt hu_lt
    have hu0 : 0 ≤ u := (lt_trans hr (mem_Ioi.mp hu_gt)).le
    have hu_hi : u < (r + 1) / 2 := mem_Iio.mp hu_lt
    rw [rightLimsupCounterexamplePhi_of_mem_Ico hu0 (by linarith)]
    exact hu_hi.le
  · refine ⟨0, zero_lt_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu1 : 1 ≤ u := le_trans (le_of_not_gt hr1) (mem_Ioi.mp hu).le
    simp [hu1]

/-- Despite satisfying $\varphi([0, \infty)) \subseteq [0, 1)$ and the right-hand upper-limit
bound at every $r > 0$, $(t, s) \mapsto s \varphi(s) - t$ for
$\varphi = \mathrm{rightLimsupCounterexamplePhi}$ is not even a Roldán simulation function,
refuting the one-sided formulation on $s_n = 1 - \frac{1}{n + 2}$ and $t_n = s_n^2$. -/
theorem not_isRoldanSimulationFunction_rightLimsupCounterexample :
    ¬ IsRoldanSimulationFunction (fun t s ↦ s * rightLimsupCounterexamplePhi s - t) := by
  intro hζ
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let t : ℕ → ℝ := fun n ↦ s n ^ 2
  have hs_bounds : ∀ n, 1 / 2 ≤ s n ∧ s n < 1 := fun n ↦ by
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by linarith)
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hden
    exact ⟨by linarith, by linarith⟩
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by linarith [(hs_bounds n).1]
  have ht_pos : ∀ n, 0 < t n := fun n ↦ sq_pos_of_pos (hs_pos n)
  have hts : ∀ n, t n < s n := fun n ↦ by
    dsimp only [t]
    nlinarith [hs_pos n, (hs_bounds n).2]
  have hs_tend : Tendsto s atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
        congr 1
        push_cast
        ring
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at hsub
    exact hsub
  have ht_tend : Tendsto t atTop (nhds 1) := by
    simpa [t] using hs_tend.pow 2
  have hlim := hζ.2.2 t s ht_pos hs_pos hts 1 zero_lt_one ht_tend hs_tend
  have hzero : ∀ n, s n * rightLimsupCounterexamplePhi (s n) - t n = 0 := fun n ↦ by
    rw [rightLimsupCounterexamplePhi_of_mem_Ico (hs_pos n).le (hs_bounds n).2]
    dsimp only [t]
    ring
  obtain ⟨b, hb0, hb⟩ := ereal_limsup_lt_zero_iff.mp hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  linarith [hN N le_rfl, hzero N]

/-- $(t, s) \mapsto s \varphi(s) - t$ for $\varphi = \mathrm{rightLimsupCounterexamplePhi}$ is not
a Khojasteh–Shukla–Radenović simulation function. -/
theorem not_isSimulationFunction_rightLimsupCounterexample :
    ¬ IsSimulationFunction (fun t s ↦ s * rightLimsupCounterexamplePhi s - t) :=
  fun h ↦ not_isRoldanSimulationFunction_rightLimsupCounterexample h.isRoldanSimulationFunction

/-- Subtractive lower-semicontinuous simulation family: if $\varphi : \mathbb{R} \to \mathbb{R}$
is lower semicontinuous and nonnegative on $[0, \infty)$ with $\varphi(s) = 0 \iff s = 0$ on
$[0, \infty)$, then $(t, s) \mapsto s - \varphi(s) - t$ is a simulation function. -/
theorem isSimulationFunction_subLscSub {φ : ℝ → ℝ} (hlsc : LowerSemicontinuousOn φ (Ici 0))
    (hnn : ∀ t ≥ 0, 0 ≤ φ t) (hzero : ∀ t ≥ 0, φ t = 0 ↔ t = 0) :
    IsSimulationFunction (fun t s ↦ s - φ s - t) := by
  have hpos_of_pos : ∀ {u : ℝ}, 0 < u → 0 < φ u := fun {u} hu ↦
    lt_of_le_of_ne (hnn u hu.le) fun h0 ↦ hu.ne' ((hzero u hu.le).mp h0.symm)
  refine ⟨by simp [(hzero 0 le_rfl).mpr rfl], fun t _ s hs ↦ by linarith [hpos_of_pos hs],
    fun t s _ hs L hL htt hst ↦ ?_⟩
  have hφL : 0 < φ L := hpos_of_pos hL
  have hnhds : ∀ᶠ u in nhdsWithin L (Ici 0), φ L / 2 < φ u :=
    hlsc L hL.le (φ L / 2) (half_lt_self hφL)
  have hs_within : Tendsto s atTop (nhdsWithin L (Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hst
      (Eventually.of_forall fun n ↦ (hs n).le)
  have hdiff : Tendsto (fun n ↦ s n - t n) atTop (nhds 0) := by
    simpa using hst.sub htt
  rw [ereal_limsup_lt_zero_iff]
  refine ⟨-(φ L / 4), by linarith, ?_⟩
  filter_upwards [hs_within.eventually hnhds,
    hdiff.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < φ L / 4))] with n hn1 hn2
  have hn2' : s n - t n < φ L / 4 := hn2
  linarith

/-- Subtractive continuous simulation family $\zeta_3(t, s) = s - \psi(s) - t$ for a continuous
nonnegative gauge $\psi$ on $[0, \infty)$ vanishing solely at $0$. -/
theorem isSimulationFunction_subAuxSub {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ici 0))
    (hnn : ∀ s ≥ 0, 0 ≤ ψ s) (hzero : ∀ s ≥ 0, ψ s = 0 ↔ s = 0) :
    IsSimulationFunction (fun t s ↦ s - ψ s - t) :=
  isSimulationFunction_subLscSub hcont.lowerSemicontinuousOn hnn hzero

end SimulationFunctions

section CClassThresholdsAndSimulation

open Set Filter

/-- A two-variable map $\mathcal{G} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ has the
*Ansari–Isik–Radenović threshold property $\mathcal{C}_{\mathcal{G}}$ at level $c$* if $c \ge 0$,
$\mathcal{G}(s, t) > c \implies t < s$ for all $s, t \ge 0$, and $\mathcal{G}(t, t) \le c$ along
the diagonal $t \ge 0$. -/
def HasCClassThreshold (G : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ (∀ s ≥ 0, ∀ t ≥ 0, c < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ c

/-- Unfolding identity for `HasCClassThreshold G c`. -/
lemma hasCClassThreshold_def (G : ℝ → ℝ → ℝ) (c : ℝ) :
    HasCClassThreshold G c =
      (0 ≤ c ∧ (∀ s ≥ 0, ∀ t ≥ 0, c < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ c) := rfl

/-- Unfolding characterization of `HasCClassThreshold G c`. -/
@[grind =]
lemma hasCClassThreshold_iff {G : ℝ → ℝ → ℝ} {c : ℝ} :
    HasCClassThreshold G c ↔
      0 ≤ c ∧ (∀ s ≥ 0, ∀ t ≥ 0, c < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ c := Iff.rfl

/-- For every nonnegative $c \ge 0$, the off-diagonal inequality $s - t \le c$ fails at
$(s, t) = (c + 1, 0)$, confirming that condition `(2)` of property $\mathcal{C}_{\mathcal{G}}$ is
the diagonal bound $\mathcal{G}(t, t) \le c$ rather than $\forall s, t \ge 0, \mathcal{G}(s, t)
\le c$. -/
theorem not_forall_sub_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ¬ ∀ s ≥ 0, ∀ t ≥ 0, s - t ≤ c := by
  intro hall
  have hle := hall (c + 1) (add_nonneg hc zero_le_one) 0 le_rfl
  linarith

/-- Subtraction $(s, t) \mapsto s - t$ satisfies property $\mathcal{C}_{\mathcal{G}}$ with
threshold $r$ for every $r \ge 0$. -/
theorem hasCClassThreshold_sub {r : ℝ} (hr : 0 ≤ r) :
    HasCClassThreshold (fun s t ↦ s - t) r :=
  ⟨hr, fun _ _ _ _ hlt ↦ by linarith, fun t _ ↦ by simpa using hr⟩

/-- Rational subtractive $\mathcal{C}$-class model
$\mathcal{G}(s, t) = s - \frac{(2 + t) t}{1 + t}$ on $[0, \infty)^2$. -/
noncomputable def subRationalCClass (s t : ℝ) : ℝ :=
  s - (2 + t) * t / (1 + t)

/-- Unfolding identity for `subRationalCClass`. -/
lemma subRationalCClass_def :
    subRationalCClass = fun s t : ℝ ↦ s - (2 + t) * t / (1 + t) := rfl

/-- Evaluation formula for `subRationalCClass s t`. -/
@[simp, grind =]
lemma subRationalCClass_apply (s t : ℝ) :
    subRationalCClass s t = s - (2 + t) * t / (1 + t) := rfl

/-- `subRationalCClass` is an Ansari $\mathcal{C}$-class function on $[0, \infty)^2$. -/
theorem isCClassFunction_subRationalCClass : IsCClassFunction subRationalCClass := by
  refine isCClassFunction_sub_of_zero_iff ?_ ?_ ?_
  · exact ((continuousOn_const.add continuousOn_id).mul continuousOn_id).div
      (continuousOn_const.add continuousOn_id) fun t ht ↦ by linarith [mem_Ici.mp ht]
  · intro t ht
    exact div_nonneg (mul_nonneg (by linarith) ht) (by linarith)
  · intro t ht h0
    have hden : 1 + t ≠ 0 := by linarith
    have h2 : 2 + t ≠ 0 := by linarith
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden) with h | h
    · exact False.elim (h2 h)
    · exact h

/-- `subRationalCClass` satisfies property $\mathcal{C}_{\mathcal{G}}$ with threshold $0$. -/
theorem hasCClassThreshold_subRationalCClass : HasCClassThreshold subRationalCClass 0 := by
  have hge_id : ∀ {t : ℝ}, 0 ≤ t → t ≤ (2 + t) * t / (1 + t) := fun {t} ht ↦ by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨le_rfl, fun s _ t ht hlt ↦ ?_, fun t ht ↦ ?_⟩
  · rw [subRationalCClass_apply] at hlt
    linarith [hge_id ht]
  · rw [subRationalCClass_apply]
    linarith [hge_id ht]

/-- Rational damping $\mathcal{C}$-class model $\mathcal{G}_k(s, t) = \frac{s}{1 + k t}$ on
$[0, \infty)^2$. -/
noncomputable def divLinearCClass (k s t : ℝ) : ℝ :=
  s / (1 + k * t)

/-- Unfolding identity for `divLinearCClass k`. -/
lemma divLinearCClass_def (k : ℝ) :
    divLinearCClass k = fun s t : ℝ ↦ s / (1 + k * t) := rfl

/-- Evaluation formula for `divLinearCClass k s t`. -/
@[simp, grind =]
lemma divLinearCClass_apply (k s t : ℝ) :
    divLinearCClass k s t = s / (1 + k * t) := rfl

/-- For every $k \ge 1$, `divLinearCClass k` is an Ansari $\mathcal{C}$-class function on
$[0, \infty)^2$. -/
theorem isCClassFunction_divLinearCClass {k : ℝ} (hk : 1 ≤ k) :
    IsCClassFunction (divLinearCClass k) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hcont : ContinuousOn (Function.uncurry (divLinearCClass k)) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_fst.div (continuousOn_const.add (continuousOn_const.mul continuousOn_snd))
      fun p hp ↦ by nlinarith [show 0 ≤ p.2 from hp.2]
  refine ⟨hcont, fun s hs t ht ↦ div_le_self hs (by nlinarith), fun s hs t ht heq ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact Or.inl rfl
  · right
    rw [divLinearCClass_apply, div_eq_iff (by nlinarith)] at heq
    have hkt : k * t = 0 := by nlinarith
    exact (mul_eq_zero.mp hkt).resolve_left hk0.ne'

/-- For every $k \ge 1$ and $r \ge 2$, `divLinearCClass k` satisfies property
$\mathcal{C}_{\mathcal{G}}$ with threshold $\frac{r}{1 + k}$. -/
theorem hasCClassThreshold_divLinearCClass {k r : ℝ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    HasCClassThreshold (divLinearCClass k) (r / (1 + k)) := by
  have hk1 : 0 < 1 + k := by linarith
  have hcross : ∀ {t : ℝ}, 0 ≤ t → t * (1 + k) ≤ r * (1 + k * t) := fun {t} ht ↦ by
    have h1 : 0 ≤ (r - 2) * (1 + k * t) := mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ (k - 1) * t := mul_nonneg (by linarith) ht
    linarith
  refine ⟨div_nonneg (by linarith) hk1.le, fun s _ t ht hlt ↦ ?_, fun t ht ↦ ?_⟩
  · have hden : 0 < 1 + k * t := by nlinarith
    rw [divLinearCClass_apply, div_lt_div_iff₀ hk1 hden] at hlt
    have hts : t * (1 + k) < s * (1 + k) := lt_of_le_of_lt (hcross ht) hlt
    exact lt_of_mul_lt_mul_right hts hk1.le
  · have hden : 0 < 1 + k * t := by nlinarith
    rw [divLinearCClass_apply, div_le_div_iff₀ hden hk1]
    exact hcross ht

/-- A map $\zeta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a
*$\mathcal{C}_{\mathcal{G}}$-simulation function* with respect to $\mathcal{G}$ and threshold $c$
if $\mathcal{G}$ is a $\mathcal{C}$-class function satisfying `HasCClassThreshold G c`,
$\zeta(t, s) < \mathcal{G}(s, t)$ for all $t, s > 0$, and for all sequences $(t_n), (s_n)$ in
$(0, \infty)$ with $t_n < s_n$ converging to $L > 0$ we have
$\limsup_{n \to \infty} (\zeta(t_n, s_n) : \overline{\mathbb{R}}) < (c : \overline{\mathbb{R}})$.
-/
def IsCGSimulationFunction (G : ℝ → ℝ → ℝ) (c : ℝ) (ζ : ℝ → ℝ → ℝ) : Prop :=
  IsCClassFunction G ∧
    HasCClassThreshold G c ∧
    (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
    ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
      Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
      limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (c : EReal)

/-- Unfolding identity for `IsCGSimulationFunction G c ζ`. -/
lemma isCGSimulationFunction_def (G : ℝ → ℝ → ℝ) (c : ℝ) (ζ : ℝ → ℝ → ℝ) :
    IsCGSimulationFunction G c ζ =
      (IsCClassFunction G ∧
        HasCClassThreshold G c ∧
        (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (c : EReal)) := rfl

/-- Unfolding characterization of `IsCGSimulationFunction G c ζ`. -/
@[grind =]
lemma isCGSimulationFunction_iff {G : ℝ → ℝ → ℝ} {c : ℝ} {ζ : ℝ → ℝ → ℝ} :
    IsCGSimulationFunction G c ζ ↔
      IsCClassFunction G ∧
        HasCClassThreshold G c ∧
        (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) → (∀ n, t n < s n) → ∀ L > 0,
          Tendsto t atTop (nhds L) → Tendsto s atTop (nhds L) →
          limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (c : EReal) := Iff.rfl

/-- Every Roldán simulation function is a $\mathcal{C}_{\mathcal{G}}$-simulation function for
$\mathcal{G}(s, t) = s - t$ at threshold $c = 0$. -/
theorem IsRoldanSimulationFunction.isCGSimulationFunction_sub {ζ : ℝ → ℝ → ℝ}
    (hζ : IsRoldanSimulationFunction ζ) :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 ζ :=
  ⟨isCClassFunction_sub, hasCClassThreshold_sub le_rfl, hζ.2.1, hζ.2.2⟩

/-- Every Khojasteh–Shukla–Radenović simulation function is a
$\mathcal{C}_{\mathcal{G}}$-simulation function for $\mathcal{G}(s, t) = s - t$ at threshold
$c = 0$. -/
theorem IsSimulationFunction.isCGSimulationFunction_sub {ζ : ℝ → ℝ → ℝ}
    (hζ : IsSimulationFunction ζ) :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 ζ :=
  hζ.isRoldanSimulationFunction.isCGSimulationFunction_sub

/-- For every $q < 1$, $(t, s) \mapsto q s - t$ is a $\mathcal{C}_{\mathcal{G}}$-simulation
function for $\mathcal{G}(s, t) = s - t$ at threshold $0$. -/
theorem isCGSimulationFunction_linearSub {q : ℝ} (hq : q < 1) :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ q * s - t) :=
  (isSimulationFunction_linearSub hq).isCGSimulationFunction_sub

/-- Rational simulation function $\zeta(t, s) = \frac{s}{s + 1} - t$. -/
noncomputable def divAddOneSimulation (t s : ℝ) : ℝ :=
  s / (s + 1) - t

/-- Unfolding identity for `divAddOneSimulation`. -/
lemma divAddOneSimulation_def :
    divAddOneSimulation = fun t s : ℝ ↦ s / (s + 1) - t := rfl

/-- Evaluation formula for `divAddOneSimulation t s`. -/
@[simp, grind =]
lemma divAddOneSimulation_apply (t s : ℝ) :
    divAddOneSimulation t s = s / (s + 1) - t := rfl

/-- `divAddOneSimulation` is a Khojasteh–Shukla–Radenović simulation function. -/
theorem isSimulationFunction_divAddOneSimulation :
    IsSimulationFunction divAddOneSimulation := by
  refine ⟨by simp, fun t _ s hs ↦ ?_, fun t s _ _ L hL htt hst ↦ ?_⟩
  · rw [divAddOneSimulation_apply]
    linarith [div_lt_self hs (by linarith : 1 < s + 1)]
  · have hden : L + 1 ≠ 0 := by linarith
    have hlim : Tendsto (fun n ↦ s n / (s n + 1) - t n) atTop (nhds (L / (L + 1) - L)) :=
      (hst.div (hst.add tendsto_const_nhds) hden).sub htt
    have hneg : L / (L + 1) - L < 0 := sub_neg.mpr (div_lt_self hL (by linarith))
    rw [ereal_limsup_lt_zero_iff]
    refine ⟨(L / (L + 1) - L) / 2, by linarith, ?_⟩
    exact (hlim.eventually
      (Iio_mem_nhds (by linarith : L / (L + 1) - L < (L / (L + 1) - L) / 2))).mono
      fun _ hn ↦ hn.le

/-- `divAddOneSimulation` is a $\mathcal{C}_{\mathcal{G}}$-simulation function for
$\mathcal{G}(s, t) = s - t$ at threshold $0$. -/
theorem isCGSimulationFunction_divAddOneSimulation :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 divAddOneSimulation :=
  isSimulationFunction_divAddOneSimulation.isCGSimulationFunction_sub

/-- Subtractive lower-semicontinuous $\mathcal{C}_{\mathcal{G}}$-simulation family: for any
lower-semicontinuous nonnegative $\varphi$ on $[0, \infty)$ with $\varphi(t) = 0 \iff t = 0$,
$(t, s) \mapsto s - \varphi(s) - t$ is a $\mathcal{C}_{\mathcal{G}}$-simulation function for
$\mathcal{G}(s, t) = s - t$ at threshold $0$. -/
theorem isCGSimulationFunction_subLscSub {φ : ℝ → ℝ} (hlsc : LowerSemicontinuousOn φ (Ici 0))
    (hnn : ∀ t ≥ 0, 0 ≤ φ t) (hzero : ∀ t ≥ 0, φ t = 0 ↔ t = 0) :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ s - φ s - t) :=
  (isSimulationFunction_subLscSub hlsc hnn hzero).isCGSimulationFunction_sub

end CClassThresholdsAndSimulation

section AlphaAdmissibleAndAlphaGeraghty

open Set Filter Function

/-- A self-map $T : X \to X$ is *$\alpha$-admissible* with respect to $\alpha : X \to X \to
\mathbb{R}$ if $1 \le \alpha(x, y)$ implies $1 \le \alpha(Tx, Ty)$ for all $x, y \in X$. -/
def IsAlphaAdmissible {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y)

/-- Unfolding identity for `IsAlphaAdmissible α T`. -/
lemma isAlphaAdmissible_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    IsAlphaAdmissible α T = ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) := rfl

/-- Unfolding characterization of `IsAlphaAdmissible α T`. -/
@[grind =]
lemma isAlphaAdmissible_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    IsAlphaAdmissible α T ↔ ∀ x y : X, 1 ≤ α x y → 1 ≤ α (T x) (T y) := Iff.rfl

/-- Every iterate $T^{[n]}$ of an $\alpha$-admissible map is $\alpha$-admissible. -/
theorem IsAlphaAdmissible.iterate {X : Type*} {α : X → X → ℝ} {T : X → X}
    (hT : IsAlphaAdmissible α T) : ∀ n : ℕ, IsAlphaAdmissible α (T^[n])
  | 0 => fun _ _ hxy ↦ hxy
  | n + 1 => fun x y hxy ↦ by
    simp only [iterate_succ_apply']
    exact hT _ _ (hT.iterate n x y hxy)

/-- Along the Picard orbit of an $\alpha$-admissible map starting at $x_1$ with
$1 \le \alpha(x_1, Tx_1)$, consecutive iterates satisfy $1 \le \alpha(T^{[n]} x_1, T^{[n+1]}
x_1)$ for all $n \in \mathbb{N}$. -/
theorem IsAlphaAdmissible.one_le_iterate_succ {X : Type*} {α : X → X → ℝ} {T : X → X}
    (hT : IsAlphaAdmissible α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) (n : ℕ) :
    1 ≤ α (T^[n] x₁) (T^[n + 1] x₁) := by
  rw [iterate_succ_apply]
  exact hT.iterate n x₁ (T x₁) hx₁

/-- A self-map $T : X \to X$ is *triangular $\alpha$-admissible* if it is $\alpha$-admissible and
the relation $\{ (x, y) \mid 1 \le \alpha(x, y) \}$ is transitive on $X$. -/
def IsTriangularAlphaAdmissible {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  IsAlphaAdmissible α T ∧ ∀ x z y : X, 1 ≤ α x z → 1 ≤ α z y → 1 ≤ α x y

/-- Unfolding identity for `IsTriangularAlphaAdmissible α T`. -/
lemma isTriangularAlphaAdmissible_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    IsTriangularAlphaAdmissible α T =
      (IsAlphaAdmissible α T ∧ ∀ x z y : X, 1 ≤ α x z → 1 ≤ α z y → 1 ≤ α x y) := rfl

/-- Unfolding characterization of `IsTriangularAlphaAdmissible α T`. -/
@[grind =]
lemma isTriangularAlphaAdmissible_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    IsTriangularAlphaAdmissible α T ↔
      IsAlphaAdmissible α T ∧ ∀ x z y : X, 1 ≤ α x z → 1 ≤ α z y → 1 ≤ α x y := Iff.rfl

/-- Consecutive Picard iterates of a triangular $\alpha$-admissible map from $x_1$ with
$1 \le \alpha(x_1, Tx_1)$ satisfy $1 \le \alpha(T^{[n]} x_1, T^{[n+1]} x_1)$. -/
theorem IsTriangularAlphaAdmissible.one_le_iterate_succ {X : Type*} {α : X → X → ℝ} {T : X → X}
    (hT : IsTriangularAlphaAdmissible α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) (n : ℕ) :
    1 ≤ α (T^[n] x₁) (T^[n + 1] x₁) :=
  hT.1.one_le_iterate_succ hx₁ n

/-- For a triangular $\alpha$-admissible map $T : X \to X$ and initial point $x_1$ with
$1 \le \alpha(x_1, Tx_1)$, every pair of ordered Picard iterates $n < m$ satisfies
$1 \le \alpha(T^{[n]} x_1, T^{[m]} x_1)$. -/
theorem IsTriangularAlphaAdmissible.one_le_iterate_of_lt {X : Type*} {α : X → X → ℝ} {T : X → X}
    (hT : IsTriangularAlphaAdmissible α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) {n m : ℕ}
    (hnm : n < m) : 1 ≤ α (T^[n] x₁) (T^[m] x₁) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  clear hnm
  induction k with
  | zero => simpa using hT.one_le_iterate_succ hx₁ n
  | succ k ih =>
    have hstep : 1 ≤ α (T^[n + k + 1] x₁) (T^[n + (k + 1) + 1] x₁) := by
      simpa [Nat.add_assoc] using hT.one_le_iterate_succ hx₁ (n + k + 1)
    exact hT.2 _ _ _ ih hstep

private lemma abs_dist_sub_dist_le {X : Type*} [PseudoMetricSpace X] (u u' v v' : X) :
    |dist u v - dist u' v'| ≤ dist u u' + dist v v' := by
  rw [abs_le]
  have h1 := dist_triangle u u' v
  have h2 := dist_triangle u' v' v
  have h3 := dist_triangle u' u v'
  have h4 := dist_triangle u v v'
  rw [dist_comm v' v] at h2
  rw [dist_comm u' u] at h3
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_nhdsWithin_Ioi_of_abs_sub_le {ε : ℝ} {η D u : ℕ → ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_lim : Tendsto η atTop (nhds 0))
    (hD_lo : ∀ k, ε + η k ≤ D k) (hD_hi : ∀ k, D k ≤ ε + 5 / 4 * η k)
    (hu : ∀ k, |u k - D k| ≤ η k / 2) :
    Tendsto u atTop (nhdsWithin ε (Ioi ε)) := by
  have hu_gt : ∀ k, ε < u k := fun k ↦ by
    have h := (abs_le.mp (hu k)).1
    linarith [hη_pos k, hD_lo k]
  have hu_hi : ∀ k, u k ≤ ε + 7 / 4 * η k := fun k ↦ by
    have h := (abs_le.mp (hu k)).2
    linarith [hD_hi k]
  have hup : Tendsto (fun k ↦ ε + 7 / 4 * η k) atTop (nhds ε) := by
    simpa using (tendsto_const_nhds (x := ε)).add (hη_lim.const_mul (7 / 4 : ℝ))
  have htend : Tendsto u atTop (nhds ε) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k ↦ (hu_gt k).le) hu_hi
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
    (Eventually.of_forall hu_gt)

/-- Five-sequence right-hand limit extraction for non-Cauchy sequences with vanishing consecutive
steps: if $d(x_n, x_{n+1}) \to 0$ and $(x_n)$ is not Cauchy on a pseudometric space, there exist
$\varepsilon > 0$ and index sequences $(m_k), (n_k)$ with $k < m_k < n_k$ for all $k$ such that
$d(x_{m_k}, x_{n_k})$, $d(x_{m_k}, x_{n_k+1})$, $d(x_{m_k-1}, x_{n_k})$,
$d(x_{m_k-1}, x_{n_k+1})$, and $d(x_{m_k+1}, x_{n_k+1})$ all converge to $\varepsilon^+$
(`nhdsWithin ε (Ioi ε)`). -/
theorem exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq {X : Type*}
    [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k < m k ∧ m k < n k) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhdsWithin ε (Ioi ε)) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k + 1))) atTop (nhdsWithin ε (Ioi ε)) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k))) atTop (nhdsWithin ε (Ioi ε)) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k + 1))) atTop (nhdsWithin ε (Ioi ε)) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhdsWithin ε (Ioi ε)) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε₀, hε₀, hbad⟩ := hcauchy
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let η : ℕ → ℝ := fun k ↦ min (ε / 2) (1 / ((k : ℝ) + 1))
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_min (half_pos hε) (div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hη_lim : Tendsto η atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hη_pos k).le) fun k ↦ min_le_right _ _
  have hmin_nat : ∀ {P : ℕ → Prop}, (∃ d, P d) → ∃ d, P d ∧ ∀ j < d, ¬ P j := by
    intro P ⟨d₀, hd₀⟩
    induction d₀ using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hlt : ∃ j < d, P j
      · obtain ⟨j, hjd, hj⟩ := hlt
        exact ih j hjd hj
      · push Not at hlt
        exact ⟨d, hd₀, hlt⟩
  have hex : ∀ k : ℕ, ∃ a b : ℕ, (k < a ∧ a < b) ∧
      ε + η k ≤ dist (x a) (x b) ∧ dist (x a) (x b) ≤ ε + 5 / 4 * η k ∧
      dist (x (a - 1)) (x a) ≤ η k / 4 ∧ dist (x a) (x (a + 1)) ≤ η k / 4 ∧
      dist (x b) (x (b + 1)) ≤ η k / 4 := fun k ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (η k / 4) (by linarith [hη_pos k])
    have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < η k / 4 := fun j hj ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
    let M : ℕ := max (N₀ + 1) (k + 1)
    obtain ⟨u, hu, v, hv, huv⟩ := hbad M
    have huv_ne : u ≠ v := by
      rintro rfl
      rw [dist_self] at huv
      linarith
    let a : ℕ := min u v
    let v' : ℕ := max u v
    have haM : M ≤ a := le_min hu hv
    have hav' : a < v' := min_lt_max.mpr huv_ne
    have hdist_av' : ε + η k ≤ dist (x a) (x v') := by
      have hle : ε + η k ≤ ε₀ := by
        have h1 : η k ≤ ε / 2 := min_le_left _ _
        dsimp only [ε] at h1 ⊢
        linarith
      rcases le_total u v with h | h
      · exact hle.trans (by simpa [a, v', min_eq_left h, max_eq_right h] using huv)
      · exact hle.trans (by simpa [a, v', min_eq_right h, max_eq_left h, dist_comm] using huv)
    obtain ⟨d, hd, hmin_d⟩ := hmin_nat
      (P := fun d ↦ ε + η k ≤ dist (x a) (x (a + d + 1)))
      ⟨v' - a - 1, by
        have heq : a + (v' - a - 1) + 1 = v' := by omega
        rwa [heq]⟩
    have ha_gt : k < a := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans (le_max_right _ _) haM)
    have ha_N₀ : N₀ + 1 ≤ a := le_trans (le_max_left _ _) haM
    rcases d with _ | e
    · exfalso
      simp only [Nat.add_zero] at hd
      linarith [hstep_lt a (by omega), hη_pos k, hε]
    · let b : ℕ := a + e + 2
      have hlt_prev : dist (x a) (x (a + e + 1)) < ε + η k := not_le.mp (hmin_d e (by omega))
      have hstep_prev : dist (x (a + e + 1)) (x b) < η k / 4 := hstep_lt (a + e + 1) (by omega)
      have hhi : dist (x a) (x b) ≤ ε + 5 / 4 * η k := by
        have htri := dist_triangle (x a) (x (a + e + 1)) (x b)
        linarith
      have hsub1 : dist (x (a - 1)) (x a) ≤ η k / 4 := by
        have heq : a - 1 + 1 = a := by omega
        rw [← heq]
        exact (hstep_lt (a - 1) (by omega)).le
      exact ⟨a, b, ⟨ha_gt, by omega⟩, hd, hhi, hsub1,
        (hstep_lt a (by omega)).le, (hstep_lt b (by omega)).le⟩
  choose m n hord hlo hhi hm_prev hm_succ hn_succ using hex
  refine ⟨ε, hε, m, n, hord,
    tendsto_nhdsWithin_Ioi_of_abs_sub_le hη_pos hη_lim hlo hhi
      (fun k ↦ by simp only [sub_self, abs_zero]; linarith [hη_pos k]),
    tendsto_nhdsWithin_Ioi_of_abs_sub_le hη_pos hη_lim hlo hhi (fun k ↦ ?_),
    tendsto_nhdsWithin_Ioi_of_abs_sub_le hη_pos hη_lim hlo hhi (fun k ↦ ?_),
    tendsto_nhdsWithin_Ioi_of_abs_sub_le hη_pos hη_lim hlo hhi (fun k ↦ ?_),
    tendsto_nhdsWithin_Ioi_of_abs_sub_le hη_pos hη_lim hlo hhi (fun k ↦ ?_)⟩
  · have h := abs_dist_sub_dist_le (x (m k)) (x (m k)) (x (n k + 1)) (x (n k))
    rw [dist_self, zero_add, dist_comm (x (n k + 1)) (x (n k))] at h
    linarith [hn_succ k, hη_pos k]
  · have h := abs_dist_sub_dist_le (x (m k - 1)) (x (m k)) (x (n k)) (x (n k))
    rw [dist_self, add_zero] at h
    linarith [hm_prev k, hη_pos k]
  · have h := abs_dist_sub_dist_le (x (m k - 1)) (x (m k)) (x (n k + 1)) (x (n k))
    rw [dist_comm (x (n k + 1)) (x (n k))] at h
    linarith [hm_prev k, hn_succ k]
  · have h := abs_dist_sub_dist_le (x (m k + 1)) (x (m k)) (x (n k + 1)) (x (n k))
    rw [dist_comm (x (m k + 1)) (x (m k)), dist_comm (x (n k + 1)) (x (n k))] at h
    linarith [hm_succ k, hn_succ k]

/-- A self-map $T : X \to X$ on a pseudometric space is an *$\alpha$-Geraghty contraction with
auxiliary function $\beta$* if $\beta \in \mathcal{F}$ (`IsGeraghtyFunction β`) and
$\alpha(x, y) \, d(Tx, Ty) \le \beta(d(x, y)) \, d(x, y)$ for all $x, y \in X$. -/
def IsAlphaGeraghtyContractionWith {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ)
    (β : ℝ → ℝ) (T : X → X) : Prop :=
  IsGeraghtyFunction β ∧ ∀ x y : X, α x y * dist (T x) (T y) ≤ β (dist x y) * dist x y

/-- Unfolding identity for `IsAlphaGeraghtyContractionWith α β T`. -/
lemma isAlphaGeraghtyContractionWith_def {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ)
    (β : ℝ → ℝ) (T : X → X) :
    IsAlphaGeraghtyContractionWith α β T =
      (IsGeraghtyFunction β ∧ ∀ x y : X, α x y * dist (T x) (T y) ≤ β (dist x y) * dist x y) :=
  rfl

/-- Unfolding characterization of `IsAlphaGeraghtyContractionWith α β T`. -/
@[grind =]
lemma isAlphaGeraghtyContractionWith_iff {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ}
    {β : ℝ → ℝ} {T : X → X} :
    IsAlphaGeraghtyContractionWith α β T ↔
      IsGeraghtyFunction β ∧ ∀ x y : X, α x y * dist (T x) (T y) ≤ β (dist x y) * dist x y :=
  Iff.rfl

/-- A self-map $T : X \to X$ on a pseudometric space is an *$\alpha$-Geraghty contraction* if
there exists $\beta \in \mathcal{F}$ such that `IsAlphaGeraghtyContractionWith α β T` holds. -/
def IsAlphaGeraghtyContraction {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ) (T : X → X) :
    Prop :=
  ∃ β : ℝ → ℝ, IsAlphaGeraghtyContractionWith α β T

/-- Unfolding identity for `IsAlphaGeraghtyContraction α T`. -/
lemma isAlphaGeraghtyContraction_def {X : Type*} [PseudoMetricSpace X] (α : X → X → ℝ)
    (T : X → X) :
    IsAlphaGeraghtyContraction α T = ∃ β : ℝ → ℝ, IsAlphaGeraghtyContractionWith α β T := rfl

/-- Unfolding characterization of `IsAlphaGeraghtyContraction α T`. -/
@[grind =]
lemma isAlphaGeraghtyContraction_iff {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ}
    {T : X → X} :
    IsAlphaGeraghtyContraction α T ↔ ∃ β : ℝ → ℝ, IsAlphaGeraghtyContractionWith α β T := Iff.rfl

/-- Every `IsAlphaGeraghtyContractionWith α β T` witness certifies
`IsAlphaGeraghtyContraction α T`. -/
theorem IsAlphaGeraghtyContractionWith.isAlphaGeraghtyContraction {X : Type*}
    [PseudoMetricSpace X] {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X}
    (hT : IsAlphaGeraghtyContractionWith α β T) :
    IsAlphaGeraghtyContraction α T :=
  ⟨β, hT⟩

/-- **Cho–Bae–Karapınar Fixed-Point Theorem**: on a complete metric space, if $T : X \to X$ is a
continuous, triangular $\alpha$-admissible $\alpha$-Geraghty contraction and there exists
$x_1 \in X$ with $1 \le \alpha(x_1, Tx_1)$, then the Picard sequence $n \mapsto T^{[n]} x_1$
converges to a fixed point of $T$. -/
theorem IsAlphaGeraghtyContraction.exists_fixedPt_and_tendsto {X : Type*} [MetricSpace X]
    [CompleteSpace X] {α : X → X → ℝ} {T : X → X} (hT : IsAlphaGeraghtyContraction α T)
    (hcont : Continuous T) (htri : IsTriangularAlphaAdmissible α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  obtain ⟨β, hβ, hcontr⟩ := hT
  have hβpos : IsGeraghtyFunctionPos β := hβ.isGeraghtyFunctionPos
  let u : ℕ → X := fun n ↦ T^[n] x₁
  have horb : ∀ {n m : ℕ}, n < m →
      dist (u (n + 1)) (u (m + 1)) ≤ β (dist (u n) (u m)) * dist (u n) (u m) :=
    fun {n m} hnm ↦ by
      have hα : 1 ≤ α (u n) (u m) := htri.one_le_iterate_of_lt hx₁ hnm
      have h1 : dist (T (u n)) (T (u m)) ≤ α (u n) (u m) * dist (T (u n)) (T (u m)) := by
        simpa using mul_le_mul_of_nonneg_right hα dist_nonneg
      simpa only [u, iterate_succ_apply'] using h1.trans (hcontr (u n) (u m))
  let d : ℕ → ℝ := fun n ↦ dist (u n) (u (n + 1))
  have hd_step : ∀ n, d (n + 1) ≤ β (d n) * d n := fun n ↦ horb (Nat.lt_succ_self n)
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    have hlt1 : β (d n) < 1 := (hβ.1 (d n) dist_nonneg).2
    nlinarith [hd_step n, (dist_nonneg : 0 ≤ d n)]
  have hstep : Tendsto d atTop (nhds 0) := by
    have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    let r := ⨅ n, d n
    have htend : Tendsto d atTop (nhds r) := tendsto_atTop_ciInf hd_anti hbdd
    have hr_nn : 0 ≤ r := le_ciInf fun n : ℕ ↦ (dist_nonneg : 0 ≤ d n)
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · rwa [← hr0] at htend
    · exfalso
      have hd_ge : ∀ n, r ≤ d n := ciInf_le hbdd
      have hd_pos : ∀ n, 0 < d n := fun n ↦ lt_of_lt_of_le hr_pos (hd_ge n)
      have hlow : Tendsto (fun n ↦ r / d n) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := r)).div htend hr_pos.ne'
        rwa [div_self hr_pos.ne'] at h
      have hβ_tend : Tendsto (fun n ↦ β (d n)) atTop (nhds 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ (div_le_iff₀ (hd_pos n)).mpr ((hd_ge (n + 1)).trans (hd_step n)))
          (fun n ↦ (hβpos.lt_one_of_pos (hd_pos n)).le)
      exact hr_pos.ne' (tendsto_nhds_unique htend (hβpos.2 d hd_pos hβ_tend))
  have hcauchy : CauchySeq u := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hord, ht1, _, _, _, ht5⟩ :=
      exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq hstep hnot
    have ht1_nhds : Tendsto (fun k ↦ dist (u (m k)) (u (n k))) atTop (nhds ε) :=
      tendsto_nhds_of_tendsto_nhdsWithin ht1
    have ht5_nhds : Tendsto (fun k ↦ dist (u (m k + 1)) (u (n k + 1))) atTop (nhds ε) :=
      tendsto_nhds_of_tendsto_nhdsWithin ht5
    have hgt : ∀ᶠ k in atTop, ε < dist (u (m k)) (u (n k)) :=
      eventually_mem_of_tendsto_nhdsWithin ht1
    obtain ⟨K, hK⟩ := eventually_atTop.mp hgt
    let w : ℕ → ℝ := fun j ↦ dist (u (m (j + K))) (u (n (j + K)))
    let w' : ℕ → ℝ := fun j ↦ dist (u (m (j + K) + 1)) (u (n (j + K) + 1))
    have hw_pos : ∀ j, 0 < w j := fun j ↦ lt_trans hε (hK (j + K) (Nat.le_add_left K j))
    have hw_tend : Tendsto w atTop (nhds ε) := (tendsto_add_atTop_iff_nat K).mpr ht1_nhds
    have hw'_tend : Tendsto w' atTop (nhds ε) := (tendsto_add_atTop_iff_nat K).mpr ht5_nhds
    have hdiv : Tendsto (fun j ↦ w' j / w j) atTop (nhds 1) := by
      have h := hw'_tend.div hw_tend hε.ne'
      rwa [div_self hε.ne'] at h
    have hβ_tend : Tendsto (fun j ↦ β (w j)) atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hdiv tendsto_const_nhds
        (fun j ↦ (div_le_iff₀ (hw_pos j)).mpr (horb (hord (j + K)).2))
        (fun j ↦ (hβpos.lt_one_of_pos (hw_pos j)).le)
    exact hε.ne' (tendsto_nhds_unique hw_tend (hβpos.2 w hw_pos hβ_tend))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfp : IsFixedPt T x := by
    have hc : Tendsto (fun n ↦ T (u n)) atTop (nhds (T x)) := (hcont.tendsto x).comp hx
    have hc' : Tendsto (fun n ↦ u (n + 1)) atTop (nhds (T x)) := by
      simpa only [u, iterate_succ_apply'] using hc
    exact tendsto_nhds_unique hc' ((tendsto_add_atTop_iff_nat 1).mpr hx)
  exact ⟨x, hfp, hx⟩

end AlphaAdmissibleAndAlphaGeraghty

end Papers.arxiv_1810_10868
