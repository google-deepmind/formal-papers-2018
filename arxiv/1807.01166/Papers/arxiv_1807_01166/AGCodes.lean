module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Satyanarayana V.
   Lokam, Sai Vikneshwar Mani Jayaraman, "$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for
   Exact Repair", arXiv:1807.01166 (v1), https://arxiv.org/abs/1807.01166. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_01166.Defs
public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.InformationTheory.Coding.Equivalence
public import Mathlib.Algebra.IsPrimePow

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower
import PaperLib.FieldTheory.FunctionField.GarciaStichtenothPlaces
import Papers.arxiv_1807_01166.GarciaStichtenothGenus
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Algebraic-Geometry Goppa Codes and Full-Weight Codeword Bounds

Formalization of scaled functional algebraic-geometry (AG) Goppa codes
$C_{\mathcal{L}}(R, G, \mathbf{v})$, their Riemann-Roch dimension and designed minimum distance
estimates, the Jin-Xing inclusion-exclusion lower bound on full-weight
codewords in `\label{theorem:ag1}`, the unconditional infinite-family instantiation of
`\label{theorem:ag1}` via the Garcia-Stichtenoth optimal tower over $\mathbb{F}_{q_0^2}$, and the
prime-power parameter selection and asymptotic subpacketization and field-size scaling
calculations in `\label{theorem:ag1}` and `\label{Lemma:inffamily}`.

## Main declarations

* `Papers.arxiv_1807_01166.scaledGoppaEvalLinearMap` and
  `Papers.arxiv_1807_01166.scaledGoppaEvalCode`: unit-scaled functional Goppa evaluation map and
  linear code $C_{\mathcal{L}}(R, G, \mathbf{v})$.
* `Papers.arxiv_1807_01166.isMonomialEquivalent_goppaEvalCode_scaledGoppaEvalCode`: monomial
  equivalence between $C_{\mathcal{L}}(R, G, \mathbf{1})$ and $C_{\mathcal{L}}(R, G, \mathbf{v})$.
* `Papers.arxiv_1807_01166.proposition_rr`: dimension and minimum distance bounds for
  $C_{\mathcal{L}}(R, G, \mathbf{v})$.
* `Papers.arxiv_1807_01166.card_fullWeight_ge_of_functionField`: Jin-Xing truncated
  inclusion-exclusion lower bound of $q^{(u - 1) g}$ full-weight codewords for one-point Goppa
  codes over $\mathbb{F}_{q_0^2}$.
* `Papers.arxiv_1807_01166.exists_finiteField_card_eq_sq`: existence of a finite field of
  cardinality $q_0^2$ for every prime power $q_0$.
* `Papers.arxiv_1807_01166.theorem_ag1_largeEps_counterexample`: counterexample showing that the
  literal unbounded-`ε` statement of `\label{theorem:ag1}` (`tau-optimal-repair.tex:90-92`, line
  172) fails without the sharp threshold `u + 2 ≤ q₀` (or an upper bound on `ε`).
* `Papers.arxiv_1807_01166.exists_agCode_family_over_field`,
  `Papers.arxiv_1807_01166.exists_agCode_family`, and
  `Papers.arxiv_1807_01166.exists_agCode_family_of_le_r`: unconditional explicit infinite
  families of functional AG codes over $\mathbb{F}_{q_0^2}$ instantiated via the
  Garcia-Stichtenoth optimal tower under the sharp repair `u + 2 ≤ q₀`
  (and as a corollary whenever `0 < ε ≤ r`).
* `Papers.arxiv_1807_01166.exists_primePower_sq_gt_threshold` and
  `Papers.arxiv_1807_01166.subpacketization_and_fieldSize_scaling`: prime-power square existence
  and subpacketization/field-size scaling identities.

## Source correspondence

* `section3_appendix.tex` (`arXiv:1807.01166v1`):
  * `\label{agcodes}`: `scaledGoppaEvalLinearMap`, `scaledGoppaEvalCode`,
    `isMonomialEquivalent_goppaEvalCode_scaledGoppaEvalCode`.
  * `\label{prop:r-r}`: `proposition_rr`.
* `tau-optimal-repair.tex` (`arXiv:1807.01166v1`):
  * `\label{theorem:ag1}`: `card_fullWeight_ge_of_functionField`,
    `exists_finiteField_card_eq_sq`, `exists_agCode_family_over_field`,
    `theorem_ag1_largeEps_counterexample`, `exists_agCode_family`,
    `exists_agCode_family_of_le_r`, `exists_primePower_sq_gt_threshold`.
  * `\label{Lemma:inffamily}`: `subpacketization_and_fieldSize_scaling`.

## Formalization Notes

Theorem 3.3 (`\label{theorem:ag1}`, `tau-optimal-repair.tex:90-92` and line 172,
`arXiv:1807.01166v1`) omits an upper bound on $\varepsilon$ (or equivalently the lower bound
$u + 2 \le q_0$): at $q_0 = 2$ ($q = 4$), $u = 4$, $r = 2$, and $\varepsilon = 100$, the
hypothesis $q > 2 (u + 1)^2 (r / \varepsilon)^2$ holds while the proof inequality on line 172
fails and no linear code of length $(q_0 - 1) g = g$ can have dimension $u g = 4 g$
(`theorem_ag1_largeEps_counterexample`). Adding the sharp hypothesis `u + 2 ≤ q₀` repairs
Theorem 3.3 for all $\varepsilon > 0$ (`exists_agCode_family_over_field`, `exists_agCode_family`),
and the corollary `exists_agCode_family_of_le_r` derives `u + 2 ≤ q₀` automatically whenever
`0 < ε ≤ r`. See `Papers/arxiv_1807_01166/README.md`, `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_1807_01166

open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

/-! ### Unit-scaled functional AG Goppa codes and Proposition `prop:r-r` -/

section ScaledGoppaCode

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Unit-scaled Goppa functional evaluation map `f ↦ (v_i * f(P_i))_{i ∈ ι}`. -/
noncomputable def scaledGoppaEvalLinearMap {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (v : ι → kˣ) :
    riemannRochSpace G →ₗ[k] (ι → k) where
  toFun f i := (v i : k) * goppaEvalLinearMap hP hG f i
  map_add' f g := funext fun i ↦ by
    rw [(goppaEvalLinearMap hP hG).map_add f g, Pi.add_apply, mul_add]
    rfl
  map_smul' c f := funext fun i ↦ by
    rw [(goppaEvalLinearMap hP hG).map_smul c f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm]
    rfl

/-- Coordinatewise evaluation formula for `scaledGoppaEvalLinearMap`. -/
@[simp, grind =]
theorem scaledGoppaEvalLinearMap_apply {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (v : ι → kˣ) (f : riemannRochSpace G)
    (i : ι) :
    scaledGoppaEvalLinearMap hP hG v f i = (v i : k) * goppaEvalLinearMap hP hG f i := (rfl)

/-- The unit-scaled functional Goppa code `C_L(R, G, v) = im(ψ)`. -/
noncomputable def scaledGoppaEvalCode {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (v : ι → kˣ) : LinearCode k ι :=
  LinearMap.range (scaledGoppaEvalLinearMap hP hG v)

/-- Definitional formula for `scaledGoppaEvalCode`. -/
theorem scaledGoppaEvalCode_def {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (v : ι → kˣ) :
    scaledGoppaEvalCode hP hG v = LinearMap.range (scaledGoppaEvalLinearMap hP hG v) := (rfl)

/-- Membership characterization for `scaledGoppaEvalCode`. -/
@[simp, grind =]
theorem mem_scaledGoppaEvalCode_iff {P : ι → Place k F} {hP : ∀ i, (P i).degree = 1}
    {G : Divisor k F} {hG : ∀ i, G.coeff (P i) = 0} {v : ι → kˣ} {c : ι → k} :
    c ∈ scaledGoppaEvalCode hP hG v ↔
      ∃ f : riemannRochSpace G, scaledGoppaEvalLinearMap hP hG v f = c :=
  LinearMap.mem_range

/-- Scaling evaluation coordinates by units `v : ι → kˣ` yields a monomially equivalent code. -/
theorem isMonomialEquivalent_goppaEvalCode_scaledGoppaEvalCode {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (v : ι → kˣ) :
    TauCeti.IsMonomialEquivalent (goppaEvalCode hP hG) (scaledGoppaEvalCode hP hG v) := by
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨v, Equiv.refl ι, ?_⟩
  rw [goppaEvalCode_def, scaledGoppaEvalCode_def, ← LinearMap.range_comp]
  congr 1
  ext f i
  simp [TauCeti.monomialEquiv_apply]

/-- Parameters of a scaled functional Goppa code `C_L(R, G, v)`: dimension `ℓ(G) - ℓ(G - R)`,
designed distance `D ≥ N - deg(G)`,
and Riemann-Roch dimension formulas for `g ≤ deg(G) < N` and `2g - 2 < deg(G) < N`. -/
theorem proposition_rr [Fintype ι] [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (v : ι → kˣ) :
    (Module.finrank k (scaledGoppaEvalCode hP hG v) = G.dim - (G - goppaEvalDivisor P).dim ∧
      (scaledGoppaEvalCode hP hG v ≠ ⊥ →
        (Fintype.card ι : ℤ) - Divisor.degree G ≤
          (Set.hammingMinDist (scaledGoppaEvalCode hP hG v : Set (ι → k)) : ℤ))) ∧
    ((genus k F : ℤ) ≤ Divisor.degree G → Divisor.degree G < Fintype.card ι →
      Module.finrank k (scaledGoppaEvalCode hP hG v) = G.dim ∧
        Divisor.degree G - genus k F + 1 ≤
          (Module.finrank k (scaledGoppaEvalCode hP hG v) : ℤ)) ∧
    (2 * (genus k F : ℤ) - 2 < Divisor.degree G → Divisor.degree G < Fintype.card ι →
      (Module.finrank k (scaledGoppaEvalCode hP hG v) : ℤ) =
        Divisor.degree G - genus k F + 1) := by
  have heq := isMonomialEquivalent_goppaEvalCode_scaledGoppaEvalCode hP hG v
  have hfin : Module.finrank k (scaledGoppaEvalCode hP hG v) =
      Module.finrank k (goppaEvalCode hP hG) := heq.finrank_eq.symm
  have hdist : (Set.hammingMinDist (scaledGoppaEvalCode hP hG v : Set (ι → k)) : ℤ) =
      (Set.hammingMinDist (goppaEvalCode hP hG : Set (ι → k)) : ℤ) := by
    exact_mod_cast heq.hammingMinDist_eq.symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact hfin.trans (finrank_goppaEvalCode hF hPinj hP hG)
  · intro hne
    have hne₀ : goppaEvalCode hP hG ≠ ⊥ := by
      intro hbot
      have hcard := heq.card_eq
      rw [hbot, Nat.card_unique] at hcard
      apply hne
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hsub := Nat.card_eq_one_iff_unique.mp hcard.symm
      have hss : Subsingleton (scaledGoppaEvalCode hP hG v) := hsub.1
      exact congrArg Subtype.val (@Subsingleton.elim _ hss ⟨x, hx⟩ 0)
    rw [hdist]
    exact sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hne₀
  · intro _ hhigh
    have hdim := hfin.trans (finrank_goppaEvalCode_of_degree_lt hF hPinj hP hG hhigh)
    refine ⟨hdim, ?_⟩
    rw [hdim]
    linarith [degree_add_one_sub_genus_le_dim hF G]
  · intro hlow hhigh
    have hns := finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hG hlow hhigh
    have hfinZ : (Module.finrank k (scaledGoppaEvalCode hP hG v) : ℤ) =
        (Module.finrank k (goppaEvalCode hP hG) : ℤ) := by exact_mod_cast hfin
    omega

end ScaledGoppaCode

/-! ### Elementary combinatorial and analytic bounds for the Jin-Xing estimate -/

section Helpers

private def interSet {α ι : Type*} [DecidableEq α] (Ω : Finset α) (Z : ι → Finset α)
    (S : Finset ι) : Finset α :=
  Ω.filter fun x ↦ ∀ i ∈ S, x ∈ Z i

private lemma mem_interSet {α ι : Type*} [DecidableEq α] {Ω : Finset α} {Z : ι → Finset α}
    {S : Finset ι} {x : α} :
    x ∈ interSet Ω Z S ↔ x ∈ Ω ∧ ∀ i ∈ S, x ∈ Z i :=
  Finset.mem_filter

private lemma alt_choose_succ_sum (m : ℕ) : ∀ t₀ : ℕ,
    ∑ p ∈ Finset.range (t₀ + 1), (-1 : ℝ) ^ p * (Nat.choose (m + 1) p : ℝ) =
      (-1 : ℝ) ^ t₀ * (Nat.choose m t₀ : ℝ)
  | 0 => by simp
  | t₀ + 1 => by
    rw [Finset.sum_range_succ, alt_choose_succ_sum m t₀, Nat.choose_succ_succ]
    push_cast
    ring

private lemma card_sdiff_biUnion_ge_of_odd {α ι : Type*} [DecidableEq α] [Fintype ι]
    (Ω : Finset α) (Z : ι → Finset α) {t₀ : ℕ} (ht₀ : Odd t₀) :
    ∑ p ∈ Finset.range (t₀ + 1), (-1 : ℝ) ^ p *
        ∑ S ∈ Finset.univ.powersetCard p, ((interSet Ω Z S).card : ℝ) ≤
      ((Ω \ Finset.univ.biUnion Z).card : ℝ) := by
  classical
  let bad : α → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x ∈ Z i
  have hcount : ∀ p : ℕ,
      ∑ S ∈ Finset.univ.powersetCard p, ((interSet Ω Z S).card : ℝ) =
        ∑ x ∈ Ω, (Nat.choose (bad x).card p : ℝ) := by
    intro p
    have h1 : ∀ S : Finset ι, ((interSet Ω Z S).card : ℝ) =
        ∑ x ∈ Ω, if S ⊆ bad x then (1 : ℝ) else 0 := by
      intro S
      rw [interSet, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : (∀ i ∈ S, x ∈ Z i) ↔ S ⊆ bad x := by
        simp [bad, Finset.subset_iff]
      simp [hiff]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpow : (Finset.univ.powersetCard p).filter (fun S ↦ S ⊆ bad x) =
        (bad x).powersetCard p := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    simp [Finset.sum_boole, hpow]
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsdiff : ((Ω \ Finset.univ.biUnion Z).card : ℝ) =
      ∑ x ∈ Ω, if (bad x).card = 0 then (1 : ℝ) else 0 := by
    have hfilt : Ω \ Finset.univ.biUnion Z = Ω.filter fun x ↦ (bad x).card = 0 := by
      ext x
      simp [bad, Finset.filter_eq_empty_iff]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hsdiff]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases Nat.eq_zero_or_pos (bad x).card with h0 | hpos
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp [Nat.choose_zero_succ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hne0 : (bad x).card ≠ 0 := hpos.ne'
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne0, hm, alt_choose_succ_sum]
    have hneg : (-1 : ℝ) ^ t₀ = -1 := ht₀.neg_one_pow
    rw [hneg]
    have hnonneg : (0 : ℝ) ≤ (Nat.choose m t₀ : ℝ) := Nat.cast_nonneg _
    linarith

private lemma alt_sum_le_head : ∀ (M : ℕ) {a : ℕ → ℝ},
    (∀ j, 0 ≤ a j) → (∀ j, a (j + 1) ≤ a j) →
    ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a j ≤ a 0
  | 0, a, ha0, _ => by simp [ha0 0]
  | 1, a, _, _ => by simp
  | k + 2, a, ha0, hanti => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hih := alt_sum_le_head k (fun j ↦ ha0 (j + 2)) (fun j ↦ hanti (j + 2))
    have h12 := hanti 1
    simp only [zero_add, pow_zero, one_mul, pow_one, neg_one_mul] at hih ⊢
    have hpow2 : ∀ x : ℕ, (-1 : ℝ) ^ (x + 1 + 1) = (-1 : ℝ) ^ x := by
      intro x
      rw [show x + 1 + 1 = x + 2 by omega, pow_add]
      norm_num
    simp_rw [hpow2]
    linarith

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hbound : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    have h1 : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith
  calc
    Real.exp (-2 * x) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr (hbound.trans hlog)
    _ = 1 - x := Real.exp_log hpos

private lemma choose_cast_le_exp_pow (N k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose N k : ℝ) ≤ ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hdesc : (Nat.factorial k : ℝ) * (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N k ▸ Nat.descFactorial_le_pow N k)
  have hexp_term : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have hkk : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (Nat.factorial k : ℝ) := by
    rw [div_le_iff₀ hfac_pos, hexp_eq] at hexp_term
    exact hexp_term
  have hpow_pos : 0 < (k : ℝ) ^ k := pow_pos hk_pos k
  rw [div_pow, mul_pow, le_div_iff₀ hpow_pos]
  calc
    (Nat.choose N k : ℝ) * (k : ℝ) ^ k
        ≤ (Nat.choose N k : ℝ) * ((Real.exp 1) ^ k * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left hkk (Nat.cast_nonneg _)
    _ = ((Nat.factorial k : ℝ) * (Nat.choose N k : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (N : ℝ) ^ k * (Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hdesc (by positivity)

private lemma jin_xing_analytic_bound {q₀ u g N t₀ : ℕ} (hq₀ : 2 ≤ q₀) (hu : 4 ≤ u)
    (hg : 2 ≤ g) (hN_high : N ≤ q₀ * g) (hN_deg : (u + 1) * g ≤ N) (ht₀_odd : Odd t₀)
    (ht₀_le : t₀ ≤ (u - 1) * g) (hm_le_t₀1 : (u - 1) * g ≤ t₀ + 1) :
    let q := q₀ ^ 2
    (q : ℝ) ^ ((u - 1) * g) ≤
      ∑ p ∈ Finset.range (t₀ + 1),
        (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) := by
  intro q
  have hq₀R : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqR : (q : ℝ) = (q₀ : ℝ) ^ 2 := by dsimp only [q]; push_cast; ring
  have hq_ge4 : (4 : ℝ) ≤ (q : ℝ) := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hm_ge6 : 6 ≤ (u - 1) * g := by
    have : 3 ≤ u - 1 := by omega
    nlinarith
  have ht₀1_le_N1 : t₀ + 1 ≤ N + 1 := by
    have : (u - 1) * g ≤ (u + 1) * g := Nat.mul_le_mul_right g (by omega)
    omega
  -- Full binomial expansion of `q^(u*g) * (1 - 1/q)^N`
  have hbinom : (q : ℝ) ^ (u * g) * (1 - 1 / (q : ℝ)) ^ N =
      ∑ p ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) := by
    have hpow : (1 - 1 / (q : ℝ)) ^ N =
        ∑ p ∈ Finset.range (N + 1), (-1 / (q : ℝ)) ^ p * (Nat.choose N p : ℝ) := by
      rw [sub_eq_add_neg, add_comm (1 : ℝ), add_pow]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← zpow_natCast (q : ℝ) (u * g), Nat.cast_mul, zpow_sub₀ hq_pos.ne', zpow_natCast,
      show (-1 : ℝ) / (q : ℝ) = (-1) * (q : ℝ)⁻¹ by ring, mul_pow, inv_pow]
    field_simp [hq_pos.ne']
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun p ↦ (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p)) ht₀1_le_N1
  let k := t₀ + 1
  have hk_ge_m : (u - 1) * g ≤ k := hm_le_t₀1
  have hk_ge1 : 1 ≤ k := by omega
  let a : ℕ → ℝ := fun j ↦
    (Nat.choose N (k + j) : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - (k + j))
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by dsimp only [a]; positivity
  have ha_anti : ∀ j, a (j + 1) ≤ a j := by
    intro j
    dsimp only [a]
    by_cases hN_lt : N < k + j
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < k + (j + 1)), Nat.cast_zero, zero_mul]
      positivity
    · push Not at hN_lt
      have hchoose_rel : ((k + j + 1 : ℕ) : ℝ) * (Nat.choose N (k + (j + 1)) : ℝ) =
          ((N - (k + j) : ℕ) : ℝ) * (Nat.choose N (k + j) : ℝ) := by
        have hnat : (k + j + 1) * Nat.choose N (k + (j + 1)) =
            (N - (k + j)) * Nat.choose N (k + j) := by
          have h1 := Nat.choose_succ_right_eq N (k + j)
          rw [← (show k + j + 1 = k + (j + 1) by omega)]
          linarith
        exact_mod_cast hnat
      have hq_step : (q : ℝ) ^ ((u * g : ℤ) - ((k + (j + 1) : ℕ) : ℤ)) * (q : ℝ) =
          (q : ℝ) ^ ((u * g : ℤ) - ((k + j : ℕ) : ℤ)) := by
        rw [← zpow_add_one₀ hq_pos.ne']
        congr 1; push_cast; ring
      have hprod_pos : (0 : ℝ) < ((k + j + 1 : ℕ) : ℝ) * (q : ℝ) := by positivity
      have hN_sub_le : ((N - (k + j) : ℕ) : ℝ) ≤ ((k + j + 1 : ℕ) : ℝ) * (q : ℝ) := by
        have h1 : ((N - (k + j) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (k + j)
        have h2 : (N : ℝ) ≤ (q₀ : ℝ) * (g : ℝ) := by
          have : (N : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) := by exact_mod_cast hN_high
          simpa [Nat.cast_mul] using this
        have h3 : (q₀ : ℝ) * (g : ℝ) ≤ ((k + j + 1 : ℕ) : ℝ) * (q : ℝ) := by
          have hk_ge_g : (g : ℝ) ≤ ((k + j + 1 : ℕ) : ℝ) := by
            have : g ≤ (u - 1) * g := Nat.le_mul_of_pos_left g (by omega)
            exact_mod_cast (by omega : g ≤ k + j + 1)
          have hq₀_le_q : (q₀ : ℝ) ≤ (q : ℝ) := by nlinarith
          nlinarith [show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]
        linarith
      have hc_nonneg : 0 ≤ (Nat.choose N (k + j) : ℝ) *
          (q : ℝ) ^ ((u * g : ℤ) - ((k + j : ℕ) : ℤ)) := by positivity
      rw [← mul_le_mul_iff_of_pos_left hprod_pos]
      calc
        ((k + j + 1 : ℕ) : ℝ) * (q : ℝ) *
            ((Nat.choose N (k + (j + 1)) : ℝ) *
              (q : ℝ) ^ ((u * g : ℤ) - ((k + (j + 1) : ℕ) : ℤ)))
            = (((k + j + 1 : ℕ) : ℝ) * (Nat.choose N (k + (j + 1)) : ℝ)) *
                ((q : ℝ) ^ ((u * g : ℤ) - ((k + (j + 1) : ℕ) : ℤ)) * (q : ℝ)) := by ring
        _ = ((N - (k + j) : ℕ) : ℝ) * ((Nat.choose N (k + j) : ℝ) *
              (q : ℝ) ^ ((u * g : ℤ) - ((k + j : ℕ) : ℤ))) := by
            rw [hchoose_rel, hq_step]; ring
        _ ≤ (((k + j + 1 : ℕ) : ℝ) * (q : ℝ)) * ((Nat.choose N (k + j) : ℝ) *
              (q : ℝ) ^ ((u * g : ℤ) - ((k + j : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hN_sub_le hc_nonneg
  have htail_le : ∑ p ∈ Finset.Ico (t₀ + 1) (N + 1),
      (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) ≤ a 0 := by
    have hk_even : Even k := ht₀_odd.add_odd odd_one
    have hshift : ∑ p ∈ Finset.Ico k (N + 1),
        (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) =
        ∑ j ∈ Finset.range (N + 1 - k), (-1 : ℝ) ^ j * a j := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]; rw [pow_add, hk_even.neg_one_pow, one_mul]; push_cast; ring
    change ∑ p ∈ Finset.Ico k (N + 1),
      (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) ≤ a 0
    rw [hshift]
    exact alt_sum_le_head (N + 1 - k) ha_nonneg ha_anti
  have ha0_lt : a 0 < (q : ℝ) ^ ((u - 1) * g) := by
    dsimp only [a]
    rw [add_zero]
    have hch := choose_cast_le_exp_pow N k hk_ge1
    have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hbase_le : (N : ℝ) * Real.exp 1 / (k : ℝ) ≤ (q₀ : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
      have hN_le : (N : ℝ) ≤ (q₀ : ℝ) * (g : ℝ) := by
        have : (N : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) := by exact_mod_cast hN_high
        simpa [Nat.cast_mul] using this
      have hk_ge : (3 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by
        have : 3 * g ≤ k := le_trans (Nat.mul_le_mul_right g (by omega : 3 ≤ u - 1)) hk_ge_m
        have : ((3 * g : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        simpa [Nat.cast_mul] using this
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N,
        show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]
    have hpow_le : ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k ≤ (q₀ : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase_le k
    have hzpow_eq : (q : ℝ) ^ ((u * g : ℤ) - (k : ℤ)) =
        (q₀ : ℝ) ^ ((2 : ℤ) * ((u * g : ℤ) - (k : ℤ))) := by
      rw [hqR, ← zpow_natCast (q₀ : ℝ) 2, ← zpow_mul]; push_cast; rfl
    have hcomb : (q₀ : ℝ) ^ k * (q : ℝ) ^ ((u * g : ℤ) - (k : ℤ)) =
        (q₀ : ℝ) ^ ((2 : ℤ) * u * g - k) := by
      rw [hzpow_eq, ← zpow_natCast (q₀ : ℝ) k, ← zpow_add₀ (by linarith : (q₀ : ℝ) ≠ 0)]
      congr 1; ring
    have hexp_lt : ((2 : ℤ) * u * g - k) < ((2 * ((u - 1) * g) : ℕ) : ℤ) := by
      have hkZ : (((u - 1) * g : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge_m
      have hsub1 : (((u - 1) * g : ℕ) : ℤ) = ((u : ℤ) - 1) * g := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      have hsub2 : ((2 * ((u - 1) * g) : ℕ) : ℤ) = 2 * (((u : ℤ) - 1) * g) := by
        rw [Nat.cast_mul, hsub1]; norm_num
      nlinarith [show (4 : ℤ) ≤ (u : ℤ) by exact_mod_cast hu,
        show (2 : ℤ) ≤ (g : ℤ) by exact_mod_cast hg]
    have hfinal_zpow : (q₀ : ℝ) ^ ((2 : ℤ) * u * g - k) <
        (q₀ : ℝ) ^ ((2 * ((u - 1) * g) : ℕ) : ℤ) :=
      zpow_lt_zpow_right₀ (by linarith : (1 : ℝ) < (q₀ : ℝ)) hexp_lt
    have hq_rhs : (q₀ : ℝ) ^ ((2 * ((u - 1) * g) : ℕ) : ℤ) = (q : ℝ) ^ ((u - 1) * g) := by
      rw [zpow_natCast, pow_mul, hqR]
    calc
      (Nat.choose N k : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - (k : ℤ))
          ≤ ((N : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * (q : ℝ) ^ ((u * g : ℤ) - (k : ℤ)) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
      _ ≤ (q₀ : ℝ) ^ k * (q : ℝ) ^ ((u * g : ℤ) - (k : ℤ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (q₀ : ℝ) ^ ((2 : ℤ) * u * g - k) := hcomb
      _ < (q₀ : ℝ) ^ ((2 * ((u - 1) * g) : ℕ) : ℤ) := hfinal_zpow
      _ = (q : ℝ) ^ ((u - 1) * g) := hq_rhs
  have hmain_ge : 2 * (q : ℝ) ^ ((u - 1) * g) ≤ (q : ℝ) ^ (u * g) * (1 - 1 / (q : ℝ)) ^ N := by
    have hx1 : 1 / (q : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    have hexp1 := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 1 / (q : ℝ)) hx1
    have hexpN : Real.exp (-2 * (N : ℝ) / (q : ℝ)) ≤ (1 - 1 / (q : ℝ)) ^ N := by
      calc
        Real.exp (-2 * (N : ℝ) / (q : ℝ))
            = Real.exp ((N : ℕ) * (-2 * (1 / (q : ℝ)))) := by congr 1; ring
        _ = (Real.exp (-2 * (1 / (q : ℝ)))) ^ N := Real.exp_nat_mul _ N
        _ ≤ (1 - 1 / (q : ℝ)) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 N
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_q₀ : Real.log 2 ≤ Real.log (q₀ : ℝ) := Real.log_le_log (by norm_num) hq₀R
    have hlog_q : Real.log (q : ℝ) = 2 * Real.log (q₀ : ℝ) := by rw [hqR, Real.log_pow]; norm_num
    have h2_le_exp34 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      norm_num at hsum; linarith
    have hN_le : (N : ℝ) ≤ (q₀ : ℝ) * (g : ℝ) := by
      have : (N : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) := by exact_mod_cast hN_high
      simpa [Nat.cast_mul] using this
    have h2Nq : 2 * (N : ℝ) / (q : ℝ) ≤ (g : ℝ) := by
      rw [div_le_iff₀ hq_pos, hqR]; nlinarith [show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]
    have hdiff_ge : (3 / 4 : ℝ) ≤ (g : ℝ) * Real.log (q : ℝ) - 2 * (N : ℝ) / (q : ℝ) := by
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have hgl : (g : ℝ) * (2 * Real.log 2) ≤ (g : ℝ) * Real.log (q : ℝ) := by nlinarith
      nlinarith
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((g : ℝ) * Real.log (q : ℝ) - 2 * (N : ℝ) / (q : ℝ)) :=
      h2_le_exp34.trans (Real.exp_le_exp.mpr hdiff_ge)
    have hq_split : (q : ℝ) ^ (u * g) = (q : ℝ) ^ ((u - 1) * g) * (q : ℝ) ^ g := by
      rw [← pow_add]; congr 1
      calc
        u * g = (u - 1 + 1) * g := by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
        _ = (u - 1) * g + g := by ring
    have hqg_eq : (q : ℝ) ^ g = Real.exp ((g : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
    have hneg : -(2 * (N : ℝ) / (q : ℝ)) = -2 * (N : ℝ) / (q : ℝ) := by ring
    calc
      2 * (q : ℝ) ^ ((u - 1) * g)
          ≤ Real.exp ((g : ℝ) * Real.log (q : ℝ) - 2 * (N : ℝ) / (q : ℝ)) *
              (q : ℝ) ^ ((u - 1) * g) :=
            mul_le_mul_of_nonneg_right hexp_ge2 (by positivity)
      _ = ((q : ℝ) ^ ((u - 1) * g) * (q : ℝ) ^ g) * Real.exp (-2 * (N : ℝ) / (q : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, hqg_eq, hneg]; ring
      _ ≤ (q : ℝ) ^ (u * g) * (1 - 1 / (q : ℝ)) ^ N := by
            rw [← hq_split]; exact mul_le_mul_of_nonneg_left hexpN (by positivity)
  linarith

private lemma coeff_sub_sum_ofPoint_mem {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    {G : Divisor k F} {P : ι → Place k F}
    (hPinj : Function.Injective P) (hG : ∀ i, G.coeff (P i) = 0)
    {S : Finset ι} {i : ι} (hiS : i ∈ S) :
    (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff (P i) = -1 := by
  classical
  rw [WeilDivisor.coeff_sub, hG i]
  have hsum : (∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff (P i) = 1 := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · exact WeilDivisor.coeff_ofPoint_self (P i)
    · intro j _ hji
      exact WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
    · intro hi'
      exact absurd hiS hi'
  rw [hsum]
  ring

private lemma coeff_sub_sum_ofPoint_not_mem {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    {G : Divisor k F} {P : ι → Place k F}
    {S : Finset ι} {Q : Place k F} (hQ : ∀ i ∈ S, P i ≠ Q) :
    (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff Q = G.coeff Q := by
  classical
  rw [WeilDivisor.coeff_sub]
  have hsum : (∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff Q = 0 := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_zero]
    intro j hjS
    exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hQ j hjS h.symm)
  rw [hsum, sub_zero]

end Helpers

/-! ### Jin-Xing full-weight codeword bound and scaling -/

section TheoremAG1AndScaling

/-- Jin-Xing inclusion-exclusion lower bound on full-weight codewords in `\label{theorem:ag1}`:
for a one-point functional AG code `C = C_L(P, ((u + 1)g - 1) P_∞)` over `k` with `|k| = q₀^2`
(`q₀ ≥ 2`, `u ≥ 4`, `g ≥ 2`, `(q₀ - 1)g ≤ N ≤ q₀ g`, `(u + 1)g ≤ N`, and
`q₀^2 > 2(u + 1)^2 (r / ε)^2`), `C` has dimension `u g`, size `q^(u g)`, relative distance at
least `1 - ε / (r - 1)`, and at least `q^((u - 1)g)` codewords of full Hamming weight `N`. -/
theorem card_fullWeight_ge_of_functionField {k F : Type*} [Field k] [Fintype k] [DecidableEq k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {q₀ u r N : ℕ} {ε : ℝ} (hq₀ : 2 ≤ q₀) (hk_card : Fintype.card k = q₀ ^ 2)
    (hu : 4 ≤ u) (hr : 2 ≤ r) (hε : 0 < ε)
    (hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ))
    (hg : 2 ≤ genus k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {P : Fin N → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hP_avoid : ∀ i, P i ≠ P_inf)
    (hN_low : (q₀ - 1) * genus k F ≤ N) (hN_high : N ≤ q₀ * genus k F)
    (hN_deg : (u + 1) * genus k F ≤ N) :
    let G : Divisor k F := (((u + 1) * genus k F - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
    have hG : ∀ i, G.coeff (P i) = 0 := fun i ↦ by
      simp [G, hP_avoid i]
    let C := goppaEvalCode hP hG
    let q := q₀ ^ 2
    Module.finrank k C = u * genus k F ∧
      Nat.card C = q ^ (u * genus k F) ∧
      (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤
        (Set.hammingMinDist (C : Set (Fin N → k)) : ℝ) ∧
      (q : ℝ) ^ ((u - 1) * genus k F) ≤
        (Nat.card {c : C // hammingNorm c.1 = N} : ℝ) := by
  intro G hG C q
  classical
  set g := genus k F
  have hg' : 2 ≤ g := hg
  have hG_deg : Divisor.degree G = ((u + 1 : ℤ) * g - 1) := by
    have hpos1 : 1 ≤ (u + 1) * g := by nlinarith
    dsimp only [G]
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP_inf, Nat.cast_one, mul_one,
      Nat.cast_sub hpos1]
    push_cast; ring
  have hlow : 2 * (g : ℤ) - 2 < Divisor.degree G := by
    have hgZ : (2 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg'
    have huZ : (4 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    nlinarith
  have hhigh : Divisor.degree G < Fintype.card (Fin N) := by
    have : ((u + 1 : ℤ) * g) ≤ (N : ℤ) := by exact_mod_cast hN_deg
    rw [Fintype.card_fin]; omega
  have hfinrank : Module.finrank k C = u * g := by
    have hns := finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hG hlow hhigh
    have hns' : (Module.finrank k C : ℤ) = (u : ℤ) * g := by rw [hns, hG_deg]; ring
    exact_mod_cast hns'
  have _ : FiniteDimensional k (riemannRochSpace G) := finiteDimensional_riemannRochSpace hF G
  have _ : Finite (riemannRochSpace G) := Module.finite_of_finite k
  have _ : Fintype (riemannRochSpace G) := Fintype.ofFinite _
  have _ : Finite C := Finite.of_injective _ Subtype.val_injective
  have _ : Fintype C := Fintype.ofFinite _
  have hcardC : Nat.card C = q ^ (u * g) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := C), hk_card, hfinrank]
  have hC_ne_bot : C ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank k C = 0 := by rw [hbot, finrank_bot]
    nlinarith
  have hdist_bound :
      (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤ (Set.hammingMinDist (C : Set (Fin N → k)) : ℝ) := by
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    by_cases hε_ge : (r : ℝ) - 1 ≤ ε
    · have hle0 : 1 - ε / ((r : ℝ) - 1) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr1_pos]; linarith
      have hnonneg : (0 : ℝ) ≤ (Set.hammingMinDist (C : Set (Fin N → k)) : ℝ) := Nat.cast_nonneg _
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    · push Not at hε_ge
      have hGdistZ := sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hC_ne_bot
      rw [Fintype.card_fin] at hGdistZ
      have hGdistR : (N : ℝ) - ((u + 1 : ℝ) * (g : ℝ)) ≤
          (Set.hammingMinDist (C : Set (Fin N → k)) : ℝ) := by
        have h1 : ((N : ℤ) - ((u + 1 : ℤ) * g - 1) : ℤ) ≤
            (Set.hammingMinDist (C : Set (Fin N → k)) : ℤ) := by linarith [hGdistZ, hG_deg]
        have h2 : (N : ℝ) - ((u + 1 : ℝ) * (g : ℝ) - 1) ≤
            (Set.hammingMinDist (C : Set (Fin N → k)) : ℝ) := by exact_mod_cast h1
        linarith
      set X : ℝ := (u + 1 : ℝ) * (((r : ℝ) - 1) / ε)
      have hX_gt5 : 5 < X := by
        have hu1 : (5 : ℝ) ≤ (u + 1 : ℝ) := by
          have : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
          linarith
        have hrat : 1 < ((r : ℝ) - 1) / ε := (one_lt_div hε).mpr hε_ge
        nlinarith
      have hq₀_gt : X + 1 < (q₀ : ℝ) := by
        by_contra hle
        push Not at hle
        have hq₀_nonneg : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
        have hsq1 : (q₀ : ℝ) ^ 2 ≤ (X + 1) ^ 2 := by nlinarith
        have hsq2 : (X + 1) ^ 2 < 2 * X ^ 2 := by nlinarith
        have hrat_lt : ((r : ℝ) - 1) / ε < (r : ℝ) / ε :=
          div_lt_div_of_pos_right (by linarith) hε
        have hX_lt : X < (u + 1 : ℝ) * ((r : ℝ) / ε) :=
          mul_lt_mul_of_pos_left hrat_lt (by linarith)
        have hsq3 : 2 * X ^ 2 < 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 := by
          nlinarith [show 0 < X by linarith]
        have hq_cast : ((q₀ ^ 2 : ℕ) : ℝ) = (q₀ : ℝ) ^ 2 := by push_cast; ring
        linarith
      have hg_pos : (0 : ℝ) < (g : ℝ) := by
        have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg'
        linarith
      have hN_lowR : ((q₀ : ℝ) - 1) * (g : ℝ) ≤ (N : ℝ) := by
        have hsub : ((q₀ - 1 : ℕ) : ℝ) = (q₀ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q₀), Nat.cast_one]
        have hcast : (((q₀ - 1) * g : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_low
        rw [Nat.cast_mul, hsub] at hcast
        exact hcast
      have hXg : (u + 1 : ℝ) * (g : ℝ) ≤ (ε / ((r : ℝ) - 1)) * (N : ℝ) := by
        have h1 : X * (g : ℝ) ≤ ((q₀ : ℝ) - 1) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hg_pos.le
        have h2 : X * (g : ℝ) ≤ (N : ℝ) := h1.trans hN_lowR
        have h3 : (u + 1 : ℝ) * (g : ℝ) * ((r : ℝ) - 1) ≤ ε * (N : ℝ) := by
          have hXeq : X * (g : ℝ) = ((u + 1 : ℝ) * (g : ℝ) * ((r : ℝ) - 1)) / ε := by
            dsimp only [X]; ring
          rw [hXeq, div_le_iff₀ hε, mul_comm (N : ℝ) ε] at h2
          exact h2
        rw [div_mul_eq_mul_div, le_div_iff₀ hr1_pos]
        linarith
      linarith
  refine ⟨hfinrank, hcardC, hdist_bound, ?_⟩
  have hev_inj := goppaEvalLinearMap_injective_of_degree_lt hF hPinj hP hG hhigh
  let Z : Fin N → Finset (riemannRochSpace G) := fun i ↦
    Finset.univ.filter fun f ↦ goppaEvalLinearMap hP hG f i = 0
  have hbij : (Finset.univ \ Finset.univ.biUnion Z).card =
      Nat.card {c : C // hammingNorm c.1 = N} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij
      (fun (f : riemannRochSpace G) (_ : f ∈ Finset.univ \ Finset.univ.biUnion Z) ↦
        (⟨goppaEvalLinearMap hP hG f, mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩⟩ : C)) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hammingNorm]
      have hall : ∀ i : Fin N, goppaEvalLinearMap hP hG f i ≠ 0 := fun i hi ↦
        hf.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩⟩
      have hfilt : (Finset.univ.filter fun i : Fin N ↦ goppaEvalLinearMap hP hG f i ≠ 0) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall i
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    · intro f₁ _ f₂ _ heq
      exact hev_inj (congrArg Subtype.val heq)
    · intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨f, hf_eq⟩ := mem_goppaEvalCode_iff.mp c.2
      refine ⟨f, ?_, Subtype.ext hf_eq⟩
      rw [Finset.mem_sdiff, Finset.mem_biUnion]
      refine ⟨Finset.mem_univ f, ?_⟩
      rintro ⟨i, -, hiZ⟩
      dsimp only [Z] at hiZ
      rw [Finset.mem_filter] at hiZ
      have hsub : (Finset.univ.filter fun j : Fin N ↦ c.1 j ≠ 0) ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rintro rfl
        rw [← hf_eq] at hj
        exact hj.2 hiZ.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hnorm : (Finset.univ.filter fun j : Fin N ↦ c.1 j ≠ 0).card = N := hc.2
      have hiN : (i : ℕ) < N := i.2
      omega
  set m := (u - 1) * g
  have hm_ge6 : 6 ≤ m := by
    dsimp only [m]
    have : 3 ≤ u - 1 := by omega
    nlinarith
  let t₀ := if Odd m then m else m - 1
  have ht₀_odd : Odd t₀ := by
    dsimp only [t₀]
    split_ifs with h
    · exact h
    · rw [Nat.not_odd_iff_even] at h
      obtain ⟨r', hr'⟩ := h
      exact ⟨r' - 1, by omega⟩
  have ht₀_le : t₀ ≤ m := by dsimp only [t₀]; split_ifs <;> omega
  have hm_le_t₀1 : m ≤ t₀ + 1 := by dsimp only [t₀]; split_ifs <;> omega
  have hm_le_ug : m ≤ u * g := Nat.mul_le_mul_right g (by omega)
  have hinter_card : ∀ (p : ℕ) (_ : p ≤ t₀) (S : Finset (Fin N)),
      S.card = p → (interSet Finset.univ Z S).card = q ^ (u * g - p) := by
    intro p hp S hScard
    let D_S : Divisor k F := ∑ i ∈ S, WeilDivisor.ofPoint (P i)
    let GS : Divisor k F := G - D_S
    have hD_S_nonneg : 0 ≤ D_S := Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)
    have hGS_le : GS ≤ G := sub_le_self G hD_S_nonneg
    have hD_S_deg : Divisor.degree D_S = p := by
      dsimp only [D_S]; rw [map_sum]; simp [hP, hScard]
    have hGS_deg : Divisor.degree GS = (u + 1 : ℤ) * g - 1 - p := by
      rw [Divisor.degree_sub, hG_deg, hD_S_deg]
    have hGS_low : 2 * (g : ℤ) - 1 ≤ Divisor.degree GS := by
      have : (p : ℤ) ≤ ((u - 1) * g : ℕ) := by exact_mod_cast (hp.trans ht₀_le)
      have hsub : (((u - 1) * g : ℕ) : ℤ) = ((u : ℤ) - 1) * g := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      rw [hsub] at this
      linarith
    have hGS_dim : GS.dim = u * g - p := by
      have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex hGS_low
      have hsub : ((u * g - p : ℕ) : ℤ) = (u : ℤ) * g - p :=
        Nat.cast_sub (hp.trans (ht₀_le.trans hm_le_ug))
      have h1 : (GS.dim : ℤ) = ((u * g - p : ℕ) : ℤ) := by rw [hrr, hGS_deg, hsub]; ring
      exact_mod_cast h1
    let subM : Submodule k (riemannRochSpace G) :=
      (riemannRochSpace GS).submoduleOf (riemannRochSpace G)
    have _ : Finite subM := Finite.of_injective _ Subtype.val_injective
    have _ : Fintype subM := Fintype.ofFinite _
    have hsubM_finrank : Module.finrank k subM = u * g - p := by
      have heq := (Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono hGS_le)).finrank_eq
      rw [heq, ← Divisor.dim_def GS, hGS_dim]
    have hsubM_card : Nat.card subM = q ^ (u * g - p) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := subM), hk_card,
        hsubM_finrank]
    have hset_eq : interSet Finset.univ Z S = Finset.univ.filter fun f : riemannRochSpace G ↦
        f ∈ subM := by
      ext f
      simp only [mem_interSet, Finset.mem_univ, true_and, Finset.mem_filter]
      change (∀ i ∈ S, f ∈ Z i) ↔ f.1 ∈ riemannRochSpace GS
      refine ⟨fun hf ↦ mem_riemannRochSpace_iff.mpr fun Q ↦ ?_, fun hf i hiS ↦ ?_⟩
      · by_cases hQ : ∃ i ∈ S, P i = Q
        · obtain ⟨i, hiS, rfl⟩ := hQ
          have hval_lt : (P i).valuation f.1 < 1 := by
            have h0 : goppaEvalLinearMap hP hG f i = 0 := (Finset.mem_filter.mp (hf i hiS)).2
            rwa [goppaEvalLinearMap_apply,
              (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i)] at h0
          rw [coeff_sub_sum_ofPoint_mem hPinj hG hiS]
          rcases eq_or_ne f.1 0 with hf0 | hf0
          · simp [hf0]
          · have hord := ((P i).valuation_lt_one_iff_ord_pos hf0).mp hval_lt
            rw [(P i).valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp]
            omega
        · push Not at hQ
          rw [coeff_sub_sum_ofPoint_not_mem hQ]
          exact mem_riemannRochSpace_iff.mp f.2 Q
      · dsimp only [Z]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ f, ?_⟩
        rw [goppaEvalLinearMap_apply, (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i)]
        have h1 := mem_riemannRochSpace_iff.mp hf (P i)
        rw [coeff_sub_sum_ofPoint_mem hPinj hG hiS] at h1
        exact h1.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    have hcard_filt :
        (Finset.univ.filter fun f : riemannRochSpace G ↦ f ∈ subM).card = Fintype.card subM :=
      (Fintype.card_subtype _).symm
    rw [hset_eq, hcard_filt, ← Nat.card_eq_fintype_card, hsubM_card]
  have hbonf := card_sdiff_biUnion_ge_of_odd (Finset.univ : Finset (riemannRochSpace G)) Z ht₀_odd
  have htrunc : ∑ p ∈ Finset.range (t₀ + 1), (-1 : ℝ) ^ p *
        ∑ S ∈ Finset.univ.powersetCard p, ((interSet Finset.univ Z S).card : ℝ) =
      ∑ p ∈ Finset.range (t₀ + 1),
        (-1 : ℝ) ^ p * (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : p ≤ t₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hsumS : ∑ S ∈ Finset.univ.powersetCard p, ((interSet Finset.univ Z S).card : ℝ) =
        (Nat.choose N p : ℝ) * (q : ℝ) ^ ((u * g : ℤ) - p) := by
      have hterm : ∀ S ∈ Finset.univ.powersetCard p,
          ((interSet Finset.univ Z S).card : ℝ) = (q : ℝ) ^ ((u * g : ℤ) - p) := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [hinter_card p hp_le S hS.2, Nat.cast_pow,
          ← zpow_natCast (q : ℝ) (u * g - p),
          Nat.cast_sub (hp_le.trans (ht₀_le.trans hm_le_ug)), Nat.cast_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsumS]
    ring
  have hanalytic := jin_xing_analytic_bound hq₀ hu hg' hN_high hN_deg ht₀_odd ht₀_le hm_le_t₀1
  have hbijR : (Nat.card {c : C // hammingNorm c.1 = N} : ℝ) =
      ((Finset.univ \ Finset.univ.biUnion Z).card : ℝ) := by exact_mod_cast hbij.symm
  linarith

/-- For every prime power `q₀`, there exists a finite field `k` of cardinality `q₀ ^ 2`. -/
theorem exists_finiteField_card_eq_sq {q₀ : ℕ} (hq₀ : IsPrimePow q₀) :
    ∃ (k : Type) (_ : Field k) (_ : Fintype k), Fintype.card k = q₀ ^ 2 := by
  rw [isPrimePow_nat_iff] at hq₀
  obtain ⟨p, m, hp, hm, hpm⟩ := hq₀
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p (2 * m)) := Fintype.ofFinite _
  refine ⟨GaloisField p (2 * m), inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * m) (by omega),
    mul_comm 2 m, pow_mul, hpm]

/-- Unconditional explicit family of functional AG codes over any finite field `k` of
cardinality `q = q₀^2` (`u ≥ 4`, `r ≥ 2`, `ε > 0`, `u + 2 ≤ q₀`, and
`q > 2 (u + 1)^2 (r / ε)^2`), instantiated via the Garcia--Stichtenoth optimal tower
(`PaperLib.FieldTheory.FunctionField.GarciaStichtenoth{Tower,Places}` and
`Papers.arxiv_1807_01166.GarciaStichtenothGenus`). For every `n : ℕ`, the code has genus
`g n ≥ 2` (strictly increasing), length `N n = (q₀ - 1) * g n` (strictly increasing, achieving
exact ratio `g n / N n = 1 / (√q - 1)`), dimension `u * g n`, cardinality `q^(u * g n)`,
relative distance at least `1 - ε / (r - 1)`, and at least `q^((u - 1) * g n)` full-weight
codewords. -/
theorem exists_agCode_family_over_field {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {q₀ u r : ℕ} {ε : ℝ} (hk_card : Fintype.card k = q₀ ^ 2)
    (hu : 4 ≤ u) (hr : 2 ≤ r) (hε : 0 < ε) (hq₀_u : u + 2 ≤ q₀)
    (hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ)) :
    ∃ (g N : ℕ → ℕ) (C : ∀ n, LinearCode k (Fin (N n))),
      StrictMono g ∧
      StrictMono N ∧
      ∀ n, 2 ≤ g n ∧
        N n = (q₀ - 1) * g n ∧
        Module.finrank k (C n) = u * g n ∧
        Nat.card (C n) = (q₀ ^ 2) ^ (u * g n) ∧
        (1 - ε / ((r : ℝ) - 1)) * (N n : ℝ) ≤
          (Set.hammingMinDist (C n : Set (Fin (N n) → k)) : ℝ) ∧
        ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g n)) ≤
          (Nat.card {c : C n // hammingNorm c.1 = N n} : ℝ) := by
  have hq₀ : 2 ≤ q₀ := by omega
  let g : ℕ → ℕ := fun n ↦ gsGenus q₀ (n + 1)
  let N : ℕ → ℕ := fun n ↦ (q₀ - 1) * g n
  have hg_mono : StrictMono g := gsGenus_strictMono hq₀
  have hN_mono : StrictMono N := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_left (hg_mono hab) (by omega)
  have hg0_ge2 : 2 ≤ g 0 := by
    dsimp only [g]
    rw [gsGenus_def]
    have hq₀1 : 5 ≤ q₀ - 1 := by omega
    norm_num
    nlinarith
  have hg_ge2 : ∀ n, 2 ≤ g n := fun n ↦ hg0_ge2.trans (hg_mono.monotone (Nat.zero_le n))
  have hex_code : ∀ n : ℕ, ∃ C : LinearCode k (Fin (N n)),
      Module.finrank k C = u * g n ∧
      Nat.card C = (q₀ ^ 2) ^ (u * g n) ∧
      (1 - ε / ((r : ℝ) - 1)) * (N n : ℝ) ≤
        (Set.hammingMinDist (C : Set (Fin (N n) → k)) : ℝ) ∧
      ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g n)) ≤
        (Nat.card {c : C // hammingNorm c.1 = N n} : ℝ) := by
    intro n
    set m : ℕ := n + 1
    let F := FunctionField.GarciaStichtenoth.fullField k q₀ m
    have hF : IsFunctionField k F :=
      FunctionField.GarciaStichtenoth.fullField_isFunctionField k hk_card m
    have hex : IsIntegrallyClosedIn k F :=
      FunctionField.GarciaStichtenoth.fullField_isIntegrallyClosedIn k hk_card m
    have hgen : genus k F = g n :=
      genus_fullField_eq k hk_card m
    let P_inf : Place k F :=
      FunctionField.GarciaStichtenoth.fullFieldInftyPlace k hk_card m
    have hP_inf : P_inf.degree = 1 :=
      FunctionField.GarciaStichtenoth.degree_fullFieldInftyPlace k hk_card m
    let S : Finset (Fin (m + 1) → k) :=
      FunctionField.GarciaStichtenoth.splittingTupleSet k hk_card m
    have hS_card : S.card = q₀ ^ (m + 1) * (q₀ - 1) :=
      FunctionField.GarciaStichtenoth.card_splittingTupleSet k hk_card m
    have hg_le : g n ≤ q₀ ^ (m + 1) :=
      gsGenus_le q₀ m
    have hN_le_S : N n ≤ S.card := by
      dsimp only [N]
      rw [hS_card, mul_comm]
      exact Nat.mul_le_mul_right (q₀ - 1) hg_le
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hN_le_S
    let eT : Fin (N n) ≃ T := (T.equivFinOfCardEq hT_card).symm
    let P : Fin (N n) → Place k F := fun i ↦
      FunctionField.GarciaStichtenoth.fullFieldEvalPlace k hk_card (eT i).1
        (FunctionField.GarciaStichtenoth.isTowerEvalTuple_of_mem_splittingTupleSet
          hk_card (hT_sub (eT i).2))
    have hPinj : Function.Injective P := by
      intro i j hij
      let ti : {a : Fin (m + 1) → k // FunctionField.GarciaStichtenoth.IsTowerEvalTuple q₀ m a} :=
        ⟨(eT i).1, FunctionField.GarciaStichtenoth.isTowerEvalTuple_of_mem_splittingTupleSet
          hk_card (hT_sub (eT i).2)⟩
      let tj : {a : Fin (m + 1) → k // FunctionField.GarciaStichtenoth.IsTowerEvalTuple q₀ m a} :=
        ⟨(eT j).1, FunctionField.GarciaStichtenoth.isTowerEvalTuple_of_mem_splittingTupleSet
          hk_card (hT_sub (eT j).2)⟩
      have hsub_eq : ti = tj :=
        FunctionField.GarciaStichtenoth.fullFieldEvalPlace_injective k hk_card m hij
      have hval : (eT i).1 = (eT j).1 := congrArg (fun x ↦ x.1) hsub_eq
      exact eT.injective (Subtype.ext hval)
    have hP : ∀ i, (P i).degree = 1 := fun i ↦
      FunctionField.GarciaStichtenoth.degree_fullFieldEvalPlace k hk_card _ _
    have hP_avoid : ∀ i, P i ≠ P_inf := fun i ↦
      FunctionField.GarciaStichtenoth.fullFieldEvalPlace_ne_infty k hk_card _ _
    have hg_F : 2 ≤ genus k F := hgen ▸ hg_ge2 n
    have hN_low : (q₀ - 1) * genus k F ≤ N n := by rw [hgen]
    have hN_high : N n ≤ q₀ * genus k F := by
      rw [hgen]
      exact Nat.mul_le_mul_right (g n) (by omega)
    have hN_deg : (u + 1) * genus k F ≤ N n := by
      rw [hgen]
      exact Nat.mul_le_mul_right (g n) (by omega)
    have hres := card_fullWeight_ge_of_functionField hF hex hq₀ hk_card hu hr hε hq_bound
      hg_F hP_inf hPinj hP hP_avoid hN_low hN_high hN_deg
    let G : Divisor k F := (((u + 1) * genus k F - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
    have hG : ∀ i, G.coeff (P i) = 0 := fun i ↦ by simp [G, hP_avoid i]
    refine ⟨goppaEvalCode hP hG, ?_, ?_, ?_, ?_⟩
    · rw [← hgen]; exact hres.1
    · rw [← hgen]; exact hres.2.1
    · exact hres.2.2.1
    · rw [← hgen]
      have hq_cast : ((q₀ ^ 2 : ℕ) : ℝ) = ((q₀ : ℝ) ^ 2) := by push_cast; ring
      simpa only [hq_cast] using hres.2.2.2
  refine ⟨g, N, fun n ↦ Classical.choose (hex_code n), hg_mono, hN_mono, fun n ↦ ?_⟩
  have hspec := Classical.choose_spec (hex_code n)
  exact ⟨hg_ge2 n, rfl, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- Counterexample showing that literal Theorem 3.3 (`\label{theorem:ag1}`,
`tau-optimal-repair.tex:90-92` and line 172) fails without the lower bound `u + 2 ≤ q₀` (or
equivalently an upper bound on `ε`): at `q₀ = 2` (`q = 4`), `u = 4`, `r = 2`, `ε = 100`, we
have `IsPrimePow 2` and `2 (u + 1)^2 (r / ε)^2 < q`, yet line 172's inequality
`((u + 1) (r - 1) / ε + 1)^2 ≤ 2 (u + 1)^2 (r / ε)^2` is false, and for every finite field `k`
of cardinality `4`, every `g ≥ 1`, and every `C : LinearCode k (Fin ((2 - 1) * g))`,
`Module.finrank k C ≠ 4 * g` (since `Module.finrank k C ≤ g < 4 * g`). -/
theorem theorem_ag1_largeEps_counterexample :
    IsPrimePow 2 ∧
    2 * (((4 : ℕ) + 1 : ℝ) ^ 2) * (((2 : ℕ) : ℝ) / 100) ^ 2 < ((2 ^ 2 : ℕ) : ℝ) ∧
    ¬ ((((4 : ℕ) + 1 : ℝ) * (((2 : ℕ) : ℝ) - 1) / 100 + 1) ^ 2 ≤
        2 * (((4 : ℕ) + 1 : ℝ) ^ 2) * (((2 : ℕ) : ℝ) / 100) ^ 2) ∧
    ∀ (k : Type*) [Field k] [Fintype k] (_ : Fintype.card k = 2 ^ 2)
      (g : ℕ) (_ : 1 ≤ g) (C : LinearCode k (Fin ((2 - 1) * g))),
      Module.finrank k C ≠ 4 * g := by
  refine ⟨Nat.Prime.isPrimePow Nat.prime_two, by norm_num, by norm_num, ?_⟩
  intro k _ _ _ g hg C
  have hle := Submodule.finrank_le C
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Unconditional formalization of Theorem 3.3: for every `u ≥ 4`,
`r ≥ 2`, `ε > 0`, and square prime power `q = q₀^2 > 2 (u + 1)^2 (r / ε)^2` satisfying the
sharp threshold `u + 2 ≤ q₀` (necessary as shown by `theorem_ag1_largeEps_counterexample`),
there exists a finite field `k` of size `q` and an explicit infinite family of AG codes over `k`
with strictly increasing genera `g n ≥ 2` and lengths `N n = (q₀ - 1) * g n`, dimension
`u * g n`, size `q^(u * g n)`, relative distance at least `1 - ε / (r - 1)`, and at least
`q^((u - 1) * g n)` full-weight codewords. -/
theorem exists_agCode_family {q₀ u r : ℕ} {ε : ℝ}
    (hq₀_pp : IsPrimePow q₀) (hu : 4 ≤ u) (hr : 2 ≤ r)
    (hε : 0 < ε) (hq₀_u : u + 2 ≤ q₀)
    (hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ)) :
    ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k)
      (g N : ℕ → ℕ) (C : ∀ n, LinearCode k (Fin (N n))),
      Fintype.card k = q₀ ^ 2 ∧
      StrictMono g ∧
      StrictMono N ∧
      ∀ n, 2 ≤ g n ∧
        N n = (q₀ - 1) * g n ∧
        Module.finrank k (C n) = u * g n ∧
        Nat.card (C n) = (q₀ ^ 2) ^ (u * g n) ∧
        (1 - ε / ((r : ℝ) - 1)) * (N n : ℝ) ≤
          (Set.hammingMinDist (C n : Set (Fin (N n) → k)) : ℝ) ∧
        ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g n)) ≤
          (Nat.card {c : C n // hammingNorm c.1 = N n} : ℝ) := by
  obtain ⟨k, hk_field, hk_fin, hk_card⟩ := exists_finiteField_card_eq_sq hq₀_pp
  let hk_dec : DecidableEq k := Classical.decEq k
  obtain ⟨g, N, C, hg_mono, hN_mono, hprops⟩ :=
    @exists_agCode_family_over_field k hk_field hk_fin hk_dec q₀ u r ε
      hk_card hu hr hε hq₀_u hq_bound
  exact ⟨k, hk_field, hk_fin, hk_dec, g, N, C, hk_card, hg_mono, hN_mono, hprops⟩

/-- Corollary of `exists_agCode_family` under `0 < ε ≤ r` (which covers all practical repair
tolerances `ε ∈ (0, 1]`): the inequality `q₀^2 > 2 (u + 1)^2 (r / ε)^2` automatically implies
`u + 2 ≤ q₀`. -/
theorem exists_agCode_family_of_le_r {q₀ u r : ℕ} {ε : ℝ}
    (hq₀_pp : IsPrimePow q₀) (hu : 4 ≤ u) (hr : 2 ≤ r)
    (hε : 0 < ε) (hε_le : ε ≤ (r : ℝ))
    (hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ)) :
    ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k)
      (g N : ℕ → ℕ) (C : ∀ n, LinearCode k (Fin (N n))),
      Fintype.card k = q₀ ^ 2 ∧
      StrictMono g ∧
      StrictMono N ∧
      ∀ n, 2 ≤ g n ∧
        N n = (q₀ - 1) * g n ∧
        Module.finrank k (C n) = u * g n ∧
        Nat.card (C n) = (q₀ ^ 2) ^ (u * g n) ∧
        (1 - ε / ((r : ℝ) - 1)) * (N n : ℝ) ≤
          (Set.hammingMinDist (C n : Set (Fin (N n) → k)) : ℝ) ∧
        ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g n)) ≤
          (Nat.card {c : C n // hammingNorm c.1 = N n} : ℝ) := by
  have hq₀_u : u + 2 ≤ q₀ := by
    have hrat_ge1 : (1 : ℝ) ≤ (r : ℝ) / ε := (one_le_div hε).mpr hε_le
    have hrat_sq : (1 : ℝ) ≤ ((r : ℝ) / ε) ^ 2 := by nlinarith
    have huR : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hsq_lt : ((u + 2 : ℝ) ^ 2) < 2 * ((u + 1 : ℝ) ^ 2) := by nlinarith
    have hq_cast : ((q₀ ^ 2 : ℕ) : ℝ) = (q₀ : ℝ) ^ 2 := by push_cast; ring
    have hlt_sq : ((u + 2 : ℝ) ^ 2) < (q₀ : ℝ) ^ 2 := by nlinarith
    have hltR : (u + 2 : ℝ) < (q₀ : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (q₀ : ℝ) from Nat.cast_nonneg q₀]
    have hltN : u + 2 < q₀ := by exact_mod_cast hltR
    omega
  exact exists_agCode_family hq₀_pp hu hr hε hq₀_u hq_bound

/-- Existence of a square prime power `q = (p ^ m) ^ 2 > 2 (u + 1)^2 (r / ε)^2`. -/
theorem exists_primePower_sq_gt_threshold (r u : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 ≤ m ∧
      2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < (((p ^ m) ^ 2 : ℕ) : ℝ) := by
  have hdiv : 0 ≤ (r : ℝ) / ε := div_nonneg (Nat.cast_nonneg r) hε.le
  have hnonneg : 0 ≤ 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2)
  refine ⟨2, B + 1, Nat.prime_two, by omega, ?_⟩
  have hlt1 : B < B + 1 := Nat.lt_succ_self B
  have hlt2 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  have hle3 : 2 ^ (B + 1) ≤ (2 ^ (B + 1)) ^ 2 :=
    Nat.le_self_pow (by decide : 2 ≠ 0) (2 ^ (B + 1))
  have hltR : (B : ℝ) < (((2 ^ (B + 1)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (lt_trans hlt1 hlt2).trans_le hle3
  linarith [hnonneg]

/-- Asymptotic subpacketization and field-size scaling identities for the outer/inner concatenated
code in `\label{Lemma:inffamily}`: when `N = (q₀ - 1) g`, `q = q₀^2`, and `ℒ = N s^q`,
`log(q^(u g)) = u ℒ / (s^q (q₀ - 1)) log q` and `q^(u g) (q s)^2 + 2 ≤ ((q s)^2 + 2) q^(u g)`. -/
theorem subpacketization_and_fieldSize_scaling {q₀ u g s N : ℕ} (hq₀ : 2 ≤ q₀) (hs : 1 ≤ s)
    (hN : N = (q₀ - 1) * g) :
    let q := q₀ ^ 2
    let C_const := (q * s) ^ 2 + 2
    Real.log ((q : ℝ) ^ (u * g)) =
      (u : ℝ) * ((N * (s ^ q) : ℕ) : ℝ) / (((s ^ q : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) *
        Real.log (q : ℝ) ∧
      q ^ (u * g) * (q * s) ^ 2 + 2 ≤ C_const * q ^ (u * g) := by
  intro q C_const
  refine ⟨?_, ?_⟩
  · have hq₀_sub1 : ((q₀ - 1 : ℕ) : ℝ) = (q₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q₀), Nat.cast_one]
    have hsq_ne : (((s ^ q : ℕ) : ℝ)) ≠ 0 := by
      have : 1 ≤ s ^ q := Nat.one_le_pow q s hs
      positivity
    have hq₀_ne : (q₀ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
      linarith
    rw [Real.log_pow, hN, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hq₀_sub1]
    field_simp [hsq_ne, hq₀_ne]
  · have hq_pos : 1 ≤ q := Nat.one_le_pow 2 q₀ (by omega)
    have hpow_pos : 1 ≤ q ^ (u * g) := Nat.one_le_pow (u * g) q hq_pos
    dsimp only [C_const]
    nlinarith

end TheoremAG1AndScaling

end Papers.arxiv_1807_01166
