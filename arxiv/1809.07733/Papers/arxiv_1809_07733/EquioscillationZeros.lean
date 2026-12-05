module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Reverse Markov- and
   Bernstein-type inequalities for incomplete polynomials", arXiv:1809.07733 (v1),
   https://arxiv.org/abs/1809.07733. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_1809_07733.Defs

import PaperLib.Analysis.Approximation.WeightedChebyshev.Alternation
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial

/-!
# Equioscillating Incomplete and Müntz–Chebyshev Polynomials and Zero Upper Bounds

Construction and uniqueness of the equioscillating incomplete polynomial $q_n$ on $[-1, 1]$ and the
Müntz–Chebyshev polynomial $T_{\nu,\kappa}$ on $[0, 1]$, together with Chebyshev zero comparison
upper bounds and quadratic gap estimates near $1$, proved under standard Lean axioms.

## Main declarations

- `not_exists_unscaled_incompleteEquioscPoly`: counterexample showing that the unscaled monic
  ansatz $(x + 1)^{n-k} \prod_{j=1}^k (x - \rho_j)$ cannot equioscillate between $-1$ and $1$ on
  $[-1, 1]$ at $k = 1$, $m = 1$ ($n = 3$).
- `incompleteEquioscPoly`, `incompleteEquioscRoot`: the uniquely normalized incomplete polynomial
  $q_n(x) = c (x + 1)^{k+m} \prod_{j=1}^k (x - \rho_j)$ equioscillating $k + 1$ times between
  $-1$ and $1$ on $[-1, 1]$, and its strictly decreasing zeros $\rho_1 > \dots > \rho_k$ in
  $(-1, 1)$, with uniqueness theorem `eq_incompleteEquioscPoly_of_equiosc`.
- `equioscZeroGapConst`, `incompleteEquioscRoot_le_gammaNode`, `incompleteEquioscRoot_le_one_sub`,
  `lemma_3_7`: upper bound $\rho_j \le \gamma_j$ via de la Vallée-Poussin sign alternation against
  a shifted even-degree Chebyshev polynomial, and quadratic gap bound
  $\rho_j \le 1 - c_4 j^2 / (nk)$ with $c_4 = 1/32$.
- `muntzChebyshev`, `muntzChebyshevRoot`: the Chebyshev polynomial $T_{\nu,\kappa}$ on $[0, 1]$ for
  the Müntz space $\mathrm{span}\{x^\nu, \dots, x^{\nu+\kappa}\}$ normalized by
  $T_{\nu,\kappa}(1) = 1$, its strictly decreasing zeros $\beta_1 > \dots > \beta_\kappa$ in
  $(0, 1)$, its unit supremum norm, extremal leading-coefficient characterization, zero count bound
  in `openUnitDiameterDisk`, and affine relation to `incompleteEquioscPoly`.
- `not_lemma_3_8_second_ineq_same_const`, `muntzChebyshevRoot_le_one_sub`, `lemma_3_8_repaired`:
  reversal of the second inequality in the stated chain when the same constant $c_4 > 0$ is kept in
  both denominators, and the sharp repaired chain with $c_4 / 2$ in the second bound.

## Source correspondence

- Section 3 of Tamás Erdélyi, *Reverse Markov- and Bernstein-type inequalities for incomplete
  polynomials*, `arXiv:1809.07733v1`:
  - Equioscillating polynomial $q_n$ and zeros $\rho_j$: `incompleteEquioscPoly`,
    `incompleteEquioscRoot`, `exists_equiosc_incompleteEquioscPoly`,
    `eq_incompleteEquioscPoly_of_equiosc`.
  - Lemma 3.7: `equioscZeroGapConst`, `incompleteEquioscRoot_le_gammaNode`,
    `incompleteEquioscRoot_le_one_sub`, `lemma_3_7`.
  - Müntz–Chebyshev polynomial $T_{\nu,\kappa}$ and zeros $\beta_j$: `muntzChebyshev`,
    `muntzChebyshevRoot`, `exists_equiosc_muntzChebyshev`,
    `muntzChebyshev_roots_in_openUnitDiameterDisk`.
  - Lemma 3.8: `muntzChebyshevRoot_le_one_sub`, `lemma_3_8_repaired`.

## Implementation notes

- Section 3 (p. 4 of `arXiv:1809.07733v1`): the display
  $q_n(x) = (x + 1)^{n-k} \prod_{j=1}^k (x - \rho_j)$ omits the positive leading normalization
  factor $c > 0$ needed for $q_n$ to equioscillate with unit norm between $-1$ and $1$ on $[-1, 1]$
  (`not_exists_unscaled_incompleteEquioscPoly`). Including $c > 0$ makes $q_n$ exist uniquely
  (`incompleteEquioscPoly`, `eq_incompleteEquioscPoly_of_equiosc`) without affecting $\rho_j$.
- Lemma 3.8 (p. 4 of `arXiv:1809.07733v1`): for $c_4 > 0$ and $1 \le \kappa \le \nu - 1$, since
  $\nu + \kappa > \nu$, the second inequality in
  $1 - c_4 j^2 / ((\nu + \kappa)\kappa) \le 1 - c_4 j^2 / (\nu\kappa)$ goes in the opposite
  direction (`not_lemma_3_8_second_ineq_same_const`). Because $\nu + \kappa < 2\nu$, replacing the
  second constant by $c_4 / 2$ restores the inequality chain (`lemma_3_8_repaired`).
-/

public section

namespace Papers.arxiv_1809_07733

open Polynomial

/-! ### Unscaled equioscillation counterexample and general weighted Chebyshev helpers -/

/-- No unscaled polynomial of the form $q(x) = (x + 1)^2 (x - \rho)$ ($n = 3$, $k = 1$, $m = 1$)
can attain $q(x_0) = 1$ at $x_0 = 1$ and $q(x_1) = -1$ at $x_1 \in (-1, 1)$. -/
theorem not_exists_unscaled_incompleteEquioscPoly :
    ¬ ∃ (ρ : ℝ) (x₀ x₁ : ℝ), 1 = x₀ ∧ x₁ < x₀ ∧ -1 < x₁ ∧
      let q : ℝ[X] := (X + 1) ^ 2 * (X - C ρ)
      q.eval x₀ = 1 ∧ q.eval x₀ = supNormOn (Set.Icc (-1) 1) (fun t ↦ q.eval t) ∧
      q.eval x₁ = -1 := by
  rintro ⟨ρ, x₀, x₁, rfl, hx₁_lt, hx₁_gt, hq₀, -, hq₁⟩
  have h0 : (1 + 1 : ℝ) ^ 2 * (1 - ρ) = 1 := by
    simpa [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one, eval_C] using hq₀
  have hρ : ρ = 3 / 4 := by linarith
  have h1 : (x₁ + 1) ^ 2 * (x₁ - ρ) = -1 := by
    simpa [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one, eval_C] using hq₁
  rw [hρ] at h1
  have hpos : 0 ≤ (x₁ - 1 / 6) ^ 2 * (x₁ + 19 / 12) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

private lemma roots_prod_X_sub_C_eq_ofFn {k : ℕ} (ρ : Fin k → ℝ) :
    (∏ j : Fin k, (X - C (ρ j))).roots = (List.ofFn ρ : Multiset ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_castSucc, List.ofFn_succ', List.concat_eq_append]
      have hmon : (∏ i : Fin n, (X - C (ρ i.castSucc))).Monic :=
        monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
      have hmul_ne : (∏ i : Fin n, (X - C (ρ i.castSucc))) * (X - C (ρ (Fin.last n))) ≠ 0 :=
        mul_ne_zero hmon.ne_zero (X_sub_C_ne_zero _)
      rw [roots_mul hmul_ne, ih (fun i ↦ ρ i.castSucc), roots_X_sub_C, ← Multiset.coe_singleton]
      exact (Multiset.coe_add _ _).symm

private lemma sort_ge_roots_prod_of_strictAnti {k : ℕ} {ρ : Fin k → ℝ} (hρ : StrictAnti ρ) :
    ((∏ j : Fin k, (X - C (ρ j))).roots.sort (· ≥ ·)) = List.ofFn ρ := by
  rw [roots_prod_X_sub_C_eq_ofFn, Multiset.coe_sort]
  refine List.mergeSort_eq_self _ ?_
  rw [List.pairwise_ofFn]
  intro i j hij
  exact (hρ hij).le

private lemma eq_of_prod_X_sub_C_eq_of_strictAnti {k : ℕ} {ρ₁ ρ₂ : Fin k → ℝ}
    (hρ₁ : StrictAnti ρ₁) (hρ₂ : StrictAnti ρ₂)
    (heq : (∏ j : Fin k, (X - C (ρ₁ j))) = ∏ j : Fin k, (X - C (ρ₂ j))) :
    ρ₁ = ρ₂ := by
  have hlist : List.ofFn ρ₁ = List.ofFn ρ₂ := by
    rw [← sort_ge_roots_prod_of_strictAnti hρ₁, heq, sort_ge_roots_prod_of_strictAnti hρ₂]
  funext j
  have hget := congrArg (fun l : List ℝ ↦ l.getD (j : ℕ) 0) hlist
  simpa using hget

private lemma weightedSupNorm_eq_supNormOn {w : ℝ → ℝ} {K : Set ℝ} {c : ℝ} (p : ℝ[X]) :
    supNormOn K (fun x ↦ c * (w x * p.eval x)) = |c| * Polynomial.weightedSupNorm w K p := by
  rw [supNormOn_def, ← Polynomial.weightedSupNorm_smul]
  rw [Polynomial.weightedSupNorm_def]
  congr 1
  ext y
  simp only [Set.mem_image, eval_smul, smul_eq_mul]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rw [← hy]; congr 1; ring
  · rw [← hy]; congr 1; ring

private lemma neg_one_pow_sub {n i : ℕ} (hi : i ≤ n) :
    (-1 : ℝ) ^ (n - i) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i := by
  have hsum : (n - i) + i = n := Nat.sub_add_cancel hi
  have hp1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ i := by rw [← pow_add, hsum]
  have hp2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (n - i) = (-1 : ℝ) ^ (n - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
        rw [hp2, mul_one]
    _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i := by rw [hp1]; ring

private lemma weightedChebyshev_right_endpoint_and_equiosc {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_nn : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (hw_pos : ∀ x ∈ Set.Ioo a b, 0 < w x)
    (hwb : 0 < w b) (k : ℕ) :
    let p := Polynomial.weightedChebyshev w (Set.Icc a b) k
    let M := Polynomial.weightedSupNorm w (Set.Icc a b) p
    let ρ : Fin k → ℝ := fun j ↦ (p.roots.sort (· ≥ ·)).getD (j : ℕ) 0
    0 < M ∧ w b * p.eval b = M ∧ StrictAnti ρ ∧ (∀ j, ρ j ∈ Set.Ioo a b) ∧
      p = ∏ j : Fin k, (X - C (ρ j)) ∧
      (w a = 0 → ∃ x : Fin (k + 1) → ℝ, x 0 = b ∧ StrictAnti x ∧ (∀ j, a < x j) ∧
        (∀ j, x j ∈ Set.Icc a b) ∧
        (∀ j : Fin (k + 1), M⁻¹ * (w (x j) * p.eval (x j)) = (-1 : ℝ) ^ (j : ℕ)) ∧
        (∀ j : Fin k, ρ j ∈ Set.Ioo (x j.succ) (x j.castSucc))) := by
  intro p M ρ
  have hp_cheb : Polynomial.IsWeightedChebyshev w (Set.Icc a b) k p :=
    Polynomial.isWeightedChebyshev_weightedChebyshev isCompact_Icc hw k
  obtain ⟨z, hz_inj, hz_spec⟩ := Polynomial.exists_inj_Icc_ne_zero_of_pos_on_Ioo hab hw_pos (k + 1)
  have hM_pos : 0 < M :=
    Polynomial.weightedSupNorm_pos_of_inj isCompact_Icc hw hp_cheb.1.ne_zero hp_cheb.2.1.le hz_inj
      (fun j ↦ (hz_spec j).1) (fun j ↦ (hz_spec j).2)
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp_cheb.1 hp_cheb.2.1
    have hM_eq : M = w b := by
      refine le_antisymm (Polynomial.weightedSupNorm_le hwb.le fun x hx ↦ ?_) ?_
      · rw [hp1, eval_one, mul_one, abs_of_nonneg (hw_nn x hx)]
        exact hw_mono hx ⟨hab.le, le_rfl⟩ hx.2
      · have hle :=
          Polynomial.le_weightedSupNorm_of_continuousOn isCompact_Icc hw p ⟨hab.le, le_rfl⟩
        rwa [hp1, eval_one, mul_one, abs_of_pos hwb, ← hp1] at hle
    refine ⟨hM_pos, by rw [hp1, eval_one, mul_one, hM_eq], fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [hp1], fun _ ↦ ⟨fun _ ↦ b, rfl, fun _ _ h ↦ False.elim (by omega), fun _ ↦ hab,
        fun _ ↦ ⟨hab.le, le_rfl⟩, fun j ↦ ?_, fun j ↦ j.elim0⟩⟩
    rw [show (j : ℕ) = 0 by omega, pow_zero, hp1, eval_one, mul_one, ← hM_eq,
      inv_mul_cancel₀ hM_pos.ne']
  · obtain ⟨t, s, ht_mono, ht_mem, hs_mem, halt⟩ :=
      Polynomial.exists_alternating_of_isWeightedChebyshev hab hw hw_nn ⟨z, hz_inj, hz_spec⟩ hp_cheb
    have hs_abs : |s| = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
    have hs_sq : s * s = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
    have hs_ne : s ≠ 0 := by rcases hs_mem with rfl | rfl <;> norm_num
    have hroot_between : ∀ i : Fin k, ∃ c ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval c = 0 := by
      intro i
      have hprod : (w (t i.castSucc) * p.eval (t i.castSucc)) *
          (w (t i.succ) * p.eval (t i.succ)) < 0 := by
        rw [halt i.castSucc, halt i.succ, Fin.val_castSucc, Fin.val_succ, pow_succ]
        have hp2 : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have heq : (s * (-1 : ℝ) ^ (i : ℕ) * M) * (s * ((-1 : ℝ) ^ (i : ℕ) * -1) * M) =
            -((s * s) * (((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ))) * (M * M)) := by ring
        rw [heq, hs_sq, hp2, one_mul, one_mul, neg_lt_zero]; exact mul_pos hM_pos hM_pos
      have hw12 : 0 < w (t i.castSucc) * w (t i.succ) := by
        by_contra! hle
        have h0 := le_antisymm hle (mul_nonneg (hw_nn _ (ht_mem _)) (hw_nn _ (ht_mem _)))
        have hzero : w (t i.castSucc) * p.eval (t i.castSucc) *
            (w (t i.succ) * p.eval (t i.succ)) = 0 := by
          calc w (t i.castSucc) * p.eval (t i.castSucc) * (w (t i.succ) * p.eval (t i.succ))
              = (w (t i.castSucc) * w (t i.succ)) *
                  (p.eval (t i.castSucc) * p.eval (t i.succ)) := by ring
            _ = 0 := by rw [h0, zero_mul]
        linarith
      have hp_neg : p.eval (t i.castSucc) * p.eval (t i.succ) < 0 := by nlinarith
      have ht_lt : t i.castSucc < t i.succ := ht_mono Fin.castSucc_lt_succ
      rcases lt_trichotomy (p.eval (t i.castSucc)) 0 with hneg | hzero | hpos
      · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc ht_lt.le p.continuous.continuousOn
          ⟨hneg.le, by nlinarith⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc_mem.1 (fun h ↦ by subst h; linarith),
          lt_of_le_of_ne hc_mem.2 (fun h ↦ by subst h; nlinarith)⟩, hc0⟩
      · rw [hzero, zero_mul] at hp_neg; exact False.elim (lt_irrefl 0 hp_neg)
      · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' ht_lt.le p.continuous.continuousOn
          ⟨by nlinarith, hpos.le⟩
        exact ⟨c, ⟨lt_of_le_of_ne hc_mem.1 (fun h ↦ by subst h; nlinarith),
          lt_of_le_of_ne hc_mem.2 (fun h ↦ by subst h; nlinarith)⟩, hc0⟩
    let r : Fin k → ℝ := fun i ↦ (hroot_between i).choose
    have hr_mem : ∀ i : Fin k, r i ∈ Set.Ioo (t i.castSucc) (t i.succ) :=
      fun i ↦ (hroot_between i).choose_spec.1
    have hr_root : ∀ i : Fin k, p.eval (r i) = 0 := fun i ↦ (hroot_between i).choose_spec.2
    have hr_mono : StrictMono r := fun i j hij ↦
      (hr_mem i).2.trans_le ((ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
        (hr_mem j).1.le)
    have hr_Ioo : ∀ i : Fin k, r i ∈ Set.Ioo a b := fun i ↦
      ⟨lt_of_le_of_lt (ht_mem i.castSucc).1 (hr_mem i).1,
        lt_of_lt_of_le (hr_mem i).2 (ht_mem i.succ).2⟩
    have hp_prod_r : p = ∏ i : Fin k, (X - C (r i)) := by
      have hP_mon : (∏ i : Fin k, (X - C (r i))).Monic :=
        monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
      have hP_deg : (∏ i : Fin k, (X - C (r i))).natDegree = k := by
        rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]; simp
      exact Polynomial.eq_of_monic_natDegree_eq_of_roots hp_cheb.1 hp_cheb.2.1 hP_mon hP_deg
        hr_mono.injective fun i ↦ by
          rw [hr_root i, eval_prod]; exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp)).symm
    let ρ' : Fin k → ℝ := fun j ↦ r j.rev
    have hρ'_anti : StrictAnti ρ' := fun i j hij ↦ hr_mono (Fin.rev_lt_rev.mpr hij)
    have hp_prod_ρ' : p = ∏ j : Fin k, (X - C (ρ' j)) :=
      hp_prod_r.trans (Equiv.prod_comp Fin.revPerm (fun i : Fin k ↦ X - C (r i))).symm
    have hρ_eq : ρ = ρ' := by
      funext j; dsimp only [ρ]; rw [hp_prod_ρ', sort_ge_roots_prod_of_strictAnti hρ'_anti]; simp
    let lastK : Fin k := ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one⟩
    have hlast_succ : lastK.succ = Fin.last k := Fin.ext (by simp [lastK]; omega)
    have hr_lt_tlast : r lastK < t (Fin.last k) := hlast_succ ▸ (hr_mem lastK).2
    have htlast_eq_b : t (Fin.last k) = b := by
      refine le_antisymm (ht_mem (Fin.last k)).2 ?_
      by_contra! hlt
      have hpos_fac : ∀ i : Fin k, 0 < t (Fin.last k) - r i := fun i ↦ by
        have hri : r i ≤ r lastK := hr_mono.monotone (Fin.le_def.mpr (by simp [lastK]; omega))
        linarith
      have hlt_fac : ∀ i : Fin k, t (Fin.last k) - r i < b - r i := fun i ↦ by linarith
      have hp_lt : p.eval (t (Fin.last k)) < p.eval b := by
        rw [hp_prod_r, eval_prod, eval_prod]; simp only [eval_sub, eval_X, eval_C]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastK),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ b - r i) (Finset.mem_univ lastK)]
        have hrem_pos : 0 < ∏ i ∈ Finset.univ.erase lastK, (t (Fin.last k) - r i) :=
          Finset.prod_pos fun i _ ↦ hpos_fac i
        have hrem_le : (∏ i ∈ Finset.univ.erase lastK, (t (Fin.last k) - r i)) ≤
            ∏ i ∈ Finset.univ.erase lastK, (b - r i) := by
          gcongr; intro j _; exact (hpos_fac j).le
        exact mul_lt_mul (hlt_fac lastK) hrem_le hrem_pos
          ((hpos_fac lastK).trans (hlt_fac lastK)).le
      have hp_pos : 0 < p.eval (t (Fin.last k)) := by
        rw [hp_prod_r, eval_prod]; exact Finset.prod_pos fun i _ ↦ by simpa using hpos_fac i
      have hw_tlast_pos : 0 < w (t (Fin.last k)) :=
        hw_pos _ ⟨(hr_Ioo lastK).1.trans hr_lt_tlast, hlt⟩
      have hw_le : w (t (Fin.last k)) ≤ w b := hw_mono (ht_mem (Fin.last k)) ⟨hab.le, le_rfl⟩ hlt.le
      have hprod_lt := mul_lt_mul' hw_le hp_lt hp_pos.le hwb
      have hM_tlast : w (t (Fin.last k)) * p.eval (t (Fin.last k)) = M := by
        have habs : |w (t (Fin.last k)) * p.eval (t (Fin.last k))| = M := by
          rw [halt (Fin.last k), abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, one_mul, abs_of_pos hM_pos]
        rwa [abs_of_pos (mul_pos hw_tlast_pos hp_pos)] at habs
      have hwb_le_M := (le_abs_self _).trans
        (Polynomial.le_weightedSupNorm_of_continuousOn isCompact_Icc hw p ⟨hab.le, le_rfl⟩)
      linarith
    have hwb_pb_pos : 0 < w b * p.eval b := mul_pos hwb (by
      rw [hp_prod_r, eval_prod]
      exact Finset.prod_pos fun i _ ↦ by
        simp only [eval_sub, eval_X, eval_C]; linarith [(hr_Ioo i).2])
    have hwb_pb_eq_M : w b * p.eval b = M := by
      have habs : |w b * p.eval b| = M := by
        rw [← htlast_eq_b, halt (Fin.last k), abs_mul, abs_mul, hs_abs, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, one_mul, abs_of_pos hM_pos]
      rwa [abs_of_pos hwb_pb_pos] at habs
    have hs_sign : s * (-1 : ℝ) ^ k = 1 := by
      have hlast := halt (Fin.last k); rw [htlast_eq_b, hwb_pb_eq_M, Fin.val_last] at hlast
      exact mul_right_cancel₀ hM_pos.ne' (by linarith)
    refine ⟨hM_pos, hwb_pb_eq_M, hρ_eq ▸ hρ'_anti, fun j ↦ hρ_eq ▸ hr_Ioo j.rev,
      hρ_eq ▸ hp_prod_ρ', fun hwa ↦ ?_⟩
    have ha_lt_t0 : a < t 0 := lt_of_le_of_ne (ht_mem 0).1 fun heq ↦ by
      have h0 := halt 0; rw [← heq, hwa, zero_mul, Fin.val_zero, pow_zero, mul_one] at h0
      exact (mul_ne_zero hs_ne hM_pos.ne') h0.symm
    refine ⟨fun j ↦ t j.rev, by simp [Fin.rev_zero, htlast_eq_b],
      fun i j hij ↦ ht_mono (Fin.rev_lt_rev.mpr hij),
      fun j ↦ ha_lt_t0.trans_le (ht_mono.monotone (Fin.zero_le j.rev)),
      fun j ↦ ht_mem j.rev, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [halt j.rev, Fin.val_rev, show k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) by omega,
        neg_one_pow_sub (Nat.lt_succ_iff.mp j.isLt)]
      change M⁻¹ * (s * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (j : ℕ)) * M) = (-1 : ℝ) ^ (j : ℕ)
      rw [← mul_assoc s, hs_sign, one_mul, ← mul_assoc, mul_comm M⁻¹, mul_assoc,
        inv_mul_cancel₀ hM_pos.ne', mul_one]
    · rw [hρ_eq]; dsimp [ρ']
      have hrev_succ : j.rev.castSucc = j.succ.rev := Fin.ext (by simp [Fin.val_rev])
      have hrev_cast : j.rev.succ = j.castSucc.rev := Fin.ext (by simp [Fin.val_rev]; omega)
      rw [← hrev_succ, ← hrev_cast]; exact hr_mem j.rev

/-! ### Equioscillating incomplete polynomials on `[-1, 1]` -/

private lemma shiftWeight_props (M : ℕ) :
    let w : ℝ → ℝ := fun x ↦ (x + 1) ^ M
    ContinuousOn w (Set.Icc (-1) 1) ∧ MonotoneOn w (Set.Icc (-1) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w x) ∧ (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < w x) ∧
      0 < w 1 := by
  refine ⟨((continuous_id.add continuous_const).pow M).continuousOn,
    fun x hx y hy hxy ↦ pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) M,
    fun x hx ↦ pow_nonneg (by linarith [hx.1]) M,
    fun x hx ↦ pow_pos (by linarith [hx.1]) M, ?_⟩
  norm_num

/-- The incomplete polynomial $q_n \in \mathcal{P}_n$ ($n = 2k + m$) of the form
$c (x + 1)^{k+m} \prod_{j=1}^k (x - \rho_j)$ normalized so that $q_n(1) = 1$ and
$\|q_n\|_{[-1, 1]} = 1$, equioscillating $k + 1$ times on $[-1, 1]$ when $k + m \ge 1$. -/
noncomputable def incompleteEquioscPoly (k m : ℕ) : ℝ[X] :=
  let w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
  let p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
  let E := Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p
  C E⁻¹ * (X + 1) ^ (k + m) * p

/-- Definitional unfolding of `incompleteEquioscPoly`. -/
theorem incompleteEquioscPoly_def (k m : ℕ) :
    incompleteEquioscPoly k m =
      let w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
      let p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
      C (Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p)⁻¹ * (X + 1) ^ (k + m) * p := by
  rfl

/-- The $j$-th simple zero $\rho_j \in (-1, 1)$ (ordered strictly decreasingly) of
`incompleteEquioscPoly k m` outside $-1$. -/
noncomputable def incompleteEquioscRoot (k m : ℕ) (j : Fin k) : ℝ :=
  let w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
  let p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
  (p.roots.sort (· ≥ ·)).getD (j : ℕ) 0

/-- Definitional unfolding of `incompleteEquioscRoot`. -/
theorem incompleteEquioscRoot_def (k m : ℕ) (j : Fin k) :
    incompleteEquioscRoot k m j =
      ((Polynomial.weightedChebyshev (fun x ↦ (x + 1) ^ (k + m))
        (Set.Icc (-1) 1) k).roots.sort (· ≥ ·)).getD (j : ℕ) 0 := by
  rfl

private lemma incompleteEquiosc_core (k m : ℕ) :
    let w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
    let p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
    let E := Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p
    0 < E ∧ w 1 * p.eval 1 = E ∧ StrictAnti (incompleteEquioscRoot k m) ∧
      (∀ j : Fin k, incompleteEquioscRoot k m j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      p = ∏ j : Fin k, (X - C (incompleteEquioscRoot k m j)) ∧
      (w (-1) = 0 → ∃ x : Fin (k + 1) → ℝ, x 0 = 1 ∧ StrictAnti x ∧ (∀ j, -1 < x j) ∧
        (∀ j, x j ∈ Set.Icc (-1) 1) ∧
        (∀ j : Fin (k + 1), E⁻¹ * (w (x j) * p.eval (x j)) = (-1 : ℝ) ^ (j : ℕ)) ∧
        (∀ j : Fin k, incompleteEquioscRoot k m j ∈ Set.Ioo (x j.succ) (x j.castSucc))) := by
  obtain ⟨hw, hmono, hnn, hpos, hw1⟩ := shiftWeight_props (k + m)
  exact weightedChebyshev_right_endpoint_and_equiosc (by norm_num : (-1 : ℝ) < 1)
    hw hmono hnn hpos hw1 k

/-- `incompleteEquioscPoly k m` has degree at most $2k + m$. -/
theorem incompleteEquioscPoly_mem_polyDegLe (k m : ℕ) :
    incompleteEquioscPoly k m ∈ polyDegLe (2 * k + m) := by
  rw [mem_polyDegLe_iff, incompleteEquioscPoly_def]
  dsimp only
  set w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
  set p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
  have hp_deg : p.natDegree = k := Polynomial.weightedChebyshev_natDegree w (Set.Icc (-1) 1) k
  have hX1_deg : ((X + 1 : ℝ[X]) ^ (k + m)).natDegree ≤ k + m := by
    refine natDegree_pow_le.trans ?_
    have h1 : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le X 1).trans (max_le (by simp) (by simp))
    nlinarith
  have h1 : (C (Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p)⁻¹ *
      (X + 1) ^ (k + m)).natDegree ≤ k + m :=
    (natDegree_C_mul_le _ _).trans hX1_deg
  exact natDegree_mul_le.trans (by omega)

/-- Factorization $q_n(x) = c (x + 1)^{k+m} \prod_{j=1}^k (x - \rho_j)$ with $c > 0$. -/
theorem incompleteEquioscPoly_eq_mul_prod (k m : ℕ) :
    ∃ c > 0, incompleteEquioscPoly k m =
      C c * (X + 1) ^ (k + m) * ∏ j : Fin k, (X - C (incompleteEquioscRoot k m j)) := by
  obtain ⟨hE_pos, -, -, -, hp_prod, -⟩ := incompleteEquiosc_core k m
  refine ⟨(Polynomial.weightedSupNorm (fun x ↦ (x + 1) ^ (k + m)) (Set.Icc (-1) 1)
    (Polynomial.weightedChebyshev (fun x ↦ (x + 1) ^ (k + m)) (Set.Icc (-1) 1) k))⁻¹,
    inv_pos.mpr hE_pos, ?_⟩
  rw [incompleteEquioscPoly_def]
  dsimp only
  rw [← hp_prod]

/-- The zeros `incompleteEquioscRoot k m` are strictly decreasing. -/
theorem incompleteEquioscRoot_strictAnti (k m : ℕ) :
    StrictAnti (incompleteEquioscRoot k m) :=
  (incompleteEquiosc_core k m).2.2.1

/-- Every zero `incompleteEquioscRoot k m j` lies in $(-1, 1)$. -/
theorem incompleteEquioscRoot_mem_Ioo (k m : ℕ) (j : Fin k) :
    incompleteEquioscRoot k m j ∈ Set.Ioo (-1 : ℝ) 1 :=
  (incompleteEquiosc_core k m).2.2.2.1 j

/-- Normalization `(incompleteEquioscPoly k m).eval 1 = 1`. -/
@[simp, grind =]
theorem incompleteEquioscPoly_eval_one (k m : ℕ) :
    (incompleteEquioscPoly k m).eval 1 = 1 := by
  obtain ⟨hE_pos, hw1_eq, -, -, -, -⟩ := incompleteEquiosc_core k m
  rw [incompleteEquioscPoly_def]
  dsimp only
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [mul_assoc]
  change (Polynomial.weightedSupNorm _ _ _)⁻¹ *
    ((fun x : ℝ ↦ (x + 1) ^ (k + m)) 1 * (Polynomial.weightedChebyshev _ _ k).eval 1) = 1
  rw [hw1_eq, inv_mul_cancel₀ hE_pos.ne']

/-- Unit uniform norm `supNormOn (Set.Icc (-1) 1) (incompleteEquioscPoly k m) = 1`. -/
@[simp]
theorem supNormOn_incompleteEquioscPoly (k m : ℕ) :
    supNormOn (Set.Icc (-1) 1) (fun t ↦ (incompleteEquioscPoly k m).eval t) = 1 := by
  obtain ⟨hE_pos, -, -, -, -, -⟩ := incompleteEquiosc_core k m
  set w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
  set p := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
  set E := Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p
  have heval : (fun t ↦ (incompleteEquioscPoly k m).eval t) =
      fun t ↦ E⁻¹ * (w t * p.eval t) := by
    ext t
    simp [incompleteEquioscPoly_def, w, p, E, mul_assoc]
  rw [heval, weightedSupNorm_eq_supNormOn, abs_of_pos (inv_pos.mpr hE_pos)]
  exact inv_mul_cancel₀ hE_pos.ne'

/-- Equioscillation of `incompleteEquioscPoly k m` at $k + 1$ points
$1 = x_0 > x_1 > \dots > x_k > -1$ with interlacing roots when $k + m \ge 1$. -/
theorem exists_equiosc_incompleteEquioscPoly {k m : ℕ} (hkm : 1 ≤ k + m) :
    ∃ x : Fin (k + 1) → ℝ, x 0 = 1 ∧ StrictAnti x ∧ (∀ j, -1 < x j) ∧
      (∀ j, x j ∈ Set.Icc (-1) 1) ∧
      (∀ j : Fin (k + 1), (incompleteEquioscPoly k m).eval (x j) = (-1 : ℝ) ^ (j : ℕ)) ∧
      (∀ j : Fin k, incompleteEquioscRoot k m j ∈ Set.Ioo (x j.succ) (x j.castSucc)) := by
  obtain ⟨-, -, -, -, -, hequiosc⟩ := incompleteEquiosc_core k m
  have hw0 : ((-1 : ℝ) + 1) ^ (k + m) = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  obtain ⟨x, hx0, hx_anti, hx_gt, hx_mem, halt, hbetw⟩ := hequiosc hw0
  refine ⟨x, hx0, hx_anti, hx_gt, hx_mem, fun j ↦ ?_, hbetw⟩
  rw [incompleteEquioscPoly_def]
  simpa [mul_assoc] using halt j

/-- Uniqueness of the equioscillating incomplete polynomial `incompleteEquioscPoly k m` and its
strictly decreasing root vector `incompleteEquioscRoot k m`. -/
theorem eq_incompleteEquioscPoly_of_equiosc {k m : ℕ} {q : ℝ[X]} {c : ℝ} {ρ : Fin k → ℝ}
    (hq : q = C c * (X + 1) ^ (k + m) * ∏ j : Fin k, (X - C (ρ j)))
    (hρ : StrictAnti ρ) {x : Fin (k + 1) → ℝ} (hx0 : x 0 = 1) (hx_anti : StrictAnti x)
    (hx_gt : ∀ j, -1 < x j)
    (hnorm : supNormOn (Set.Icc (-1) 1) (fun t ↦ q.eval t) = 1)
    (halt : ∀ j : Fin (k + 1), q.eval (x j) = (-1 : ℝ) ^ (j : ℕ)) :
    q = incompleteEquioscPoly k m ∧ ρ = incompleteEquioscRoot k m := by
  let w : ℝ → ℝ := fun x ↦ (x + 1) ^ (k + m)
  obtain ⟨hw, -, hnn, -, -⟩ := shiftWeight_props (k + m)
  obtain ⟨hE_pos, hw1_eq, hρ₀_anti, -, hp₀_prod, -⟩ := incompleteEquiosc_core k m
  set p₀ := Polynomial.weightedChebyshev w (Set.Icc (-1) 1) k
  set E₀ := Polynomial.weightedSupNorm w (Set.Icc (-1) 1) p₀
  let pq : ℝ[X] := ∏ j : Fin k, (X - C (ρ j))
  have hpq_mon : pq.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ρ j)
  have hpq_deg : pq.natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ρ j)]
    simp
  have hq_eval : ∀ t : ℝ, q.eval t = c * (w t * pq.eval t) := fun t ↦ by
    simp [hq, w, pq, mul_assoc]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 := halt 0
    rw [hq_eval, hc0, zero_mul, Fin.val_zero, pow_zero] at h0
    norm_num at h0
  have heval_fn : (fun t ↦ q.eval t) = fun t ↦ c * (w t * pq.eval t) := funext hq_eval
  have hnorm_eq : |c| * Polynomial.weightedSupNorm w (Set.Icc (-1) 1) pq = 1 := by
    rw [← weightedSupNorm_eq_supNormOn, ← heval_fn, hnorm]
  set Eq := Polynomial.weightedSupNorm w (Set.Icc (-1) 1) pq
  have hEq_pos : 0 < Eq := by
    by_contra! hle
    have h0 : Eq = 0 := le_antisymm hle (Polynomial.weightedSupNorm_nonneg w _ pq)
    rw [h0, mul_zero] at hnorm_eq
    norm_num at hnorm_eq
  let t : Fin (k + 1) → ℝ := fun i ↦ x i.rev
  have ht_mono : StrictMono t := fun i j hij ↦ hx_anti (Fin.rev_lt_rev.mpr hij)
  have ht_mem : ∀ i : Fin (k + 1), t i ∈ Set.Icc (-1) 1 := fun i ↦
    ⟨(hx_gt i.rev).le, (hx_anti.antitone (Fin.zero_le i.rev)).trans_eq hx0⟩
  let s : ℝ := (if 0 < c then 1 else -1) * (-1 : ℝ) ^ k
  have hs_mem : s ∈ ({-1, 1} : Set ℝ) := by
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · dsimp [s]; split_ifs <;> simp [pow_mul]
    · dsimp [s]; split_ifs <;> simp [pow_add, pow_mul]
  have hc_abs : (if 0 < c then (1 : ℝ) else -1) * |c| = c := by
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul]
    · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne
      rw [abs_of_neg hneg]; ring
  have ht_alt : ∀ i : Fin (k + 1), w (t i) * pq.eval (t i) = s * (-1 : ℝ) ^ (i : ℕ) * Eq := by
    intro i
    have hi := halt i.rev
    rw [hq_eval] at hi
    have hrev_pow :
        (-1 : ℝ) ^ ((i.rev : Fin (k + 1)) : ℕ) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) := by
      have hsum : ((i.rev : Fin (k + 1)) : ℕ) + (i : ℕ) = k := by rw [Fin.val_rev]; omega
      have h1 : (-1 : ℝ) ^ k = (-1 : ℝ) ^ ((i.rev : Fin (k + 1)) : ℕ) * (-1 : ℝ) ^ (i : ℕ) := by
        rw [← pow_add, hsum]
      have h2 : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ ((i.rev : Fin (k + 1)) : ℕ)
          = (-1 : ℝ) ^ ((i.rev : Fin (k + 1)) : ℕ) *
              ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) := by rw [h2, mul_one]
        _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) := by rw [h1]; ring
    apply mul_left_cancel₀ hc_ne
    calc c * (w (t i) * pq.eval (t i))
        = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * 1 := by rw [hi, hrev_pow, mul_one]
      _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * (|c| * Eq) := by rw [hnorm_eq]
      _ = ((if 0 < c then 1 else -1) * |c|) * (s * (-1 : ℝ) ^ (i : ℕ) * Eq) := by
          dsimp [s]
          have hsign2 : (if 0 < c then (1 : ℝ) else -1) * (if 0 < c then 1 else -1) = 1 := by
            split_ifs <;> norm_num
          calc (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * (|c| * Eq)
              = ((if 0 < c then (1 : ℝ) else -1) * (if 0 < c then 1 else -1)) *
                  ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * (|c| * Eq)) := by rw [hsign2, one_mul]
            _ = (if 0 < c then 1 else -1) * |c| *
                  ((if 0 < c then 1 else -1) * (-1 : ℝ) ^ k *
                    (-1 : ℝ) ^ (i : ℕ) * Eq) := by ring
      _ = c * (s * (-1 : ℝ) ^ (i : ℕ) * Eq) := by rw [hc_abs]
  have hp₀_cheb : Polynomial.IsWeightedChebyshev w (Set.Icc (-1) 1) k p₀ :=
    Polynomial.isWeightedChebyshev_weightedChebyshev isCompact_Icc hw k
  have hp_eq : p₀ = pq :=
    Polynomial.eq_of_isWeightedChebyshev_of_alternating isCompact_Icc hw hpq_mon hpq_deg
      ht_mono ht_mem (fun i ↦ hnn _ (ht_mem i)) hs_mem hEq_pos ht_alt hp₀_cheb
  have hρ_eq : ρ = incompleteEquioscRoot k m :=
    eq_of_prod_X_sub_C_eq_of_strictAnti hρ hρ₀_anti (hp_eq.symm.trans hp₀_prod)
  have hc_eq : c = E₀⁻¹ := by
    have h0 := halt 0
    rw [hx0, hq_eval, ← hp_eq, hw1_eq, Fin.val_zero, pow_zero] at h0
    exact eq_inv_of_mul_eq_one_left h0
  refine ⟨?_, hρ_eq⟩
  change q = C E₀⁻¹ * (X + 1) ^ (k + m) * p₀
  rw [hq, hc_eq, hp_eq]

/-! ### Müntz–Chebyshev polynomials on `[0, 1]` and affine relation to `incompleteEquioscPoly` -/

private lemma powerWeight_props (ν : ℕ) :
    let w : ℝ → ℝ := fun t ↦ t ^ ν
    ContinuousOn w (Set.Icc 0 1) ∧ MonotoneOn w (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t) ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < w t) ∧
      0 < w 1 := by
  refine ⟨(continuous_pow ν).continuousOn,
    fun x hx y _ hxy ↦ pow_le_pow_left₀ hx.1 hxy ν,
    fun x hx ↦ pow_nonneg hx.1 ν,
    fun x hx ↦ pow_pos hx.1 ν, ?_⟩
  simp

/-- The Müntz–Chebyshev polynomial
$T_{\nu,\kappa} \in \mathrm{span}\{X^\nu, \dots, X^{\nu+\kappa}\}$ on $[0, 1]$, normalized so that
$T_{\nu,\kappa}(1) = 1$. -/
noncomputable def muntzChebyshev (ν κ : ℕ) : ℝ[X] :=
  let w : ℝ → ℝ := fun t ↦ t ^ ν
  let p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  let E := Polynomial.weightedSupNorm w (Set.Icc 0 1) p
  C E⁻¹ * X ^ ν * p

/-- Definitional unfolding of `muntzChebyshev`. -/
theorem muntzChebyshev_def (ν κ : ℕ) :
    muntzChebyshev ν κ =
      let w : ℝ → ℝ := fun t ↦ t ^ ν
      let p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
      C (Polynomial.weightedSupNorm w (Set.Icc 0 1) p)⁻¹ * X ^ ν * p := by
  rfl

/-- The $j$-th simple zero $\beta_j \in (0, 1)$ (ordered strictly decreasingly) of
`muntzChebyshev ν κ` in $(0, 1)$. -/
noncomputable def muntzChebyshevRoot (ν κ : ℕ) (j : Fin κ) : ℝ :=
  let w : ℝ → ℝ := fun t ↦ t ^ ν
  let p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  (p.roots.sort (· ≥ ·)).getD (j : ℕ) 0

/-- Definitional unfolding of `muntzChebyshevRoot`. -/
theorem muntzChebyshevRoot_def (ν κ : ℕ) (j : Fin κ) :
    muntzChebyshevRoot ν κ j =
      ((Polynomial.weightedChebyshev (fun t ↦ t ^ ν)
        (Set.Icc 0 1) κ).roots.sort (· ≥ ·)).getD (j : ℕ) 0 := by
  rfl

private lemma muntzChebyshev_core (ν κ : ℕ) :
    let w : ℝ → ℝ := fun t ↦ t ^ ν
    let p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
    let E := Polynomial.weightedSupNorm w (Set.Icc 0 1) p
    0 < E ∧ w 1 * p.eval 1 = E ∧ StrictAnti (muntzChebyshevRoot ν κ) ∧
      (∀ j : Fin κ, muntzChebyshevRoot ν κ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      p = ∏ j : Fin κ, (X - C (muntzChebyshevRoot ν κ j)) ∧
      (w 0 = 0 → ∃ x : Fin (κ + 1) → ℝ, x 0 = 1 ∧ StrictAnti x ∧ (∀ j, 0 < x j) ∧
        (∀ j, x j ∈ Set.Icc 0 1) ∧
        (∀ j : Fin (κ + 1), E⁻¹ * (w (x j) * p.eval (x j)) = (-1 : ℝ) ^ (j : ℕ)) ∧
        (∀ j : Fin κ, muntzChebyshevRoot ν κ j ∈ Set.Ioo (x j.succ) (x j.castSucc))) := by
  obtain ⟨hw, hmono, hnn, hpos, hw1⟩ := powerWeight_props ν
  exact weightedChebyshev_right_endpoint_and_equiosc zero_lt_one hw hmono hnn hpos hw1 κ

/-- `muntzChebyshev ν κ` belongs to `muntzSpace ν κ`. -/
theorem muntzChebyshev_mem_muntzSpace (ν κ : ℕ) :
    muntzChebyshev ν κ ∈ muntzSpace ν κ := by
  rw [mem_muntzSpace_iff, muntzChebyshev_def]
  set w : ℝ → ℝ := fun t ↦ t ^ ν
  set p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  set E := Polynomial.weightedSupNorm w (Set.Icc 0 1) p
  refine ⟨C E⁻¹ * p, ?_, by ring⟩
  rw [mem_polyDegLe_iff]
  exact (natDegree_C_mul_le E⁻¹ p).trans_eq (Polynomial.weightedChebyshev_natDegree w _ κ)

/-- `muntzChebyshev ν κ` has degree at most $\nu + \kappa$. -/
theorem muntzChebyshev_mem_polyDegLe (ν κ : ℕ) :
    muntzChebyshev ν κ ∈ polyDegLe (ν + κ) := by
  obtain ⟨S, hS, hEq⟩ := mem_muntzSpace_iff.mp (muntzChebyshev_mem_muntzSpace ν κ)
  rw [hEq]
  exact mul_mem_polyDegLe (X_pow_mem_polyDegLe le_rfl) hS

/-- Normalization `(muntzChebyshev ν κ).eval 1 = 1`. -/
@[simp, grind =]
theorem muntzChebyshev_eval_one (ν κ : ℕ) :
    (muntzChebyshev ν κ).eval 1 = 1 := by
  obtain ⟨hE_pos, hw1_eq, -, -, -, -⟩ := muntzChebyshev_core ν κ
  rw [muntzChebyshev_def]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have hp1 : (Polynomial.weightedChebyshev (fun t ↦ t ^ ν) (Set.Icc 0 1) κ).eval 1 =
      Polynomial.weightedSupNorm (fun t ↦ t ^ ν) (Set.Icc 0 1)
        (Polynomial.weightedChebyshev (fun t ↦ t ^ ν) (Set.Icc 0 1) κ) := by
    simpa using hw1_eq
  rw [hp1, inv_mul_cancel₀ hE_pos.ne']

/-- Unit uniform norm `supNormOn (Set.Icc 0 1) (muntzChebyshev ν κ) = 1`. -/
@[simp]
theorem supNormOn_muntzChebyshev (ν κ : ℕ) :
    supNormOn (Set.Icc 0 1) (fun t ↦ (muntzChebyshev ν κ).eval t) = 1 := by
  obtain ⟨hE_pos, -, -, -, -, -⟩ := muntzChebyshev_core ν κ
  set w : ℝ → ℝ := fun t ↦ t ^ ν
  set p := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  set E := Polynomial.weightedSupNorm w (Set.Icc 0 1) p
  have heval : (fun t ↦ (muntzChebyshev ν κ).eval t) = fun t ↦ E⁻¹ * (w t * p.eval t) := by
    ext t
    simp [muntzChebyshev_def, w, p, E, mul_assoc]
  rw [heval, weightedSupNorm_eq_supNormOn, abs_of_pos (inv_pos.mpr hE_pos)]
  exact inv_mul_cancel₀ hE_pos.ne'

/-- Extremal leading-coefficient bound for `muntzChebyshev ν κ`: for every
$P \in \mathrm{span}\{X^\nu, \dots, X^{\nu+\kappa}\}$,
$|P_{\nu+\kappa}| \le (T_{\nu,\kappa})_{\nu+\kappa} \|P\|_{[0, 1]}$. -/
theorem abs_coeff_le_muntzChebyshev_mul_supNormOn {ν κ : ℕ} {P : ℝ[X]}
    (hP : P ∈ muntzSpace ν κ) :
    |P.coeff (ν + κ)| ≤ (muntzChebyshev ν κ).coeff (ν + κ) *
      supNormOn (Set.Icc 0 1) (fun t ↦ P.eval t) := by
  obtain ⟨hE_pos, -, -, -, -, -⟩ := muntzChebyshev_core ν κ
  obtain ⟨hw, -, -, -, -⟩ := powerWeight_props ν
  set w : ℝ → ℝ := fun t ↦ t ^ ν
  set p₀ := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  set E₀ := Polynomial.weightedSupNorm w (Set.Icc 0 1) p₀
  have hp₀_cheb : Polynomial.IsWeightedChebyshev w (Set.Icc 0 1) κ p₀ :=
    Polynomial.isWeightedChebyshev_weightedChebyshev isCompact_Icc hw κ
  have hT_coeff : (muntzChebyshev ν κ).coeff (ν + κ) = E₀⁻¹ := by
    have hEq : muntzChebyshev ν κ = X ^ ν * (C E₀⁻¹ * p₀) := by rw [muntzChebyshev_def]; ring
    rw [hEq, Nat.add_comm ν κ, coeff_X_pow_mul, coeff_C_mul, ← hp₀_cheb.2.1,
      hp₀_cheb.1.coeff_natDegree, mul_one]
  obtain ⟨S, hS, rfl⟩ := mem_muntzSpace_iff.mp hP
  rw [hT_coeff, Nat.add_comm ν κ, coeff_X_pow_mul]
  rcases eq_or_ne (S.coeff κ) 0 with hc0 | hc_ne
  · rw [hc0, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hE_pos.le) (supNormOn_nonneg _ _)
  · rw [mem_polyDegLe_iff] at hS
    have hS_deg : S.natDegree = κ := le_antisymm hS (le_natDegree_of_ne_zero hc_ne)
    have hS_lc : S.leadingCoeff = S.coeff κ := by rw [leadingCoeff, hS_deg]
    let q : ℝ[X] := C (S.coeff κ)⁻¹ * S
    have hq_mon : q.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hS_lc, inv_mul_cancel₀ hc_ne]
    have hq_deg : q.natDegree = κ := by
      rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hc_ne)) (fun h ↦ hc_ne (by simp [h])),
        natDegree_C, zero_add, hS_deg]
    have hE_le : E₀ ≤ Polynomial.weightedSupNorm w (Set.Icc 0 1) q :=
      (Polynomial.isWeightedChebyshev_iff_forall_le.mp hp₀_cheb).2.2 q hq_mon hq_deg
    have hsup : supNormOn (Set.Icc 0 1) (fun t ↦ (X ^ ν * S).eval t) =
        |S.coeff κ| * Polynomial.weightedSupNorm w (Set.Icc 0 1) q := by
      have heval : (fun t : ℝ ↦ (X ^ ν * S).eval t) = fun t ↦ S.coeff κ * (w t * q.eval t) := by
        ext t
        simp only [q, w, eval_mul, eval_pow, eval_X, eval_C]
        field_simp [hc_ne]
      rw [heval, weightedSupNorm_eq_supNormOn]
    rw [hsup]
    calc |S.coeff κ|
        = E₀⁻¹ * (|S.coeff κ| * E₀) := by field_simp [hE_pos.ne']
      _ ≤ E₀⁻¹ * (|S.coeff κ| * Polynomial.weightedSupNorm w (Set.Icc 0 1) q) := by
          gcongr

/-- Every polynomial in `muntzSpace ν κ` with leading coefficient matching `muntzChebyshev ν κ`
has uniform norm at least $1$ on $[0, 1]$. -/
theorem one_le_supNormOn_of_mem_muntzSpace_of_coeff {ν κ : ℕ} {P : ℝ[X]}
    (hP : P ∈ muntzSpace ν κ)
    (hcoeff : P.coeff (ν + κ) = (muntzChebyshev ν κ).coeff (ν + κ)) :
    1 ≤ supNormOn (Set.Icc 0 1) (fun t ↦ P.eval t) := by
  obtain ⟨hE_pos, -, -, -, -, -⟩ := muntzChebyshev_core ν κ
  set w : ℝ → ℝ := fun t ↦ t ^ ν
  set p₀ := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  set E₀ := Polynomial.weightedSupNorm w (Set.Icc 0 1) p₀
  have hp₀_deg : p₀.natDegree = κ := Polynomial.weightedChebyshev_natDegree w (Set.Icc 0 1) κ
  have hp₀_mon : p₀.Monic := Polynomial.weightedChebyshev_monic w (Set.Icc 0 1) κ
  have hT_pos : 0 < (muntzChebyshev ν κ).coeff (ν + κ) := by
    have hEq : muntzChebyshev ν κ = X ^ ν * (C E₀⁻¹ * p₀) := by rw [muntzChebyshev_def]; ring
    rw [hEq, Nat.add_comm ν κ, coeff_X_pow_mul, coeff_C_mul, ← hp₀_deg, hp₀_mon.coeff_natDegree,
      mul_one]
    exact inv_pos.mpr hE_pos
  have hle := abs_coeff_le_muntzChebyshev_mul_supNormOn hP
  rw [hcoeff, abs_of_pos hT_pos] at hle
  exact le_of_mul_le_mul_left (by simpa using hle) hT_pos

/-- Extremal uniqueness of `muntzChebyshev ν κ`: it is the unique polynomial in `muntzSpace ν κ`
with leading coefficient `(muntzChebyshev ν κ).coeff (ν + κ)` and uniform norm at most $1$ on
$[0, 1]$. -/
theorem eq_muntzChebyshev_of_coeff_and_supNormOn_le_one {ν κ : ℕ} {P : ℝ[X]}
    (hP : P ∈ muntzSpace ν κ)
    (hcoeff : P.coeff (ν + κ) = (muntzChebyshev ν κ).coeff (ν + κ))
    (hle : supNormOn (Set.Icc 0 1) (fun t ↦ P.eval t) ≤ 1) :
    P = muntzChebyshev ν κ := by
  obtain ⟨hE_pos, -, -, -, -, -⟩ := muntzChebyshev_core ν κ
  obtain ⟨hw, -, -, hpos, -⟩ := powerWeight_props ν
  set w : ℝ → ℝ := fun t ↦ t ^ ν
  set p₀ := Polynomial.weightedChebyshev w (Set.Icc 0 1) κ
  set E₀ := Polynomial.weightedSupNorm w (Set.Icc 0 1) p₀
  have hp₀_cheb : Polynomial.IsWeightedChebyshev w (Set.Icc 0 1) κ p₀ :=
    Polynomial.isWeightedChebyshev_weightedChebyshev isCompact_Icc hw κ
  have hT_coeff : (muntzChebyshev ν κ).coeff (ν + κ) = E₀⁻¹ := by
    have hEq : muntzChebyshev ν κ = X ^ ν * (C E₀⁻¹ * p₀) := by rw [muntzChebyshev_def]; ring
    rw [hEq, Nat.add_comm ν κ, coeff_X_pow_mul, coeff_C_mul, ← hp₀_cheb.2.1,
      hp₀_cheb.1.coeff_natDegree, mul_one]
  obtain ⟨S, hS, rfl⟩ := mem_muntzSpace_iff.mp hP
  rw [hT_coeff, Nat.add_comm ν κ, coeff_X_pow_mul] at hcoeff
  have hc_pos : 0 < E₀⁻¹ := inv_pos.mpr hE_pos
  have hc_ne : S.coeff κ ≠ 0 := by rw [hcoeff]; exact hc_pos.ne'
  rw [mem_polyDegLe_iff] at hS
  have hS_deg : S.natDegree = κ := le_antisymm hS (le_natDegree_of_ne_zero hc_ne)
  let q : ℝ[X] := C E₀ * S
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hS_deg, hcoeff,
      mul_inv_cancel₀ hE_pos.ne']
  have hq_deg : q.natDegree = κ := by
    rw [natDegree_mul (C_ne_zero.mpr hE_pos.ne') (fun h ↦ hc_ne (by simp [h])),
      natDegree_C, zero_add, hS_deg]
  have hsup : supNormOn (Set.Icc 0 1) (fun t ↦ (X ^ ν * S).eval t) =
      E₀⁻¹ * Polynomial.weightedSupNorm w (Set.Icc 0 1) q := by
    have heval : (fun t : ℝ ↦ (X ^ ν * S).eval t) = fun t ↦ E₀⁻¹ * (w t * q.eval t) := by
      ext t
      simp only [q, w, eval_mul, eval_pow, eval_X, eval_C]
      field_simp [hE_pos.ne']
    rw [heval, weightedSupNorm_eq_supNormOn, abs_of_pos hc_pos]
  rw [hsup] at hle
  have hq_le : Polynomial.weightedSupNorm w (Set.Icc 0 1) q ≤ E₀ := by
    have hmul := mul_le_mul_of_nonneg_left hle hE_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul, mul_one] at hmul
  have hq_cheb : Polynomial.IsWeightedChebyshev w (Set.Icc 0 1) κ q := by
    refine Polynomial.isWeightedChebyshev_iff_forall_le.mpr ⟨hq_mon, hq_deg, fun r hr hrd ↦ ?_⟩
    exact hq_le.trans ((Polynomial.isWeightedChebyshev_iff_forall_le.mp hp₀_cheb).2.2 r hr hrd)
  obtain ⟨z, hz_inj, hz_spec⟩ := Polynomial.exists_inj_Icc_ne_zero_of_pos_on_Ioo zero_lt_one hpos κ
  have hq_eq : q = p₀ :=
    Polynomial.eq_of_isWeightedChebyshev isCompact_Icc hw ⟨z, hz_inj, hz_spec⟩ hq_cheb hp₀_cheb
  have hS_eq : S = C E₀⁻¹ * p₀ := by
    rw [← hq_eq]
    dsimp [q]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hE_pos.ne', C_1, one_mul]
  rw [hS_eq, muntzChebyshev_def]
  ring

/-- Factorization $T_{\nu,\kappa}(x) = c x^\nu \prod_{j=1}^\kappa (x - \beta_j)$ with $c > 0$. -/
theorem muntzChebyshev_eq_mul_prod (ν κ : ℕ) :
    ∃ c > 0, muntzChebyshev ν κ =
      C c * X ^ ν * ∏ j : Fin κ, (X - C (muntzChebyshevRoot ν κ j)) := by
  obtain ⟨hE_pos, -, -, -, hp_prod, -⟩ := muntzChebyshev_core ν κ
  refine ⟨(Polynomial.weightedSupNorm (fun t ↦ t ^ ν) (Set.Icc 0 1)
    (Polynomial.weightedChebyshev (fun t ↦ t ^ ν) (Set.Icc 0 1) κ))⁻¹,
    inv_pos.mpr hE_pos, ?_⟩
  rw [muntzChebyshev_def]
  dsimp only
  rw [← hp_prod]

/-- The zeros `muntzChebyshevRoot ν κ` are strictly decreasing. -/
theorem muntzChebyshevRoot_strictAnti (ν κ : ℕ) :
    StrictAnti (muntzChebyshevRoot ν κ) :=
  (muntzChebyshev_core ν κ).2.2.1

/-- Every zero `muntzChebyshevRoot ν κ j` lies in $(0, 1)$. -/
theorem muntzChebyshevRoot_mem_Ioo (ν κ : ℕ) (j : Fin κ) :
    muntzChebyshevRoot ν κ j ∈ Set.Ioo (0 : ℝ) 1 :=
  (muntzChebyshev_core ν κ).2.2.2.1 j

/-- Equioscillation of `muntzChebyshev ν κ` at $\kappa + 1$ points
$1 = x_0 > x_1 > \dots > x_\kappa > 0$ with interlacing roots when $\nu \ge 1$. -/
theorem exists_equiosc_muntzChebyshev {ν : ℕ} (hν : 1 ≤ ν) (κ : ℕ) :
    ∃ x : Fin (κ + 1) → ℝ, x 0 = 1 ∧ StrictAnti x ∧ (∀ j, 0 < x j) ∧
      (∀ j, x j ∈ Set.Icc 0 1) ∧
      (∀ j : Fin (κ + 1), (muntzChebyshev ν κ).eval (x j) = (-1 : ℝ) ^ (j : ℕ)) ∧
      (∀ j : Fin κ, muntzChebyshevRoot ν κ j ∈ Set.Ioo (x j.succ) (x j.castSucc)) := by
  obtain ⟨-, -, -, -, -, hequiosc⟩ := muntzChebyshev_core ν κ
  obtain ⟨x, hx0, hx_anti, hx_pos, hx_mem, halt, hbetw⟩ :=
    hequiosc (zero_pow (by omega : ν ≠ 0))
  refine ⟨x, hx0, hx_anti, hx_pos, hx_mem, fun j ↦ ?_, hbetw⟩
  rw [muntzChebyshev_def]
  simpa [mul_assoc] using halt j

/-- `muntzChebyshev ν κ` has at most $\kappa$ complex roots (counted with multiplicity) in the open
disk `openUnitDiameterDisk` with diameter $(0, 1)$. -/
theorem muntzChebyshev_roots_in_openUnitDiameterDisk (ν κ : ℕ)
    [DecidablePred (· ∈ openUnitDiameterDisk)] :
    (((muntzChebyshev ν κ).map (algebraMap ℝ ℂ)).roots.filter
      (· ∈ openUnitDiameterDisk)).card ≤ κ := by
  obtain ⟨c, hc_pos, hfac⟩ := muntzChebyshev_eq_mul_prod ν κ
  set R : ℝ[X] := ∏ j : Fin κ, (X - C (muntzChebyshevRoot ν κ j))
  have hR_mon : R.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hR_deg : R.natDegree = κ := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp
  have hmap : (muntzChebyshev ν κ).map (algebraMap ℝ ℂ) =
      (C (c : ℂ) * X ^ ν) * R.map (algebraMap ℝ ℂ) := by
    rw [hfac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    rfl
  have hc_ne : (C (c : ℂ) : ℂ[X]) ≠ 0 := C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  have hX_ne : (X ^ ν : ℂ[X]) ≠ 0 := pow_ne_zero ν X_ne_zero
  have hR_map_mon : (R.map (algebraMap ℝ ℂ)).Monic := hR_mon.map (algebraMap ℝ ℂ)
  have hR_map_deg : (R.map (algebraMap ℝ ℂ)).natDegree = κ := by
    rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hR_deg]
  rw [hmap, roots_mul (mul_ne_zero (mul_ne_zero hc_ne hX_ne) hR_map_mon.ne_zero),
    roots_mul (mul_ne_zero hc_ne hX_ne), roots_C, zero_add, roots_X_pow, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun z hz ↦ by
      simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hz
      rcases hz with ⟨_, rfl⟩
      exact zero_notMem_openUnitDiameterDisk),
    zero_add]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    ((card_roots' _).trans_eq hR_map_deg)

private lemma incompleteEquiosc_eq_muntzChebyshev_comp {k m : ℕ} (hkm : 1 ≤ k + m) :
    incompleteEquioscPoly k m = (muntzChebyshev (k + m) k).comp (C (1 / 2 : ℝ) * (X + 1)) ∧
      ∀ j : Fin k, incompleteEquioscRoot k m j = 2 * muntzChebyshevRoot (k + m) k j - 1 := by
  set ν := k + m
  let L : ℝ[X] := C (1 / 2 : ℝ) * (X + 1)
  let q : ℝ[X] := (muntzChebyshev ν k).comp L
  obtain ⟨c, hc_pos, hT_fac⟩ := muntzChebyshev_eq_mul_prod ν k
  let ρ : Fin k → ℝ := fun j ↦ 2 * muntzChebyshevRoot ν k j - 1
  have hρ_anti : StrictAnti ρ := fun i j hij ↦ by
    have hlt := muntzChebyshevRoot_strictAnti ν k hij
    dsimp [ρ]; linarith
  have hX_comp : (X : ℝ[X]).comp L = C (1 / 2 : ℝ) * (X + 1) := by simp [L]
  have hfac_j : ∀ j : Fin k, (X - C (muntzChebyshevRoot ν k j)).comp L =
      C (1 / 2 : ℝ) * (X - C (ρ j)) := fun j ↦ by
    ext d
    simp only [L, ρ, sub_comp, X_comp, C_comp]
    rcases d with _ | _ | d
    · simp; ring
    · simp
    · simp
  have hprod_comp : (∏ j : Fin k, (X - C (muntzChebyshevRoot ν k j))).comp L =
      C ((1 / 2 : ℝ) ^ k) * ∏ j : Fin k, (X - C (ρ j)) := by
    rw [prod_comp]
    simp_rw [hfac_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← C_pow]
  have hq_fac : q = C (c * (1 / 2 : ℝ) ^ (ν + k)) * (X + 1) ^ ν *
      ∏ j : Fin k, (X - C (ρ j)) := by
    dsimp only [q]
    rw [hT_fac, mul_comp, mul_comp, C_comp, pow_comp, hX_comp, mul_pow, ← C_pow, hprod_comp,
      pow_add (1 / 2 : ℝ) ν k, C_mul, C_mul]
    ring
  obtain ⟨t, ht0, ht_anti, ht_pos, ht_mem, ht_alt, -⟩ := exists_equiosc_muntzChebyshev hkm k
  let x : Fin (k + 1) → ℝ := fun s ↦ 2 * t s - 1
  have hx0 : x 0 = 1 := by dsimp [x]; rw [ht0]; norm_num
  have hx_anti : StrictAnti x := fun i j hij ↦ by
    have hlt := ht_anti hij; dsimp [x]; linarith
  have hx_gt : ∀ s : Fin (k + 1), -1 < x s := fun s ↦ by
    have hp := ht_pos s; dsimp [x]; linarith
  have hq_eval : ∀ u : ℝ, q.eval u = (muntzChebyshev ν k).eval ((u + 1) / 2) := fun u ↦ by
    simp [q, L, eval_comp]; ring_nf
  have hq_norm : supNormOn (Set.Icc (-1) 1) (fun u ↦ q.eval u) = 1 := by
    refine le_antisymm ?_ ?_
    · refine supNormOn_le_of_forall (Set.nonempty_Icc.mpr (by norm_num)) fun u hu ↦ ?_
      rw [hq_eval u]
      have hu_mem : (u + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (le_supNormOn_of_continuousOn isCompact_Icc (muntzChebyshev ν k).continuous.continuousOn
        hu_mem).trans_eq (supNormOn_muntzChebyshev ν k)
    · have h1 := le_supNormOn_of_continuousOn isCompact_Icc q.continuous.continuousOn
        (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1) 1)
      rw [hq_eval 1, show (1 + 1 : ℝ) / 2 = 1 by norm_num, muntzChebyshev_eval_one, abs_one] at h1
      exact h1
  have hq_alt : ∀ s : Fin (k + 1), q.eval (x s) = (-1 : ℝ) ^ (s : ℕ) := fun s ↦ by
    rw [hq_eval (x s), show (x s + 1) / 2 = t s by dsimp [x]; ring]
    exact ht_alt s
  obtain ⟨hq_eq, hρ_eq⟩ :=
    eq_incompleteEquioscPoly_of_equiosc hq_fac hρ_anti hx0 hx_anti hx_gt hq_norm hq_alt
  exact ⟨hq_eq.symm, fun j ↦ (congrFun hρ_eq j).symm⟩

/-- Affine relation $\beta_j = (1 + \rho_j) / 2$ between the zeros of `muntzChebyshev ν κ` on
$[0, 1]$ and the zeros of `incompleteEquioscPoly κ (ν - κ)` on $[-1, 1]$ when $\kappa \le \nu$. -/
theorem muntzChebyshevRoot_eq_incompleteEquioscRoot {ν κ : ℕ} (hν : κ ≤ ν) (j : Fin κ) :
    muntzChebyshevRoot ν κ j = (1 + incompleteEquioscRoot κ (ν - κ) j) / 2 := by
  have hsub : κ + (ν - κ) = ν := Nat.add_sub_of_le hν
  have hκ_pos : 0 < κ := j.pos
  have hkm : 1 ≤ κ + (ν - κ) := by omega
  have h := (incompleteEquiosc_eq_muntzChebyshev_comp hkm).2 j
  rw [hsub] at h
  linarith

/-! ### Step A and Step B: Elementary zero upper bounds and quadratic gap near `1` -/

private lemma incompleteEquioscRoot_zero_le_alphaNode_sub_one {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    incompleteEquioscRoot k 0 j ≤ alphaNode k ((j : ℕ) + 1) - 1 := by
  obtain ⟨c₀, -, hq₀_fac⟩ := incompleteEquioscPoly_eq_mul_prod k 0
  obtain ⟨x₀, -, hx₀_anti, -, hx₀_mem, hx₀_alt, hx₀_betw⟩ :=
    exists_equiosc_incompleteEquioscPoly (k := k) (m := 0) (by omega)
  set ρ₀ := incompleteEquioscRoot k 0
  set q₀ := incompleteEquioscPoly k 0
  set θ := Real.pi * (2 * (((j : ℕ) + 1 : ℕ) : ℝ) - 1) / (4 * (k : ℝ))
  set ζ := alphaNode k ((j : ℕ) + 1) - 1
  have hζ_cos : ζ = Real.cos θ := by simp [ζ, alphaNode_def, θ]
  have hα_Ioo := alphaNode_mem_Ioo (Nat.le_add_left 1 (j : ℕ)) (Nat.succ_le_of_lt j.isLt)
  have hζ_Ioo : ζ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ζ]; linarith [hα_Ioo.1], by dsimp [ζ]; linarith [hα_Ioo.2]⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]; refine div_nonneg (mul_nonneg Real.pi_pos.le ?_) (by positivity)
    have : (1 : ℝ) ≤ ((j : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (j : ℕ)
    linarith
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    nlinarith [Real.pi_pos]
  have hq₀_neg_one : q₀.eval (-1) = 0 := by rw [hq₀_fac]; simp [Nat.ne_of_gt hk]
  have hq₀_root : q₀.eval (ρ₀ j) = 0 := by
    rw [hq₀_fac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  have hq₀_deg : q₀.natDegree ≤ 2 * k := by simpa using incompleteEquioscPoly_mem_polyDegLe k 0
  have hq₀_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q₀.eval u| ≤ 1 := fun u hu ↦
    (le_supNormOn_of_continuousOn isCompact_Icc q₀.continuous.continuousOn hu).trans_eq
      (supNormOn_incompleteEquioscPoly k 0)
  have hρ₀_Ioo : ρ₀ j ∈ Set.Ioo (-1 : ℝ) 1 := incompleteEquioscRoot_mem_Ioo k 0 j
  set N : ℕ := 2 * k
  have hN_ne : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN_ne
  let T₂k : ℝ[X] := Chebyshev.T ℝ (N : ℤ)
  have hT_deg : T₂k.natDegree ≤ 2 * k :=
    ((Chebyshev.natDegree_T ℝ (N : ℤ)).trans (Int.natAbs_natCast N)).le
  have hT_ζ : T₂k.eval ζ = 0 := by
    rw [hζ_cos]; dsimp [T₂k]; rw [Chebyshev.T_real_cos, Int.cast_natCast]
    have harg : (N : ℝ) * θ = ((j : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [N, θ]; have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; push_cast; field_simp; ring
    rw [harg, Real.cos_add_pi_div_two, ← Int.cast_natCast (j : ℕ), Real.sin_int_mul_pi, neg_zero]
  by_contra! hlt
  set μ : ℝ := (1 - ζ) / (1 - ρ₀ j)
  have h1ρ_pos : 0 < 1 - ρ₀ j := sub_pos.mpr hρ₀_Ioo.2
  have hμ_gt_one : 1 < μ := (one_lt_div h1ρ_pos).mpr (by linarith)
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt_one
  let L : ℝ[X] := 1 - C μ⁻¹ * (1 - X)
  have hL_eval : ∀ x : ℝ, L.eval x = 1 - (1 - x) / μ := fun x ↦ by
    simp [L, div_eq_mul_inv, mul_comm]
  have hL_deg : L.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))))
  let G : ℝ[X] := q₀.comp L
  have hG_deg : G.natDegree ≤ 2 * k :=
    natDegree_comp.trans_le ((Nat.mul_le_mul hq₀_deg hL_deg).trans_eq (Nat.mul_one _))
  have hG_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |G.eval x| ≤ 1 := fun x hx ↦ by
    rw [eval_comp, hL_eval]; refine hq₀_le _ ⟨?_, ?_⟩
    · have : (1 - x) / μ < 2 := by rw [div_lt_iff₀ hμ_pos]; nlinarith [hx.1]
      linarith
    · have : 0 ≤ (1 - x) / μ := div_nonneg (by linarith [hx.2]) hμ_pos.le
      linarith
  have hG_ζ : G.eval ζ = 0 := by
    rw [eval_comp, hL_eval]
    have hLζ : 1 - (1 - ζ) / μ = ρ₀ j := by
      dsimp [μ]; field_simp [h1ρ_pos.ne', (sub_pos.mpr hζ_Ioo.2).ne']; ring
    rw [hLζ, hq₀_root]
  obtain ⟨Q, hQ_fac⟩ : (X - C ζ) ∣ (G - T₂k) :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, eval_sub, hG_ζ, hT_ζ, sub_self])
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hsub_deg : (G - T₂k).natDegree ≤ 2 * k :=
      (natDegree_sub_le G T₂k).trans (max_le hG_deg hT_deg)
    have hQ_deg : Q.natDegree < 2 * k := by
      rw [hQ_fac, natDegree_mul (X_sub_C_ne_zero ζ) hQ_ne, natDegree_X_sub_C] at hsub_deg; omega
    let z : Fin (2 * k + 1) → ℝ := fun i ↦
      if hi : (j : ℕ) < 2 * k - (i : ℕ) then
        Real.cos (((2 * k - (i : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ))
      else 1 - μ * (1 - x₀ ⟨2 * k - (i : ℕ), by have := j.isLt; omega⟩)
    have hz_left : ∀ i : Fin (2 * k + 1), (j : ℕ) < 2 * k - (i : ℕ) →
        z i ∈ Set.Icc (-1) 1 ∧ z i < ζ ∧ 0 ≤ (-1 : ℝ) ^ (i : ℕ) * Q.eval (z i) := by
      intro i hi
      set s : ℕ := 2 * k - (i : ℕ)
      have hz_eq : z i = Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) := by simp [z, hi, s]
      set φ := (s : ℝ) * Real.pi / (N : ℝ)
      have hθ_lt_φ : θ < φ := by
        dsimp [θ, φ]
        have hs_ge : ((j : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hi
        have h4k : (4 * (k : ℝ)) = 2 * (N : ℝ) := by dsimp [N]; push_cast; ring
        rw [h4k, div_lt_div_iff₀ (by positivity) hN_pos,
          show (((j : ℕ) + 1 : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 by push_cast; rfl]
        have hπN : 0 < Real.pi * (N : ℝ) := mul_pos Real.pi_pos hN_pos; nlinarith
      have hφ_le_pi : φ ≤ Real.pi := by
        dsimp [φ]; rw [div_le_iff₀ hN_pos]
        have : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le (2 * k) (i : ℕ)
        nlinarith [Real.pi_pos]
      have hzi_Icc : z i ∈ Set.Icc (-1 : ℝ) 1 := hz_eq ▸ Real.cos_mem_Icc φ
      have hzi_lt_ζ : z i < ζ := by
        rw [hz_eq, hζ_cos]
        exact Real.strictAntiOn_cos ⟨hθ_nn, hθ_lt_pi.le⟩ ⟨hθ_nn.trans hθ_lt_φ.le, hφ_le_pi⟩ hθ_lt_φ
      have hT_zi : T₂k.eval (z i) = (-1 : ℝ) ^ (i : ℕ) := by
        rw [hz_eq]; dsimp [T₂k, φ]
        rw [Chebyshev.eval_T_real_cos_int_mul_pi_div hN_ne, Int.cast_negOnePow, zpow_natCast]
        dsimp [s]; rw [neg_one_pow_sub (Nat.lt_succ_iff.mp i.isLt), pow_mul]; norm_num
      have hprod_le : (-1 : ℝ) ^ (i : ℕ) * ((z i - ζ) * Q.eval (z i)) ≤ 0 := by
        have hev : (G - T₂k).eval (z i) = (z i - ζ) * Q.eval (z i) := by rw [hQ_fac]; simp
        rw [← hev, eval_sub, hT_zi]
        have hp2 : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have habs : (-1 : ℝ) ^ (i : ℕ) * G.eval (z i) ≤ 1 :=
          (le_abs_self _).trans ((by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] :
            |(-1 : ℝ) ^ (i : ℕ) * G.eval (z i)| = |G.eval (z i)|).le.trans (hG_le (z i) hzi_Icc))
        nlinarith
      exact ⟨hzi_Icc, hzi_lt_ζ, by have := sub_neg.mpr hzi_lt_ζ; nlinarith⟩
    have hz_right : ∀ i : Fin (2 * k + 1), ¬ (j : ℕ) < 2 * k - (i : ℕ) →
        z i ∈ Set.Icc (-1) 1 ∧ ζ < z i ∧ 0 ≤ (-1 : ℝ) ^ (i : ℕ) * Q.eval (z i) := by
      intro i hi
      set s : ℕ := 2 * k - (i : ℕ)
      let idx : Fin (k + 1) := ⟨s, by have := j.isLt; omega⟩
      have hz_eq : z i = 1 - μ * (1 - x₀ idx) := by simp only [z, hi, ↓reduceDIte, idx, s]
      have hρ_lt_x₀ : ρ₀ j < x₀ idx :=
        (hx₀_betw j).2.trans_le (hx₀_anti.antitone (Fin.le_def.mpr (not_lt.mp hi)))
      have hzi_gt_ζ : ζ < z i := by
        rw [hz_eq]
        have hmul_lt := mul_lt_mul_of_pos_left (by linarith : 1 - x₀ idx < 1 - ρ₀ j) hμ_pos
        have hμ_cancel : μ * (1 - ρ₀ j) = 1 - ζ := div_mul_cancel₀ (1 - ζ) h1ρ_pos.ne'
        linarith
      have hzi_le_one : z i ≤ 1 := by rw [hz_eq]; have := sub_nonneg.mpr (hx₀_mem idx).2; nlinarith
      have hzi_Icc : z i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hζ_Ioo.1], hzi_le_one⟩
      have hL_zi : L.eval (z i) = x₀ idx := by rw [hL_eval, hz_eq]; field_simp [hμ_pos.ne']; ring
      have hG_zi : G.eval (z i) = (-1 : ℝ) ^ (i : ℕ) := by
        rw [eval_comp, hL_zi, hx₀_alt idx]; dsimp [idx, s]
        rw [neg_one_pow_sub (Nat.lt_succ_iff.mp i.isLt), pow_mul]; norm_num
      have hT_zi : |T₂k.eval (z i)| ≤ 1 :=
        Chebyshev.abs_eval_T_real_le_one (N : ℤ) (abs_le.mpr hzi_Icc)
      have hprod_nn : 0 ≤ (-1 : ℝ) ^ (i : ℕ) * ((z i - ζ) * Q.eval (z i)) := by
        have hev : (G - T₂k).eval (z i) = (z i - ζ) * Q.eval (z i) := by rw [hQ_fac]; simp
        rw [← hev, eval_sub, hG_zi]
        have hp2 : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have habs : (-1 : ℝ) ^ (i : ℕ) * T₂k.eval (z i) ≤ 1 :=
          (le_abs_self _).trans ((by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] :
            |(-1 : ℝ) ^ (i : ℕ) * T₂k.eval (z i)| = |T₂k.eval (z i)|).le.trans hT_zi)
        nlinarith
      exact ⟨hzi_Icc, hzi_gt_ζ, by have := sub_pos.mpr hzi_gt_ζ; nlinarith⟩
    have hz_mono : StrictMono z := by
      intro i₁ i₂ hi₁₂
      have hs_lt : 2 * k - (i₂ : ℕ) < 2 * k - (i₁ : ℕ) := by
        have := i₁.isLt; have := i₂.isLt; have : (i₁ : ℕ) < (i₂ : ℕ) := hi₁₂; omega
      by_cases h1 : (j : ℕ) < 2 * k - (i₁ : ℕ) <;> by_cases h2 : (j : ℕ) < 2 * k - (i₂ : ℕ)
      · simp only [z, h1, h2, ↓reduceDIte]
        set φ₁ := ((2 * k - (i₁ : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ)
        have hφ_lt : ((2 * k - (i₂ : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ) < φ₁ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hs_lt) Real.pi_pos)
            hN_pos
        have hφ₁_le : φ₁ ≤ Real.pi := by
          dsimp [φ₁]; rw [div_le_iff₀ hN_pos]
          have : ((2 * k - (i₁ : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.sub_le (2 * k) (i₁ : ℕ)
          nlinarith [Real.pi_pos]
        exact Real.strictAntiOn_cos ⟨by positivity, hφ_lt.le.trans hφ₁_le⟩ ⟨by positivity, hφ₁_le⟩
          hφ_lt
      · exact (hz_left i₁ h1).2.1.trans (hz_right i₂ h2).2.1
      · exfalso; omega
      · simp only [z, h1, h2, ↓reduceDIte]
        have hx_lt : x₀ ⟨2 * k - (i₁ : ℕ), by have := j.isLt; omega⟩ <
            x₀ ⟨2 * k - (i₂ : ℕ), by have := j.isLt; omega⟩ := hx₀_anti (Fin.lt_def.mpr hs_lt)
        have := mul_lt_mul_of_pos_left (by linarith :
          1 - x₀ ⟨2 * k - (i₂ : ℕ), by have := j.isLt; omega⟩ <
            1 - x₀ ⟨2 * k - (i₁ : ℕ), by have := j.isLt; omega⟩) hμ_pos
        linarith
    exact hQ_ne (Polynomial.eq_zero_of_alternating_nonneg hQ_deg hz_mono one_ne_zero fun i ↦ by
      rw [one_mul]; by_cases hi : (j : ℕ) < 2 * k - (i : ℕ)
      · exact (hz_left i hi).2.2
      · exact (hz_right i hi).2.2)
  rw [hQ_zero, mul_zero, sub_eq_zero] at hQ_fac
  let x_star : ℝ := 1 - 2 * μ
  have hL_xstar : L.eval x_star = -1 := by
    rw [hL_eval]; dsimp [x_star]; field_simp [hμ_pos.ne']; ring
  have hG_xstar : G.eval x_star = 0 := by rw [eval_comp, hL_xstar, hq₀_neg_one]
  have hT_ge_one : 1 ≤ |T₂k.eval x_star| := Chebyshev.one_le_abs_eval_T_real (N : ℤ)
    (by rw [abs_of_neg (by dsimp [x_star]; linarith)]; dsimp [x_star]; linarith)
  rw [← hQ_fac, hG_xstar, abs_zero] at hT_ge_one; linarith

private lemma muntzChebyshevRoot_step {M k : ℕ} (hM : 1 ≤ M) (j : Fin k) :
    (M : ℝ) * (1 - muntzChebyshevRoot M k j) ≤
      ((M : ℝ) + 1) * (1 - muntzChebyshevRoot (M + 1) k j) := by
  by_contra! hlt
  set t₀ := muntzChebyshevRoot M k j
  set t₁ := muntzChebyshevRoot (M + 1) k j
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := muntzChebyshevRoot_mem_Ioo M k j
  have ht₁_Ioo : t₁ ∈ Set.Ioo (0 : ℝ) 1 := muntzChebyshevRoot_mem_Ioo (M + 1) k j
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀_Ioo.2
  have h1t₁_pos : 0 < 1 - t₁ := sub_pos.mpr ht₁_Ioo.2
  set μ : ℝ := (1 - t₀) / (1 - t₁)
  have hμ_gt_ratio : ((M : ℝ) + 1) / (M : ℝ) < μ := by
    dsimp [μ]; rw [div_lt_div_iff₀ hM_pos h1t₁_pos]; linarith
  have hMμ_gt_one : 1 < (M : ℝ) * (μ - 1) := by
    have hmul := mul_lt_mul_of_pos_left hμ_gt_ratio hM_pos
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul; linarith
  have hμ_sub_pos : 0 < μ - 1 := pos_of_mul_pos_right (zero_lt_one.trans hMμ_gt_one) hM_pos.le
  have hμ_pos : 0 < μ := by linarith
  let A : ℝ → ℝ := fun t ↦ (μ - 1) / μ + μ⁻¹ * t
  have hA_eq : ∀ t : ℝ, A t = ((μ - 1) + t) / μ := fun t ↦ by dsimp [A]; field_simp [hμ_pos.ne']
  have hA_one : A 1 = 1 := by rw [hA_eq]; field_simp [hμ_pos.ne']; ring
  have hA_t₀ : A t₀ = t₁ := by rw [hA_eq]; dsimp [μ]; field_simp [h1t₁_pos.ne', hμ_pos.ne']; ring
  have hA_Ioc : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t ∈ Set.Ioc 0 1 := fun t ht ↦ by
    rw [hA_eq]
    exact ⟨div_pos (by linarith [ht.1]) hμ_pos, (div_le_one hμ_pos).mpr (by linarith [ht.2])⟩
  let φ : ℝ → ℝ := fun t ↦ A t ^ (M + 1) * (t ^ M)⁻¹
  have hdφ : ∀ t : ℝ, 0 < t →
      HasDerivAt φ (A t ^ M * (t - (M : ℝ) * (μ - 1)) / (μ * t ^ (M + 1))) t := by
    intro t ht
    have hdA : HasDerivAt A μ⁻¹ t := by
      have h1 := (hasDerivAt_const t ((μ - 1) / μ)).add ((hasDerivAt_id t).const_mul μ⁻¹)
      simpa using h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (rfl : A x = _))
    have hd1 : HasDerivAt (fun s : ℝ ↦ A s ^ (M + 1)) (((M + 1 : ℕ) : ℝ) * A t ^ M * μ⁻¹) t :=
      hdA.pow (M + 1)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ M)⁻¹) (-((M : ℝ) * t ^ (M - 1)) / (t ^ M) ^ 2) t :=
      (hasDerivAt_pow M t).inv (pow_ne_zero M ht.ne')
    convert hd1.mul hd2 using 1
    have htM : t ^ M = t ^ (M - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ]
    have htM1 : t ^ (M + 1) = t ^ (M - 1) * t * t := by rw [pow_succ, htM]
    have ht_ne : t ≠ 0 := ht.ne'
    have htM_ne : t ^ (M - 1) ≠ 0 := pow_ne_zero _ ht_ne
    rw [pow_succ (A t) M, htM1, htM]; dsimp only [A]; push_cast
    field_simp [hμ_pos.ne', ht_ne, htM_ne]; ring
  have hφ_anti : StrictAntiOn φ (Set.Ioc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1)
      (fun t ht ↦ (hdφ t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdφ t (interior_subset ht).1).hasDerivWithinAt) fun t ht ↦ ?_
    obtain ⟨ht0, ht1⟩ := interior_subset ht
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos (hA_Ioc t ⟨ht0.le, ht1⟩).1 M) (by linarith)) (by positivity)
  have hφ_one : φ 1 = 1 := by simp [φ, hA_one]
  have hφ_t₀_gt_one : 1 < φ t₀ :=
    hφ_one ▸ hφ_anti ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ ⟨zero_lt_one, le_rfl⟩ ht₀_Ioo.2
  have hφ_t₀_pos : 0 < φ t₀ := zero_lt_one.trans hφ_t₀_gt_one
  obtain ⟨hE₀_pos, -, -, -, hp₀_prod, -⟩ := muntzChebyshev_core M k
  obtain ⟨hE₁_pos, -, -, -, hp₁_prod, -⟩ := muntzChebyshev_core (M + 1) k
  set p₀ := Polynomial.weightedChebyshev (fun t ↦ t ^ M) (Set.Icc 0 1) k
  set E₀ := Polynomial.weightedSupNorm (fun t ↦ t ^ M) (Set.Icc 0 1) p₀
  set p₁ := Polynomial.weightedChebyshev (fun t ↦ t ^ (M + 1)) (Set.Icc 0 1) k
  set E₁ := Polynomial.weightedSupNorm (fun t ↦ t ^ (M + 1)) (Set.Icc 0 1) p₁
  let A_poly : ℝ[X] := C ((μ - 1) / μ) + C μ⁻¹ * X
  have hAp_eval : ∀ t : ℝ, A_poly.eval t = A t := fun t ↦ by simp [A_poly, A]
  have hAp_deg : A_poly.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  let U : ℝ[X] := C (φ t₀ * E₁⁻¹) * p₁.comp A_poly
  let V : ℝ[X] := C E₀⁻¹ * p₀
  have hU_deg : U.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (natDegree_comp.trans_le
    ((Nat.mul_le_mul (Polynomial.weightedChebyshev_natDegree _ _ k).le hAp_deg).trans_eq
      (Nat.mul_one k)))
  have hV_deg : V.natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans_eq (Polynomial.weightedChebyshev_natDegree _ _ k)
  have hU_rel : ∀ t : ℝ, A t ^ (M + 1) * U.eval t =
      φ t₀ * (muntzChebyshev (M + 1) k).eval (A t) := fun t ↦ by
    rw [muntzChebyshev_def]; simp only [U, eval_mul, eval_C, eval_comp, hAp_eval, eval_pow, eval_X]
    ring
  have hV_rel : ∀ t : ℝ, t ^ M * V.eval t = (muntzChebyshev M k).eval t := fun t ↦ by
    rw [muntzChebyshev_def]; simp only [V, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hU_t₀ : U.eval t₀ = 0 := by
    have hp₁_t₁ : p₁.eval t₁ = 0 := by
      rw [hp₁_prod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [t₁])
    simp [U, hAp_eval, hA_t₀, hp₁_t₁]
  have hV_t₀ : V.eval t₀ = 0 := by
    have hp₀_t₀ : p₀.eval t₀ = 0 := by
      rw [hp₀_prod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [t₀])
    simp [V, hp₀_t₀]
  obtain ⟨Q, hQ_fac⟩ : (X - C t₀) ∣ (U - V) :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, eval_sub, hU_t₀, hV_t₀, sub_self])
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hev1 : (U - V).eval 1 = 0 := by rw [hQ_fac, hQ0, mul_zero, eval_zero]
    have hU1 : U.eval 1 = φ t₀ := by
      have h := hU_rel 1; rwa [hA_one, one_pow, one_mul, muntzChebyshev_eval_one, mul_one] at h
    have hV1 : V.eval 1 = 1 := by
      have h := hV_rel 1; rwa [one_pow, one_mul, muntzChebyshev_eval_one] at h
    rw [eval_sub, hU1, hV1] at hev1; linarith
  have hQ_deg : Q.natDegree < k := by
    have hsub_deg : (U - V).natDegree ≤ k := (natDegree_sub_le U V).trans (max_le hU_deg hV_deg)
    rw [hQ_fac, natDegree_mul (X_sub_C_ne_zero t₀) hQ_ne, natDegree_X_sub_C] at hsub_deg; omega
  obtain ⟨x₀, -, hx₀_anti, hx₀_pos, hx₀_mem, hx₀_alt, hx₀_betw⟩ :=
    exists_equiosc_muntzChebyshev hM k
  obtain ⟨x₁, -, hx₁_anti, hx₁_pos, hx₁_mem, hx₁_alt, hx₁_betw⟩ :=
    exists_equiosc_muntzChebyshev (Nat.le_add_left 1 M) k
  let z : Fin (k + 1) → ℝ := fun i ↦
    if hi : (j : ℕ) < k - (i : ℕ) then x₀ ⟨k - (i : ℕ), by omega⟩
    else 1 - μ * (1 - x₁ ⟨k - (i : ℕ), by omega⟩)
  have hz_left : ∀ i : Fin (k + 1), (j : ℕ) < k - (i : ℕ) →
      z i < t₀ ∧ 0 ≤ (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * Q.eval (z i) := by
    intro i hi
    set s : ℕ := k - (i : ℕ)
    let idx : Fin (k + 1) := ⟨s, by omega⟩
    have hz_eq : z i = x₀ idx := by simp only [z, hi, ↓reduceDIte, idx, s]
    have hzi_lt_t₀ : z i < t₀ := hz_eq ▸
      (hx₀_anti.antitone (Fin.le_def.mpr (by dsimp [idx, s]; omega))).trans_lt (hx₀_betw j).1
    have hzi_Icc : z i ∈ Set.Icc (0 : ℝ) 1 := hz_eq ▸ hx₀_mem idx
    have hzi_pos : 0 < z i := hz_eq ▸ hx₀_pos idx
    have hA_Icc : A (z i) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hA_Ioc (z i) hzi_Icc).1.le, (hA_Ioc (z i) hzi_Icc).2⟩
    have hA_pos : 0 < A (z i) := (hA_Ioc (z i) hzi_Icc).1
    have hφ_gt : φ t₀ < φ (z i) :=
      hφ_anti ⟨hzi_pos, hzi_Icc.2⟩ ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ hzi_lt_t₀
    have hU_abs : A (z i) ^ (M + 1) * |U.eval (z i)| ≤ φ t₀ := by
      have hT_le : |(muntzChebyshev (M + 1) k).eval (A (z i))| ≤ 1 :=
        (le_supNormOn_of_continuousOn isCompact_Icc
          (muntzChebyshev (M + 1) k).continuous.continuousOn hA_Icc).trans_eq
            (supNormOn_muntzChebyshev (M + 1) k)
      have habs := congrArg abs (hU_rel (z i))
      rw [abs_mul, abs_of_pos (pow_pos hA_pos _), abs_mul, abs_of_pos hφ_t₀_pos] at habs; nlinarith
    have hU_lt : |U.eval (z i)| < ((z i) ^ M)⁻¹ := by
      have h1 : |U.eval (z i)| ≤ φ t₀ * (A (z i) ^ (M + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hA_pos _), mul_comm]; exact hU_abs
      have h2 : φ t₀ * (A (z i) ^ (M + 1))⁻¹ < ((z i) ^ M)⁻¹ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hA_pos _)]
        have hφ_def : φ (z i) * (A (z i) ^ (M + 1))⁻¹ = ((z i) ^ M)⁻¹ := by
          dsimp [φ]; field_simp [(pow_pos hA_pos (M + 1)).ne']
        have hmul := mul_lt_mul_of_pos_right hφ_gt (pow_pos hA_pos (M + 1))
        dsimp [φ] at hmul
        nlinarith [pow_pos hA_pos (M + 1)]
      exact h1.trans_lt h2
    have hV_val : (-1 : ℝ) ^ s * V.eval (z i) = ((z i) ^ M)⁻¹ := by
      have hv := hV_rel (z i); rw [hz_eq, hx₀_alt idx, ← hz_eq] at hv; dsimp [idx] at hv
      have hp2 : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      apply mul_left_cancel₀ (pow_pos hzi_pos M).ne'
      rw [mul_inv_cancel₀ (pow_pos hzi_pos M).ne']
      calc (z i) ^ M * ((-1 : ℝ) ^ s * V.eval (z i))
          = (-1 : ℝ) ^ s * ((z i) ^ M * V.eval (z i)) := by ring
        _ = (-1 : ℝ) ^ s * (-1 : ℝ) ^ s := by rw [hv]
        _ = 1 := hp2
    have hdiff_neg : (-1 : ℝ) ^ s * (U.eval (z i) - V.eval (z i)) < 0 := by
      have habs : (-1 : ℝ) ^ s * U.eval (z i) ≤ |U.eval (z i)| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
      linarith
    have hev : U.eval (z i) - V.eval (z i) = (z i - t₀) * Q.eval (z i) := by
      rw [← eval_sub, hQ_fac]; simp
    rw [hev] at hdiff_neg
    have hQ_pos : 0 < (-1 : ℝ) ^ s * Q.eval (z i) := by have := sub_neg.mpr hzi_lt_t₀; nlinarith
    exact ⟨hzi_lt_t₀, neg_one_pow_sub (Nat.lt_succ_iff.mp i.isLt) ▸ hQ_pos.le⟩
  have hz_right : ∀ i : Fin (k + 1), ¬ (j : ℕ) < k - (i : ℕ) →
      t₀ < z i ∧ 0 ≤ (-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * Q.eval (z i) := by
    intro i hi
    set s : ℕ := k - (i : ℕ)
    let idx : Fin (k + 1) := ⟨s, by omega⟩
    have hz_eq : z i = 1 - μ * (1 - x₁ idx) := by simp only [z, hi, ↓reduceDIte, idx, s]
    have ht₁_lt_x₁ : t₁ < x₁ idx :=
      (hx₁_betw j).2.trans_le (hx₁_anti.antitone (Fin.le_def.mpr (not_lt.mp hi)))
    have hzi_gt_t₀ : t₀ < z i := by
      rw [hz_eq]
      have hmul_lt := mul_lt_mul_of_pos_left (by linarith : 1 - x₁ idx < 1 - t₁) hμ_pos
      have hμ_cancel : μ * (1 - t₁) = 1 - t₀ := div_mul_cancel₀ (1 - t₀) h1t₁_pos.ne'
      linarith
    have hzi_le_one : z i ≤ 1 := by rw [hz_eq]; have := sub_nonneg.mpr (hx₁_mem idx).2; nlinarith
    have hzi_pos : 0 < z i := ht₀_Ioo.1.trans hzi_gt_t₀
    have hzi_Icc : z i ∈ Set.Icc (0 : ℝ) 1 := ⟨hzi_pos.le, hzi_le_one⟩
    have hA_zi : A (z i) = x₁ idx := by rw [hA_eq, hz_eq]; field_simp [hμ_pos.ne']; ring
    have hA_pos : 0 < A (z i) := hA_zi ▸ hx₁_pos idx
    have hφ_lt : φ (z i) < φ t₀ :=
      hφ_anti ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ ⟨hzi_pos, hzi_le_one⟩ hzi_gt_t₀
    have hV_abs : |V.eval (z i)| ≤ ((z i) ^ M)⁻¹ := by
      have hT_le : |(muntzChebyshev M k).eval (z i)| ≤ 1 :=
        (le_supNormOn_of_continuousOn isCompact_Icc (muntzChebyshev M k).continuous.continuousOn
          hzi_Icc).trans_eq (supNormOn_muntzChebyshev M k)
      have habs := congrArg abs (hV_rel (z i))
      rw [abs_mul, abs_of_pos (pow_pos hzi_pos M)] at habs
      rw [← one_div, le_div_iff₀ (pow_pos hzi_pos M), mul_comm]; linarith
    have hU_val : (-1 : ℝ) ^ s * U.eval (z i) = φ t₀ * (A (z i) ^ (M + 1))⁻¹ := by
      have hu := hU_rel (z i); rw [hA_zi, hx₁_alt idx, ← hA_zi] at hu; dsimp [idx] at hu
      have hp2 : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      apply mul_left_cancel₀ (pow_pos hA_pos (M + 1)).ne'
      calc A (z i) ^ (M + 1) * ((-1 : ℝ) ^ s * U.eval (z i))
          = (-1 : ℝ) ^ s * (A (z i) ^ (M + 1) * U.eval (z i)) := by ring
        _ = (-1 : ℝ) ^ s * (φ t₀ * (-1 : ℝ) ^ s) := by rw [hu]
        _ = φ t₀ * ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) := by ring
        _ = φ t₀ * (A (z i) ^ (M + 1) * (A (z i) ^ (M + 1))⁻¹) := by
            rw [hp2, mul_inv_cancel₀ (pow_pos hA_pos (M + 1)).ne']
        _ = A (z i) ^ (M + 1) * (φ t₀ * (A (z i) ^ (M + 1))⁻¹) := by ring
    have hU_gt : ((z i) ^ M)⁻¹ < (-1 : ℝ) ^ s * U.eval (z i) := by
      rw [hU_val, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hA_pos (M + 1))]
      have : ((z i) ^ M)⁻¹ * A (z i) ^ (M + 1) = φ (z i) := by dsimp [φ]; ring
      linarith
    have hdiff_pos : 0 < (-1 : ℝ) ^ s * (U.eval (z i) - V.eval (z i)) := by
      have habs : (-1 : ℝ) ^ s * V.eval (z i) ≤ |V.eval (z i)| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
      linarith
    have hev : U.eval (z i) - V.eval (z i) = (z i - t₀) * Q.eval (z i) := by
      rw [← eval_sub, hQ_fac]; simp
    rw [hev] at hdiff_pos
    have hQ_pos : 0 < (-1 : ℝ) ^ s * Q.eval (z i) := by have := sub_pos.mpr hzi_gt_t₀; nlinarith
    exact ⟨hzi_gt_t₀, neg_one_pow_sub (Nat.lt_succ_iff.mp i.isLt) ▸ hQ_pos.le⟩
  have hz_mono : StrictMono z := by
    intro i₁ i₂ hi₁₂
    have hs_lt : k - (i₂ : ℕ) < k - (i₁ : ℕ) := by
      have := i₁.isLt; have := i₂.isLt; have : (i₁ : ℕ) < (i₂ : ℕ) := hi₁₂; omega
    by_cases h1 : (j : ℕ) < k - (i₁ : ℕ) <;> by_cases h2 : (j : ℕ) < k - (i₂ : ℕ)
    · simp only [z, h1, h2, ↓reduceDIte]; exact hx₀_anti (Fin.lt_def.mpr hs_lt)
    · exact (hz_left i₁ h1).1.trans (hz_right i₂ h2).1
    · exfalso; omega
    · simp only [z, h1, h2, ↓reduceDIte]
      have hx_lt : x₁ ⟨k - (i₁ : ℕ), by omega⟩ < x₁ ⟨k - (i₂ : ℕ), by omega⟩ :=
        hx₁_anti (Fin.lt_def.mpr hs_lt)
      have := mul_lt_mul_of_pos_left
        (by linarith : 1 - x₁ ⟨k - (i₂ : ℕ), by omega⟩ < 1 - x₁ ⟨k - (i₁ : ℕ), by omega⟩) hμ_pos
      linarith
  have hs_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact hQ_ne (Polynomial.eq_zero_of_alternating_nonneg hQ_deg hz_mono hs_ne fun i ↦ by
    by_cases hi : (j : ℕ) < k - (i : ℕ)
    · exact (hz_left i hi).2
    · exact (hz_right i hi).2)

private lemma muntzChebyshevRoot_add_ge {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (j : Fin k) :
    (k : ℝ) * (1 - muntzChebyshevRoot k k j) ≤
      ((k + m : ℕ) : ℝ) * (1 - muntzChebyshevRoot (k + m) k j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      refine ih.trans ?_
      have hstep := muntzChebyshevRoot_step (by omega : 1 ≤ k + m) j
      rw [← Nat.add_assoc]
      exact_mod_cast hstep

/-- Explicit positive constant $1 / 32$ in the quadratic gap upper bounds near $1$ for the zeros of
equioscillating incomplete and Müntz–Chebyshev polynomials. -/
noncomputable def equioscZeroGapConst : ℝ := 1 / 32

/-- Definitional unfolding of `equioscZeroGapConst`. -/
theorem equioscZeroGapConst_def : equioscZeroGapConst = 1 / 32 := by rfl

/-- Strict positivity of `equioscZeroGapConst`. -/
theorem equioscZeroGapConst_pos : 0 < equioscZeroGapConst := by
  rw [equioscZeroGapConst_def]; norm_num

/-- Upper bound $\rho_j \le \gamma_j$ comparing the $j$-th zero of `incompleteEquioscPoly k m` with
the shifted Chebyshev node `gammaNode k m (j + 1)`. -/
theorem incompleteEquioscRoot_le_gammaNode {k m : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    incompleteEquioscRoot k m j ≤ gammaNode k m ((j : ℕ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + m)
  have hbase := incompleteEquioscRoot_zero_le_alphaNode_sub_one hk j
  have hind := muntzChebyshevRoot_add_ge hk m j
  have h0_eq : incompleteEquioscRoot k 0 j = 2 * muntzChebyshevRoot k k j - 1 := by
    simpa using (incompleteEquiosc_eq_muntzChebyshev_comp (k := k) (m := 0) (by omega)).2 j
  have hm_eq : incompleteEquioscRoot k m j = 2 * muntzChebyshevRoot (k + m) k j - 1 :=
    (incompleteEquiosc_eq_muntzChebyshev_comp (k := k) (m := m) (by omega)).2 j
  have hgap : (k : ℝ) * (2 - alphaNode k ((j : ℕ) + 1)) ≤
      ((k + m : ℕ) : ℝ) * (1 - incompleteEquioscRoot k m j) := by
    calc (k : ℝ) * (2 - alphaNode k ((j : ℕ) + 1))
        ≤ (k : ℝ) * (1 - incompleteEquioscRoot k 0 j) :=
          mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      _ = 2 * ((k : ℝ) * (1 - muntzChebyshevRoot k k j)) := by rw [h0_eq]; ring
      _ ≤ 2 * (((k + m : ℕ) : ℝ) * (1 - muntzChebyshevRoot (k + m) k j)) :=
          mul_le_mul_of_nonneg_left hind zero_le_two
      _ = ((k + m : ℕ) : ℝ) * (1 - incompleteEquioscRoot k m j) := by rw [hm_eq]; ring
  have hgamma : ((k + m : ℕ) : ℝ) * (1 - gammaNode k m ((j : ℕ) + 1)) =
      (k : ℝ) * (2 - alphaNode k ((j : ℕ) + 1)) := by
    rw [gammaNode_def]
    have hden_pos : 0 < 1 + (m : ℝ) / (k : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg m) hk_pos.le)
    push_cast; field_simp [hk_pos.ne', hden_pos.ne']; ring
  rw [← hgamma] at hgap
  linarith [le_of_mul_le_mul_left hgap hkm_pos]

/-- Quadratic gap bound $\rho_j \le 1 - \frac{c_4 j^2}{(2k + m)k}$ near $1$ for the zeros of
`incompleteEquioscPoly k m` when $k, m \ge 1$, with $c_4 = 1 / 32$. -/
theorem incompleteEquioscRoot_le_one_sub {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (j : Fin k) :
    incompleteEquioscRoot k m j ≤
      1 - equioscZeroGapConst * (((j : ℕ) + 1 : ℝ) ^ 2) / (((2 * k + m : ℕ) : ℝ) * (k : ℝ)) := by
  have h1 := incompleteEquioscRoot_le_gammaNode (m := m) hk j
  have h2 := one_sub_gammaNode_ge hk hm (Nat.le_add_left 1 (j : ℕ)) (Nat.succ_le_of_lt j.isLt)
  rw [show (((j : ℕ) + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl] at h2
  rw [equioscZeroGapConst_def]
  have hpos : 0 < ((2 * k + m : ℕ) : ℝ) * (k : ℝ) := by positivity
  have hhalf : (1 / 32 : ℝ) * (((j : ℕ) + 1 : ℝ) ^ 2) / (((2 * k + m : ℕ) : ℝ) * (k : ℝ)) ≤
      (((j : ℕ) + 1 : ℝ) ^ 2) / (16 * ((2 * k + m : ℕ) : ℝ) * (k : ℝ)) := by
    rw [div_le_div_iff₀ hpos (by positivity)]; nlinarith [sq_nonneg ((j : ℕ) + 1 : ℝ)]
  linarith

/-- Combined Chebyshev node comparison $\rho_j \le \gamma_j$ and quadratic gap bound
$\rho_j \le 1 - \frac{c_4 j^2}{(2k + m)k}$ for the zeros of `incompleteEquioscPoly k m`
($k, m \ge 1$). -/
theorem lemma_3_7 {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (j : Fin k) :
    incompleteEquioscRoot k m j ≤ gammaNode k m ((j : ℕ) + 1) ∧
      incompleteEquioscRoot k m j ≤
        1 - equioscZeroGapConst * (((j : ℕ) + 1 : ℝ) ^ 2) /
          (((2 * k + m : ℕ) : ℝ) * (k : ℝ)) :=
  ⟨incompleteEquioscRoot_le_gammaNode hk j, incompleteEquioscRoot_le_one_sub hk hm j⟩

/-- Reversal of the inequality $1 - \frac{c_4 j^2}{(\nu + \kappa)\kappa} \le
1 - \frac{c_4 j^2}{\nu\kappa}$ whenever $c_4 > 0$, $\kappa + 1 \le \nu$, and
$1 \le j \le \kappa$. -/
theorem not_lemma_3_8_second_ineq_same_const {c₄ : ℝ} (hc₄ : 0 < c₄) {ν κ j : ℕ}
    (hν : κ + 1 ≤ ν) (hj1 : 1 ≤ j) (hjκ : j ≤ κ) :
    ¬ (1 - c₄ * (j : ℝ) ^ 2 / (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) ≤
        1 - c₄ * (j : ℝ) ^ 2 / ((ν : ℝ) * (κ : ℝ))) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjκ))
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < κ + 1) hν)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hden_lt : (ν : ℝ) * (κ : ℝ) < ((ν + κ : ℕ) : ℝ) * (κ : ℝ) := by push_cast; nlinarith
  have hdiv_lt := div_lt_div_of_pos_left (by positivity : 0 < c₄ * (j : ℝ) ^ 2)
    (mul_pos hν_pos hκ_pos) hden_lt
  linarith

/-- Quadratic gap bound $\beta_j \le 1 - \frac{(c_4 / 2) j^2}{(\nu + \kappa)\kappa}$ near $1$
for the zeros of `muntzChebyshev ν κ` when $1 \le \kappa \le \nu - 1$. -/
theorem muntzChebyshevRoot_le_one_sub {ν κ : ℕ} (hκ : 1 ≤ κ) (hν : κ + 1 ≤ ν) (j : Fin κ) :
    muntzChebyshevRoot ν κ j ≤
      1 - (equioscZeroGapConst / 2) * (((j : ℕ) + 1 : ℝ) ^ 2) /
        (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) := by
  have haff := muntzChebyshevRoot_eq_incompleteEquioscRoot (by omega : κ ≤ ν) j
  have hrho := incompleteEquioscRoot_le_one_sub hκ (by omega : 1 ≤ ν - κ) j
  rw [show 2 * κ + (ν - κ) = ν + κ by omega] at hrho
  have hdiv_eq : (equioscZeroGapConst / 2) * (((j : ℕ) + 1 : ℝ) ^ 2) /
      (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) =
      (equioscZeroGapConst * (((j : ℕ) + 1 : ℝ) ^ 2) / (((ν + κ : ℕ) : ℝ) * (κ : ℝ))) / 2 := by
    ring
  linarith

/-- Repaired two-step quadratic gap bound
$\beta_j \le 1 - \frac{(c_4 / 2) j^2}{(\nu + \kappa)\kappa}
  \le 1 - \frac{(c_4 / 4) j^2}{\nu\kappa}$
for the zeros of `muntzChebyshev ν κ` when $1 \le \kappa \le \nu - 1$. -/
theorem lemma_3_8_repaired {ν κ : ℕ} (hκ : 1 ≤ κ) (hν : κ + 1 ≤ ν) (j : Fin κ) :
    muntzChebyshevRoot ν κ j ≤
        1 - (equioscZeroGapConst / 2) * (((j : ℕ) + 1 : ℝ) ^ 2) /
          (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) ∧
      1 - (equioscZeroGapConst / 2) * (((j : ℕ) + 1 : ℝ) ^ 2) /
          (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) ≤
        1 - (equioscZeroGapConst / 4) * (((j : ℕ) + 1 : ℝ) ^ 2) / ((ν : ℝ) * (κ : ℝ)) := by
  refine ⟨muntzChebyshevRoot_le_one_sub hκ hν j, ?_⟩
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  have hc_pos : 0 < equioscZeroGapConst := equioscZeroGapConst_pos
  have h2ν : ((ν + κ : ℕ) : ℝ) ≤ 2 * (ν : ℝ) := by exact_mod_cast (by omega : ν + κ ≤ 2 * ν)
  have hdiv : (equioscZeroGapConst / 4) * (((j : ℕ) + 1 : ℝ) ^ 2) / ((ν : ℝ) * (κ : ℝ)) ≤
      (equioscZeroGapConst / 2) * (((j : ℕ) + 1 : ℝ) ^ 2) / (((ν + κ : ℕ) : ℝ) * (κ : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hν_pos hκ_pos) (by positivity)]
    have : 0 ≤ equioscZeroGapConst * (((j : ℕ) + 1 : ℝ) ^ 2) * (κ : ℝ) := by positivity
    nlinarith
  linarith

end Papers.arxiv_1809_07733
