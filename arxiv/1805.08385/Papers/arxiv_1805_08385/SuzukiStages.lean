module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Papers.arxiv_1805_08385.RandomizationLemma

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Suzuki stage representation and Corollary 1 (`cor:randpf`)

This module develops the explicit stage representation of the permuted `(2k)`th-order Suzuki
product formula `S₂ₖ^σ(λ)` with `κ = 2 · 5^(k-1)` forward/backward sweeps, proving its weight sum
(`= 1`), weight bound (`|q_a| ≤ 1`), palindromic symmetry, and exact equality with `stageProduct`,
and derives **Corollary 1** (`cor:randpf`, `eq:nondegpf`) of Childs–Ostrander–Su
(`arXiv:1805.08385`).

## Main definitions

* `Papers.arxiv_1805_08385.suzukiStageList`: recursive list of `(weight, reversed?)` stages.
* `Papers.arxiv_1805_08385.suzukiStageWeights`, `suzukiStagePerms`: explicit `2 · 5^(k-1)`
  stage weights and sweep permutations of `S₂ₖ^σ`.
* `Papers.arxiv_1805_08385.stageListFactors`: expanded factor list of a stage list.

## Main results

* `Papers.arxiv_1805_08385.suzukiCoeff_bounds`, `suzukiCoeff_odd_sum_eq_zero`: bounds and
  cancellation identity `4 p_k^(2k-1) + (1 - 4 p_k)^(2k-1) = 0`.
* `Papers.arxiv_1805_08385.permutedSuzuki_eq_stageProduct`: `S₂ₖ^σ(λ)` as a `stageProduct`.
* `Papers.arxiv_1805_08385.randomized_product_formula_nondeg`: Corollary 1 (`cor:randpf`).
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Bounds and identities for Suzuki's coefficients `p_k` -/

/-- Bounds on Suzuki's coefficient `p_k = 1 / (4 - 4^(1/(2k-1)))` for `k ≥ 2`:
`1 / 3 < p_k < 1 / 2`, hence `|p_k| ≤ 1` and `|1 - 4 p_k| ≤ 1`. -/
theorem suzukiCoeff_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) < suzukiCoeff k ∧ suzukiCoeff k < (1 / 2 : ℝ) := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_ge3 : (3 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (2 * (k : ℝ) - 1) := by positivity
  have hexp_le : (1 : ℝ) / (2 * (k : ℝ) - 1) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ hk_pos (by norm_num)]
    linarith
  have h4_gt1 : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) :=
    Real.one_lt_rpow (by norm_num) hexp_pos
  have h4_lt2 : (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < 2 := by
    calc
      (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < (4 : ℝ) ^ ((1 / 2 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_le
      _ = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  rw [suzukiCoeff_eq]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- Key Suzuki cancellation identity: `4 p_k^(2k-1) + (1 - 4 p_k)^(2k-1) = 0` for `k ≥ 2`. -/
theorem suzukiCoeff_odd_sum_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    4 * suzukiCoeff k ^ (2 * k - 1) + (1 - 4 * suzukiCoeff k) ^ (2 * k - 1) = 0 := by
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    have : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub this]
    push_cast
    rfl
  set α : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1))
  have hα_pow : α ^ (2 * k - 1) = 4 := by
    rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (by norm_num)]
    have hne : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [div_mul_cancel₀ 1 hne, Real.rpow_one]
  have hp : suzukiCoeff k = 1 / (4 - α) := suzukiCoeff_eq k
  have hdenom : 4 - α ≠ 0 := by
    have ⟨hgt, _⟩ := suzukiCoeff_bounds hk
    rw [hp] at hgt
    intro h0
    rw [h0, div_zero] at hgt
    linarith
  have h1m4p : 1 - 4 * suzukiCoeff k = -α * suzukiCoeff k := by
    rw [hp]
    field_simp
    ring
  have hodd : Odd (2 * k - 1) := by
    refine ⟨k - 1, ?_⟩
    omega
  rw [h1m4p, mul_pow, neg_pow, hodd.neg_one_pow, hα_pow]
  ring

/-! ### Stage list and explicit stage weights/permutations -/

/-- Recursive list of `(weight, reversed?)` stages representing `S_{2(m+1)}^σ`. -/
noncomputable def suzukiStageList : ℕ → List (ℝ × Bool)
  | 0 => [(1 / 2, false), (1 / 2, true)]
  | m + 1 =>
    let p := suzukiCoeff (m + 2)
    let prev := suzukiStageList m
    let sp := prev.map fun x => (p * x.1, x.2)
    let sm := prev.map fun x => ((1 - 4 * p) * x.1, x.2)
    sp ++ sp ++ sm ++ sp ++ sp

/-- Base equation for `suzukiStageList 0`. -/
theorem suzukiStageList_zero : suzukiStageList 0 = [(1 / 2, false), (1 / 2, true)] := by
  rfl

/-- Recursive equation for `suzukiStageList (m + 1)`. -/
theorem suzukiStageList_succ (m : ℕ) :
    suzukiStageList (m + 1) =
      (suzukiStageList m).map (fun x => (suzukiCoeff (m + 2) * x.1, x.2)) ++
        (suzukiStageList m).map (fun x => (suzukiCoeff (m + 2) * x.1, x.2)) ++
        (suzukiStageList m).map (fun x => ((1 - 4 * suzukiCoeff (m + 2)) * x.1, x.2)) ++
        (suzukiStageList m).map (fun x => (suzukiCoeff (m + 2) * x.1, x.2)) ++
        (suzukiStageList m).map (fun x => (suzukiCoeff (m + 2) * x.1, x.2)) := by
  rfl

/-- `suzukiStageList m` has length `2 * 5 ^ m`. -/
theorem suzukiStageList_length (m : ℕ) : (suzukiStageList m).length = 2 * 5 ^ m := by
  induction m with
  | zero => simp [suzukiStageList_zero]
  | succ m ih =>
    simp only [suzukiStageList_succ, List.length_append, List.length_map, ih]
    ring

/-- The stage weights in `suzukiStageList m` sum to `1`. -/
theorem suzukiStageList_weight_sum (m : ℕ) :
    ((suzukiStageList m).map Prod.fst).sum = 1 := by
  induction m with
  | zero =>
    rw [suzukiStageList_zero]
    norm_num
  | succ m ih =>
    have hscale : ∀ (c : ℝ) (l : List (ℝ × Bool)),
        ((l.map fun x => (c * x.1, x.2)).map Prod.fst).sum = c * (l.map Prod.fst).sum := by
      intro c l
      induction l with
      | nil => simp
      | cons a rest ihr => simp only [List.map_cons, List.sum_cons, ihr, mul_add]
    simp only [suzukiStageList_succ, List.map_append, List.sum_append, hscale, ih]
    ring

/-- Every stage weight in `suzukiStageList m` has absolute value at most `1`. -/
theorem suzukiStageList_abs_le_one (m : ℕ) :
    ∀ x ∈ suzukiStageList m, |x.1| ≤ 1 := by
  induction m with
  | zero =>
    intro x hx
    simp only [suzukiStageList_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  | succ m ih =>
    have ⟨hp_gt, hp_lt⟩ := suzukiCoeff_bounds (k := m + 2) (by omega)
    have hp_abs : |suzukiCoeff (m + 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hm_abs : |1 - 4 * suzukiCoeff (m + 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hmul1 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun {a b} ha hb => by
      rw [abs_mul]
      calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    intro x hx
    simp only [suzukiStageList_succ, List.mem_append, List.mem_map] at hx
    rcases hx with ((((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact hmul1 hp_abs (ih y hy)
    · exact hmul1 hp_abs (ih y hy)
    · exact hmul1 hm_abs (ih y hy)
    · exact hmul1 hp_abs (ih y hy)
    · exact hmul1 hp_abs (ih y hy)

/-- Palindromic symmetry of `suzukiStageList m`: reversing flips each stage's direction bit. -/
theorem suzukiStageList_reverse (m : ℕ) :
    (suzukiStageList m).reverse = (suzukiStageList m).map fun x => (x.1, !x.2) := by
  induction m with
  | zero => simp [suzukiStageList_zero]
  | succ m ih =>
    have hmap_rev : ∀ (c : ℝ) (l : List (ℝ × Bool)),
        (l.map fun x => (c * x.1, x.2)).reverse =
          (l.reverse).map fun x => (c * x.1, x.2) := fun _ _ => (List.map_reverse).symm
    simp only [suzukiStageList_succ, List.reverse_append, hmap_rev, ih, List.map_append,
      List.map_map, Function.comp_def, List.append_assoc]

/-- Stage weights `q : Fin (2 * 5^(k-1)) → ℝ` for the `(2k)`th-order Suzuki formula. -/
noncomputable def suzukiStageWeights (k : ℕ) : Fin (2 * 5 ^ (k - 1)) → ℝ :=
  fun a => ((suzukiStageList (k - 1))[a.1]'(by rw [suzukiStageList_length]; exact a.2)).1

/-- Stage permutations `π : Fin (2 * 5^(k-1)) → Perm (Fin L)` for the `(2k)`th-order Suzuki
formula (`1` for forward sweeps, `Fin.revPerm` for backward sweeps). -/
noncomputable def suzukiStagePerms (k L : ℕ) : Fin (2 * 5 ^ (k - 1)) → Equiv.Perm (Fin L) :=
  fun a =>
    if ((suzukiStageList (k - 1))[a.1]'(by rw [suzukiStageList_length]; exact a.2)).2 then
      Fin.revPerm
    else
      1

/-- The Suzuki stage weights sum to `1`. -/
theorem sum_suzukiStageWeights (k : ℕ) :
    ∑ a : Fin (2 * 5 ^ (k - 1)), suzukiStageWeights k a = 1 := by
  have h1 :
      (∑ a : Fin (2 * 5 ^ (k - 1)), suzukiStageWeights k a) =
        ((suzukiStageList (k - 1)).map Prod.fst).sum := by
    rw [Fin.sum_univ_def]
    congr 1
    refine List.ext_getElem (by simp [suzukiStageList_length]) fun i hi₁ hi₂ => ?_
    simp [suzukiStageWeights]
  rw [h1]
  exact suzukiStageList_weight_sum (k - 1)

/-- Every Suzuki stage weight has absolute value at most `1`. -/
theorem abs_suzukiStageWeights_le_one (k : ℕ) (a : Fin (2 * 5 ^ (k - 1))) :
    |suzukiStageWeights k a| ≤ 1 :=
  suzukiStageList_abs_le_one (k - 1) _ (List.getElem_mem _)

/-! ### Stage-factor expansion and Corollary 1 (`cor:randpf`) -/

section StageExpansion

variable {d : Type*}

/-- Factor list of a stage list `stages : List (ℝ × Bool)` applied to `σ`, `H`, `lam`. -/
noncomputable def stageListFactors {L : ℕ} (stages : List (ℝ × Bool))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) : List (Matrix d d ℂ) :=
  stages.flatMap fun st =>
    (List.finRange L).map fun b =>
      ((st.1 : ℂ) * lam) • H (σ (if st.2 then b.rev else b))

/-- Explicit formula for `stageListFactors`. -/
theorem stageListFactors_eq {L : ℕ} (stages : List (ℝ × Bool))
    (σ : Equiv.Perm (Fin L)) (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    stageListFactors stages σ H lam =
      stages.flatMap fun st =>
        (List.finRange L).map fun b =>
          ((st.1 : ℂ) * lam) • H (σ (if st.2 then b.rev else b)) := by
  rfl

/-- `stageFactors` of Suzuki stages equals `stageListFactors (suzukiStageList (k - 1))`. -/
theorem stageFactors_suzuki_eq {L : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    stageFactors (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam =
      stageListFactors (suzukiStageList (k - 1)) σ H lam := by
  rw [stageFactors_eq, stageListFactors_eq]
  have hmap :
      ((List.finRange (2 * 5 ^ (k - 1) * L)).map fun i =>
        let p := finProdFinEquiv.symm i
        ((suzukiStageWeights k p.1 : ℂ) * lam) • H (σ (suzukiStagePerms k L p.1 p.2))) =
      ((List.finRange (2 * 5 ^ (k - 1) * L)).map finProdFinEquiv.symm).map fun p =>
        ((suzukiStageWeights k p.1 : ℂ) * lam) • H (σ (suzukiStagePerms k L p.1 p.2)) := by
    rw [List.map_map]; rfl
  rw [hmap, map_finProdFinEquiv_symm_finRange, List.map_flatMap]
  have hlist :
      suzukiStageList (k - 1) =
        (List.finRange (2 * 5 ^ (k - 1))).map fun a =>
          (suzukiStageList (k - 1))[a.1]'(by rw [suzukiStageList_length]; exact a.2) := by
    refine List.ext_getElem (by simp [suzukiStageList_length]) fun i hi₁ hi₂ => ?_
    simp
  conv_rhs => rw [hlist, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  simp only [List.map_map, Function.comp_def, suzukiStageWeights, suzukiStagePerms]
  refine List.map_congr_left fun b _ => ?_
  by_cases hb : ((suzukiStageList (k - 1))[a.1]'(by rw [suzukiStageList_length]; exact a.2)).2 <;>
    simp [hb]

/-- Reversing `stageListFactors (suzukiStageList m)` leaves it unchanged (it is a palindrome). -/
theorem stageListFactors_suzuki_reverse {L : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    (stageListFactors (suzukiStageList m) σ H lam).reverse =
      stageListFactors (suzukiStageList m) σ H lam := by
  rw [stageListFactors_eq, List.reverse_flatMap, suzukiStageList_reverse, List.flatMap_map]
  refine List.flatMap_congr fun st _ => ?_
  dsimp only [Function.comp_def]
  rw [← List.map_reverse, reverse_finRange, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  cases st.2 <;> simp

variable [Fintype d] [DecidableEq d]

/-- Exact equality between the recursive definition `permutedSuzuki k` (`eq:permpf`) and the
stage-ordered exponential product `stageProduct` (`eq:avg`) for `k ≥ 1`. -/
theorem permutedSuzuki_eq_stageProduct {L k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin L))
    (H : Fin L → Matrix d d ℂ) (lam : ℂ) :
    permutedSuzuki k σ H lam =
      stageProduct (suzukiStageWeights k) (suzukiStagePerms k L) σ H lam := by
  rw [stageProduct_eq_exp_prod, stageFactors_suzuki_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  clear hk
  induction m generalizing lam with
  | zero =>
    rw [Nat.zero_add, permutedSuzuki_one, suzukiStageList_zero, stageListFactors_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.prod_append, List.map_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
    rw [reverse_finRange, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun b _ => ?_
      congr 2
      push_cast
      ring
    · congr 1
      refine List.map_congr_left fun b _ => ?_
      dsimp only [Function.comp_def]
      congr 2
      push_cast
      ring
  | succ m ih =>
    have hscale : ∀ (c : ℝ) (l : List (ℝ × Bool)),
        stageListFactors (l.map fun x => (c * x.1, x.2)) σ H lam =
          stageListFactors l σ H ((c : ℂ) * lam) := by
      intro c l
      rw [stageListFactors_eq, stageListFactors_eq, List.flatMap_map]
      refine List.flatMap_congr fun st _ => ?_
      dsimp only [Function.comp_def]
      refine List.map_congr_left fun b _ => ?_
      congr 1
      push_cast
      ring
    rw [show m + 1 + 1 = m + 2 by omega, permutedSuzuki_succ_succ, suzukiStageList_succ]
    simp only [stageListFactors_eq, List.flatMap_append, List.map_append, List.prod_append]
    have h1 := hscale (suzukiCoeff (m + 2)) (suzukiStageList m)
    have h2 := hscale (1 - 4 * suzukiCoeff (m + 2)) (suzukiStageList m)
    rw [stageListFactors_eq, stageListFactors_eq] at h1 h2
    rw [h1, h2]
    have ihp := ih ((suzukiCoeff (m + 2) : ℂ) * lam)
    have ihm := ih ((1 - 4 * (suzukiCoeff (m + 2) : ℂ)) * lam)
    rw [stageListFactors_eq] at ihp ihm
    have hcast : ((1 - 4 * suzukiCoeff (m + 2) : ℝ) : ℂ) * lam =
        (1 - 4 * (suzukiCoeff (m + 2) : ℂ)) * lam := by push_cast; ring
    rw [hcast, ← ihp, ← ihm]
    simp only [sq, Matrix.mul_assoc]

/-- **Corollary 1 (`cor:randpf`, `eq:nondegpf`)** of Childs–Ostrander–Su (`arXiv:1805.08385`):
for any `k ≥ 1`, matrices `{H_j}_{j=1}^L`, `λ ∈ ℂ`, and `s ∈ ℕ`, the `s`th-order nondegenerate term
of the average `(2k)`th-order randomized product formula equals the `s`th-order nondegenerate term
of `V(λ)`, namely `(λ^s / s!) ∑_{m₁,…,m_s pairwise distinct} H_{m₁} ⋯ H_{m_s}`. -/
theorem randomized_product_formula_nondeg {L k : ℕ} (H : Fin L → Matrix d d ℂ) (lam : ℂ) (s : ℕ) :
    avgNondegTerm (suzukiStageWeights k) (suzukiStagePerms k L) H lam s =
      idealNondegTerm H lam s := by
  rw [randomization_lemma, idealNondegTerm_eq]
  have hsumC : (∑ a : Fin (2 * 5 ^ (k - 1)), (suzukiStageWeights k a : ℂ)) = 1 := by
    exact_mod_cast sum_suzukiStageWeights k
  rw [hsumC, one_mul]

end StageExpansion

end Papers.arxiv_1805_08385
