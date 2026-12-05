module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_01062.Defs

import Mathlib.Algebra.Ring.GeomSum
import Papers.arxiv_1801_01062.CompanionNorm
import Papers.arxiv_1801_01062.CongruenceBounds
import Papers.arxiv_1801_01062.IntegerSystems

/-!
# Canonical Number Systems and `k`-Block Parallel Addition

Canonical Number Systems (`IsCanonicalNumberSystem`), Euclidean radix-step termination criteria,
negative integer CNS instantiations, the expanding-base property of every CNS base, and existence of
`k`-block parallel addition on both `{0, ..., 2|N(β)| - 2}` and `{-|N(β)| + 1, ..., |N(β)| - 1}`
from Jan Legerský and Milena Svobodová, *Construction of Algorithms for Parallel Addition*
(`arXiv:1801.01062v2`, Section 7.3.3), proved under standard Lean axioms.

## Main declarations

- **Definition and radix-step criterion**: `IsCanonicalNumberSystem`,
  `isCanonicalNumberSystem_of_radixStep`, `isCanonicalNumberSystem_neg_intCast`.
- **Algebraic norm and expanding property**: `IsCanonicalNumberSystem.two_le_natAbs_eval_zero`,
  `IsCanonicalNumberSystem.isExpanding`.
- **`k`-block parallel addition in a CNS**:
  `IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition`,
  `IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition_natIic`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 7.3.3 (Remark 7.1, Table 6)**: `IsCanonicalNumberSystem`,
  `isCanonicalNumberSystem_neg_intCast`, `IsCanonicalNumberSystem.two_le_natAbs_eval_zero`,
  `IsCanonicalNumberSystem.isExpanding`,
  `IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition`,
  `IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition_natIic`.

## Formalization Notes

Table 6 (lines 1094 and 1100–1101) in Section 7.3.3 of `arXiv:1801.01062v2` prints `β = 1 - i`
alongside `m_β = X^2 + 2X + 2`, prints `β = 1 - ω` alongside `m_β = X^2 + 3X + 3`, and lists
`{0, 1, ±ω, ω^2}` for the `3`-block Eisenstein alphabet; see `PenneySystems.lean`,
`EisensteinSystems.lean`, and `README.md` (`## Formalization Notes`) for compiling disproofs and
the true Section 7.4/7.5 bases `-1 + i`, `-1 + ω`, and `{0, 1, ω, -ω, -ω^2}`.
-/

public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Matrix Pointwise

/-! ### Definition and Radix-Step Criterion -/

/-- An algebraic integer `β` forms a *Canonical Number System (CNS)* if `|(minpoly ℤ β)(0)| ≥ 1`
and every `x ∈ ℤ[β]` admits a unique finitely supported radix representation
`x = ∑' k, c k * β ^ k` with digits `c k ∈ {0, ..., |(minpoly ℤ β)(0)| - 1}`. -/
@[expose] def IsCanonicalNumberSystem (β : ℂ) : Prop :=
  IsIntegral ℤ β ∧ 1 ≤ ((minpoly ℤ β).eval 0).natAbs ∧
    ∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℂ), ∃! c : ℕ → ℕ,
      (Function.support c).Finite ∧ (∀ k, c k < ((minpoly ℤ β).eval 0).natAbs) ∧
        x = ∑' k : ℕ, (c k : ℂ) * β ^ k

theorem isCanonicalNumberSystem_def (β : ℂ) : IsCanonicalNumberSystem β =
    (IsIntegral ℤ β ∧ 1 ≤ ((minpoly ℤ β).eval 0).natAbs ∧
      ∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℂ), ∃! c : ℕ → ℕ,
        (Function.support c).Finite ∧ (∀ k, c k < ((minpoly ℤ β).eval 0).natAbs) ∧
          x = ∑' k : ℕ, (c k : ℂ) * β ^ k) := rfl

@[simp, grind =] theorem isCanonicalNumberSystem_iff {β : ℂ} : IsCanonicalNumberSystem β ↔
    IsIntegral ℤ β ∧ 1 ≤ ((minpoly ℤ β).eval 0).natAbs ∧
      ∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℂ), ∃! c : ℕ → ℕ,
        (Function.support c).Finite ∧ (∀ k, c k < ((minpoly ℤ β).eval 0).natAbs) ∧
          x = ∑' k : ℕ, (c k : ℂ) * β ^ k := Iff.rfl

/-- Radix-step criterion for Canonical Number Systems: if a coordinate parametrization `emb : α → ℂ`
of `ℤ[β]` admits unique Euclidean division `emb p = digit p + β * emb (step p)` with
`digit p < |(minpoly ℤ β)(0)|` and every orbit of `step` reaches `zero_α`, then `β` forms a
Canonical Number System. -/
theorem isCanonicalNumberSystem_of_radixStep {β : ℂ} {α : Type*} (emb : α → ℂ) (zero_α : α)
    (digit : α → ℕ) (step : α → α) (hint : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    (hN : 1 ≤ ((minpoly ℤ β).eval 0).natAbs) (hemb_zero : emb zero_α = 0)
    (hstep_zero : step zero_α = zero_α)
    (hsurj : ∀ x ∈ Algebra.adjoin ℤ ({β} : Set ℂ), ∃ p : α, emb p = x)
    (hdigit_lt : ∀ p : α, digit p < ((minpoly ℤ β).eval 0).natAbs)
    (hdiv : ∀ p : α, emb p = (digit p : ℂ) + β * emb (step p))
    (huniq : ∀ {d₁ d₂ : ℕ} {q₁ q₂ : α},
      d₁ < ((minpoly ℤ β).eval 0).natAbs → d₂ < ((minpoly ℤ β).eval 0).natAbs →
        (d₁ : ℂ) + β * emb q₁ = (d₂ : ℂ) + β * emb q₂ → d₁ = d₂)
    (hterm : ∀ p : α, ∃ m : ℕ, step^[m] p = zero_α) :
    IsCanonicalNumberSystem β := by
  classical
  let N := ((minpoly ℤ β).eval 0).natAbs
  let R := Algebra.adjoin ℤ ({β} : Set ℂ)
  have hdigit_zero : digit zero_α = 0 := by
    refine huniq (q₁ := zero_α) (q₂ := zero_α) (hdigit_lt zero_α) (by omega) ?_
    have h0 := hdiv zero_α; rw [hstep_zero, hemb_zero] at h0; rw [hemb_zero]; simpa using h0.symm
  have hiter_zero : ∀ d : ℕ, step^[d] zero_α = zero_α := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih, hstep_zero]
  have hexpand : ∀ (p : α) (m : ℕ), emb p =
      (∑ k ∈ Finset.range m, (digit (step^[k] p) : ℂ) * β ^ k) + emb (step^[m] p) * β ^ m := by
    intro p m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', ih, hdiv (step^[m] p), pow_succ']
      ring
  have htsum_mem_and_unfold : ∀ f : ℕ → ℕ, (Function.support f).Finite →
      (∑' k : ℕ, (f k : ℂ) * β ^ k) ∈ R ∧
        (∑' k : ℕ, (f k : ℂ) * β ^ k) =
          (f 0 : ℂ) + β * ∑' k : ℕ, (f (k + 1) : ℂ) * β ^ k := by
    intro f hf
    let M := hf.toFinset.sup id + 1
    have hf_out : ∀ k : ℕ, M ≤ k → f k = 0 := fun k hk ↦ by
      by_contra hne
      have hle : k ≤ hf.toFinset.sup id :=
        Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hf).mpr hne)
      omega
    have hsum1 : (∑' k : ℕ, (f k : ℂ) * β ^ k) = ∑ k ∈ Finset.range (M + 1), (f k : ℂ) * β ^ k :=
      tsum_eq_sum fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [hf_out k (by omega)]
    have hsum2 : (∑' k : ℕ, (f (k + 1) : ℂ) * β ^ k) =
        ∑ k ∈ Finset.range M, (f (k + 1) : ℂ) * β ^ k :=
      tsum_eq_sum fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [hf_out (k + 1) (by omega)]
    refine ⟨hsum1 ▸ R.sum_mem fun k _ ↦ R.mul_mem (R.natCast_mem (f k))
      (R.pow_mem (Algebra.self_mem_adjoin_singleton ℤ β) k), ?_⟩
    rw [hsum1, hsum2, Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  have hcoeff_eq : ∀ (k : ℕ) (p : α) (f : ℕ → ℕ), (Function.support f).Finite → (∀ n, f n < N) →
      emb p = (∑' n : ℕ, (f n : ℂ) * β ^ n) → f k = digit (step^[k] p) := by
    intro k; induction k with
    | zero =>
      intro p f hf_fin hf_lt heq
      obtain ⟨q, hq⟩ := hsurj _ (htsum_mem_and_unfold (fun n ↦ f (n + 1))
        (hf_fin.preimage (add_left_injective 1).injOn)).1
      have hdiv_f := (htsum_mem_and_unfold f hf_fin).2
      rw [← hq, ← heq, hdiv p] at hdiv_f
      exact (huniq (hdigit_lt p) (hf_lt 0) hdiv_f).symm
    | succ k ih =>
      intro p f hf_fin hf_lt heq
      have hf1_fin : (Function.support fun n ↦ f (n + 1)).Finite :=
        hf_fin.preimage (add_left_injective 1).injOn
      obtain ⟨q, hq⟩ := hsurj _ (htsum_mem_and_unfold (fun n ↦ f (n + 1)) hf1_fin).1
      have hdiv_f := (htsum_mem_and_unfold f hf_fin).2
      rw [← hq, ← heq, hdiv p] at hdiv_f
      have hd0 : digit p = f 0 := huniq (hdigit_lt p) (hf_lt 0) hdiv_f
      rw [hd0] at hdiv_f
      have hstep_eq : emb (step p) = ∑' n : ℕ, (f (n + 1) : ℂ) * β ^ n := by
        rw [← hq]; exact mul_left_cancel₀ hβ0 (add_left_cancel hdiv_f)
      rw [Function.iterate_succ_apply]
      exact ih (step p) (fun n ↦ f (n + 1)) hf1_fin (fun n ↦ hf_lt (n + 1)) hstep_eq
  refine isCanonicalNumberSystem_iff.mpr ⟨hint, hN, fun x hx ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hsurj x hx; obtain ⟨m, hm⟩ := hterm p
  let c : ℕ → ℕ := fun k ↦ digit (step^[k] p)
  have hc_out : ∀ k : ℕ, m ≤ k → c k = 0 := fun k hk ↦ by
    dsimp only [c]
    rw [show k = (k - m) + m by omega, Function.iterate_add_apply, hm, hiter_zero, hdigit_zero]
  have hc_fin : (Function.support c).Finite :=
    (Finset.range m).finite_toSet.subset fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; exact hk (hc_out k (by omega))
  refine ⟨c, ⟨hc_fin, fun k ↦ hdigit_lt _, ?_⟩, fun c' ⟨hc'_fin, hc'_lt, hc'_eq⟩ ↦ ?_⟩
  · rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [hc_out k hk]]
    have hex := hexpand p m; rw [hm, hemb_zero, zero_mul, add_zero] at hex; exact hex
  · exact funext fun k ↦ hcoeff_eq k p c' hc'_fin hc'_lt hc'_eq

/-- Every negative integer base `-b` with `2 ≤ b` forms a Canonical Number System on
`{0, ..., b - 1}`. -/
theorem isCanonicalNumberSystem_neg_intCast {b : ℕ} (hb : 2 ≤ b) :
    IsCanonicalNumberSystem (-(b : ℂ)) := by
  have hexp : IsExpanding (-(b : ℂ)) := by
    simpa using isExpanding_intCast_of_two_le (b := -(b : ℤ))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
  have hmin : minpoly ℤ (-(b : ℂ)) = X - C (-(b : ℤ)) := by
    simpa using minpoly_int_intCast (-(b : ℤ))
  have hN : ((minpoly ℤ (-(b : ℂ))).eval 0).natAbs = b := by simp [hmin]
  let digit : ℤ → ℕ := fun z ↦ (z % (b : ℤ)).toNat
  let step : ℤ → ℤ := fun z ↦ -(z / (b : ℤ))
  have hterm : ∀ z : ℤ, ∃ m : ℕ, step^[m] z = 0 := by
    let μ : ℤ → ℕ := fun z ↦ if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs
    suffices h : ∀ n : ℕ, ∀ z : ℤ, μ z ≤ n → ∃ m : ℕ, step^[m] z = 0 from fun z ↦ h (μ z) z le_rfl
    intro n; induction n with
    | zero => intro z hz; refine ⟨0, ?_⟩; dsimp [μ] at hz ⊢; split_ifs at hz <;> omega
    | succ n ih =>
      intro z hz; by_cases hz0 : z = 0
      · exact ⟨0, hz0⟩
      · have hdec : μ (step z) < μ z := by
          let q := z / (b : ℤ); let r := z % (b : ℤ)
          have hdiv : q * (b : ℤ) + r = z := Int.ediv_mul_add_emod z (b : ℤ)
          have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
          have hrb : r < (b : ℤ) := Int.emod_lt_of_pos z (by omega)
          change (if -q < 0 then 2 * (-q).natAbs + 1 else 2 * (-q).natAbs) <
            if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs
          rcases lt_or_gt_of_ne hz0 with hz_neg | hz_pos
          · have hq_neg : q ≤ -1 := by by_contra h; nlinarith [show 0 ≤ q by omega]
            have hq_lo : z ≤ q := by by_contra h; nlinarith [show q ≤ z - 1 by omega]
            split_ifs <;> omega
          · have hq_nn : 0 ≤ q := by by_contra h; nlinarith [show q ≤ -1 by omega]
            have hq_hi : q < z := by by_contra h; nlinarith [show z ≤ q by omega]
            split_ifs <;> omega
        obtain ⟨m, hm⟩ := ih (step z) (by omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  refine isCanonicalNumberSystem_of_radixStep (fun z : ℤ ↦ (z : ℂ)) 0 digit step hexp.isIntegral
    hexp.ne_zero (by rw [hN]; omega) (by simp) (by simp [step]) ?_ (fun z ↦ ?_) (fun z ↦ ?_)
    (fun {d₁ d₂ q₁ q₂} hd₁ hd₂ heq ↦ ?_) hterm
  · intro x hx
    have hbot : Algebra.adjoin ℤ ({-(b : ℂ)} : Set ℂ) ≤ ⊥ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨-(b : ℤ), by simp⟩)
    obtain ⟨z, hz⟩ := hbot hx; exact ⟨z, by simpa [Algebra.algebraMap_eq_smul_one] using hz⟩
  · rw [hN, ← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
    exact Int.emod_lt_of_pos z (by omega)
  · have h1 : (digit z : ℤ) + (-(b : ℤ)) * step z = z := by
      dsimp only [digit, step]; rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
      linear_combination Int.ediv_mul_add_emod z (b : ℤ)
    exact_mod_cast h1.symm
  · rw [hN] at hd₁ hd₂
    have heqC : (((d₁ : ℤ) - (b : ℤ) * q₁ : ℤ) : ℂ) = (((d₂ : ℤ) - (b : ℤ) * q₂ : ℤ) : ℂ) := by
      push_cast; linear_combination heq
    have hinj := Int.cast_injective heqC
    have hq_eq : q₁ = q₂ := by
      rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
      · exfalso; nlinarith [show q₁ + 1 ≤ q₂ by omega]
      · rfl
      · exfalso; nlinarith [show q₂ + 1 ≤ q₁ by omega]
    subst hq_eq; nlinarith

/-! ### Algebraic Norm and Expanding Property of CNS Bases -/

/-- Every Canonical Number System base `β` satisfies `2 ≤ |(minpoly ℤ β)(0)|`. -/
theorem IsCanonicalNumberSystem.two_le_natAbs_eval_zero {β : ℂ}
    (hcns : IsCanonicalNumberSystem β) :
    2 ≤ ((minpoly ℤ β).eval 0).natAbs := by
  obtain ⟨_, h1, hrep⟩ := isCanonicalNumberSystem_iff.mp hcns
  by_contra hlt
  have hN1 : ((minpoly ℤ β).eval 0).natAbs = 1 := by omega
  have h2_mem : (2 : ℂ) ∈ Algebra.adjoin ℤ ({β} : Set ℂ) := by simp
  obtain ⟨c, _, hc_lt, hsum⟩ := (hrep 2 h2_mem).exists
  have hc0 : ∀ k, c k = 0 := fun k ↦ by have := hc_lt k; omega
  simp [hc0] at hsum

/-- Every Canonical Number System base `β` is an expanding algebraic integer (`IsExpanding β`). -/
theorem IsCanonicalNumberSystem.isExpanding {β : ℂ} (hcns : IsCanonicalNumberSystem β) :
    IsExpanding β := by
  have h2N : 2 ≤ ((minpoly ℤ β).eval 0).natAbs := hcns.two_le_natAbs_eval_zero
  obtain ⟨hint, _, hrep⟩ := isCanonicalNumberSystem_iff.mp hcns
  let N := ((minpoly ℤ β).eval 0).natAbs
  let R := Algebra.adjoin ℤ ({β} : Set ℂ)
  refine isExpanding_iff.mpr ⟨hint, fun γ hγ ↦ ?_⟩
  have hge1 : 1 ≤ ‖γ‖ := by
    by_contra hlt; push Not at hlt
    obtain ⟨σ, hσ_int, _, hσ_poly, _⟩ := exists_conjEval_of_mem_rootSet hint hγ
    have h1g : 0 < 1 - ‖γ‖ := sub_pos.mpr hlt
    let m : ℕ := ⌈(N : ℝ) / (1 - ‖γ‖)⌉₊ + 1
    obtain ⟨c, hc_fin, hc_lt, hm_eq⟩ := (hrep m (R.natCast_mem m)).exists
    let M := hc_fin.toFinset.sup id
    have hc_out : ∀ k : ℕ, M < k → c k = 0 := fun k hk ↦ by
      by_contra hne
      exact hk.not_ge (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset hc_fin).mpr hne))
    have hm_sum : (m : ℂ) = ∑ i ∈ Finset.range (M + 1), (c i : ℂ) * β ^ i :=
      hm_eq.trans (tsum_eq_sum fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; simp [hc_out k (by omega)])
    have hσ_nat : ∀ n : ℕ, σ (n : ℂ) = (n : ℂ) := fun n ↦ by simpa using hσ_int n
    have hm_γ : (m : ℂ) = ∑ i ∈ Finset.range (M + 1), (c i : ℂ) * γ ^ i := by
      have h := congrArg σ hm_sum
      rw [hσ_nat m, hσ_poly M (fun i ↦ (c i : ℂ)) (fun i _ ↦ R.natCast_mem (c i))] at h
      simpa [hσ_nat] using h
    have hm_le : (m : ℝ) ≤ (N : ℝ) * ∑ i ∈ Finset.range (M + 1), ‖γ‖ ^ i := by
      calc (m : ℝ) = ‖(m : ℂ)‖ := by simp
        _ = ‖∑ i ∈ Finset.range (M + 1), (c i : ℂ) * γ ^ i‖ := by rw [hm_γ]
        _ ≤ ∑ i ∈ Finset.range (M + 1), ‖(c i : ℂ) * γ ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (M + 1), (N : ℝ) * ‖γ‖ ^ i := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_pow, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc_lt i).le) (by positivity)
        _ = (N : ℝ) * ∑ i ∈ Finset.range (M + 1), ‖γ‖ ^ i := (Finset.mul_sum ..).symm
    have hgeom : (1 - ‖γ‖) * ∑ i ∈ Finset.range (M + 1), ‖γ‖ ^ i ≤ 1 := by
      have hg := geom_sum_mul ‖γ‖ (M + 1)
      have hpow : 0 ≤ ‖γ‖ ^ (M + 1) := by positivity
      linarith
    have hmul : (1 - ‖γ‖) * (m : ℝ) ≤ (N : ℝ) := by
      calc (1 - ‖γ‖) * (m : ℝ)
          ≤ (1 - ‖γ‖) * ((N : ℝ) * ∑ i ∈ Finset.range (M + 1), ‖γ‖ ^ i) :=
            mul_le_mul_of_nonneg_left hm_le h1g.le
        _ = (N : ℝ) * ((1 - ‖γ‖) * ∑ i ∈ Finset.range (M + 1), ‖γ‖ ^ i) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _
    have hm_gt : (N : ℝ) / (1 - ‖γ‖) < (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.le_ceil ((N : ℝ) / (1 - ‖γ‖))]
    have hN_lt : (N : ℝ) < (1 - ‖γ‖) * (m : ℝ) := by rwa [div_lt_iff₀' h1g] at hm_gt
    linarith
  refine lt_of_le_of_ne hge1 fun h1_eq ↦ ?_
  have hγ1 : ‖γ‖ = 1 := h1_eq.symm
  have hγ0 : γ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let p : ℚ[X] := minpoly ℚ β
  let d : ℕ := p.natDegree
  have hintQ : IsIntegral ℚ β := hint.tower_top
  have hp_monic : p.Monic := minpoly.monic hintQ
  have hp_irr : Irreducible p := minpoly.irreducible hintQ
  have hp_map : p = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  let c₀ : ℤ := (minpoly ℤ β).eval 0
  have hp0_eq : p.coeff 0 = (c₀ : ℚ) := by
    rw [hp_map, coeff_map, coeff_zero_eq_eval_zero]; rfl
  have hc₀_sq : 4 ≤ c₀ * c₀ := by
    have habs : 2 ≤ c₀.natAbs := h2N
    rcases le_or_gt 0 c₀ with hnn | hneg
    · have : 2 ≤ c₀ := by omega
      nlinarith
    · have : c₀ ≤ -2 := by omega
      nlinarith
  have hp0_ne : p.coeff 0 ≠ 0 := by
    rw [hp0_eq]; exact_mod_cast (show c₀ ≠ 0 by nlinarith)
  have hp0_sq_ne : p.coeff 0 * p.coeff 0 ≠ 1 := by
    rw [hp0_eq]; exact_mod_cast (show c₀ * c₀ ≠ 1 by omega)
  have hconj_γ : starRingEnd ℂ γ = γ⁻¹ := by
    refine mul_left_cancel₀ hγ0 ?_
    rw [mul_inv_cancel₀ hγ0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ1, one_pow]
    norm_num
  have haeval_γ : aeval γ p = 0 := aeval_eq_zero_of_mem_rootSet hγ
  have haeval_inv : aeval γ⁻¹ p = 0 := by
    rw [← hconj_γ, aeval_eq_sum_range]
    have h0 : starRingEnd ℂ (aeval γ p) = 0 := by rw [haeval_γ, map_zero]
    rw [aeval_eq_sum_range, map_sum] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
    rw [Rat.smul_def, Rat.smul_def, map_mul, map_pow, map_ratCast]
  let rev : ℚ[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff (d - i)) * X ^ i
  let q : ℚ[X] := C (p.coeff 0)⁻¹ * rev
  have hrev_coeff : ∀ k : ℕ, rev.coeff k = if k ≤ d then p.coeff (d - k) else 0 := fun k ↦ by
    simp only [rev, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero]
    by_cases hk : k ≤ d
    · rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk.symm)
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem), ite_eq_left rfl,
        ite_eq_left hk]
    · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right (by have := Finset.mem_range.mp hb; omega)
  have haeval_rev : aeval γ rev = 0 := by
    have hsum : aeval γ rev = ∑ i ∈ Finset.range (d + 1), (p.coeff (d - i) : ℂ) * γ ^ i := by
      simp only [rev, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast]
    rw [hsum]
    have hrefl := Finset.sum_range_reflect (fun j ↦ (p.coeff j : ℂ) * γ ^ (d - j)) (d + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hpow_sub : ∀ j ∈ Finset.range (d + 1), γ ^ (d - j) = γ ^ d * (γ⁻¹) ^ j := fun j hj ↦ by
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc γ ^ (d - j) = γ ^ (d - j) * (γ * γ⁻¹) ^ j := by
            rw [mul_inv_cancel₀ hγ0, one_pow, mul_one]
        _ = (γ ^ (d - j) * γ ^ j) * (γ⁻¹) ^ j := by rw [mul_pow, mul_assoc]
        _ = γ ^ d * (γ⁻¹) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjd]
    calc ∑ i ∈ Finset.range (d + 1), (p.coeff (d - i) : ℂ) * γ ^ i
        = ∑ i ∈ Finset.range (d + 1), (p.coeff (d - i) : ℂ) * γ ^ (d - (d - i)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      _ = ∑ j ∈ Finset.range (d + 1), (p.coeff j : ℂ) * γ ^ (d - j) := hrefl
      _ = ∑ j ∈ Finset.range (d + 1), γ ^ d * ((p.coeff j : ℂ) * (γ⁻¹) ^ j) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hpow_sub j hj]; ring
      _ = γ ^ d * aeval γ⁻¹ p := by
          rw [← Finset.mul_sum, aeval_eq_sum_range]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (Rat.smul_def _ _).symm
      _ = 0 := by rw [haeval_inv, mul_zero]
  have haeval_q : aeval γ q = 0 := by simp [q, haeval_rev]
  have hq_deg_le : q.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_C_mul, hrev_coeff k, ite_eq_right (by omega), mul_zero]
  have hq_coeff_d : q.coeff d = 1 := by
    rw [coeff_C_mul, hrev_coeff d, ite_eq_left le_rfl, Nat.sub_self, inv_mul_cancel₀ hp0_ne]
  have hq_deg : q.natDegree = d :=
    le_antisymm hq_deg_le (le_natDegree_of_ne_zero (by rw [hq_coeff_d]; exact one_ne_zero))
  have hq_monic : q.Monic := by rw [Monic.def, leadingCoeff, hq_deg, hq_coeff_d]
  have hmin_γ : p = minpoly ℚ γ := minpoly.eq_of_irreducible_of_monic hp_irr haeval_γ hp_monic
  have hdvd : p ∣ q := hmin_γ.symm ▸ minpoly.dvd ℚ γ haeval_q
  have hpq : p = q := (eq_of_monic_of_dvd_of_natDegree_le hp_monic hq_monic hdvd hq_deg_le).symm
  have hcoeff0 : p.coeff 0 = (p.coeff 0)⁻¹ := by
    have h0 := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hpq
    dsimp only [q] at h0
    rw [coeff_C_mul, hrev_coeff 0, ite_eq_left (Nat.zero_le d), Nat.sub_zero] at h0
    have hp_lead : p.coeff d = 1 := hp_monic.coeff_natDegree
    rw [hp_lead, mul_one] at h0
    exact h0
  exact hp0_sq_ne ((congrArg (p.coeff 0 * ·) hcoeff0).trans (mul_inv_cancel₀ hp0_ne))

/-! ### `k`-Block Parallel Addition in Canonical Number Systems -/

private lemma vandermonde_coord_pow_mul {β : ℂ} (hint : IsIntegral ℤ β) (m : ℕ)
    (x : Algebra.adjoin ℤ ({β} : Set ℂ)) (i : Fin (minpoly ℤ β).natDegree) :
    (vandermondeConjugates hint *ᵥ fun j ↦
      (adjoinCoordEquiv hint (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ ^ m * x) j : ℂ)) i =
      conjugateEnum hint i ^ m *
        (vandermondeConjugates hint *ᵥ fun j ↦ (adjoinCoordEquiv hint x j : ℂ)) i := by
  let βs : Algebra.adjoin ℤ ({β} : Set ℂ) := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let V := vandermondeConjugates hint
  let S := (companionInt β).map (Int.castRingHom ℂ)
  have hstep : ∀ y : Algebra.adjoin ℤ ({β} : Set ℂ),
      (V *ᵥ fun j ↦ (adjoinCoordEquiv hint (βs * y) j : ℂ)) i =
        conjugateEnum hint i * (V *ᵥ fun j ↦ (adjoinCoordEquiv hint y j : ℂ)) i := fun y ↦ by
    have hz : (fun j ↦ (adjoinCoordEquiv hint (βs * y) j : ℂ)) =
        S *ᵥ fun j ↦ (adjoinCoordEquiv hint y j : ℂ) := by
      ext j
      rw [congrFun (adjoinCoordEquiv_mul_beta hint y) j]
      simp only [Matrix.mulVec, dotProduct, S, Matrix.map_apply, Int.coe_castRingHom]
      push_cast; rfl
    calc (V *ᵥ fun j ↦ (adjoinCoordEquiv hint (βs * y) j : ℂ)) i
        = ((V * S) *ᵥ fun j ↦ (adjoinCoordEquiv hint y j : ℂ)) i := by
            rw [hz, Matrix.mulVec_mulVec]
      _ = (Matrix.diagonal (conjugateEnum hint) *ᵥ
            (V *ᵥ fun j ↦ (adjoinCoordEquiv hint y j : ℂ))) i := by
            rw [vandermondeConjugates_mul_companion hint, ← Matrix.mulVec_mulVec]
      _ = conjugateEnum hint i * (V *ᵥ fun j ↦ (adjoinCoordEquiv hint y j : ℂ)) i := by
            rw [Matrix.mulVec_diagonal]
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, hstep (βs ^ m * x), ih x]; ring

private lemma betaNorm_le_of_pow_mul_eq_sum_range {β : ℂ} (hexp : IsExpanding β) {k : ℕ}
    {q : Algebra.adjoin ℤ ({β} : Set ℂ)} {B : ℝ} (hB : 0 ≤ B) (e : ℕ → ℤ)
    (he : ∀ m < k, |(e m : ℝ)| ≤ B)
    (heq : (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ :
      Algebra.adjoin ℤ ({β} : Set ℂ)) ^ k * q =
        ∑ m ∈ Finset.range k, e m • ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ ^ m) :
    betaNorm hexp.isIntegral q ≤
      (B / (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) - 1)) *
        betaNorm hexp.isIntegral 1 := by
  let hint := hexp.isIntegral
  let R := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : R := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let V := vandermondeConjugates hint
  let v : R →+ (Fin (minpoly ℤ β).natDegree → ℂ) :=
    { toFun := fun x ↦ V *ᵥ fun j ↦ (adjoinCoordEquiv hint x j : ℂ)
      map_zero' := by
        rw [map_zero]; exact (congrArg (V *ᵥ ·) (by ext; simp)).trans (Matrix.mulVec_zero V)
      map_add' := fun x y ↦ by
        rw [← Matrix.mulVec_add]; congr 1; ext j; simp [map_add] }
  have hv_zsmul : ∀ (z : ℤ) (x : R) (i : Fin (minpoly ℤ β).natDegree),
      v (z • x) i = (z : ℂ) * v x i := fun z x i ↦ by
    have hfun : (fun j ↦ (adjoinCoordEquiv hint (z • x) j : ℂ)) =
        (z : ℂ) • fun j ↦ (adjoinCoordEquiv hint x j : ℂ) := by
      ext j; rw [map_zsmul]; simp
    change (V *ᵥ fun j ↦ (adjoinCoordEquiv hint (z • x) j : ℂ)) i =
      (z : ℂ) * (V *ᵥ fun j ↦ (adjoinCoordEquiv hint x j : ℂ)) i
    rw [hfun, Matrix.mulVec_smul]; rfl
  let γ_min := sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ)
  have h1lt : 1 < γ_min := hexp.one_lt_sInf_norm_rootSet
  have hsub_pos : 0 < γ_min - 1 := sub_pos.mpr h1lt
  let C₀ : ℝ := B / (γ_min - 1)
  have hC₀_nn : 0 ≤ C₀ := div_nonneg hB hsub_pos.le
  have hcoord : ∀ i : Fin (minpoly ℤ β).natDegree, ‖v q i‖ ≤ C₀ * ‖v 1 i‖ := fun i ↦ by
    let γ := conjugateEnum hint i
    have hγ_mem : γ ∈ (minpoly ℚ β).rootSet ℂ := conjugateEnum_mem_rootSet hint i
    have hγ_ge : γ_min ≤ ‖γ‖ :=
      csInf_le (((minpoly ℚ β).rootSet_finite ℂ).image _).bddBelow ⟨γ, hγ_mem, rfl⟩
    have hγ1_pos : 0 < ‖γ‖ - 1 := by linarith
    have hlhs : v (βs ^ k * q) i = γ ^ k * v q i := vandermonde_coord_pow_mul hint k q i
    have hrhs : v (∑ m ∈ Finset.range k, e m • βs ^ m) i =
        ∑ m ∈ Finset.range k, (e m : ℂ) * (γ ^ m * v 1 i) := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hv_zsmul, show βs ^ m = βs ^ m * 1 by rw [mul_one]]
      exact congrArg ((e m : ℂ) * ·) (vandermonde_coord_pow_mul hint m 1 i)
    have hnorm_eq : ‖γ‖ ^ k * ‖v q i‖ =
        ‖∑ m ∈ Finset.range k, (e m : ℂ) * (γ ^ m * v 1 i)‖ := by
      rw [← norm_pow, ← norm_mul, ← hlhs, heq, hrhs]
    have hsum_le : ‖γ‖ ^ k * ‖v q i‖ ≤ B * ‖v 1 i‖ * ∑ m ∈ Finset.range k, ‖γ‖ ^ m := by
      rw [hnorm_eq]
      calc ‖∑ m ∈ Finset.range k, (e m : ℂ) * (γ ^ m * v 1 i)‖
          ≤ ∑ m ∈ Finset.range k, ‖(e m : ℂ) * (γ ^ m * v 1 i)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range k, B * ‖v 1 i‖ * ‖γ‖ ^ m := Finset.sum_le_sum fun m hm ↦ by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_intCast, ← Real.norm_eq_abs]
            have hm' := he m (Finset.mem_range.mp hm)
            rw [Real.norm_eq_abs]
            calc |(e m : ℝ)| * (‖γ‖ ^ m * ‖v 1 i‖)
                ≤ B * (‖γ‖ ^ m * ‖v 1 i‖) :=
                  mul_le_mul_of_nonneg_right hm' (by positivity)
              _ = B * ‖v 1 i‖ * ‖γ‖ ^ m := by ring
        _ = B * ‖v 1 i‖ * ∑ m ∈ Finset.range k, ‖γ‖ ^ m := (Finset.mul_sum ..).symm
    have hgeom : (∑ m ∈ Finset.range k, ‖γ‖ ^ m) * (‖γ‖ - 1) ≤ ‖γ‖ ^ k := by
      linarith [geom_sum_mul ‖γ‖ k]
    have hmul : ‖γ‖ ^ k * ((γ_min - 1) * ‖v q i‖) ≤ ‖γ‖ ^ k * (B * ‖v 1 i‖) := by
      calc ‖γ‖ ^ k * ((γ_min - 1) * ‖v q i‖)
          ≤ ‖γ‖ ^ k * ((‖γ‖ - 1) * ‖v q i‖) := by gcongr
        _ = (‖γ‖ ^ k * ‖v q i‖) * (‖γ‖ - 1) := by ring
        _ ≤ (B * ‖v 1 i‖ * ∑ m ∈ Finset.range k, ‖γ‖ ^ m) * (‖γ‖ - 1) :=
            mul_le_mul_of_nonneg_right hsum_le hγ1_pos.le
        _ = (B * ‖v 1 i‖) * ((∑ m ∈ Finset.range k, ‖γ‖ ^ m) * (‖γ‖ - 1)) := by ring
        _ ≤ (B * ‖v 1 i‖) * ‖γ‖ ^ k :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ‖γ‖ ^ k * (B * ‖v 1 i‖) := by ring
    have hγ_pow_pos : 0 < ‖γ‖ ^ k := pow_pos (by linarith) k
    have hcancel : (γ_min - 1) * ‖v q i‖ ≤ B * ‖v 1 i‖ := le_of_mul_le_mul_left hmul hγ_pow_pos
    dsimp [C₀]; rw [div_mul_eq_mul_div, le_div_iff₀' hsub_pos]; exact hcancel
  have hsq : betaNorm hint q ^ 2 ≤ (C₀ * betaNorm hint 1) ^ 2 := by
    rw [betaNorm_def, vecNormOfMatrix_sq, mul_pow, betaNorm_def, vecNormOfMatrix_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hcoord i
    have hsq_i : ‖v q i‖ ^ 2 ≤ (C₀ * ‖v 1 i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₀_nn (norm_nonneg _))).mpr hi
    simpa [v, mul_pow] using hsq_i
  exact (sq_le_sq₀ (betaNorm_nonneg hint q) (mul_nonneg hC₀_nn (betaNorm_nonneg hint 1))).mp hsq

/-- In any Canonical Number System `(β, {0, ..., N - 1})` with `N = |(minpoly ℤ β)(0)|`, `k`-block
parallel addition is possible both on the nonnegative consecutive integer alphabet
`{0, ..., 2N - 2}` and on the symmetric consecutive integer alphabet `{-N + 1, ..., N - 1}`. -/
theorem IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition {β : ℂ}
    (hcns : IsCanonicalNumberSystem β) :
    let N : ℕ := ((minpoly ℤ β).eval 0).natAbs
    (∃ k : ℕ, AllowsKBlockParallelAddition β
      (((↑) : ℤ → ℂ) '' Set.Icc 0 (2 * (N : ℤ) - 2)) k) ∧
    (∃ k : ℕ, AllowsKBlockParallelAddition β
      (((↑) : ℤ → ℂ) '' Set.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)) k) := by
  classical
  intro N
  have h2N : 2 ≤ N := hcns.two_le_natAbs_eval_zero
  have hexp : IsExpanding β := hcns.isExpanding
  have hint : IsIntegral ℤ β := hcns.1
  let R := Algebra.adjoin ℤ ({β} : Set ℂ)
  let βs : R := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let C : Set ℂ := ((↑) : ℕ → ℂ) '' Set.Iio N
  let cnsDigits : ℂ → ℕ → ℕ := fun x ↦
    if hx : x ∈ R then Classical.choose (hcns.2.2 x hx).exists else 0
  have hdig_fin : ∀ x : ℂ, (Function.support (cnsDigits x)).Finite := fun x ↦ by
    by_cases hx : x ∈ R
    · simpa [cnsDigits, hx] using (Classical.choose_spec (hcns.2.2 x hx).exists).1
    · simp [cnsDigits, hx]
  have hdig_lt : ∀ (x : ℂ) (m : ℕ), cnsDigits x m < N := fun x m ↦ by
    by_cases hx : x ∈ R
    · simpa [cnsDigits, hx] using (Classical.choose_spec (hcns.2.2 x hx).exists).2.1 m
    · simp [cnsDigits, hx]; omega
  have hdig_sum : ∀ x ∈ R, x = ∑' m : ℕ, (cnsDigits x m : ℂ) * β ^ m := fun x hx ↦ by
    simpa [cnsDigits, hx] using (Classical.choose_spec (hcns.2.2 x hx).exists).2.2
  have hdig_zero : cnsDigits 0 = 0 :=
    (hcns.2.2 0 R.zero_mem).unique ⟨hdig_fin 0, hdig_lt 0, hdig_sum 0 R.zero_mem⟩
      ⟨by simp, fun _ ↦ by rw [Pi.zero_apply]; omega, by simp⟩
  let suppBound : ℂ → ℕ := fun x ↦ (hdig_fin x).toFinset.sup id + 1
  have hdig_eq_zero_of_le : ∀ (x : ℂ) (m : ℕ), suppBound x ≤ m → cnsDigits x m = 0 :=
    fun x m hm ↦ by
      by_contra hne
      have hle := Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hdig_fin x)).mpr hne)
      dsimp only [suppBound, id] at hm hle; omega
  let rem : ℕ → ℂ → ℂ := fun k x ↦ ∑ m ∈ Finset.range k, (cnsDigits x m : ℂ) * β ^ m
  let quot : ℕ → ℂ → ℂ := fun k x ↦ ∑' m : ℕ, (cnsDigits x (m + k) : ℂ) * β ^ m
  have hquot_eq_sum : ∀ (k : ℕ) (x : ℂ),
      quot k x = ∑ m ∈ Finset.range (suppBound x), (cnsDigits x (m + k) : ℂ) * β ^ m :=
    fun k x ↦ tsum_eq_sum fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      simp [hdig_eq_zero_of_le x (m + k) (by omega)]
  have hquot_mem : ∀ (k : ℕ) (x : ℂ), quot k x ∈ R := fun k x ↦ by
    rw [hquot_eq_sum k x]
    exact R.sum_mem fun m _ ↦ R.mul_mem (R.natCast_mem _) (R.pow_mem βs.2 m)
  have hsplit : ∀ (k : ℕ) {x : ℂ}, x ∈ R → x = rem k x + β ^ k * quot k x := fun k {x} hx ↦ by
    have htot : x = ∑ n ∈ Finset.range (k + suppBound x), (cnsDigits x n : ℂ) * β ^ n :=
      (hdig_sum x hx).trans (tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        simp [hdig_eq_zero_of_le x n (by omega)])
    conv_lhs => rw [htot, Finset.sum_range_add]
    rw [hquot_eq_sum k x, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm k m, pow_add]; ring
  have hrem_mem_C : ∀ (k : ℕ) (x : ℂ), rem k x ∈ kBlockAlphabet β C k := fun k x ↦
    ⟨fun m ↦ (cnsDigits x m : ℂ), fun m _ ↦ ⟨cnsDigits x m, hdig_lt x m, rfl⟩, rfl⟩
  have hquot_zero : ∀ k : ℕ, quot k 0 = 0 := fun k ↦ by simp [quot, hdig_zero]
  have hmem_C_of_suppBound : ∀ {k : ℕ} {x : ℂ}, x ∈ R → suppBound x ≤ k →
      x ∈ kBlockAlphabet β C k := fun {k x} hx hle ↦ by
    have hq0 : quot k x = 0 := by
      rw [hquot_eq_sum k x]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [hdig_eq_zero_of_le x (m + k) (by omega)]
    have hx_eq := hsplit k hx; rw [hq0, mul_zero, add_zero] at hx_eq
    exact hx_eq ▸ hrem_mem_C k x
  let γ_min := sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ)
  let K₀ : ℝ := ((5 * (N : ℝ)) / (γ_min - 1)) * betaNorm hint 1
  let S_sub : Set R := {q : R | betaNorm hint q ≤ K₀}
  have hS_fin : S_sub.Finite := finite_setOf_betaNorm_le hint K₀
  let k : ℕ := hS_fin.toFinset.sup
    (fun q : R ↦ max (suppBound (q : ℂ)) (suppBound (-(q : ℂ)))) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hq_mem_C : ∀ q ∈ S_sub, (q : ℂ) ∈ kBlockAlphabet β C k ∧
      -(q : ℂ) ∈ kBlockAlphabet β C k := fun q hq ↦ by
    have hqF : q ∈ hS_fin.toFinset := (Set.Finite.mem_toFinset hS_fin).mpr hq
    have hle := Finset.le_sup (f := fun r : R ↦ max (suppBound (r : ℂ)) (suppBound (-(r : ℂ)))) hqF
    exact ⟨hmem_C_of_suppBound q.2 (by dsimp [k]; omega),
      hmem_C_of_suppBound (R.neg_mem q.2) (by dsimp [k]; omega)⟩
  have hquot_in_S : ∀ {A : Set ℂ},
      A ⊆ ((↑) : ℤ → ℂ) '' Set.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) →
      ∀ w ∈ kBlockAlphabet β A k + kBlockAlphabet β A k,
        w ∈ R ∧ (⟨quot k w, hquot_mem k w⟩ : R) ∈ S_sub := by
    intro A hA_sub w hw
    rcases hw with ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    have ha_int : ∀ m < k, ∃ z : ℤ, z ∈ Set.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ∧ a m = (z : ℂ) :=
      fun m hm ↦ by obtain ⟨z, hz, heq⟩ := hA_sub (ha m hm); exact ⟨z, hz, heq.symm⟩
    have hb_int : ∀ m < k, ∃ z : ℤ, z ∈ Set.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) ∧ b m = (z : ℂ) :=
      fun m hm ↦ by obtain ⟨z, hz, heq⟩ := hA_sub (hb m hm); exact ⟨z, hz, heq.symm⟩
    let za : ℕ → ℤ := fun m ↦ if hm : m < k then Classical.choose (ha_int m hm) else 0
    let zb : ℕ → ℤ := fun m ↦ if hm : m < k then Classical.choose (hb_int m hm) else 0
    let d : ℕ → ℤ := fun m ↦ za m + zb m
    have hd_bd : ∀ m < k, -(4 * (N : ℤ)) ≤ d m ∧ d m ≤ 4 * (N : ℤ) := fun m hm ↦ by
      have hza := (Classical.choose_spec (ha_int m hm)).1
      have hzb := (Classical.choose_spec (hb_int m hm)).1
      rw [Set.mem_Icc] at hza hzb; simp only [d, za, zb, hm, ↓reduceDIte]; omega
    have hw_sum : (∑ m ∈ Finset.range k, a m * β ^ m) + (∑ m ∈ Finset.range k, b m * β ^ m) =
        ∑ m ∈ Finset.range k, (d m : ℂ) * β ^ m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      have ha_eq := (Classical.choose_spec (ha_int m hm')).2
      have hb_eq := (Classical.choose_spec (hb_int m hm')).2
      simp only [d, za, zb, hm', ↓reduceDIte, Int.cast_add, ← ha_eq, ← hb_eq]; ring
    let w_val := (∑ m ∈ Finset.range k, a m * β ^ m) + (∑ m ∈ Finset.range k, b m * β ^ m)
    have hwR : w_val ∈ R := by
      dsimp only [w_val]; rw [hw_sum]
      exact R.sum_mem fun m _ ↦ R.mul_mem (R.intCast_mem _) (R.pow_mem βs.2 m)
    refine ⟨hwR, ?_⟩
    let e : ℕ → ℤ := fun m ↦ d m - (cnsDigits w_val m : ℤ)
    have he_bd : ∀ m < k, |(e m : ℝ)| ≤ 5 * (N : ℝ) := fun m hm ↦ by
      have hdm := hd_bd m hm; have hcm := hdig_lt w_val m
      rw [abs_le]; constructor <;> exact_mod_cast (by dsimp [e]; omega)
    have hpow_eq : βs ^ k * ⟨quot k w_val, hquot_mem k w_val⟩ =
        ∑ m ∈ Finset.range k, e m • βs ^ m := by
      apply Subtype.ext; push_cast [βs]
      have hsub : w_val - rem k w_val = β ^ k * quot k w_val := by
        linear_combination hsplit k hwR
      rw [← hsub]
      change ((∑ m ∈ Finset.range k, a m * β ^ m) + (∑ m ∈ Finset.range k, b m * β ^ m)) -
        (∑ m ∈ Finset.range k, (cnsDigits w_val m : ℂ) * β ^ m) = _
      rw [hw_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [e, zsmul_eq_mul, sub_mul]
    exact betaNorm_le_of_pow_mul_eq_sum_range hexp (by positivity) e he_bd hpow_eq
  have hallow : ∀ {A : Set ℂ}, (0 : ℂ) ∈ A →
      A ⊆ ((↑) : ℤ → ℂ) '' Set.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) →
      (∀ u ∈ kBlockAlphabet β C k, ∀ q ∈ S_sub, u + (q : ℂ) ∈ kBlockAlphabet β A k) →
      AllowsKBlockParallelAddition β A k := by
    intro A h0A hA_sub hcomb
    let Q : Set ℂ := ((↑) : R → ℂ) '' S_sub
    let q_fn : (Fin 1 → ℂ) → ℂ := fun u ↦ quot k (u 0)
    refine ⟨hk_pos, (allowsParallelAdditionZeroAnticipation_of_weightFunction
      (pow_ne_zero k hexp.ne_zero) (zero_mem_kBlockAlphabet h0A k)
      (Q := Q) (r := 1) (q := q_fn) ?_).allowsParallelAddition⟩
    refine isWeightFunction_iff.mpr ⟨Nat.one_pos, fun u hu ↦ ?_, hquot_zero k, fun w hw ↦ ?_⟩
    · obtain ⟨_, hqS⟩ := hquot_in_S hA_sub (u 0) (hu 0)
      exact ⟨⟨quot k (u 0), hquot_mem k (u 0)⟩, hqS, rfl⟩
    · obtain ⟨hw0R, _⟩ := hquot_in_S hA_sub (w 0) (hw 0)
      obtain ⟨_, hq1S⟩ := hquot_in_S hA_sub (w 1) (hw 1)
      have heq : w 0 + q_fn (fun i : Fin 1 ↦ w i.succ) -
          β ^ k * q_fn (fun i : Fin 1 ↦ w i.castSucc) = rem k (w 0) + quot k (w 1) := by
        dsimp only [q_fn]; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
        linear_combination hsplit k hw0R
      rw [heq]
      exact hcomb (rem k (w 0)) (hrem_mem_C k (w 0)) ⟨quot k (w 1), hquot_mem k (w 1)⟩ hq1S
  refine ⟨⟨k, hallow ⟨0, ⟨by omega, by omega⟩, by simp⟩
    (Set.image_mono fun z hz ↦ ⟨by rw [Set.mem_Icc] at hz; omega,
      by rw [Set.mem_Icc] at hz; omega⟩) fun u hu q hqS ↦ ?_⟩,
    ⟨k, hallow ⟨0, ⟨by omega, by omega⟩, by simp⟩
      (Set.image_mono fun z hz ↦ ⟨by rw [Set.mem_Icc] at hz; omega,
        by rw [Set.mem_Icc] at hz; omega⟩) fun u hu q hqS ↦ ?_⟩⟩
  · obtain ⟨a₁, ha₁, ha₁_eq⟩ := hu
    obtain ⟨a₂, ha₂, ha₂_eq⟩ := (hq_mem_C q hqS).1
    refine ⟨fun m ↦ a₁ m + a₂ m, fun m hm ↦ ?_, ?_⟩
    · obtain ⟨c₁, hc₁, hc₁_eq⟩ := ha₁ m hm; obtain ⟨c₂, hc₂, hc₂_eq⟩ := ha₂ m hm
      rw [Set.mem_Iio] at hc₁ hc₂
      exact ⟨(c₁ : ℤ) + (c₂ : ℤ), ⟨by omega, by omega⟩, by push_cast; rw [hc₁_eq, hc₂_eq]⟩
    · rw [ha₁_eq, ha₂_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  · obtain ⟨a₁, ha₁, ha₁_eq⟩ := hu
    obtain ⟨a₂, ha₂, ha₂_eq⟩ := (hq_mem_C q hqS).2
    refine ⟨fun m ↦ a₁ m - a₂ m, fun m hm ↦ ?_, ?_⟩
    · obtain ⟨c₁, hc₁, hc₁_eq⟩ := ha₁ m hm; obtain ⟨c₂, hc₂, hc₂_eq⟩ := ha₂ m hm
      rw [Set.mem_Iio] at hc₁ hc₂
      exact ⟨(c₁ : ℤ) - (c₂ : ℤ), ⟨by omega, by omega⟩, by push_cast; rw [hc₁_eq, hc₂_eq]⟩
    · have hq_eq : (q : ℂ) = -∑ m ∈ Finset.range k, a₂ m * β ^ m := by linear_combination -ha₂_eq
      rw [ha₁_eq, hq_eq, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Nonnegative `Nat.cast '' Set.Iic (2N - 2)` formulation of
`IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition`. -/
theorem IsCanonicalNumberSystem.exists_allowsKBlockParallelAddition_natIic {β : ℂ}
    (hcns : IsCanonicalNumberSystem β) :
    ∃ k : ℕ, AllowsKBlockParallelAddition β
      (((↑) : ℕ → ℂ) '' Set.Iic (2 * ((minpoly ℤ β).eval 0).natAbs - 2)) k := by
  have h2N : 2 ≤ ((minpoly ℤ β).eval 0).natAbs := hcns.two_le_natAbs_eval_zero
  let N := ((minpoly ℤ β).eval 0).natAbs
  have hset : (((↑) : ℕ → ℂ) '' Set.Iic (2 * N - 2)) =
      (((↑) : ℤ → ℂ) '' Set.Icc 0 (2 * (N : ℤ) - 2)) := by
    ext x; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨(n : ℤ), ⟨Int.natCast_nonneg n, by omega⟩, by simp⟩
    · rintro ⟨z, ⟨hz0, hzu⟩, rfl⟩
      exact ⟨z.toNat, by omega, by exact_mod_cast Int.toNat_of_nonneg hz0⟩
  rw [hset]
  exact hcns.exists_allowsKBlockParallelAddition.1

end Papers.arxiv_1801_01062
