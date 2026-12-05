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

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characterization of Complex Bases Allowing Parallel Addition

Complete characterization of complex bases $\beta$ with $|\beta| > 1$ admitting $k$-block parallel
addition over a finite alphabet $\mathcal{A} \subset \mathbb{Z}[\beta]$ with $0 \in \mathcal{A}$
and $1 \in \mathrm{Fin}_{\mathcal{A}}(\beta)$, together with the constructive existence of
consecutive-integer alphabets enabling $1$-block parallel addition, from Jan Legerský and Milena
Svobodová, *Construction of Algorithms for Parallel Addition* (`arXiv:1801.01062v2`, Section 2.4).
All results are proved under standard Lean axioms.

## Main declarations

- `isAlgebraic_and_norm_ne_one_of_allowsKBlockParallelAddition`: if $|\beta| > 1$ and a finite
  alphabet $\mathcal{A} \subset \mathbb{Z}[\beta]$ with $0 \in \mathcal{A}$ and
  $1 \in \mathrm{Fin}_{\mathcal{A}}(\beta)$ allows $k$-block parallel addition, then $\beta$ is
  algebraic over $\mathbb{Q}$ and has no Galois conjugate of modulus $1$.
- `exists_consecutive_int_allowsParallelAddition_of_isAlgebraic_norm_ne_one`: if $|\beta| > 1$ is
  algebraic over $\mathbb{Q}$ and has no Galois conjugate of modulus $1$, then some
  $\{-a, \dots, a\}$ ($a \ge 1$) enables $1$-block parallel addition in base $\beta$.
- `exists_allowsKBlockParallelAddition_iff`: equivalence between $k$-block parallel addition over
  a finite $\mathcal{A} \subset \mathbb{Z}[\beta]$ ($0 \in \mathcal{A}$,
  $1 \in \mathrm{Fin}_{\mathcal{A}}(\beta)$) and $\beta$ being algebraic over $\mathbb{Q}$ with no
  unit-modulus conjugate.
- `tfae_allowsParallelAddition_base`: `List.TFAE` equivalence linking $k$-block parallel addition
  over $\mathbb{Z}[\beta]$, the algebraic unit-circle-free condition, and symmetric or general
  consecutive-integer $1$-block parallel addition.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 2.4 (Theorem 2.3)**:
  `isAlgebraic_and_norm_ne_one_of_allowsKBlockParallelAddition`,
  `exists_consecutive_int_allowsParallelAddition_of_isAlgebraic_norm_ne_one`,
  `exists_allowsKBlockParallelAddition_iff`, `tfae_allowsParallelAddition_base`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Pointwise Matrix

/-! ### Forward direction: algebraicity and absence of unit-modulus conjugates -/

private lemma sq_succ_le_four_pow : ∀ n : ℕ, (n + 1) ^ 2 ≤ 4 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := sq_succ_le_four_pow n
    have hstep : (n + 1 + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
      have h1 : (n + 1 + 1) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
      have h2 : 4 * (n + 1) ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by ring
      omega
    exact hstep.trans ((Nat.mul_le_mul_left 4 ih).trans_eq (pow_succ' 4 n).symm)

private lemma not_exists_unit_ringHom {R : Subalgebra ℤ ℂ} {b : ℂ} (hb : b ∈ R)
    {A' : Set ℂ} (hA'_fin : A'.Finite) (hA'_sub : A' ⊆ (R : Set ℂ))
    (h1 : (1 : ℂ) ∈ finRepSet b A') (hpar : AllowsParallelAddition b A')
    (σ : R →+* ℂ) (hσ : ‖σ ⟨b, hb⟩‖ = 1) : False := by
  classical
  have hb0 : b ≠ 0 := fun h0 ↦ by
    have hzero : (⟨b, hb⟩ : R) = 0 := Subtype.ext h0
    rw [hzero, map_zero, norm_zero] at hσ; norm_num at hσ
  obtain ⟨φ, hpar_conv⟩ := allowsParallelAddition_iff.mp hpar
  obtain ⟨hconv, _, hp⟩ := isParallelConversion_iff.mp hpar_conv
  obtain ⟨r, t, _, hloc⟩ := isPLocal_iff.mp hp
  obtain ⟨h0A', h0AA', hφ_mem, hφ_conv⟩ := isDigitSetConversion_iff.mp hconv
  obtain ⟨φ_loc, _, hφ_loc_eq⟩ := isLocalWith_iff.mp hloc
  have hφ_loc_zero : φ_loc (fun _ ↦ 0) = 0 :=
    (isLocalWith_zero_Window h0AA' hφ_loc_eq (hφ_conv 0 (fun _ ↦ h0AA') (by simp)).1).1
  obtain ⟨R₁, L₁, w₁, hw₁, heq₁⟩ := mem_finRepSet_iff.mp h1
  let R₀ : ℤ := min R₁ 0; let L₀ : ℤ := max L₁ 0
  have hR₀ : R₀ ≤ 0 := min_le_right R₁ 0; have hL₀ : 0 ≤ L₀ := le_max_right L₁ 0
  let u₀ : ℤ → ℂ := fun j ↦ if j ∈ Finset.Icc R₁ L₁ then w₁ j else 0
  have hu₀_mem : ∀ j, u₀ j ∈ A' := fun j ↦ by
    dsimp only [u₀]; split_ifs with hj; exacts [hw₁ j hj, h0A']
  have hu₀_out : ∀ j, (j < R₀ ∨ L₀ < j) → u₀ j = 0 := fun j hj ↦ by
    have hnot : j ∉ Finset.Icc R₁ L₁ := by
      rw [Finset.mem_Icc]; have := min_le_left R₁ 0; have := le_max_left L₁ 0; omega
    dsimp only [u₀]; exact ite_eq_right_iff.mpr fun hmem ↦ (hnot hmem).elim
  have hu₀_eval : evalSeq b u₀ = 1 := by
    have hsupp : Function.support u₀ ⊆ (Finset.Icc R₁ L₁ : Set ℤ) := fun j hj ↦ by
      by_contra hnot
      exact hj (by dsimp only [u₀]; exact ite_eq_right_iff.mpr fun hm ↦ (hnot hm).elim)
    rw [evalSeq_eq_sum_of_finite_support hsupp]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans heq₁.symm
    dsimp only [u₀]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hj).elim]
  let u : ℕ → ℤ → ℂ := Nat.rec u₀ fun _ um ↦ φ (um + um)
  let R_bd : ℕ → ℤ := fun m ↦ R₀ - (m : ℤ) * (t : ℤ)
  let L_bd : ℕ → ℤ := fun m ↦ L₀ + (m : ℤ) * (r : ℤ)
  have hu_prop : ∀ m : ℕ, (∀ j, u m j ∈ A') ∧
      (∀ j, (j < R_bd m ∨ L_bd m < j) → u m j = 0) ∧ evalSeq b (u m) = (2 : ℂ) ^ m := by
    intro m; induction m with
    | zero =>
      exact ⟨hu₀_mem, fun j hj ↦ hu₀_out j (by simpa [R_bd, L_bd] using hj),
        hu₀_eval.trans (pow_zero 2).symm⟩
    | succ m ih =>
      obtain ⟨hm_mem, hm_out, hm_eval⟩ := ih
      have hsum_mem : ∀ j, (u m + u m) j ∈ A' + A' :=
        fun j ↦ Set.add_mem_add (hm_mem j) (hm_mem j)
      have hsupp_m : (Function.support (u m)).Finite :=
        (Finset.Icc (R_bd m) (L_bd m)).finite_toSet.subset fun j hj ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot; exact hj (hm_out j (by omega))
      have hsupp_add : (Function.support (u m + u m)).Finite :=
        hsupp_m.subset fun j hj h0 ↦ hj (by simp [h0])
      refine ⟨hφ_mem (u m + u m) hsum_mem, fun j hj ↦ ?_, ?_⟩
      · change φ (u m + u m) j = 0; rw [hφ_loc_eq (u m + u m) hsum_mem j]
        have hwin : (fun i : Fin (r + t + 1) ↦ (u m + u m) (j + (t : ℤ) - (i.1 : ℤ))) =
            fun _ ↦ 0 := by
          ext i
          have hout : j + (t : ℤ) - (i.1 : ℤ) < R_bd m ∨ L_bd m < j + (t : ℤ) - (i.1 : ℤ) := by
            have hi := i.2; simp only [R_bd, L_bd] at hj ⊢
            push_cast at hj; rw [add_one_mul, add_one_mul] at hj; omega
          simp [hm_out _ hout]
        rw [hwin, hφ_loc_zero]
      · obtain ⟨_, heval_φ⟩ := hφ_conv (u m + u m) hsum_mem hsupp_add
        change evalSeq b (φ (u m + u m)) = (2 : ℂ) ^ (m + 1)
        rw [← heval_φ, evalSeq_add hsupp_m hsupp_m, hm_eval, pow_succ]; ring
  obtain ⟨M₀, hM₀⟩ :=
    ((hA'_fin.preimage Subtype.val_injective.injOn).image (fun z : R ↦ ‖σ z‖)).bddAbove
  let M' : ℝ := max M₀ 1
  have hM'_bd : ∀ z : R, (z : ℂ) ∈ A' → ‖σ z‖ ≤ M' := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 1)
  let bR : R := ⟨b, hb⟩
  have hexp_le : ∀ m : ℕ,
      (2 : ℝ) ^ m ≤ ((L₀.toNat + (-R₀).toNat + 1 + m * (r + t) : ℕ) : ℝ) * M' := by
    intro m; obtain ⟨hm_mem, hm_out, hm_eval⟩ := hu_prop m
    let S_m : ℕ := (-R₀).toNat + m * t; let N_m : ℕ := L₀.toNat + m * r + S_m
    have hsupp_Icc : Function.support (u m) ⊆ (Finset.Icc (R_bd m) (L_bd m) : Set ℤ) :=
      fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot; exact hj (hm_out j (by omega))
    have hsum_Icc : ∑ j ∈ Finset.Icc (R_bd m) (L_bd m), u m j * b ^ j = (2 : ℂ) ^ m := by
      rw [← evalSeq_eq_sum_of_finite_support hsupp_Icc, hm_eval]
    have hR_eq : (-(S_m : ℤ)) = R_bd m := by
      have h1 : ((-R₀).toNat : ℤ) = -R₀ := Int.toNat_of_nonneg (by omega)
      simp only [S_m, R_bd]; push_cast; omega
    have hL_eq : (N_m : ℤ) - (S_m : ℤ) = L_bd m := by
      have h1 : (L₀.toNat : ℤ) = L₀ := Int.toNat_of_nonneg hL₀
      simp only [N_m, L_bd]; push_cast; omega
    have hsum_C : ∑ n ∈ Finset.range (N_m + 1), u m ((n : ℤ) - (S_m : ℤ)) * b ^ n =
        (2 : ℂ) ^ m * b ^ S_m := by
      rw [← hsum_Icc, Finset.sum_mul]
      refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ) - (S_m : ℤ))
        (fun n hn ↦ by
          rw [Finset.mem_Icc, ← hR_eq, ← hL_eq]; have := Finset.mem_range.mp hn; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc, ← hR_eq, ← hL_eq] at hj
          refine ⟨(j + (S_m : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          have := Int.toNat_of_nonneg (a := j + (S_m : ℤ)) (by omega); omega)
        (fun n _ ↦ by
          rw [mul_assoc, ← zpow_natCast b S_m, ← zpow_add₀ hb0, sub_add_cancel, zpow_natCast])
    let d : ℕ → R := fun n ↦ ⟨u m ((n : ℤ) - (S_m : ℤ)), hA'_sub (hm_mem _)⟩
    have hsum_R : ∑ n ∈ Finset.range (N_m + 1), d n * bR ^ n = (2 : R) ^ m * bR ^ S_m := by
      apply Subtype.ext; push_cast; exact hsum_C
    have hsum_σ : ∑ n ∈ Finset.range (N_m + 1), σ (d n) * (σ bR) ^ n =
        (2 : ℂ) ^ m * (σ bR) ^ S_m := by simpa [map_ofNat] using congrArg σ hsum_R
    have hnorm_rhs : ‖(2 : ℂ) ^ m * (σ bR) ^ S_m‖ = (2 : ℝ) ^ m := by
      rw [norm_mul, norm_pow, norm_pow, hσ, one_pow, mul_one, Complex.norm_ofNat]
    have hN_eq : N_m + 1 = L₀.toNat + (-R₀).toNat + 1 + m * (r + t) := by
      dsimp only [N_m, S_m]; ring
    calc (2 : ℝ) ^ m = ‖∑ n ∈ Finset.range (N_m + 1), σ (d n) * (σ bR) ^ n‖ := by
          rw [hsum_σ, hnorm_rhs]
      _ ≤ ∑ n ∈ Finset.range (N_m + 1), ‖σ (d n) * (σ bR) ^ n‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range (N_m + 1), ‖σ (d n)‖ :=
          Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, hσ, one_pow, mul_one]
      _ ≤ ∑ _ ∈ Finset.range (N_m + 1), M' :=
          Finset.sum_le_sum fun n _ ↦ hM'_bd (d n) (hm_mem _)
      _ = ((L₀.toNat + (-R₀).toNat + 1 + m * (r + t) : ℕ) : ℝ) * M' := by simp [hN_eq]
  let C : ℕ := max (L₀.toNat + (-R₀).toNat + 1) (r + t + 1)
  let K : ℕ := ⌈M'⌉₊; let Q : ℕ := C * K; let n : ℕ := 2 * Q + 1; let m : ℕ := 2 * n
  have hMK : M' ≤ (K : ℝ) := Nat.le_ceil M'
  have hlen_le : L₀.toNat + (-R₀).toNat + 1 + m * (r + t) ≤ C * (m + 1) := by
    calc L₀.toNat + (-R₀).toNat + 1 + m * (r + t)
        ≤ C + m * C := Nat.add_le_add (le_max_left _ _)
          (Nat.mul_le_mul_left m (Nat.le_of_succ_le (le_max_right _ _)))
      _ = C * (m + 1) := by ring
  have hub : (2 : ℝ) ^ m ≤ (Q : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ m
        ≤ ((L₀.toNat + (-R₀).toNat + 1 + m * (r + t) : ℕ) : ℝ) * M' := hexp_le m
      _ ≤ ((C * (m + 1) : ℕ) : ℝ) * (K : ℝ) :=
          mul_le_mul (Nat.cast_le.mpr hlen_le) hMK (by positivity) (by positivity)
      _ = (Q : ℝ) * ((m + 1 : ℕ) : ℝ) := by push_cast [Q]; ring
  have hnat_lt : Q * (m + 1) < 2 ^ m := by
    have h4 : (n + 1) ^ 2 ≤ 2 ^ m := (sq_succ_le_four_pow n).trans_eq (by
      calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
        _ = 2 ^ m := (pow_mul 2 2 n).symm)
    exact lt_of_lt_of_le (by dsimp only [m, n]; nlinarith) h4
  have hreal_lt : (Q : ℝ) * ((m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hnat_lt
  linarith

/-- If a complex base `β` with `1 < ‖β‖` admits `k`-block parallel addition over a finite alphabet
`A ⊆ ℤ[β]` containing `0` with `1 ∈ finRepSet β A`, then `β` is algebraic over `ℚ` and no complex
root of `minpoly ℚ β` has modulus `1`. -/
theorem isAlgebraic_and_norm_ne_one_of_allowsKBlockParallelAddition {β : ℂ} (hβ : 1 < ‖β‖)
    {A : Set ℂ} (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ))
    (h0A : (0 : ℂ) ∈ A) (h1 : (1 : ℂ) ∈ finRepSet β A)
    {k : ℕ} (hpar : AllowsKBlockParallelAddition β A k) :
    IsAlgebraic ℚ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ ≠ 1 := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ; linarith
  obtain ⟨hk, hpar'⟩ := allowsKBlockParallelAddition_iff.mp hpar
  let R : Subalgebra ℤ ℂ := Algebra.adjoin ℤ ({β} : Set ℂ)
  let A' : Set ℂ := kBlockAlphabet β A k
  have hβ_mem : β ∈ R := Algebra.self_mem_adjoin_singleton ℤ β
  have hβk_mem : β ^ k ∈ R := Subalgebra.pow_mem R hβ_mem k
  have hA'_fin : A'.Finite := kBlockAlphabet_finite hA_fin β k
  have hA'_sub : A' ⊆ (R : Set ℂ) := by
    rintro _ ⟨a, ha, rfl⟩
    refine Subalgebra.sum_mem R fun j hj ↦ ?_
    exact Subalgebra.mul_mem R (hA_sub (ha j (Finset.mem_range.mp hj)))
      (Subalgebra.pow_mem R hβ_mem j)
  have h1' : (1 : ℂ) ∈ finRepSet (β ^ k) A' := by
    rwa [finRepSet_kBlockAlphabet_eq hβ0 h0A hk]
  have halg : IsAlgebraic ℚ β := by
    by_contra htrans
    let f : ℤ[X] →ₐ[ℤ] R := Polynomial.aeval ⟨β, hβ_mem⟩
    have hf_val : ∀ p : ℤ[X], ((f p : R) : ℂ) = Polynomial.aeval β p := fun p ↦ by
      dsimp only [f]; rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      push_cast; rfl
    have hf_inj : Function.Injective f := by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro p hp
      have haeval_Z : Polynomial.aeval β p = 0 := (hf_val p).symm.trans (congrArg Subtype.val hp)
      by_contra hp0
      have hpQ_ne : p.map (algebraMap ℤ ℚ) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int |>.mpr hp0
      exact htrans ⟨p.map (algebraMap ℤ ℚ), hpQ_ne,
        (Polynomial.aeval_map_algebraMap ℚ β p).trans haeval_Z⟩
    have hf_surj : Function.Surjective f := fun z ↦ by
      obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval ℤ β z.2
      exact ⟨p, Subtype.ext ((hf_val p).trans hp)⟩
    have hbij : Function.Bijective f.toRingHom := ⟨hf_inj, hf_surj⟩
    let e : ℤ[X] ≃+* R := RingEquiv.ofBijective f.toRingHom hbij
    have heX : e.symm ⟨β, hβ_mem⟩ = X := by
      have he_app : e X = ⟨β, hβ_mem⟩ := Polynomial.aeval_X (R := ℤ) (⟨β, hβ_mem⟩ : R)
      rw [← he_app, e.symm_apply_apply]
    let σ : R →+* ℂ := (Int.castRingHom ℂ).comp ((Polynomial.evalRingHom 1).comp e.symm.toRingHom)
    have hσ_pow : σ ⟨β ^ k, hβk_mem⟩ = 1 := by
      have hpow : (⟨β ^ k, hβk_mem⟩ : R) = (⟨β, hβ_mem⟩ : R) ^ k := Subtype.ext rfl
      rw [hpow, map_pow]; simp [σ, heX]
    exact not_exists_unit_ringHom hβk_mem hA'_fin hA'_sub h1' hpar' σ (by rw [hσ_pow, norm_one])
  refine ⟨halg, fun γ hγ hnorm ↦ ?_⟩
  have hintQ : IsIntegral ℚ β := halg.isIntegral
  let K := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hintQ
  let x : K := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  have hmin_x : minpoly ℚ x = minpoly ℚ β :=
    (minpoly.algHom_eq K.val Subtype.val_injective x).symm
  rw [← hmin_x, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ x] at hγ
  obtain ⟨ψ, rfl⟩ := hγ
  have hRK : ∀ z : ℂ, z ∈ R → z ∈ K :=
    Algebra.adjoin_le (S := K.toSubalgebra.restrictScalars ℤ) fun _ hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; exact IntermediateField.mem_adjoin_simple_self ℚ β
  let σ : R →+* ℂ :=
    { toFun := fun z ↦ ψ ⟨z.1, hRK z.1 z.2⟩
      map_one' := map_one ψ
      map_mul' := fun a b ↦ map_mul ψ ⟨a.1, hRK a.1 a.2⟩ ⟨b.1, hRK b.1 b.2⟩
      map_zero' := map_zero ψ
      map_add' := fun a b ↦ map_add ψ ⟨a.1, hRK a.1 a.2⟩ ⟨b.1, hRK b.1 b.2⟩ }
  have hσ_pow : ‖σ ⟨β ^ k, hβk_mem⟩‖ = 1 := by
    have hpow : (⟨β ^ k, hβk_mem⟩ : R) = (⟨β, hβ_mem⟩ : R) ^ k := Subtype.ext rfl
    rw [hpow, map_pow, norm_pow]; change ‖ψ x‖ ^ k = 1; rw [hnorm, one_pow]
  exact not_exists_unit_ringHom hβk_mem hA'_fin hA'_sub h1' hpar' σ hσ_pow

/-! ### Constructive converse: dominant-coefficient polynomial and step conversion -/

private lemma tendsto_sum {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α]
    (S : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ S, f i N) Filter.atTop (nhds (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_coeff_C {c : ℕ → ℂ} {c₀ : ℂ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (j : ℕ) :
    Filter.Tendsto (fun N ↦ (C (c N) : ℂ[X]).coeff j) Filter.atTop
      (nhds ((C c₀ : ℂ[X]).coeff j)) := by
  simp_rw [Polynomial.coeff_C]; split_ifs; exacts [hc, tendsto_const_nhds]

private lemma tendsto_coeff_mul {f g : ℕ → ℂ[X]} {f₀ g₀ : ℂ[X]}
    (hf : ∀ j, Filter.Tendsto (fun N ↦ (f N).coeff j) Filter.atTop (nhds (f₀.coeff j)))
    (hg : ∀ j, Filter.Tendsto (fun N ↦ (g N).coeff j) Filter.atTop (nhds (g₀.coeff j))) (j : ℕ) :
    Filter.Tendsto (fun N ↦ (f N * g N).coeff j) Filter.atTop (nhds ((f₀ * g₀).coeff j)) := by
  simp_rw [Polynomial.coeff_mul]; exact tendsto_sum _ fun p _ ↦ (hf p.1).mul (hg p.2)

private lemma tendsto_coeff_finset_prod {ι : Type*} (S : Finset ι) {g : ι → ℕ → ℂ[X]}
    {g₀ : ι → ℂ[X]} (hg : ∀ i ∈ S, ∀ j,
      Filter.Tendsto (fun N ↦ (g i N).coeff j) Filter.atTop (nhds ((g₀ i).coeff j))) :
    ∀ j, Filter.Tendsto (fun N ↦ (∏ i ∈ S, g i N).coeff j) Filter.atTop
      (nhds ((∏ i ∈ S, g₀ i).coeff j)) := by
  classical
  induction S using Finset.induction with
  | empty => intro j; simp
  | insert a s has ih =>
    intro j; simp_rw [Finset.prod_insert has]
    exact tendsto_coeff_mul (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) j

private lemma vandermonde_mul_companion_rat {p : ℚ[X]} (hp : p.Monic)
    {γ : Fin p.natDegree → ℂ} (hγ : ∀ i, Polynomial.aeval (γ i) p = 0) :
    Matrix.vandermonde γ * (PaperLib.Matrix.companion p.natDegree p).map (algebraMap ℚ ℂ) =
      Matrix.diagonal γ * Matrix.vandermonde γ := by
  let pC : ℂ[X] := p.map (algebraMap ℚ ℂ)
  have hpC_monic : pC.Monic := hp.map (algebraMap ℚ ℂ)
  have hpC_deg : pC.natDegree = p.natDegree := hp.natDegree_map (algebraMap ℚ ℂ)
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, Matrix.map_apply, PaperLib.Matrix.companion_apply,
    eq_ratCast]
  by_cases hj : j.1 + 1 < p.natDegree
  · rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
    · simp [hj]
    · intro k _ hk; have hne : k.1 ≠ j.1 + 1 := fun h ↦ hk (Fin.ext h); simp [hj, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hj_eq : j.1 + 1 = p.natDegree := by omega
    have heval : pC.eval (γ i) = 0 := by
      dsimp [pC]; rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hγ i
    have hlead : pC.coeff p.natDegree = 1 := hpC_deg ▸ hpC_monic.coeff_natDegree
    have hexpand : pC.eval (γ i) =
        (∑ k : Fin p.natDegree, pC.coeff k.1 * γ i ^ k.1) + γ i ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range, hpC_deg, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range, hlead, one_mul]
    have hneg : -(∑ k : Fin p.natDegree, pC.coeff k.1 * γ i ^ k.1) = γ i ^ (j.1 + 1) := by
      rw [hj_eq]; linear_combination -heval + hexpand
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (by rw [Finset.sum_neg_distrib]; exact hneg)
    simp [hj, pC, Polynomial.coeff_map, mul_comm]

private lemma exists_dominant_int_poly {β : ℂ} (hβ : 1 < ‖β‖) (halg : IsAlgebraic ℚ β)
    (hunit : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ ≠ 1) :
    ∃ (s k : ℕ) (hk : k ≤ s) (r : Fin (s + 1) → ℤ),
      (∑ i : Fin (s + 1), (r i : ℂ) * β ^ i.1 = 0) ∧ 0 < r ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      1 ≤ (∑ i ∈ Finset.univ.erase ⟨k, Nat.lt_succ_of_le hk⟩, |r i|) ∧
      (∑ i ∈ Finset.univ.erase ⟨k, Nat.lt_succ_of_le hk⟩, |r i|) <
        r ⟨k, Nat.lt_succ_of_le hk⟩ := by
  classical
  have hint : IsIntegral ℚ β := halg.isIntegral
  let p : ℚ[X] := minpoly ℚ β; have hp_monic : p.Monic := minpoly.monic hint
  let d : ℕ := p.natDegree
  have hsep : (p.map (algebraMap ℚ ℂ)).Separable :=
    (PerfectField.separable_of_irreducible (minpoly.irreducible hint)).map
  have hcard : (p.aroots ℂ).toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_aroots_eq_natDegree]
  let e := (p.aroots ℂ).toFinset.equivFinOfCardEq hcard
  let γ : Fin d → ℂ := fun i ↦ (e.symm i).1
  have hγ_inj : Function.Injective γ := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hγ_mem : ∀ i : Fin d, γ i ∈ p.rootSet ℂ := fun i ↦ by
    rw [Polynomial.rootSet_def, Finset.mem_coe]; exact (e.symm i).2
  have hβ_mem : β ∈ (p.aroots ℂ).toFinset := by
    have hroot : β ∈ p.rootSet ℂ :=
      Polynomial.mem_rootSet.mpr ⟨hp_monic.ne_zero, minpoly.aeval ℚ β⟩
    rwa [Polynomial.rootSet_def, Finset.mem_coe] at hroot
  let i₀ : Fin d := e ⟨β, hβ_mem⟩
  have hγ_i₀ : γ i₀ = β := congrArg Subtype.val (e.symm_apply_apply ⟨β, hβ_mem⟩)
  let M_Q : Matrix (Fin d) (Fin d) ℚ := PaperLib.Matrix.companion d p
  let M_C : Matrix (Fin d) (Fin d) ℂ := M_Q.map (algebraMap ℚ ℂ)
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde γ
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hγ_inj)
  have hdiag1 : V * M_C = Matrix.diagonal γ * V :=
    vandermonde_mul_companion_rat hp_monic fun i ↦
      Polynomial.aeval_eq_zero_of_mem_rootSet (hγ_mem i)
  have hpow_diag : ∀ N : ℕ, V * (M_C ^ N) = Matrix.diagonal (fun i ↦ γ i ^ N) * V := by
    intro N; induction N with
    | zero => simp [show Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) = 1 from Matrix.diagonal_one]
    | succ N ih =>
      calc V * M_C ^ (N + 1) = (V * M_C ^ N) * M_C := by rw [pow_succ, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ γ i ^ N) * (V * M_C) := by rw [ih, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i ↦ γ i ^ N) * Matrix.diagonal γ) * V := by
            rw [hdiag1, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ γ i ^ (N + 1)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [← pow_succ]
  let χ : ℕ → ℚ[X] := fun N ↦ (M_Q ^ N).charpoly
  have hχ_map : ∀ N : ℕ, (χ N).map (algebraMap ℚ ℂ) = ∏ i : Fin d, (X - C (γ i ^ N)) := fun N ↦ by
    rw [show (χ N).map (algebraMap ℚ ℂ) = (M_C ^ N).charpoly by
      dsimp [χ, M_C]; rw [← Matrix.charpoly_map, Matrix.map_pow]]
    calc (M_C ^ N).charpoly = ((M_C ^ N * V⁻¹) * V).charpoly := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV, Matrix.mul_one]
      _ = ((Matrix.diagonal (fun i ↦ γ i ^ N) * V) * V⁻¹).charpoly := by
          rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hpow_diag N]
      _ = ∏ i : Fin d, (X - C (γ i ^ N)) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one,
            Matrix.charpoly_diagonal]
  let S_lt : Finset (Fin d) := Finset.univ.filter fun i ↦ ‖γ i‖ < 1
  let S_gt : Finset (Fin d) := Finset.univ.filter fun i ↦ 1 < ‖γ i‖
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2; linarith
  have hunion : S_lt ∪ S_gt = Finset.univ := by
    ext i; simp only [Finset.mem_union, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (hunit (γ i) (hγ_mem i))
  have hi₀_gt : i₀ ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ_i₀.symm ▸ hβ⟩
  let m : ℕ := S_lt.card
  have hm_lt : m < d := by
    have hsum_card : S_lt.card + S_gt.card = d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < S_gt.card := Finset.card_pos.mpr ⟨i₀, hi₀_gt⟩
    omega
  let prodGt : ℕ → ℂ := fun N ↦ ∏ i ∈ S_gt, (-γ i ^ N)
  let F : ℕ → ℂ[X] := fun N ↦
    (∏ i ∈ S_lt, (X - C (γ i ^ N))) * (∏ i ∈ S_gt, (1 - C ((γ i)⁻¹ ^ N) * X))
  have hχ_fac : ∀ N : ℕ, (χ N).map (algebraMap ℚ ℂ) = C (prodGt N) * F N := fun N ↦ by
    have hfac_gt : ∏ i ∈ S_gt, (X - C (γ i ^ N) : ℂ[X]) =
        C (prodGt N) * ∏ i ∈ S_gt, (1 - C ((γ i)⁻¹ ^ N) * X) := by
      have hterm : ∀ i ∈ S_gt,
          (X - C (γ i ^ N) : ℂ[X]) = C (-γ i ^ N) * (1 - C ((γ i)⁻¹ ^ N) * X) := fun i hi ↦ by
        have hne : γ i ≠ 0 := fun h0 ↦ by
          have h1 := (Finset.mem_filter.mp hi).2; simp [h0] at h1; linarith
        have hmul : C (-γ i ^ N) * C ((γ i)⁻¹ ^ N) = (-1 : ℂ[X]) := by
          rw [← map_mul, neg_mul, ← mul_pow, mul_inv_cancel₀ hne, one_pow, map_neg, map_one]
        calc (X - C (γ i ^ N) : ℂ[X]) = -((-1 : ℂ[X]) * X) - C (γ i ^ N) := by ring
          _ = -(C (-γ i ^ N) * C ((γ i)⁻¹ ^ N) * X) + C (-γ i ^ N) := by rw [hmul, map_neg]; ring
          _ = C (-γ i ^ N) * (1 - C ((γ i)⁻¹ ^ N) * X) := by ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod]
    rw [hχ_map N, ← hunion, Finset.prod_union hdisj, hfac_gt]; dsimp [F]; ring
  have hF_lim : ∀ j : ℕ,
      Filter.Tendsto (fun N ↦ (F N).coeff j) Filter.atTop (nhds ((X ^ m : ℂ[X]).coeff j)) := by
    have hlt_lim : ∀ j, Filter.Tendsto (fun N ↦ (∏ i ∈ S_lt, (X - C (γ i ^ N) : ℂ[X])).coeff j)
        Filter.atTop (nhds ((X ^ m : ℂ[X]).coeff j)) := by
      have hprod := tendsto_coeff_finset_prod S_lt (g := fun i N ↦ X - C (γ i ^ N))
        (g₀ := fun _ ↦ X) fun i hi j ↦ by
          have hpow0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Finset.mem_filter.mp hi).2
          simpa [Polynomial.coeff_sub] using tendsto_const_nhds.sub (tendsto_coeff_C hpow0 j)
      simpa [m, Finset.prod_const] using hprod
    have hgt_lim : ∀ j,
        Filter.Tendsto (fun N ↦ (∏ i ∈ S_gt, (1 - C ((γ i)⁻¹ ^ N) * X : ℂ[X])).coeff j)
          Filter.atTop (nhds ((1 : ℂ[X]).coeff j)) := by
      have hprod := tendsto_coeff_finset_prod S_gt
        (g := fun i N ↦ 1 - C ((γ i)⁻¹ ^ N) * X) (g₀ := fun _ ↦ 1) fun i hi j ↦ by
          have hinv_lt : ‖(γ i)⁻¹‖ < 1 := by
            rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (Finset.mem_filter.mp hi).2
          have hpow0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv_lt
          have hc0 : ∀ k, Filter.Tendsto (fun N ↦ (C ((γ i)⁻¹ ^ N) : ℂ[X]).coeff k)
              Filter.atTop (nhds ((0 : ℂ[X]).coeff k)) := fun k ↦ by
            simpa using tendsto_coeff_C hpow0 k
          have hmul0 := tendsto_coeff_mul hc0 (fun _ ↦ tendsto_const_nhds (x := X.coeff _)) j
          simpa [Polynomial.coeff_sub] using tendsto_const_nhds.sub hmul0
      simpa using hprod
    intro j; simpa [F] using tendsto_coeff_mul hlt_lim hgt_lim j
  let J : Finset ℕ := (Finset.range (d + 1)).erase m
  have hev_m : ∀ᶠ N in Filter.atTop, (2 : ℝ) / 3 < ‖(F N).coeff m‖ := by
    have hlim_m : Filter.Tendsto (fun N ↦ ‖(F N).coeff m‖) Filter.atTop (nhds 1) := by
      simpa [Polynomial.coeff_X_pow_self] using (hF_lim m).norm
    exact (tendsto_order.mp hlim_m).1 ((2 : ℝ) / 3) (by norm_num)
  have hev_J : ∀ᶠ N in Filter.atTop, ∑ j ∈ J, ‖(F N).coeff j‖ < (1 : ℝ) / 3 := by
    have hlim_J : Filter.Tendsto (fun N ↦ ∑ j ∈ J, ‖(F N).coeff j‖) Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ j ∈ J, ‖(X ^ m : ℂ[X]).coeff j‖ :=
        (Finset.sum_eq_zero fun j hj ↦ by
          simp [Polynomial.coeff_X_pow, (Finset.mem_erase.mp hj).1]).symm
      rw [h0]; exact tendsto_sum J fun j _ ↦ (hF_lim j).norm
    exact (tendsto_order.mp hlim_J).2 ((1 : ℝ) / 3) (by norm_num)
  obtain ⟨N, ⟨hN1, hFm⟩, hFJ⟩ :=
    (((Filter.eventually_ge_atTop 1).and hev_m).and hev_J).exists
  have hprod_pos : 0 < ‖prodGt N‖ := by
    refine norm_pos_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ neg_ne_zero.mpr (pow_ne_zero N ?_))
    intro h0; have h1 := (Finset.mem_filter.mp hi).2; simp [h0] at h1; linarith
  have hrat_dom : (∑ j ∈ J, |(χ N).coeff j|) < |(χ N).coeff m| := by
    have hnorm_eq : ∀ j : ℕ, |((χ N).coeff j : ℝ)| = ‖prodGt N‖ * ‖(F N).coeff j‖ := fun j ↦ by
      have h := congrArg (fun q : ℂ[X] ↦ ‖q.coeff j‖) (hχ_fac N)
      simpa [Polynomial.coeff_map, eq_ratCast, Polynomial.coeff_C_mul, Complex.norm_ratCast,
        norm_mul] using h
    have hR : (∑ j ∈ J, |((χ N).coeff j : ℝ)|) < |((χ N).coeff m : ℝ)| := by
      simp_rw [hnorm_eq, ← Finset.mul_sum]; exact mul_lt_mul_of_pos_left (by linarith) hprod_pos
    have hcast : (((∑ j ∈ J, |(χ N).coeff j| : ℚ) : ℝ)) < ((|(χ N).coeff m| : ℚ) : ℝ) := by
      simpa [Rat.cast_sum, Rat.cast_abs] using hR
    exact Rat.cast_lt.mp hcast
  have hχ_monic : (χ N).Monic := Matrix.charpoly_monic (M_Q ^ N)
  have hχ_deg : (χ N).natDegree = d :=
    (Matrix.charpoly_natDegree_eq_dim (M_Q ^ N)).trans (Fintype.card_fin d)
  let D : ℕ := ∏ j ∈ Finset.range (d + 1), ((χ N).coeff j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ Rat.den_pos _
  let b_int : ℕ → ℤ := fun j ↦ ((χ N).coeff j).num * ((D / ((χ N).coeff j).den : ℕ) : ℤ)
  have hb_cast : ∀ j ∈ Finset.range (d + 1), (b_int j : ℚ) = (χ N).coeff j * (D : ℚ) := by
    intro j hj
    have hmul_D : ((D / ((χ N).coeff j).den : ℕ) : ℚ) * (((χ N).coeff j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hj)
    have hden0 : (((χ N).coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
    have hnum : (((χ N).coeff j).num : ℚ) = (χ N).coeff j * (((χ N).coeff j).den : ℚ) :=
      (div_eq_iff hden0).mp (Rat.num_div_den _)
    dsimp only [b_int]
    rw [Int.cast_mul, Int.cast_natCast, hnum]
    linear_combination (χ N).coeff j * hmul_D
  let sgn : ℤ := if 0 ≤ b_int m then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let c_int : ℕ → ℤ := fun j ↦ sgn * b_int j
  have hc_abs_cast : ∀ j ∈ Finset.range (d + 1),
      (|c_int j| : ℚ) = |(χ N).coeff j| * (D : ℚ) := fun j hj ↦ by
    have h1 : (|c_int j| : ℚ) = |(b_int j : ℚ)| := by
      rw [← Int.cast_abs]; dsimp [c_int]; rw [abs_mul, hsgn_abs, one_mul, Int.cast_abs]
    rw [h1, hb_cast j hj, abs_mul, abs_of_pos (a := (D : ℚ)) (Nat.cast_pos.mpr hD_pos)]
  have hc_dom : (∑ j ∈ J, |c_int j|) < |c_int m| := by
    refine Int.cast_lt (R := ℚ).mp ?_
    have hm_mem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    push_cast
    rw [Finset.sum_congr rfl fun j hj ↦ hc_abs_cast j (Finset.mem_of_mem_erase hj),
      ← Finset.sum_mul, hc_abs_cast m hm_mem]
    exact mul_lt_mul_of_pos_right hrat_dom (Nat.cast_pos.mpr hD_pos)
  have hcm_eq_abs : c_int m = |c_int m| := by
    have h1 : c_int m = |b_int m| := by
      dsimp [c_int, sgn]; split_ifs with h
      · simp [abs_of_nonneg h]
      · push Not at h; simp [abs_of_neg h]
    have h2 : |c_int m| = |b_int m| := by dsimp [c_int]; rw [abs_mul, hsgn_abs, one_mul]
    exact h1.trans h2.symm
  have hJ_nonneg : 0 ≤ ∑ j ∈ J, |c_int j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcm_pos : 0 < c_int m := by rw [hcm_eq_abs]; omega
  have hc_J_ge : 1 ≤ ∑ j ∈ J, |c_int j| := by
    have hd_mem : d ∈ J :=
      Finset.mem_erase.mpr ⟨hm_lt.ne', Finset.mem_range.mpr (Nat.lt_succ_self d)⟩
    have hcd : |c_int d| = (D : ℤ) := by
      have hcoeff_d : (χ N).coeff d = 1 := hχ_deg ▸ hχ_monic.coeff_natDegree
      dsimp [c_int, b_int]; rw [abs_mul, hsgn_abs, one_mul, hcoeff_d]; simp
    have h1D : (1 : ℤ) ≤ |c_int d| := by rw [hcd]; exact_mod_cast hD_pos
    exact h1D.trans
      (Finset.single_le_sum (f := fun j ↦ |c_int j|) (fun _ _ ↦ abs_nonneg _) hd_mem)
  have hc_eval : ∑ j ∈ Finset.range (d + 1), (c_int j : ℂ) * (β ^ N) ^ j = 0 := by
    have haeval0 : Polynomial.aeval (β ^ N) (χ N) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hχ_map N, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hγ_i₀])
    have hsumQ : ∑ j ∈ Finset.range (d + 1), ((χ N).coeff j : ℂ) * (β ^ N) ^ j = 0 := by
      rw [Polynomial.aeval_eq_sum_range, hχ_deg] at haeval0
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def, mul_comm]).trans haeval0
    have hterm : ∀ j ∈ Finset.range (d + 1), (c_int j : ℂ) * (β ^ N) ^ j =
        ((sgn : ℂ) * (D : ℂ)) * (((χ N).coeff j : ℂ) * (β ^ N) ^ j) := fun j hj ↦ by
      have hq : (c_int j : ℚ) = (sgn : ℚ) * ((χ N).coeff j * (D : ℚ)) := by
        dsimp [c_int]; rw [Int.cast_mul, hb_cast j hj]
      have hcj : (c_int j : ℂ) = (sgn : ℂ) * ((χ N).coeff j : ℂ) * (D : ℂ) := by
        simpa [eq_ratCast, mul_assoc] using congrArg (algebraMap ℚ ℂ) hq
      rw [hcj]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsumQ, mul_zero]
  let s : ℕ := d * N; let k : ℕ := m * N
  have hN_pos : 0 < N := hN1
  have hk_le : k ≤ s := (Nat.mul_lt_mul_of_pos_right hm_lt hN_pos).le
  let k₀ : Fin (s + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  let r : Fin (s + 1) → ℤ := fun i ↦ if i.1 % N = 0 then c_int (i.1 / N) else 0
  have hr_k₀ : r k₀ = c_int m := by
    dsimp [r, k₀, k]; simp [Nat.mul_mod_left, Nat.mul_div_cancel m hN_pos]
  have hbij_sum : ∀ {α : Type} [AddCommMonoid α] (g : ℕ → ℤ → α), (∀ n, g n 0 = 0) →
      ∑ i : Fin (s + 1), g i.1 (r i) = ∑ j ∈ Finset.range (d + 1), g (j * N) (c_int j) := by
    intro α _ g hg0
    let S_div : Finset (Fin (s + 1)) := Finset.univ.filter fun i ↦ i.1 % N = 0
    have hfilt : ∑ i : Fin (s + 1), g i.1 (r i) = ∑ i ∈ S_div, g i.1 (c_int (i.1 / N)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [r]; split_ifs <;> [rfl; exact hg0 i.1]
    rw [hfilt]
    refine (Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.range (d + 1)) ↦
        (⟨j * N, by have := Finset.mem_range.mp hj; dsimp [s]; nlinarith⟩ : Fin (s + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_left j N⟩)
      (fun j₁ _ j₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hN_pos (congrArg Fin.val h))
      (fun i hi ↦ ?_) (fun j _ ↦ by simp [Nat.mul_div_cancel j hN_pos])).symm
    have hmul : (i.1 / N) * N = i.1 :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hi).2)
    have hle : i.1 / N ≤ d :=
      Nat.le_of_mul_le_mul_right (hmul.symm ▸ Nat.le_of_lt_succ i.2) hN_pos
    exact ⟨i.1 / N, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Fin.ext hmul⟩
  have hr_eval : ∑ i : Fin (s + 1), (r i : ℂ) * β ^ i.1 = 0 :=
    (hbij_sum (fun n z ↦ (z : ℂ) * β ^ n) fun _ ↦ by simp).trans
      ((Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm j N, pow_mul]).trans hc_eval)
  have hr_erase_sum : (∑ i ∈ Finset.univ.erase k₀, |r i|) = ∑ j ∈ J, |c_int j| := by
    have htot1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (s + 1)))
      (fun i ↦ |r i|) (Finset.mem_univ k₀)
    have htot2 := Finset.add_sum_erase (Finset.range (d + 1))
      (fun j ↦ |c_int j|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hm_lt))
    have hall := hbij_sum (fun _ z ↦ |z|) (fun _ ↦ abs_zero)
    rw [hr_k₀] at htot1; exact add_left_cancel (htot1.trans (hall.trans htot2.symm))
  exact ⟨s, k, hk_le, r, hr_eval, hr_k₀ ▸ hcm_pos, hr_erase_sum ▸ hc_J_ge,
    by rw [hr_erase_sum, hr_k₀, hcm_eq_abs]; exact hc_dom⟩

/-- If `β : ℂ` with `1 < ‖β‖` is algebraic over `ℚ` and has no complex Galois conjugate of modulus
`1`, then there exists an integer bound `a ≥ 1` such that the consecutive-integer alphabet
`{-a, ..., a}` allows `1`-block parallel addition in base `β`. -/
theorem exists_consecutive_int_allowsParallelAddition_of_isAlgebraic_norm_ne_one {β : ℂ}
    (hβ : 1 < ‖β‖) (halg : IsAlgebraic ℚ β)
    (hunit : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ ≠ 1) :
    ∃ a : ℕ, 1 ≤ a ∧
      AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ)) (a : ℤ)) := by
  classical
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ; linarith
  obtain ⟨s, k, hk, r, hr_eval, hM_pos, hS_ge, hSM⟩ := exists_dominant_int_poly hβ halg hunit
  let k₀ : Fin (s + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let M : ℤ := r k₀; let S : ℤ := ∑ i ∈ Finset.univ.erase k₀, |r i|
  change 0 < M at hM_pos; change 1 ≤ S at hS_ge; change S < M at hSM
  let a : ℕ := (M + S - 1).toNat
  have ha_ge : 1 ≤ a := by omega
  have ha_cast : (a : ℤ) = M + S - 1 := Int.toNat_of_nonneg (by omega)
  let A : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ)) (a : ℤ)
  let B : Set ℂ := ((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ) - 1) ((a : ℤ) + 1)
  let qCarry : ℂ → ℤ := fun u ↦
    if (M : ℝ) ≤ u.re then 1 else if u.re ≤ -(M : ℝ) then -1 else 0
  have hq_zero : qCarry 0 = 0 := by simp [qCarry, show ¬ M ≤ 0 by omega]
  have hq_abs : ∀ u : ℂ, |qCarry u| ≤ 1 := fun u ↦ by dsimp [qCarry]; split_ifs <;> norm_num
  have hred_int : ∀ n : ℤ, -(M + S) ≤ n → n ≤ M + S →
      |n - M * qCarry (n : ℂ)| ≤ M - 1 := fun n hn1 hn2 ↦ by
    dsimp [qCarry]; simp only [abs_le]; split_ifs with h1 h2
    · have := Int.cast_le.mp h1; omega
    · have : n ≤ -M := Int.cast_le.mp (by simpa using h2); omega
    · push Not at h1 h2
      have := Int.cast_lt.mp h1; have : -M < n := Int.cast_lt.mp (by simpa using h2); omega
  let φ_loc : (Fin ((s - k) + k + 1) → ℂ) → ℂ := fun u ↦
    u ⟨k, by omega⟩ - ∑ i : Fin (s + 1), (r i : ℂ) * (qCarry (u ⟨i.1, by omega⟩) : ℂ)
  have hφ_loc_mem : ∀ u : Fin ((s - k) + k + 1) → ℂ, (∀ idx, u idx ∈ B) → φ_loc u ∈ A := by
    intro u hu
    obtain ⟨n, hn_Icc, hn_eq⟩ := hu ⟨k, by omega⟩
    rw [Set.mem_Icc] at hn_Icc
    let z : ℤ := (n - M * qCarry (n : ℂ)) -
      ∑ i ∈ Finset.univ.erase k₀, r i * qCarry (u ⟨i.1, by omega⟩)
    have hz_abs : |z| ≤ (a : ℤ) := by
      have hsum_le : |∑ i ∈ Finset.univ.erase k₀, r i * qCarry (u ⟨i.1, by omega⟩)| ≤ S := by
        calc |∑ i ∈ Finset.univ.erase k₀, r i * qCarry (u ⟨i.1, by omega⟩)|
            ≤ ∑ i ∈ Finset.univ.erase k₀, |r i * qCarry (u ⟨i.1, by omega⟩)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.univ.erase k₀, |r i| * |qCarry (u ⟨i.1, by omega⟩)| :=
              Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ i ∈ Finset.univ.erase k₀, |r i| * 1 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hq_abs _) (abs_nonneg _)
          _ = S := by simp [S]
      have htri := abs_sub (n - M * qCarry (n : ℂ))
        (∑ i ∈ Finset.univ.erase k₀, r i * qCarry (u ⟨i.1, by omega⟩))
      have h1 := hred_int n (by omega) (by omega)
      dsimp only [z]; omega
    refine ⟨z, Set.mem_Icc.mpr (abs_le.mp hz_abs), ?_⟩
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (s + 1)))
      (fun i ↦ (r i : ℂ) * (qCarry (u ⟨i.1, by omega⟩) : ℂ)) (Finset.mem_univ k₀)
    dsimp [φ_loc, z, M]; rw [← hn_eq] at *; push_cast; rw [← hsplit]; ring
  let φ : (ℤ → ℂ) → (ℤ → ℂ) := fun w j ↦
    φ_loc (fun idx : Fin ((s - k) + k + 1) ↦ w (j + (k : ℤ) - (idx.1 : ℤ)))
  have hφ_apply : ∀ w j, φ w j =
      w j - ∑ i : Fin (s + 1), (r i : ℂ) * (qCarry (w (j + (k : ℤ) - (i.1 : ℤ))) : ℂ) := by
    intro w j; dsimp [φ, φ_loc]; rw [add_sub_cancel_right]
  have hloc : IsLocalWith (s - k) k B A φ := ⟨φ_loc, hφ_loc_mem, fun _ _ _ ↦ rfl⟩
  have h0A : (0 : ℂ) ∈ A := ⟨0, Set.mem_Icc.mpr ⟨by omega, by omega⟩, Int.cast_zero⟩
  have h0B : (0 : ℂ) ∈ B := ⟨0, Set.mem_Icc.mpr ⟨by omega, by omega⟩, Int.cast_zero⟩
  have hconv : IsDigitSetConversion β B A φ := by
    refine ⟨h0A, h0B, fun w hw j ↦
      hφ_loc_mem (fun idx ↦ w (j + (k : ℤ) - (idx.1 : ℤ))) (fun _ ↦ hw _), fun w hw hsupp ↦ ?_⟩
    let s_fin : Finset ℤ := hsupp.toFinset
    let T : Finset ℤ := s_fin ∪ s_fin.biUnion fun m ↦
      (Finset.univ : Finset (Fin (s + 1))).image fun i ↦ m - (k : ℤ) + (i.1 : ℤ)
    have hs_sub_T : s_fin ⊆ T := Finset.subset_union_left
    have hw_zero_of_not_mem : ∀ m ∉ s_fin, w m = 0 := fun m hm ↦ by
      by_contra hne; exact hm ((Set.Finite.mem_toFinset hsupp).mpr hne)
    have hsupp_w_T : Function.support w ⊆ (T : Set ℤ) := fun j hj ↦
      Finset.mem_coe.mpr (hs_sub_T ((Set.Finite.mem_toFinset hsupp).mpr hj))
    have hsupp_φ_T : Function.support (φ w) ⊆ (T : Set ℤ) := fun j hj ↦ by
      by_contra hnot; rw [Finset.mem_coe] at hnot
      have hwj : w j = 0 := hw_zero_of_not_mem j fun hjs ↦ hnot (hs_sub_T hjs)
      have hsum0 : ∑ i : Fin (s + 1),
          (r i : ℂ) * (qCarry (w (j + (k : ℤ) - (i.1 : ℤ))) : ℂ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hwm : w (j + (k : ℤ) - (i.1 : ℤ)) = 0 :=
            hw_zero_of_not_mem _ fun hms ↦ hnot (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr
                ⟨_, hms, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by omega⟩⟩))
          rw [hwm, hq_zero]; simp
      exact hj (by rw [hφ_apply, hwj, hsum0, sub_zero])
    refine ⟨T.finite_toSet.subset hsupp_φ_T, ?_⟩
    rw [evalSeq_eq_sum_of_finite_support hsupp_w_T, evalSeq_eq_sum_of_finite_support hsupp_φ_T]
    have hcarry_sum_zero : ∑ j ∈ T, (∑ i : Fin (s + 1),
        (r i : ℂ) * (qCarry (w (j + (k : ℤ) - (i.1 : ℤ))) : ℂ)) * β ^ j = 0 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hinner : ∀ i : Fin (s + 1),
          ∑ j ∈ T, (r i : ℂ) * (qCarry (w (j + (k : ℤ) - (i.1 : ℤ))) : ℂ) * β ^ j =
            ∑ m ∈ s_fin, (r i : ℂ) * (qCarry (w m) : ℂ) * β ^ (m - (k : ℤ) + (i.1 : ℤ)) := by
        intro i
        let img : Finset ℤ := s_fin.image fun m ↦ m - (k : ℤ) + (i.1 : ℤ)
        have himg_sub : img ⊆ T := fun j hj ↦ by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
        rw [← Finset.sum_subset himg_sub fun j _ hj_not ↦ by
          have hwm : w (j + (k : ℤ) - (i.1 : ℤ)) = 0 :=
            hw_zero_of_not_mem _ fun hms ↦ hj_not (Finset.mem_image.mpr ⟨_, hms, by omega⟩)
          rw [hwm, hq_zero]; simp, Finset.sum_image fun _ _ _ _ h ↦ by omega]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [show m - (k : ℤ) + (i.1 : ℤ) + (k : ℤ) - (i.1 : ℤ) = m by omega]
      simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hterm : ∀ i : Fin (s + 1),
          (r i : ℂ) * (qCarry (w m) : ℂ) * β ^ (m - (k : ℤ) + (i.1 : ℤ)) =
            ((qCarry (w m) : ℂ) * β ^ (m - (k : ℤ))) * ((r i : ℂ) * β ^ i.1) := fun i ↦ by
        rw [zpow_add₀ hβ0, zpow_natCast]; ring
      simp_rw [hterm, ← Finset.mul_sum, hr_eval, mul_zero]
    have hexpand : ∑ j ∈ T, φ w j * β ^ j = (∑ j ∈ T, w j * β ^ j) - ∑ j ∈ T,
        (∑ i : Fin (s + 1), (r i : ℂ) * (qCarry (w (j + (k : ℤ) - (i.1 : ℤ))) : ℂ)) * β ^ j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hφ_apply, sub_mul]
    rw [hexpand, hcarry_sum_zero, sub_zero]
  exact ⟨a, ha_ge, allowsParallelAddition_intIcc ⟨φ, hconv, (s - k) + k + 1, s - k, k, rfl, hloc⟩⟩

/-! ### Complete equivalence and TFAE characterization -/

/-- For a complex base `β` with `1 < ‖β‖`, there exists a finite alphabet `A ⊆ ℤ[β]` containing
`0` with `1 ∈ finRepSet β A` allowing `k`-block parallel addition for some `k ∈ ℕ` if and only if
`β` is algebraic over `ℚ` and has no complex Galois conjugate of modulus `1`. -/
theorem exists_allowsKBlockParallelAddition_iff {β : ℂ} (hβ : 1 < ‖β‖) :
    (∃ (A : Set ℂ) (k : ℕ), A.Finite ∧
        A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) ∧
        (0 : ℂ) ∈ A ∧ (1 : ℂ) ∈ finRepSet β A ∧
        AllowsKBlockParallelAddition β A k) ↔
      (IsAlgebraic ℚ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ ≠ 1) := by
  constructor
  · rintro ⟨A, k, hA_fin, hA_sub, h0A, h1, hpar⟩
    exact isAlgebraic_and_norm_ne_one_of_allowsKBlockParallelAddition hβ hA_fin hA_sub h0A h1 hpar
  · rintro ⟨halg, hunit⟩
    obtain ⟨a, ha, hpar⟩ :=
      exists_consecutive_int_allowsParallelAddition_of_isAlgebraic_norm_ne_one hβ halg hunit
    refine ⟨((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ)) (a : ℤ), 1, (Set.finite_Icc _ _).image _,
      ?_, ⟨0, Set.mem_Icc.mpr ⟨by omega, by omega⟩, Int.cast_zero⟩,
      subset_finRepSet β _ ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩, Int.cast_one⟩,
      allowsKBlockParallelAddition_one_iff.mpr hpar⟩
    rintro _ ⟨z, _, rfl⟩; exact Subalgebra.intCast_mem _ z

/-- Equivalent characterizations of complex bases `β` with `1 < ‖β‖` allowing parallel addition:
1. There exist a finite alphabet `A ⊆ ℤ[β]` containing `0` with `1 ∈ finRepSet β A` and `k ∈ ℕ`
   allowing `k`-block parallel addition in `(β, A)`.
2. `β` is algebraic over `ℚ` and has no complex Galois conjugate of modulus `1`.
3. There exists `a ≥ 1` such that the symmetric consecutive-integer alphabet `{-a, ..., a}` allows
   `1`-block parallel addition in base `β`.
4. There exist integers `m ≤ 0` and `1 ≤ M` such that the consecutive-integer alphabet
   `{m, ..., M}` allows `1`-block parallel addition in base `β`. -/
theorem tfae_allowsParallelAddition_base {β : ℂ} (hβ : 1 < ‖β‖) :
    List.TFAE
      [∃ (A : Set ℂ) (k : ℕ), A.Finite ∧
          A ⊆ (Algebra.adjoin ℤ ({β} : Set ℂ) : Set ℂ) ∧
          (0 : ℂ) ∈ A ∧ (1 : ℂ) ∈ finRepSet β A ∧
          AllowsKBlockParallelAddition β A k,
       IsAlgebraic ℚ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ ≠ 1,
       ∃ a : ℕ, 1 ≤ a ∧
          AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc (-(a : ℤ)) (a : ℤ)),
       ∃ m M : ℤ, m ≤ 0 ∧ 1 ≤ M ∧
          AllowsParallelAddition β (((↑) : ℤ → ℂ) '' Set.Icc m M)] := by
  refine List.tfae_of_cycle (.cons_cons ?_ (.cons_cons ?_ (.cons_cons ?_ (.singleton _)))) ?_
  · exact (exists_allowsKBlockParallelAddition_iff hβ).mp
  · rintro ⟨halg, hunit⟩
    exact exists_consecutive_int_allowsParallelAddition_of_isAlgebraic_norm_ne_one hβ halg hunit
  · rintro ⟨a, ha, hpar⟩
    exact ⟨-(a : ℤ), (a : ℤ), by omega, by omega, hpar⟩
  · rintro ⟨m, M, hm, hM, hpar⟩
    refine ⟨((↑) : ℤ → ℂ) '' Set.Icc m M, 1, (Set.finite_Icc m M).image _, ?_, ?_, ?_,
      allowsKBlockParallelAddition_one_iff.mpr hpar⟩
    · rintro _ ⟨z, _, rfl⟩; exact Subalgebra.intCast_mem _ z
    · exact ⟨0, Set.mem_Icc.mpr ⟨hm, by omega⟩, Int.cast_zero⟩
    · exact subset_finRepSet β _ ⟨1, Set.mem_Icc.mpr ⟨by omega, hM⟩, Int.cast_one⟩

end Papers.arxiv_1801_01062
