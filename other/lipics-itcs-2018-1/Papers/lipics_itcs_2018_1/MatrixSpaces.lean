/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Ankit Garg, Rafael
   Oliveira, Avi Wigderson, "Barriers for Rank Methods in Arithmetic Complexity",
   lipics-itcs-2018-1, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2018.1. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2018_1.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.Defs

import PaperLib.Algebra.MvPolynomial.MultiplicitySchwartzZippel
import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Matrix Spaces and Symbolic Rank

This module formalizes Appendix A.1–A.2 of Efremenko, Garg, Oliveira, and Wigderson (ITCS 2018),
*Barriers for Rank Methods in Arithmetic Complexity*, on standard Lean axioms:

- Lemma 7 (Schwartz–Zippel–DeMillo–Lipton): `schwartz_zippel_card`, `schwartz_zippel`,
  `schwartz_zippel_prob`, and the infinite-field nonvanishing corollary
  `exists_eval_ne_zero_of_infinite`.
- Minor characterization of matrix rank (`le_rank_iff_exists_det_submatrix_ne_zero`) and
  specialization bound (`evalMatrix_rank_le_symbolicRank`).
- Lemma 10 (Rank Upper Bound on Polynomial Matrices): `symbolicRank_le_of_forall_eval_rank_le`
  and `symbolicRank_eq_matrixSetRank_range_eval`.
- Proposition 9 (Symbolic Rank of a Matrix Space): `symbolicRank_span_eq_matrixSetRank` and
  `symbolicRank_basis_eq_matrixSetRank`.
- Proposition 11 (Rank of an outer-product span): `matrixSetRank_outerProdSpan_le` and
  `matrixSetRank_outerProdSpan`.
-/

public section

namespace Papers.lipics_itcs_2018_1

open scoped Matrix

/-! ### Lemma 7: Schwartz–Zippel–DeMillo–Lipton -/

section SchwartzZippel

/-- Cardinality form of Lemma 7 (Schwartz–Zippel–DeMillo–Lipton): a nonzero `n`-variate polynomial
`p` over a field `F` vanishes at most `p.totalDegree * |S|^(n - 1)` times on `S^n`. -/
theorem schwartz_zippel_card {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (S : Finset F)
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
      (fun a ↦ MvPolynomial.eval a p = 0)).card ≤ p.totalDegree * S.card ^ (n - 1) := by
  have hsum := PaperLib.MvPolynomial.sum_orderAt_le_totalDegree_mul_uniform hp S
  refine le_trans ?_ hsum
  calc
    ((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
        (fun a ↦ MvPolynomial.eval a p = 0)).card
      = ∑ _a ∈ (Fintype.piFinset (fun _ : Fin n ↦ S)).filter
          (fun a ↦ MvPolynomial.eval a p = 0), 1 := by simp
    _ ≤ ∑ a ∈ (Fintype.piFinset (fun _ : Fin n ↦ S)).filter
          (fun a ↦ MvPolynomial.eval a p = 0), (p.orderAt a).toNat := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have heval : MvPolynomial.eval a p = 0 := (Finset.mem_filter.mp ha).2
        have hpos : 0 < p.orderAt a := MvPolynomial.orderAt_pos_iff.mpr heval
        have hntop : p.orderAt a ≠ ⊤ := fun htop ↦
          hp (MvPolynomial.orderAt_eq_top_iff.mp htop)
        refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
        rcases ENat.toNat_eq_zero.mp h0 with h | h
        · exact hpos.ne' h
        · exact hntop h
    _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (p.orderAt a).toNat :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Rational probability form of Lemma 7 (Schwartz–Zippel–DeMillo–Lipton). -/
theorem schwartz_zippel {F : Type*} [Field F] [DecidableEq F] {n d : ℕ} (S : Finset F)
    (hS : d < S.card) {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    (((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
      (fun a ↦ MvPolynomial.eval a p = 0)).card : ℚ) /
      ((Fintype.piFinset (fun _ : Fin n ↦ S)).card : ℚ) ≤ (d : ℚ) / (S.card : ℚ) := by
  have hSpos : (0 : ℚ) < S.card := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hS)
  have hcard : (Fintype.piFinset (fun _ : Fin n ↦ S)).card = S.card ^ n := by
    simp [Fintype.card_piFinset]
  rw [hcard]
  rcases n with _ | n
  · have hfilt : ((Fintype.piFinset (fun _ : Fin 0 ↦ S)).filter
        (fun a ↦ MvPolynomial.eval a p = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ hev
      apply hp
      rw [MvPolynomial.eq_C_of_isEmpty p] at hev ⊢
      simp only [MvPolynomial.eval_C] at hev
      rw [hev, map_zero]
    rw [hfilt]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have hle : ((Fintype.piFinset (fun _ : Fin (n + 1) ↦ S)).filter
        (fun a ↦ MvPolynomial.eval a p = 0)).card ≤ d * S.card ^ n := by
      have h1 := schwartz_zippel_card S hp
      simp only [Nat.add_sub_cancel] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hd)
    have hpow : (0 : ℚ) < (S.card : ℚ) ^ (n + 1) := pow_pos hSpos _
    rw [Nat.cast_pow, div_le_div_iff₀ hpow hSpos]
    have hle' : (((Fintype.piFinset (fun _ : Fin (n + 1) ↦ S)).filter
        (fun a ↦ MvPolynomial.eval a p = 0)).card : ℚ) ≤ (d : ℚ) * (S.card : ℚ) ^ n := by
      exact_mod_cast hle
    calc
      (((Fintype.piFinset (fun _ : Fin (n + 1) ↦ S)).filter
          (fun a ↦ MvPolynomial.eval a p = 0)).card : ℚ) * (S.card : ℚ)
        ≤ ((d : ℚ) * (S.card : ℚ) ^ n) * (S.card : ℚ) := by gcongr
      _ = (d : ℚ) * (S.card : ℚ) ^ (n + 1) := by ring

/-- Real probability form of Lemma 7 (Schwartz–Zippel–DeMillo–Lipton):
`Pr_{a ∈ S^n}[p(a) = 0] ≤ d / |S|`. -/
theorem schwartz_zippel_prob {F : Type*} [Field F] [DecidableEq F] {n d : ℕ} (S : Finset F)
    (hS : d < S.card) {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    (((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
      (fun a ↦ MvPolynomial.eval a p = 0)).card : ℝ) /
      ((Fintype.piFinset (fun _ : Fin n ↦ S)).card : ℝ) ≤ (d : ℝ) / (S.card : ℝ) := by
  have hq := (Rat.cast_le (K := ℝ)).mpr (schwartz_zippel S hS hp hd)
  simpa [Rat.cast_div, Rat.cast_natCast] using hq

private lemma exists_eval_ne_zero_of_infinite_fin {n : ℕ} {F : Type*} [Field F] [Infinite F]
    {q : MvPolynomial (Fin n) F} (hq : q ≠ 0) :
    ∃ b : Fin n → F, MvPolynomial.eval b q ≠ 0 := by
  classical
  obtain ⟨S, -, hScard⟩ := (Set.infinite_univ (α := F)).exists_subset_card_eq (q.totalDegree + 1)
  have hlt : q.totalDegree < S.card := by omega
  have hprob := schwartz_zippel S hlt hq le_rfl
  have hSpos : (0 : ℚ) < S.card := Nat.cast_pos.mpr (by omega)
  have hlt1 : (q.totalDegree : ℚ) / (S.card : ℚ) < 1 := by
    rw [div_lt_one hSpos]
    exact_mod_cast hlt
  have hcard_pos : (0 : ℚ) < ((Fintype.piFinset (fun _ : Fin n ↦ S)).card : ℚ) := by
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    exact pow_pos hSpos _
  have hflt : ((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
      (fun a ↦ MvPolynomial.eval a q = 0)).card <
      (Fintype.piFinset (fun _ : Fin n ↦ S)).card := by
    have hdiv : (((Fintype.piFinset (fun _ : Fin n ↦ S)).filter
        (fun a ↦ MvPolynomial.eval a q = 0)).card : ℚ) /
        ((Fintype.piFinset (fun _ : Fin n ↦ S)).card : ℚ) < 1 :=
      lt_of_le_of_lt hprob hlt1
    rw [div_lt_one hcard_pos] at hdiv
    exact_mod_cast hdiv
  have hssub : (Fintype.piFinset (fun _ : Fin n ↦ S)).filter
      (fun a ↦ MvPolynomial.eval a q = 0) ⊂ Fintype.piFinset (fun _ : Fin n ↦ S) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
      rw [heq] at hflt
      exact lt_irrefl _ hflt⟩
  obtain ⟨b, hb, hbnot⟩ := Finset.exists_of_ssubset hssub
  refine ⟨b, fun h0 ↦ hbnot (Finset.mem_filter.mpr ⟨hb, h0⟩)⟩

/-- Over an infinite field `F`, every nonzero polynomial `p ∈ F[x_σ]` has a nonvanishing
evaluation point `a : σ → F`. -/
theorem exists_eval_ne_zero_of_infinite {σ F : Type*} [Field F] [Infinite F]
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ a : σ → F, MvPolynomial.eval a p ≠ 0 := by
  classical
  let s : Finset σ := p.support.biUnion Finsupp.support
  let φ : MvPolynomial σ F →+* MvPolynomial s F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ if h : i ∈ s then MvPolynomial.X ⟨i, h⟩ else 0)
  have hren : MvPolynomial.rename ((↑) : s → σ) (φ p) = p := by
    have h1 : φ p = ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) *
        ∏ i ∈ d.support,
          (if h : i ∈ s then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial s F) else 0) ^ d i :=
      MvPolynomial.eval₂_eq _ _ _
    rw [h1, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmem : i ∈ s := Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
    simp [hmem]
  have hφ : φ p ≠ 0 := fun h0 ↦ hp (by rw [← hren, h0, map_zero])
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let q : MvPolynomial (Fin s.card) F := MvPolynomial.rename e (φ p)
  have hq : q ≠ 0 := fun h0 ↦ hφ ((MvPolynomial.renameEquiv F e).injective
    (by simpa [q, map_zero] using h0))
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_infinite_fin hq
  let a : σ → F := fun i ↦ if h : i ∈ s then b (e ⟨i, h⟩) else 0
  refine ⟨a, ?_⟩
  have hcomp_eval : a ∘ ((↑) : s → σ) = b ∘ e := by
    funext ⟨i, hi⟩
    simp [a, hi]
  have hev : MvPolynomial.eval a p = MvPolynomial.eval b q := by
    conv_lhs => rw [← hren]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, hcomp_eval]
  rw [hev]
  exact hb

end SchwartzZippel

/-! ### Minor Characterization of Matrix Rank -/

section MinorRank

private lemma rank_submatrix_le {m k p q : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin k) K) (r : Fin p → Fin m) (c : Fin q → Fin k) :
    (A.submatrix r c).rank ≤ A.rank := by
  let P : Matrix (Fin p) (Fin m) K := (1 : Matrix (Fin m) (Fin m) K).submatrix r id
  let Q : Matrix (Fin k) (Fin q) K := (1 : Matrix (Fin k) (Fin k) K).submatrix id c
  have hmul : A.submatrix r c = P * A * Q := by
    ext i j
    simp [P, Q, Matrix.mul_apply, Matrix.one_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)

private lemma rank_eq_of_det_ne_zero {t : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin t) (Fin t) K) (hdet : N.det ≠ 0) : N.rank = t := by
  have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  have hbij : Function.Bijective N.mulVecLin := by
    have hinv := Matrix.mul_nonsing_inv N hunit
    have hinv' := Matrix.nonsing_inv_mul N hunit
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨N⁻¹ *ᵥ y, ?_⟩⟩
    · have := congrArg (fun v ↦ N⁻¹ *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, hinv'] using this
    · simp [Matrix.mulVec_mulVec, hinv]
  have hrange : LinearMap.range N.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hbij.2
  rw [Matrix.rank, hrange]
  simp

private lemma det_ne_zero_of_rank_eq {t : ℕ} {K : Type*} [Field K]
    (N : Matrix (Fin t) (Fin t) K) (hr : N.rank = t) : N.det ≠ 0 := by
  have hrange : LinearMap.range N.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    simpa [Matrix.rank] using hr
  have hsurj : Function.Surjective N.mulVecLin := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective N.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hsurj
  intro hdet
  obtain ⟨v, hv0, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (hinj (by simpa [Matrix.mulVecLin_apply] using hNv))

private lemma exists_col_submatrix_rank_eq {m k t : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin k) K) (ht : t ≤ A.rank) :
    ∃ c : Fin t ↪ Fin k, (A.submatrix id c).rank = t := by
  classical
  have hspan : LinearMap.range A.mulVecLin = Submodule.span K (Set.range fun j : Fin k ↦ Aᵀ j) := by
    rw [Matrix.range_mulVecLin]
    rfl
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent K (Set.range fun j : Fin k ↦ Aᵀ j)
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = A.rank := by
    have h1 : Module.finrank K (Submodule.span K (Set.range (Subtype.val : s → Fin m → K))) =
        Fintype.card s := finrank_span_eq_card hli_s
    rw [Subtype.range_val] at h1
    rw [Matrix.rank, hspan, ← hspan_s, h1]
  have hpre : ∀ x : s, ∃ j : Fin k, Aᵀ j = x.1 := fun x ↦ hs_sub x.2
  choose g hg using hpre
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let c : Fin t ↪ Fin k :=
    ⟨fun i ↦ g (e (Fin.castLE (hcard_s ▸ ht) i)), by
      intro i₁ i₂ h
      have := hg_inj h
      have := e.injective this
      exact Fin.castLE_injective _ this⟩
  refine ⟨c, ?_⟩
  have hli_c : LinearIndependent K (fun i : Fin t ↦ Aᵀ (c i)) := by
    have hcomp : (fun i : Fin t ↦ Aᵀ (c i)) =
        (fun x : s ↦ (x : Fin m → K)) ∘ (fun i : Fin t ↦ e (Fin.castLE (hcard_s ▸ ht) i)) := by
      funext i
      exact hg (e (Fin.castLE (hcard_s ▸ ht) i))
    rw [hcomp]
    exact hli_s.comp _ (fun i₁ i₂ h ↦ Fin.castLE_injective _ (e.injective h))
  have hinj : Function.Injective (A.submatrix id c).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hlin : ∑ i : Fin t, v i • Aᵀ (c i) = 0 := by
      ext r
      have hr := congrFun hv r
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hr
    have hzero := (Fintype.linearIndependent_iff.mp hli_c) v hlin
    exact funext hzero
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  simp

/-- Minor characterization of matrix rank: `t ≤ rank A` if and only if `A` has a `t × t` submatrix
with nonzero determinant. -/
theorem le_rank_iff_exists_det_submatrix_ne_zero {m k : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin k) K) (t : ℕ) :
    t ≤ A.rank ↔ ∃ (r : Fin t ↪ Fin m) (c : Fin t ↪ Fin k), (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro ht
    obtain ⟨c, hc⟩ := exists_col_submatrix_rank_eq A ht
    have ht' : t ≤ (A.submatrix id c)ᵀ.rank := by
      rw [Matrix.rank_transpose, hc]
    obtain ⟨r, hr⟩ := exists_col_submatrix_rank_eq (A.submatrix id c)ᵀ ht'
    refine ⟨r, c, ?_⟩
    have hsub : ((A.submatrix id c)ᵀ.submatrix id r)ᵀ = A.submatrix r c := by
      ext i j; rfl
    have hrank : (A.submatrix r c).rank = t := by
      rw [← hsub, Matrix.rank_transpose, hr]
    exact det_ne_zero_of_rank_eq (A.submatrix r c) hrank
  · rintro ⟨r, c, hdet⟩
    calc
      t = (A.submatrix r c).rank := (rank_eq_of_det_ne_zero _ hdet).symm
      _ ≤ A.rank := rank_submatrix_le A r c

/-- Specialization cannot increase matrix rank: for every `a : σ → F`,
`rank(M(a)) ≤ rank_{F(x)}(M(x))`. -/
theorem evalMatrix_rank_le_symbolicRank {m k : ℕ} {σ F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (a : σ → F) :
    (evalMatrix a M).rank ≤ symbolicRank M := by
  let t := (evalMatrix a M).rank
  obtain ⟨r, c, hdet⟩ := (le_rank_iff_exists_det_submatrix_ne_zero (evalMatrix a M) t).mp le_rfl
  rw [symbolicRank_eq, le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨r, c, ?_⟩
  let ι := algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  have hdet_eval : ((evalMatrix a M).submatrix r c).det =
      MvPolynomial.eval a (M.submatrix r c).det := by
    have hmap : (evalMatrix a M).submatrix r c =
        (MvPolynomial.eval a).mapMatrix (M.submatrix r c) := by
      ext i j
      simp [evalMatrix_apply]
    rw [hmap, ← RingHom.map_det]
  have hp_ne : (M.submatrix r c).det ≠ 0 := by
    intro h0
    rw [hdet_eval, h0, map_zero] at hdet
    exact hdet rfl
  have hdet_map : ((M.map ι).submatrix r c).det = ι (M.submatrix r c).det := by
    have hmap : (M.map ι).submatrix r c = ι.mapMatrix (M.submatrix r c) := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det]
  rw [hdet_map]
  intro h0
  exact hp_ne (IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
    (h0.trans (map_zero ι).symm))

end MinorRank

/-! ### Lemma 10 and Proposition 9: Symbolic Rank of Polynomial Matrices and Matrix Spaces -/

section SymbolicRank

/-- Lemma 10 (Rank Upper Bound on Polynomial Matrices): over an infinite field `F`, if
`rank(M(a)) ≤ r` for all `a : σ → F`, then the symbolic rank satisfies `rank_{F(x)}(M(x)) ≤ r`. -/
theorem symbolicRank_le_of_forall_eval_rank_le {m k : ℕ} {σ F : Type*}
    [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) {r : ℕ}
    (h : ∀ a : σ → F, (evalMatrix a M).rank ≤ r) :
    symbolicRank M ≤ r := by
  let t := symbolicRank M
  let ι := algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  obtain ⟨row, col, hdet⟩ :=
    (le_rank_iff_exists_det_submatrix_ne_zero (M.map ι) t).mp (by rw [← symbolicRank_eq])
  have hdet_map : ((M.map ι).submatrix row col).det = ι (M.submatrix row col).det := by
    have hmap : (M.map ι).submatrix row col = ι.mapMatrix (M.submatrix row col) := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det]
  have hp_ne : (M.submatrix row col).det ≠ 0 := by
    intro h0
    rw [hdet_map, h0, map_zero] at hdet
    exact hdet rfl
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hp_ne
  have hdet_eval : ((evalMatrix a M).submatrix row col).det ≠ 0 := by
    have hmap : (evalMatrix a M).submatrix row col =
        (MvPolynomial.eval a).mapMatrix (M.submatrix row col) := by
      ext i j
      simp [evalMatrix_apply]
    rw [hmap, ← RingHom.map_det]
    exact ha
  have ht_le : t ≤ (evalMatrix a M).rank :=
    (le_rank_iff_exists_det_submatrix_ne_zero (evalMatrix a M) t).mpr ⟨row, col, hdet_eval⟩
  exact ht_le.trans (h a)

/-- Over an infinite field `F`, the symbolic rank of `M(x)` equals the maximum rank of its
evaluations `M(a)`. -/
theorem symbolicRank_eq_matrixSetRank_range_eval {m k : ℕ} {σ F : Type*}
    [Field F] [Infinite F]
    (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    symbolicRank M = matrixSetRank (Set.range fun a : σ → F ↦ evalMatrix a M) := by
  refine le_antisymm ?_ ?_
  · refine symbolicRank_le_of_forall_eval_rank_le M fun a ↦ ?_
    exact rank_le_matrixSetRank ⟨a, rfl⟩
  · refine matrixSetRank_le_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact evalMatrix_rank_le_symbolicRank M a

private lemma evalMatrix_linearCombination {m k : ℕ} {ι F : Type*} [Fintype ι] [Field F]
    (B : ι → Matrix (Fin m) (Fin k) F) (a : ι → F) :
    evalMatrix a (∑ i : ι,
      (MvPolynomial.X i : MvPolynomial ι F) • (B i).map (MvPolynomial.C (σ := ι))) =
      ∑ i : ι, a i • B i := by
  ext r c
  simp [evalMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, MvPolynomial.eval_X,
    MvPolynomial.eval_C]

/-- Spanning-family version of Proposition 9: the rank of `span(B)` equals the symbolic rank of
the linear matrix `∑ i, X_i • B_i`. -/
theorem symbolicRank_span_eq_matrixSetRank {m k : ℕ} {ι F : Type*}
    [Fintype ι] [Field F] [Infinite F]
    (B : ι → Matrix (Fin m) (Fin k) F) :
    matrixSetRank (Submodule.span F (Set.range B) : Set (Matrix (Fin m) (Fin k) F)) =
      symbolicRank (∑ i : ι,
        (MvPolynomial.X i : MvPolynomial ι F) • (B i).map (MvPolynomial.C (σ := ι))) := by
  have hrange : (Set.range fun a : ι → F ↦
      evalMatrix a (∑ i : ι,
        (MvPolynomial.X i : MvPolynomial ι F) • (B i).map (MvPolynomial.C (σ := ι)))) =
      (Submodule.span F (Set.range B) : Set (Matrix (Fin m) (Fin k) F)) := by
    ext A
    simp only [Set.mem_range, evalMatrix_linearCombination, SetLike.mem_coe,
      Submodule.mem_span_range_iff_exists_fun]
  rw [← hrange, symbolicRank_eq_matrixSetRank_range_eval]

/-- Proposition 9 (Symbolic Rank of a Matrix Space): for a matrix subspace `ℳ ⊆ Mat_m(F)` over an
infinite field `F` with finite basis `b`, `rank(ℳ) = rank_{F(x)}(∑ i, x_i M_i)`. -/
theorem symbolicRank_basis_eq_matrixSetRank {m : ℕ} {ι F : Type*}
    [Fintype ι] [Field F] [Infinite F]
    (ℳ : Submodule F (Matrix (Fin m) (Fin m) F)) (b : Module.Basis ι F ℳ) :
    matrixSetRank (ℳ : Set (Matrix (Fin m) (Fin m) F)) =
      symbolicRank (∑ i : ι,
        (MvPolynomial.X i : MvPolynomial ι F) •
          (b i : Matrix (Fin m) (Fin m) F).map (MvPolynomial.C (σ := ι))) := by
  have hspan : (Submodule.span F (Set.range fun i : ι ↦ (b i : Matrix (Fin m) (Fin m) F)) :
      Set (Matrix (Fin m) (Fin m) F)) = (ℳ : Set (Matrix (Fin m) (Fin m) F)) := by
    ext A
    simp only [SetLike.mem_coe]
    constructor
    · intro hA
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2) hA
    · intro hA
      have hcomb : ∑ i : ι, b.repr ⟨A, hA⟩ i • (b i : Matrix (Fin m) (Fin m) F) = A := by
        have h1 := congrArg ℳ.subtype (b.sum_repr ⟨A, hA⟩)
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using h1
      rw [← hcomb]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hspan]
  exact symbolicRank_span_eq_matrixSetRank (fun i : ι ↦ (b i : Matrix (Fin m) (Fin m) F))

end SymbolicRank

/-! ### Proposition 11: Rank of `span(U ⊗ V)` -/

section OuterProdSpan

private lemma range_mulVecLin_le_of_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    LinearMap.range A.mulVecLin ≤ U := by
  rw [outerProdSpan_eq] at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨u, hu, v, _, rfl⟩ _ ⟨x, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVecLin x = (v ⬝ᵥ x) • u := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
        mul_left_comm, mul_comm]
    rw [hmul]
    exact U.smul_mem _ hu
  · rintro _ ⟨x, rfl⟩
    simp
  · rintro B C _ _ hB hC _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact U.add_mem (hB ⟨x, rfl⟩) (hC ⟨x, rfl⟩)
  · rintro c B _ hB _ ⟨x, rfl⟩
    have hsmul : (c • B).mulVecLin x = c • B.mulVecLin x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hsmul]
    exact U.smul_mem c (hB ⟨x, rfl⟩)

private lemma transpose_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    Aᵀ ∈ outerProdSpan V U := by
  rw [outerProdSpan_eq] at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    have htr : (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [htr]
    exact vecMulVec_mem_outerProdSpan hv hu
  · simp
  · intro B C _ _ hB hC
    rw [Matrix.transpose_add]
    exact (outerProdSpan V U).add_mem hB hC
  · intro c B _ hB
    rw [Matrix.transpose_smul]
    exact (outerProdSpan V U).smul_mem c hB

/-- Upper bound half of Proposition 11: `rank(span(U ⊗ V)) ≤ min(dim U, dim V)`. -/
theorem matrixSetRank_outerProdSpan_le {m k : ℕ} {F : Type*} [Field F]
    (U : Submodule F (Fin m → F)) (V : Submodule F (Fin k → F)) :
    matrixSetRank (outerProdSpan U V : Set (Matrix (Fin m) (Fin k) F)) ≤
      min (Module.finrank F U) (Module.finrank F V) := by
  refine matrixSetRank_le_iff.mpr fun A hA ↦ le_min ?_ ?_
  · exact Submodule.finrank_mono (range_mulVecLin_le_of_mem_outerProdSpan hA)
  · rw [← Matrix.rank_transpose]
    exact Submodule.finrank_mono
      (range_mulVecLin_le_of_mem_outerProdSpan (transpose_mem_outerProdSpan hA))

/-- Proposition 11: the rank of the matrix space `span(U ⊗ V)` equals `min(dim U, dim V)`. -/
theorem matrixSetRank_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    (U : Submodule F (Fin m → F)) (V : Submodule F (Fin k → F)) :
    matrixSetRank (outerProdSpan U V : Set (Matrix (Fin m) (Fin k) F)) =
      min (Module.finrank F U) (Module.finrank F V) := by
  refine le_antisymm (matrixSetRank_outerProdSpan_le U V) ?_
  set t := min (Module.finrank F U) (Module.finrank F V)
  let bU := Module.finBasis F U
  let bV := Module.finBasis F V
  let u : Fin t → Fin m → F := fun i ↦ (bU (Fin.castLE (min_le_left _ _) i) : Fin m → F)
  let v : Fin t → Fin k → F := fun i ↦ (bV (Fin.castLE (min_le_right _ _) i) : Fin k → F)
  have hu_mem : ∀ i : Fin t, u i ∈ U := fun i ↦ (bU _).2
  have hv_mem : ∀ i : Fin t, v i ∈ V := fun i ↦ (bV _).2
  have hu_li : LinearIndependent F u :=
    (bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)).comp
      (Fin.castLE (min_le_left _ _)) (Fin.castLE_injective _)
  have hv_li : LinearIndependent F v :=
    (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)).comp
      (Fin.castLE (min_le_right _ _)) (Fin.castLE_injective _)
  let Mv : Matrix (Fin t) (Fin k) F := Matrix.of v
  have hMvT_inj : Function.Injective Mvᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlin : ∑ i : Fin t, c i • v i = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Mv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
    exact funext ((Fintype.linearIndependent_iff.mp hv_li) c hlin)
  have hMv_rank : Mv.rank = t := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hMvT_inj]
    simp
  have hMv_surj : Function.Surjective Mv.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    simpa [Matrix.rank] using hMv_rank
  have hdual : ∀ j : Fin t, ∃ w : Fin k → F, Mv *ᵥ w = Pi.single j 1 := fun j ↦
    hMv_surj (Pi.single j 1)
  choose w hw using hdual
  let A : Matrix (Fin m) (Fin k) F := ∑ i : Fin t, Matrix.vecMulVec (u i) (v i)
  have hA_mem : A ∈ outerProdSpan U V :=
    (outerProdSpan U V).sum_mem fun i _ ↦ vecMulVec_mem_outerProdSpan (hu_mem i) (hv_mem i)
  have hAw : ∀ j : Fin t, A *ᵥ w j = u j := by
    intro j
    ext r
    have hdot : ∀ i : Fin t, v i ⬝ᵥ w j = (Pi.single j (1 : F) : Fin t → F) i := fun i ↦ by
      simpa [Mv, Matrix.mulVec] using congrFun (hw j) i
    calc
      (A *ᵥ w j) r = ∑ i : Fin t, (Matrix.vecMulVec (u i) (v i) *ᵥ w j) r := by
        simp [A, Matrix.sum_mulVec]
      _ = ∑ i : Fin t, u i r * (v i ⬝ᵥ w j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Fin t, u i r * (Pi.single j (1 : F) : Fin t → F) i := by
        simp_rw [hdot]
      _ = u j r := by
        classical
        simp [Pi.single_apply]
  have hspan_le : Submodule.span F (Set.range u) ≤ LinearMap.range A.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨w j, hAw j⟩
  calc
    t = Fintype.card (Fin t) := by simp
    _ = Module.finrank F (Submodule.span F (Set.range u)) := (finrank_span_eq_card hu_li).symm
    _ ≤ A.rank := Submodule.finrank_mono hspan_le
    _ ≤ matrixSetRank (outerProdSpan U V : Set (Matrix (Fin m) (Fin k) F)) :=
      rank_le_matrixSetRank hA_mem

end OuterProdSpan

end Papers.lipics_itcs_2018_1
