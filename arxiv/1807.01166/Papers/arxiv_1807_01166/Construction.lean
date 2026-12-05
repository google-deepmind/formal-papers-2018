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
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Explicit $\epsilon$-MSR Code Construction and Single-Node Repair Analysis

Formalization of the Rawat–Tamo–Guruswami–Efremenko (RTGE) block-diagonal parity-check
framework instantiated with the Ye–Barg $t$-optimal MSR inner code and an outer linear code
`C_out : TauCeti.LinearCode K (Fin N)` (`|K| = q ≤ n`), together with its MDS property,
compulsory helper characterization, polynomial-interpolation single-node repair scheme, and
$(\mathcal{T}, \mathcal{T}')$-repair guarantees.

## Main declarations

* `Papers.arxiv_1807_01166.rtgeParityCheck` and `Papers.arxiv_1807_01166.rtgeCode`: the
  block-diagonal Vandermonde parity-check matrix and resulting linear array code.
* `Papers.arxiv_1807_01166.exists_rtgeScalars`: existence of nonzero scalars `sigma` and
  `lam` with injective products `(a, i, u) ↦ sigma a * lam i u` over fields of size
  `|F| > |C_out| * (n * s)^2 + 1`.
* `Papers.arxiv_1807_01166.isMDSArrayCode_rtgeCode`: proof that `rtgeCode` is an
  `(M, M - r)` MDS array code.
* `Papers.arxiv_1807_01166.compulsoryHelperSet` and
  `Papers.arxiv_1807_01166.ncard_compulsoryHelperSet`: compulsory helper set for repairing a
  failed node and its exact cardinality via translation.
* `Papers.arxiv_1807_01166.singleNodeRepair_rtgeCode`: linear single-node exact repair from
  any `T = M - n + t` helpers containing `compulsoryHelperSet C_out a₁` with per-helper download
  `matchCount a₁.1 a.1.1 * s ^ n + (N - matchCount a₁.1 a.1.1) * s ^ (n - 1)`.
* `Papers.arxiv_1807_01166.balancedTTPrimeRepair_rtgeCode`,
  `Papers.arxiv_1807_01166.hasBalancedTTPrimeRepair_rtgeCode`, and
  `Papers.arxiv_1807_01166.hasTTPrimeRepair_rtgeCode`: load-balanced and general
  $(\mathcal{T}, \mathcal{T}')$-repair properties under minimum distance
  `δ ≥ 1 - ε / (r - 1)`.

## Source correspondence

* `prelims.tex` (`arXiv:1807.01166v1`):
  * `\label{Construction:main}`: `rtgeParityCheck`, `rtgeCode`.
* `tau-optimal-repair.tex` (`arXiv:1807.01166v1`):
  * `\label{d-opt-ag}`: `rtgeParityCheck`, `rtgeCode`, `exists_rtgeScalars`.
  * `\label{Claim:single-node-repair}`: `singleNodeRepair_rtgeCode`.
  * `\label{Lemma:dmain1}`: `balancedTTPrimeRepair_rtgeCode`,
    `hasBalancedTTPrimeRepair_rtgeCode`, `hasTTPrimeRepair_rtgeCode`.
* `section3_appendix.tex` (`arXiv:1807.01166v1`):
  * `\label{Lemma:d11}`, `\label{LemmaRef:d11}`: `isMDSArrayCode_rtgeCode`.
  * `\label{LemmaRef:PI1}`: `singleNodeRepair_rtgeCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1807_01166

open TauCeti
open scoped Matrix Polynomial

section Construction

/-- Block-diagonal parity-check matrix of the RTGE construction instantiated with the Ye–Barg
inner code. Rows are indexed by
`Fin r × (Fin N × (Fin n → Fin s))` and columns by `C_out × (Fin N × (Fin n → Fin s))`. -/
@[expose] def rtgeParityCheck {K F : Type*} [Semiring K] [Semiring F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F) (r : ℕ) :
    Matrix (Fin r × Fin N × (Fin n → Fin s)) (C_out × Fin N × (Fin n → Fin s)) F :=
  fun row col ↦
    if row.2 = col.2 then
      (sigma col.1 * lam (emb (col.1.1 row.2.1)) (row.2.2 (emb (col.1.1 row.2.1)))) ^ row.1.1
    else 0

/-- Defining formula for `rtgeParityCheck`. -/
theorem rtgeParityCheck_def {K F : Type*} [Semiring K] [Semiring F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F) (r : ℕ) :
    rtgeParityCheck emb lam sigma r =
      fun row col ↦
        if row.2 = col.2 then
          (sigma col.1 * lam (emb (col.1.1 row.2.1)) (row.2.2 (emb (col.1.1 row.2.1)))) ^ row.1.1
        else 0 :=
  rfl

/-- Entry evaluation of `rtgeParityCheck`. -/
@[simp, grind =]
theorem rtgeParityCheck_apply {K F : Type*} [Semiring K] [Semiring F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F) (r : ℕ)
    (row : Fin r × Fin N × (Fin n → Fin s)) (col : C_out × Fin N × (Fin n → Fin s)) :
    rtgeParityCheck emb lam sigma r row col =
      if row.2 = col.2 then
        (sigma col.1 * lam (emb (col.1.1 row.2.1)) (row.2.2 (emb (col.1.1 row.2.1)))) ^ row.1.1
      else 0 :=
  rfl

/-- The `(M, M - r)` linear array code of subpacketization `N * s ^ n` over `F` defined by
`rtgeParityCheck emb lam sigma r`. -/
@[expose] def rtgeCode {K F : Type*} [Semiring K] [Field F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F) (r : ℕ) :
    LinearArrayCode F C_out (Fin N × (Fin n → Fin s)) :=
  arrayCheckedBy (rtgeParityCheck emb lam sigma r)

/-- Defining formula for `rtgeCode`. -/
theorem rtgeCode_def {K F : Type*} [Semiring K] [Field F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F) (r : ℕ) :
    rtgeCode emb lam sigma r = arrayCheckedBy (rtgeParityCheck emb lam sigma r) :=
  rfl

/-- Membership characterization for `rtgeCode`. -/
@[simp, grind =]
theorem mem_rtgeCode_iff {K F : Type*} [Semiring K] [Field F]
    {N n s : ℕ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    {emb : K ↪ Fin n} {lam : Fin n → Fin s → F} {sigma : C_out → F} {r : ℕ}
    {c : C_out → (Fin N × (Fin n → Fin s) → F)} :
    c ∈ rtgeCode emb lam sigma r ↔
      rtgeParityCheck emb lam sigma r *ᵥ
        arrayFlattenLinearEquiv F C_out (Fin N × (Fin n → Fin s)) c = 0 :=
  mem_arrayCheckedBy_iff

private lemma card_rtgeSubpacket (N n s : ℕ) :
    Fintype.card (Fin N × (Fin n → Fin s)) = N * s ^ n := by
  simp [Fintype.card_prod, Fintype.card_pi]

/-- Existence of nonzero scalars `sigma : C_out → F` and `lam : Fin n → Fin s → F` such that
`(a, i, u) ↦ sigma a * lam i u` is injective whenever `|F| > |C_out| * (n * s)^2 + 1`. -/
theorem exists_rtgeScalars {K F : Type*} [Field K] [Field F] [Fintype F]
    {N n s : ℕ} (C_out : LinearCode K (Fin N)) [Fintype C_out]
    (hF : Fintype.card C_out * (n * s) ^ 2 + 1 < Fintype.card F) (hns : 0 < n * s) :
    ∃ (lam : Fin n → Fin s → F) (sigma : C_out → F),
      (∀ a, sigma a ≠ 0) ∧
      Function.Injective (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2) := by
  classical
  have hM_pos : 0 < Fintype.card C_out := Fintype.card_pos_iff.mpr ⟨⟨0, C_out.zero_mem⟩⟩
  have hns_le : Fintype.card (Fin n × Fin s) ≤ Fintype.card (Finset.univ.erase (0 : F)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h1 : n * s ≤ 1 * (n * s) ^ 2 := by nlinarith
    have h2 : 1 * (n * s) ^ 2 ≤ Fintype.card C_out * (n * s) ^ 2 :=
      Nat.mul_le_mul_right _ hM_pos
    omega
  obtain ⟨eLam⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n × Fin s) (β := Finset.univ.erase (0 : F)) hns_le
  let lam : Fin n → Fin s → F := fun i u ↦ (eLam (i, u)).1
  have hlam_ne : ∀ i u, lam i u ≠ 0 := fun i u ↦ (Finset.mem_erase.mp (eLam (i, u)).2).1
  have hlam_inj : ∀ {i₁ u₁ i₂ u₂}, lam i₁ u₁ = lam i₂ u₂ → i₁ = i₂ ∧ u₁ = u₂ := by
    intro i₁ u₁ i₂ u₂ heq
    have hsub : eLam (i₁, u₁) = eLam (i₂, u₂) := Subtype.ext heq
    exact Prod.mk.inj (eLam.injective hsub)
  let M := Fintype.card C_out
  have hrec : ∀ m ≤ M, ∃ τ : Fin m → F,
      (∀ j, τ j ≠ 0) ∧
      Function.Injective (fun p : Fin m × Fin n × Fin s ↦ τ p.1 * lam p.2.1 p.2.2) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun p ↦ Fin.elim0 p.1⟩
    | succ m ih =>
      intro hm
      obtain ⟨τ₀, hτ₀_ne, hτ₀_inj⟩ := ih (Nat.le_of_succ_le hm)
      let bad : Finset F :=
        insert 0 ((Finset.univ : Finset (Fin m × (Fin n × Fin s) × (Fin n × Fin s))).image
          fun t ↦ τ₀ t.1 * lam t.2.1.1 t.2.1.2 * (lam t.2.2.1 t.2.2.2)⁻¹)
      have hbad_lt : bad.card < (Finset.univ : Finset F).card := by
        have h1 : bad.card ≤ (Finset.univ :
            Finset (Fin m × (Fin n × Fin s) × (Fin n × Fin s))).card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        have h2 : (Finset.univ :
            Finset (Fin m × (Fin n × Fin s) × (Fin n × Fin s))).card = m * (n * s) ^ 2 := by
          simp [Fintype.card_prod, sq, mul_assoc]
        have h3 : m * (n * s) ^ 2 ≤ Fintype.card C_out * (n * s) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Finset.card_univ]
        omega
      obtain ⟨x, _, hx_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      have hx_ne : x ≠ 0 := fun h0 ↦ hx_not_bad (h0 ▸ Finset.mem_insert_self _ _)
      have hx_avoid : ∀ (j : Fin m) (p₁ p₂ : Fin n × Fin s),
          x * lam p₂.1 p₂.2 ≠ τ₀ j * lam p₁.1 p₁.2 := by
        intro j p₁ p₂ heq
        apply hx_not_bad
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j, p₁, p₂), Finset.mem_univ _, ?_⟩)
        have hlp : lam p₂.1 p₂.2 ≠ 0 := hlam_ne p₂.1 p₂.2
        calc
          τ₀ j * lam p₁.1 p₁.2 * (lam p₂.1 p₂.2)⁻¹
              = x * lam p₂.1 p₂.2 * (lam p₂.1 p₂.2)⁻¹ := by rw [heq]
          _ = x := mul_inv_cancel_right₀ hlp x
      let τ : Fin (m + 1) → F := Fin.snoc τ₀ x
      refine ⟨τ, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [τ] using hx_ne
        · intro i
          simpa [τ] using hτ₀_ne i
      · rintro ⟨j₁, i₁, u₁⟩ ⟨j₂, i₂, u₂⟩ heq
        dsimp only [τ] at heq
        revert heq
        refine Fin.lastCases ?_ ?_ j₁
        · refine Fin.lastCases ?_ ?_ j₂
          · intro heq
            simp only [Fin.snoc_last] at heq
            obtain ⟨hi, hu⟩ := hlam_inj (mul_left_cancel₀ hx_ne heq)
            subst hi; subst hu; rfl
          · intro k₂ heq
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact False.elim (hx_avoid k₂ (i₂, u₂) (i₁, u₁) heq)
        · intro k₁
          refine Fin.lastCases ?_ ?_ j₂
          · intro heq
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact False.elim (hx_avoid k₁ (i₁, u₁) (i₂, u₂) heq.symm)
          · intro k₂ heq
            simp only [Fin.snoc_castSucc] at heq
            have hp := hτ₀_inj (a₁ := (k₁, i₁, u₁)) (a₂ := (k₂, i₂, u₂)) heq
            have hk : k₁ = k₂ := (Prod.mk.inj hp).1
            obtain ⟨hi, hu⟩ := Prod.mk.inj (Prod.mk.inj hp).2
            subst hk; subst hi; subst hu; rfl
  obtain ⟨τ, hτ_ne, hτ_inj⟩ := hrec M le_rfl
  let eC : C_out ≃ Fin M := Fintype.equivFin C_out
  refine ⟨lam, fun a ↦ τ (eC a), fun a ↦ hτ_ne (eC a), ?_⟩
  rintro ⟨a₁, i₁, u₁⟩ ⟨a₂, i₂, u₂⟩ heq
  have hp := hτ_inj (a₁ := (eC a₁, i₁, u₁)) (a₂ := (eC a₂, i₂, u₂)) heq
  have ha : a₁ = a₂ := eC.injective (Prod.mk.inj hp).1
  obtain ⟨hi, hu⟩ := Prod.mk.inj (Prod.mk.inj hp).2
  subst ha; subst hi; subst hu; rfl

private lemma isUnit_det_vandermonde_transpose {F : Type*} [Field F] {m : ℕ}
    (v : Fin m → F) (hv : Function.Injective v) :
    IsUnit (Matrix.vandermonde v)ᵀ.det := by
  rw [Matrix.det_transpose]
  exact Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hv)

private lemma isUnit_det_vandermonde_transpose_mul_diagonal {F : Type*} [Field F] {m : ℕ}
    (v d : Fin m → F) (hv : Function.Injective v) (hd : ∀ j, d j ≠ 0) :
    IsUnit ((Matrix.vandermonde v)ᵀ * Matrix.diagonal d).det := by
  rw [Matrix.det_mul, Matrix.det_diagonal]
  exact (isUnit_det_vandermonde_transpose v hv).mul
    (Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j))

/-- `rtgeCode emb lam sigma r` is an `(M, M - r)` MDS array code whenever `r < M` and
`(a, i, u) ↦ sigma a * lam i u` is injective. -/
theorem isMDSArrayCode_rtgeCode {K F : Type*} [Field K] [Field F]
    {N n s r : ℕ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (hr : r < Fintype.card C_out)
    (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2)) :
    IsMDSArrayCode (rtgeCode emb lam sigma r) (Fintype.card C_out - r) := by
  have hk : Fintype.card C_out - r ≤ Fintype.card C_out := Nat.sub_le _ _
  have hρ : Fintype.card (Fin r × (Fin N × (Fin n → Fin s))) =
      (Fintype.card C_out - (Fintype.card C_out - r)) *
        Fintype.card (Fin N × (Fin n → Fin s)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    congr 1
    omega
  rw [rtgeCode_def, isMDSArrayCode_arrayCheckedBy_iff _ _ hk hρ]
  intro Fset hFset
  have hFcard : Fintype.card Fset = r := by
    rw [Fintype.card_coe]
    omega
  let eF : Fin r ≃ Fset := (Fintype.equivFinOfCardEq hFcard).symm
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext ⟨e, u⟩
  let v : Fin r → F := fun m ↦
    sigma (eF m).1 * lam (emb ((eF m).1.1 u.1)) (u.2 (emb ((eF m).1.1 u.1)))
  have hv_inj : Function.Injective v := by
    intro m₁ m₂ heq
    have hp := hinj
      (a₁ := ((eF m₁).1, emb ((eF m₁).1.1 u.1), u.2 (emb ((eF m₁).1.1 u.1))))
      (a₂ := ((eF m₂).1, emb ((eF m₂).1.1 u.1), u.2 (emb ((eF m₂).1.1 u.1)))) heq
    have he1 : (eF m₁).1 = (eF m₂).1 := (Prod.mk.inj hp).1
    exact eF.injective (Subtype.ext he1)
  let y : Fin r → F := fun m ↦ x (eF m, u)
  have hvy : (Matrix.vandermonde v)ᵀ *ᵥ y = 0 := by
    ext j
    have hrow := congrFun hx (j, u)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, rtgeParityCheck_apply, Pi.zero_apply] at hrow ⊢
    rw [Fintype.sum_prod_type] at hrow
    have hsum_u : ∑ e' : Fset, ∑ u' : Fin N × (Fin n → Fin s),
        (if u = u' then
          (sigma e'.1 * lam (emb (e'.1.1 u.1)) (u.2 (emb (e'.1.1 u.1)))) ^ (j : ℕ)
        else 0) * x (e', u') =
        ∑ e' : Fset,
          (sigma e'.1 * lam (emb (e'.1.1 u.1)) (u.2 (emb (e'.1.1 u.1)))) ^ (j : ℕ) *
            x (e', u) := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'
        simp [Ne.symm hu']
      · intro hu
        exact False.elim (hu (Finset.mem_univ u))
    rw [hsum_u, ← eF.sum_comp] at hrow
    simpa [Matrix.vandermonde_apply, v, y] using hrow
  have hy0 : y = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (isUnit_det_vandermonde_transpose v hv_inj).ne_zero hvy
  have hxe : y (eF.symm e) = 0 := congrFun hy0 (eF.symm e)
  simpa [y] using hxe

/-- The compulsory helper set for repairing failed node `a₁ : C_out`: all other outer codewords
`a ≠ a₁` that agree with `a₁` in at least one coordinate `idx : Fin N`. -/
@[expose] def compulsoryHelperSet {K : Type*} [Semiring K] {N : ℕ}
    (C_out : LinearCode K (Fin N)) (a₁ : C_out) : Set C_out :=
  {a : C_out | a ≠ a₁ ∧ ∃ idx : Fin N, a.1 idx = a₁.1 idx}

/-- Defining membership formula for `compulsoryHelperSet`. -/
theorem compulsoryHelperSet_def {K : Type*} [Semiring K] {N : ℕ}
    (C_out : LinearCode K (Fin N)) (a₁ : C_out) :
    compulsoryHelperSet C_out a₁ =
      {a : C_out | a ≠ a₁ ∧ ∃ idx : Fin N, a.1 idx = a₁.1 idx} :=
  rfl

/-- Membership characterization for `compulsoryHelperSet`. -/
@[simp, grind =]
theorem mem_compulsoryHelperSet {K : Type*} [Semiring K] {N : ℕ}
    {C_out : LinearCode K (Fin N)} {a₁ a : C_out} :
    a ∈ compulsoryHelperSet C_out a₁ ↔ a ≠ a₁ ∧ ∃ idx : Fin N, a.1 idx = a₁.1 idx :=
  Iff.rfl

private lemma card_filter_add_card_filter_not {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun a ↦ ¬ p a) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : s.filter p ∪ s.filter (fun a ↦ ¬ p a) = s := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Exact cardinality of `compulsoryHelperSet C_out a₁` via translation `a ↦ a - a₁`:
`M - |{a ∈ C_out | wt(a) = N}| - 1` when `1 ≤ N`. -/
theorem ncard_compulsoryHelperSet {K : Type*} [Field K] [DecidableEq K]
    {N : ℕ} (C_out : LinearCode K (Fin N)) [Fintype C_out]
    (hN : 1 ≤ N) (a₁ : C_out) :
    (compulsoryHelperSet C_out a₁).ncard =
      Fintype.card C_out -
        (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card - 1 := by
  classical
  let Scomp := Finset.univ.filter fun a : C_out ↦ a ≠ a₁ ∧ ∃ idx : Fin N, a.1 idx = a₁.1 idx
  have hnc : (compulsoryHelperSet C_out a₁).ncard = Scomp.card := by
    have heq : compulsoryHelperSet C_out a₁ = (Scomp : Set C_out) := by
      ext a
      simp [Scomp]
    rw [heq, Set.ncard_coe_finset]
  let Szero := Finset.univ.filter fun b : C_out ↦ b ≠ 0 ∧ ∃ idx : Fin N, b.1 idx = 0
  have hbij : Scomp.card = Szero.card := by
    refine Finset.card_bij (fun a _ ↦ a - a₁) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨_, hne, idx, hidx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hne, idx, ?_⟩
      change a.1 idx - a₁.1 idx = 0
      simp [hidx]
    · intro a _ b _ hab
      exact sub_left_injective hab
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hne, idx, hidx⟩
      refine ⟨b + a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, idx, ?_⟩,
        add_sub_cancel_right b a₁⟩
      · intro heq
        apply hne
        calc
          b = (b + a₁) - a₁ := (add_sub_cancel_right b a₁).symm
          _ = a₁ - a₁ := by rw [heq]
          _ = 0 := sub_self a₁
      · change b.1 idx + a₁.1 idx = a₁.1 idx
        rw [hidx, zero_add]
  let SnotFull := Finset.univ.filter fun b : C_out ↦ ¬ hammingNorm b.1 = N
  have hSzero_eq : Szero = SnotFull.erase 0 := by
    ext b
    simp only [Szero, SnotFull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have hfull : hammingNorm b.1 = N ↔ ∀ idx : Fin N, b.1 idx ≠ 0 := by
      rw [hammingNorm]
      refine ⟨fun hcard idx ↦ ?_, fun hall ↦ ?_⟩
      · have huniv : (Finset.univ.filter fun i : Fin N ↦ b.1 i ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        have hmem : idx ∈ Finset.univ.filter fun i : Fin N ↦ b.1 i ≠ 0 := by
          rw [huniv]
          exact Finset.mem_univ idx
        exact (Finset.mem_filter.mp hmem).2
      · have huniv : (Finset.univ.filter fun i : Fin N ↦ b.1 i ≠ 0) = Finset.univ :=
          Finset.filter_eq_self.mpr fun i _ ↦ hall i
        simp [huniv]
    constructor
    · rintro ⟨hb0, idx, hidx⟩
      refine ⟨hb0, fun hN_eq ↦ hfull.mp hN_eq idx hidx⟩
    · rintro ⟨hb0, hnot⟩
      refine ⟨hb0, ?_⟩
      by_contra hall
      push Not at hall
      exact hnot (hfull.mpr hall)
  have h0_mem : (0 : C_out) ∈ SnotFull := by
    simp only [SnotFull, Finset.mem_filter, Finset.mem_univ, true_and, ZeroMemClass.coe_zero,
      hammingNorm_zero]
    omega
  have hcompl : SnotFull.card +
      (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card = Fintype.card C_out := by
    have hsum := card_filter_add_card_filter_not
      (Finset.univ : Finset C_out) (fun a : C_out ↦ hammingNorm a.1 = N)
    simpa [SnotFull, add_comm] using hsum
  rw [hnc, hbij, hSzero_eq, Finset.card_erase_of_mem h0_mem]
  omega

/-- Number of coordinate positions `idx : Fin N` where `x idx = y idx`. -/
@[expose] def matchCount {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) : ℕ :=
  (Finset.univ.filter fun idx : Fin N ↦ x idx = y idx).card

/-- Defining formula for `matchCount`. -/
theorem matchCount_def {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) :
    matchCount x y = (Finset.univ.filter fun idx : Fin N ↦ x idx = y idx).card :=
  rfl

/-- Evaluation equation for `matchCount`. -/
@[simp, grind =]
theorem matchCount_apply {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) :
    matchCount x y = (Finset.univ.filter fun idx : Fin N ↦ x idx = y idx).card :=
  rfl

private lemma matchCount_le {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) :
    matchCount x y ≤ N := by
  simpa [matchCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin N)) fun idx : Fin N ↦ x idx = y idx)

private lemma matchCount_add_hammingDist {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) :
    matchCount x y + hammingDist x y = N := by
  simpa [matchCount, hammingDist] using
    (card_filter_add_card_filter_not (Finset.univ : Finset (Fin N)) fun idx : Fin N ↦ x idx = y idx)

private abbrev SubpacketSlice (n s : ℕ) (hs : 0 < s) (i₀ : Fin n) :=
  {u : Fin n → Fin s // u i₀ = ⟨0, hs⟩}

private def subpacketSliceEquiv {n s : ℕ} (hs : 0 < s) (i₀ : Fin n) :
    SubpacketSlice n s hs i₀ × Fin s ≃ (Fin n → Fin s) where
  toFun p := Function.update p.1.1 i₀ p.2
  invFun u := (⟨Function.update u i₀ ⟨0, hs⟩, Function.update_self i₀ ⟨0, hs⟩ u⟩, u i₀)
  left_inv p := by
    ext i
    · dsimp only
      by_cases hi : i = i₀
      · subst hi; simp [p.1.2]
      · simp [hi]
    · simp
  right_inv u := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]

private lemma card_subpacketSlice {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (i₀ : Fin n) :
    Fintype.card (SubpacketSlice n s hs i₀) = s ^ (n - 1) := by
  have hprod : Fintype.card (SubpacketSlice n s hs i₀) * s = s ^ n := by
    simpa [Fintype.card_prod, Fintype.card_pi] using
      Fintype.card_congr (subpacketSliceEquiv hs i₀)
  have hpow : s ^ n = s ^ (n - 1) * s := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow] at hprod
  exact Nat.eq_of_mul_eq_mul_right hs hprod

private abbrev HelperSlot {K : Type*} {N n s : ℕ} (hs : 0 < s)
    (emb : K ↪ Fin n) (x y : Fin N → K) :=
  ({idx : Fin N // x idx = y idx} × (Fin n → Fin s)) ⊕
    (Σ idx : {idx : Fin N // x idx ≠ y idx}, SubpacketSlice n s hs (emb (x idx.1)))

private lemma card_helperSlot {K : Type*} [DecidableEq K] {N n s : ℕ}
    (hn : 1 ≤ n) (hs : 0 < s) (emb : K ↪ Fin n) (x y : Fin N → K) :
    Fintype.card (HelperSlot hs emb x y) =
      matchCount x y * s ^ n + (N - matchCount x y) * s ^ (n - 1) := by
  have h1 : Fintype.card {idx : Fin N // x idx = y idx} = matchCount x y := by
    rw [Fintype.card_subtype, matchCount]
  have h2 : Fintype.card {idx : Fin N // x idx ≠ y idx} = N - matchCount x y := by
    rw [Fintype.card_subtype]
    have hsum := card_filter_add_card_filter_not
      (Finset.univ : Finset (Fin N)) (fun idx : Fin N ↦ x idx = y idx)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    rw [matchCount] at *
    simp only [ne_eq] at *
    omega
  simp only [HelperSlot, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    card_subpacketSlice hn hs, Fintype.card_pi, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, Finset.prod_const, smul_eq_mul, h1, h2]

private def helperSlotLinearMap {K F : Type*} [Semiring F]
    {N n s : ℕ} (hs : 0 < s) (emb : K ↪ Fin n) (x y : Fin N → K) :
    (Fin N × (Fin n → Fin s) → F) →ₗ[F] (HelperSlot hs emb x y → F) where
  toFun v slot := match slot with
    | Sum.inl (idx, u) => v (idx.1, u)
    | Sum.inr ⟨idx, b⟩ => ∑ κ : Fin s, v (idx.1, Function.update b.1 (emb (x idx.1)) κ)
  map_add' v w := by
    ext slot
    rcases slot with ⟨idx, u⟩ | ⟨idx, b⟩
    · rfl
    · simp [Finset.sum_add_distrib]
  map_smul' c v := by
    ext slot
    rcases slot with ⟨idx, u⟩ | ⟨idx, b⟩
    · rfl
    · simp [Finset.mul_sum]

private noncomputable def rtgePoly0 {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (a₁ : C_out) (idx : Fin N) : F[X] :=
  ∏ u : Fin s, (Polynomial.X - Polynomial.C (sigma a₁ * lam (emb (a₁.1 idx)) u))

private lemma rtgePoly0_natDegree {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (a₁ : C_out) (idx : Fin N) :
    (rtgePoly0 emb lam sigma a₁ idx).natDegree = s := by
  dsimp only [rtgePoly0]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private noncomputable def rtgePolyM {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (a₁ : C_out) (idx : Fin N) (m : ℕ) : F[X] :=
  Polynomial.X ^ m * rtgePoly0 emb lam sigma a₁ idx

private lemma rtgePolyM_natDegree_lt {K F : Type*} [Semiring K] [Field F] {N n s r : ℕ}
    {C_out : LinearCode K (Fin N)} (emb : K ↪ Fin n) (lam : Fin n → Fin s → F)
    (sigma : C_out → F) (a₁ : C_out) (idx : Fin N) {m : ℕ} (hm : m < r - s) (hsr : s ≤ r) :
    (rtgePolyM emb lam sigma a₁ idx m).natDegree < r := by
  have hle : (rtgePolyM emb lam sigma a₁ idx m).natDegree ≤
      (Polynomial.X ^ m : F[X]).natDegree + (rtgePoly0 emb lam sigma a₁ idx).natDegree :=
    Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_X_pow, rtgePoly0_natDegree] at hle
  omega

private lemma rtgePolyM_eval_root {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)} (emb : K ↪ Fin n) (lam : Fin n → Fin s → F)
    (sigma : C_out → F) (a₁ : C_out) (idx : Fin N) (m : ℕ) (κ : Fin s) :
    (rtgePolyM emb lam sigma a₁ idx m).eval (sigma a₁ * lam (emb (a₁.1 idx)) κ) = 0 := by
  simp only [rtgePolyM, rtgePoly0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
  have hzero : (∏ u : Fin s,
      (sigma a₁ * lam (emb (a₁.1 idx)) κ - sigma a₁ * lam (emb (a₁.1 idx)) u)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ κ) (sub_self _)
  rw [hzero, mul_zero]

private noncomputable def rtgeMatV {K F : Type*} [Semiring K] [Field F] {N n s m : ℕ}
    {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (a₁ : C_out) (idx : Fin N) (u : Fin n → Fin s) (g : Fin m → C_out) :
    Matrix (Fin m) (Fin m) F :=
  (Matrix.vandermonde fun l : Fin m ↦
      sigma (g l) * lam (emb ((g l).1 idx)) (u (emb ((g l).1 idx))))ᵀ *
    Matrix.diagonal fun l : Fin m ↦
      (rtgePoly0 emb lam sigma a₁ idx).eval
        (sigma (g l) * lam (emb ((g l).1 idx)) (u (emb ((g l).1 idx))))

private lemma isUnit_det_rtgeMatV {K F : Type*} [Semiring K] [Field F] {N n s m : ℕ}
    {C_out : LinearCode K (Fin N)} (emb : K ↪ Fin n) (lam : Fin n → Fin s → F)
    (sigma : C_out → F) (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2))
    (a₁ : C_out) (idx : Fin N) (u : Fin n → Fin s) {g : Fin m → C_out}
    (hg_inj : Function.Injective g) (hg_ne : ∀ l, g l ≠ a₁) :
    IsUnit (rtgeMatV emb lam sigma a₁ idx u g).det := by
  refine isUnit_det_vandermonde_transpose_mul_diagonal _ _ ?_ ?_
  · intro l₁ l₂ heq
    have hp := hinj
      (a₁ := (g l₁, emb ((g l₁).1 idx), u (emb ((g l₁).1 idx))))
      (a₂ := (g l₂, emb ((g l₂).1 idx), u (emb ((g l₂).1 idx)))) heq
    exact hg_inj (Prod.mk.inj hp).1
  · intro l
    simp only [rtgePoly0, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    intro κ hsub
    have heq := sub_eq_zero.mp hsub
    have hp := hinj
      (a₁ := (g l, emb ((g l).1 idx), u (emb ((g l).1 idx))))
      (a₂ := (a₁, emb (a₁.1 idx), κ)) heq
    exact hg_ne l (Prod.mk.inj hp).1

private def rtgeMatA {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)}
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (a₁ : C_out) (idx : Fin N) : Matrix (Fin s) (Fin s) F :=
  (Matrix.vandermonde fun κ : Fin s ↦ sigma a₁ * lam (emb (a₁.1 idx)) κ)ᵀ

private lemma isUnit_det_rtgeMatA {K F : Type*} [Semiring K] [Field F] {N n s : ℕ}
    {C_out : LinearCode K (Fin N)} (emb : K ↪ Fin n) (lam : Fin n → Fin s → F)
    (sigma : C_out → F) (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2))
    (a₁ : C_out) (idx : Fin N) :
    IsUnit (rtgeMatA emb lam sigma a₁ idx).det := by
  refine isUnit_det_vandermonde_transpose _ fun κ₁ κ₂ heq ↦ ?_
  have hp := hinj (a₁ := (a₁, emb (a₁.1 idx), κ₁)) (a₂ := (a₁, emb (a₁.1 idx), κ₂)) heq
  exact (Prod.mk.inj (Prod.mk.inj hp).2).2

private lemma sum_sdiff_add_sum_inter {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s t : Finset α) (f : α → M) :
    (∑ a ∈ s \ t, f a) + ∑ a ∈ s ∩ t, f a = ∑ a ∈ s, f a := by
  have hdisj : Disjoint (s \ t) (s ∩ t) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦
      (Finset.mem_sdiff.mp ha1).2 (Finset.mem_inter.mp ha2).2
  rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]

/-- Single-node linear exact repair of `rtgeCode emb lam sigma r` from any helper set `D` of
size `T` (`T + n = M + t`, i.e., `T = M - n + t`) containing `compulsoryHelperSet C_out a₁`,
downloading `matchCount a₁.1 a.1.1 * s ^ n + (N - matchCount a₁.1 a.1.1) * s ^ (n - 1)` symbols
from each helper `a : D`. -/
theorem singleNodeRepair_rtgeCode {K F : Type*} [Field K] [Field F] [DecidableEq K]
    {N n k t r s T : ℕ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (hkt : k ≤ t) (htn : t + 1 < n)
    (hr_eq : r = n - k) (hs_eq : s = t - k + 1)
    (hT : T + n = Fintype.card C_out + t)
    (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2))
    (a₁ : C_out) (D : Set C_out)
    (ha₁D : a₁ ∉ D) (hcomp : compulsoryHelperSet C_out a₁ ⊆ D) (hD : D.ncard = T) :
    HasLinearRepair (rtgeCode emb lam sigma r) a₁ D
      (fun a ↦ matchCount a₁.1 a.1.1 * s ^ n + (N - matchCount a₁.1 a.1.1) * s ^ (n - 1)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hs_pos : 0 < s := by omega
  have hrs_pos : 0 < r - s := by omega
  have hsr : s < r := by omega
  let Dfin : Finset C_out := D.toFinset
  have hDfin_card : Dfin.card = T := by
    simpa [Dfin, Set.ncard_eq_toFinset_card'] using hD
  have ha₁_not_Dfin : a₁ ∉ Dfin := by simpa [Dfin] using ha₁D
  let Urem : Finset C_out := (Finset.univ.erase a₁) \ Dfin
  have hUrem_card : Urem.card = r - s := by
    have hsub : Dfin ⊆ Finset.univ.erase a₁ := fun a ha ↦
      Finset.mem_erase.mpr ⟨fun h0 ↦ ha₁_not_Dfin (h0 ▸ ha), Finset.mem_univ a⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ a₁),
      Finset.card_univ, hDfin_card]
    omega
  have hUrem_ne : ∀ a ∈ Urem, ∀ idx : Fin N, a.1 idx ≠ a₁.1 idx := by
    intro a ha idx heq
    have ha' := Finset.mem_sdiff.mp ha
    have ha_ne : a ≠ a₁ := (Finset.mem_erase.mp ha'.1).1
    exact ha'.2 ((Set.mem_toFinset (s := D)).mpr (hcomp ⟨ha_ne, idx, heq⟩))
  let eU : Fin (r - s) ≃ Urem := (Fintype.equivFinOfCardEq (by simp [hUrem_card])).symm
  let β : D → ℕ := fun a ↦
    matchCount a₁.1 a.1.1 * s ^ n + (N - matchCount a₁.1 a.1.1) * s ^ (n - 1)
  let eSlot : ∀ a : D, Fin (β a) ≃ HelperSlot hs_pos emb a₁.1 a.1.1 := fun a ↦
    (Fintype.equivFinOfCardEq (card_helperSlot hn1 hs_pos emb a₁.1 a.1.1)).symm
  let helper : ∀ a : D, (Fin N × (Fin n → Fin s) → F) →ₗ[F] (Fin (β a) → F) := fun a ↦
    (LinearEquiv.funCongrLeft F F (eSlot a)).toLinearMap.comp
      (helperSlotLinearMap hs_pos emb a₁.1 a.1.1)
  let Msg := ∀ a : D, Fin (β a) → F
  let slotOf : ∀ a : D, Msg →ₗ[F] (HelperSlot hs_pos emb a₁.1 a.1.1 → F) := fun a ↦
    (LinearEquiv.funCongrLeft F F (eSlot a).symm).toLinearMap.comp (LinearMap.proj a)
  let Qidx : Fin N → Finset C_out := fun idx ↦
    Finset.univ.filter fun a : C_out ↦ a ≠ a₁ ∧ a₁.1 idx = a.1 idx
  let Vidx : Fin N → Finset C_out := fun idx ↦
    Finset.univ.filter fun a : C_out ↦ a₁.1 idx ≠ a.1 idx
  have hQ_sub_Dfin : ∀ idx : Fin N, Qidx idx ⊆ Dfin := by
    intro idx a ha
    rcases Finset.mem_filter.mp ha with ⟨_, hne, heq⟩
    exact (Set.mem_toFinset (s := D)).mpr (hcomp ⟨hne, idx, heq.symm⟩)
  have hV_sdiff : ∀ idx : Fin N, Vidx idx \ Dfin = Urem := by
    intro idx
    ext a
    simp only [Vidx, Urem, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨fun ⟨hne, haD⟩ ↦ ⟨⟨fun h0 ↦ hne (by rw [h0]), trivial⟩, haD⟩,
      fun ⟨⟨hne, _⟩, haD⟩ ↦ ?_⟩
    exact ⟨fun heq ↦ hUrem_ne a
      (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩, haD⟩)
      idx heq.symm, haD⟩
  let xVal : Fin N → (Fin n → Fin s) → C_out → F := fun idx u a ↦
    sigma a * lam (emb (a.1 idx)) (u (emb (a.1 idx)))
  have hmatV_unit : ∀ (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      IsUnit (rtgeMatV emb lam sigma a₁ idx b.1 fun l ↦ (eU l).1).det := by
    intro idx b
    refine isUnit_det_rtgeMatV emb lam sigma hinj a₁ idx b.1
      (fun l₁ l₂ heq ↦ eU.injective (Subtype.ext heq)) fun l ↦ ?_
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eU l).2).1).1
  let readQ : ∀ (idx : Fin N) (a : C_out) (_ha : a ∈ Qidx idx) (κ : Fin s)
      (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))), Msg →ₗ[F] F := fun idx a ha κ b ↦
    have haD : a ∈ D := (Set.mem_toFinset (s := D)).mp (hQ_sub_Dfin idx ha)
    have ha_eq : a₁.1 idx = a.1 idx := (Finset.mem_filter.mp ha).2.2
    (LinearMap.proj (Sum.inl (⟨idx, ha_eq⟩, Function.update b.1 (emb (a₁.1 idx)) κ))).comp
      (slotOf ⟨a, haD⟩)
  let readVD : ∀ (idx : Fin N) (a : C_out) (_ha : a ∈ Vidx idx ∩ Dfin)
      (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))), Msg →ₗ[F] F := fun idx a ha b ↦
    have ha' := Finset.mem_inter.mp ha
    have haD : a ∈ D := (Set.mem_toFinset (s := D)).mp ha'.2
    have ha_ne : a₁.1 idx ≠ a.1 idx := (Finset.mem_filter.mp ha'.1).2
    (LinearMap.proj (Sum.inr ⟨⟨idx, ha_ne⟩, b⟩)).comp (slotOf ⟨a, haD⟩)
  let rhsV : ∀ (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      Msg →ₗ[F] (Fin (r - s) → F) := fun idx b ↦
    LinearMap.pi fun m : Fin (r - s) ↦
      - (∑ a ∈ (Qidx idx).attach, ∑ κ : Fin s,
          (rtgePolyM emb lam sigma a₁ idx m.1).eval (sigma a.1 * lam (emb (a₁.1 idx)) κ) •
            readQ idx a.1 a.2 κ b) -
        ∑ a ∈ (Vidx idx ∩ Dfin).attach,
          (rtgePolyM emb lam sigma a₁ idx m.1).eval (xVal idx b.1 a.1) • readVD idx a.1 a.2 b
  let recU : ∀ (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      Msg →ₗ[F] (Fin (r - s) → F) := fun idx b ↦
    (rtgeMatV emb lam sigma a₁ idx b.1 fun l ↦ (eU l).1)⁻¹.mulVecLin.comp (rhsV idx b)
  let rhsA : ∀ (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      Msg →ₗ[F] (Fin s → F) := fun idx b ↦
    LinearMap.pi fun j : Fin s ↦
      - (∑ a ∈ (Qidx idx).attach, ∑ κ : Fin s,
          (sigma a.1 * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) • readQ idx a.1 a.2 κ b) -
        (∑ a ∈ (Vidx idx ∩ Dfin).attach,
          (xVal idx b.1 a.1) ^ (j : ℕ) • readVD idx a.1 a.2 b) -
        ∑ l : Fin (r - s),
          (xVal idx b.1 (eU l).1) ^ (j : ℕ) • ((LinearMap.proj l).comp (recU idx b))
  let recA : ∀ (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      Msg →ₗ[F] (Fin s → F) := fun idx b ↦
    (rtgeMatA emb lam sigma a₁ idx)⁻¹.mulVecLin.comp (rhsA idx b)
  let recover : Msg →ₗ[F] (Fin N × (Fin n → Fin s) → F) :=
    LinearMap.pi fun p : Fin N × (Fin n → Fin s) ↦
      (LinearMap.proj (p.2 (emb (a₁.1 p.1)))).comp
        (recA p.1 ⟨Function.update p.2 (emb (a₁.1 p.1)) ⟨0, hs_pos⟩,
          Function.update_self _ _ _⟩)
  refine ⟨ha₁D, helper, recover, fun c hc ↦ ?_⟩
  let msg : Msg := fun a ↦ helper a (c a.1)
  have hslot : ∀ (a : D) (slot : HelperSlot hs_pos emb a₁.1 a.1.1),
      slotOf a msg slot = helperSlotLinearMap hs_pos emb a₁.1 a.1.1 (c a.1) slot := by
    intro a slot
    change helperSlotLinearMap hs_pos emb a₁.1 a.1.1 (c a.1) ((eSlot a) ((eSlot a).symm slot)) =
      helperSlotLinearMap hs_pos emb a₁.1 a.1.1 (c a.1) slot
    rw [Equiv.apply_symm_apply]
  have hreadQ : ∀ idx a (ha : a ∈ Qidx idx) κ b,
      readQ idx a ha κ b msg = c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
    intro idx a ha κ b
    simp only [readQ, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hslot]
    rfl
  have hreadVD : ∀ idx a (ha : a ∈ Vidx idx ∩ Dfin) b,
      readVD idx a ha b msg = ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
    intro idx a ha b
    simp only [readVD, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hslot]
    rfl
  have hpc : ∀ (j : Fin r) (idx : Fin N) (b : SubpacketSlice n s hs_pos (emb (a₁.1 idx))),
      (∑ κ : Fin s, (sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
        c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) +
      (∑ a ∈ Qidx idx, ∑ κ : Fin s, (sigma a * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
        c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) +
      (∑ a ∈ Vidx idx, (xVal idx b.1 a) ^ (j : ℕ) *
        ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) = 0 := by
    intro j idx b
    have hsum_κ : ∑ κ : Fin s, ∑ a : C_out,
        (sigma a * lam (emb (a.1 idx))
          ((Function.update b.1 (emb (a₁.1 idx)) κ) (emb (a.1 idx)))) ^ (j : ℕ) *
          c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) = 0 := by
      refine Finset.sum_eq_zero fun κ _ ↦ ?_
      have hrow := congrFun (mem_rtgeCode_iff.mp hc)
        (j, (idx, Function.update b.1 (emb (a₁.1 idx)) κ))
      simp only [Matrix.mulVec, dotProduct, rtgeParityCheck_apply, Pi.zero_apply] at hrow
      rw [Fintype.sum_prod_type] at hrow
      have hinner : ∀ a : C_out,
          (∑ p : Fin N × (Fin n → Fin s),
            (if (idx, Function.update b.1 (emb (a₁.1 idx)) κ) = p then
              (sigma a * lam (emb (a.1 idx)) (p.2 (emb (a.1 idx)))) ^ (j : ℕ)
            else 0) * c a p) =
          (sigma a * lam (emb (a.1 idx))
            ((Function.update b.1 (emb (a₁.1 idx)) κ) (emb (a.1 idx)))) ^ (j : ℕ) *
            c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
        intro a
        rw [Finset.sum_eq_single (idx, Function.update b.1 (emb (a₁.1 idx)) κ)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simpa [hinner] using hrow
    rw [Finset.sum_comm] at hsum_κ
    have huniv_split : (Finset.univ : Finset C_out) = insert a₁ (Qidx idx ∪ Vidx idx) := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Qidx, Vidx,
        Finset.mem_filter, true_and, true_iff]
      by_cases ha : a = a₁
      · exact Or.inl ha
      · by_cases hidx : a₁.1 idx = a.1 idx
        · exact Or.inr (Or.inl ⟨ha, hidx⟩)
        · exact Or.inr (Or.inr hidx)
    have ha₁_not_mem : a₁ ∉ Qidx idx ∪ Vidx idx := by simp [Qidx, Vidx]
    have hQV_disj : Disjoint (Qidx idx) (Vidx idx) := Finset.disjoint_left.mpr fun a haQ haV ↦
      (Finset.mem_filter.mp haV).2 (Finset.mem_filter.mp haQ).2.2
    rw [huniv_split, Finset.sum_insert ha₁_not_mem, Finset.sum_union hQV_disj] at hsum_κ
    have hterm1 : (∑ κ : Fin s,
        (sigma a₁ * lam (emb (a₁.1 idx))
          ((Function.update b.1 (emb (a₁.1 idx)) κ) (emb (a₁.1 idx)))) ^ (j : ℕ) *
          c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
        ∑ κ : Fin s, (sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
          c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ) :=
      Finset.sum_congr rfl fun κ _ ↦ by simp
    have htermQ : (∑ a ∈ Qidx idx, ∑ κ : Fin s,
        (sigma a * lam (emb (a.1 idx))
          ((Function.update b.1 (emb (a₁.1 idx)) κ) (emb (a.1 idx)))) ^ (j : ℕ) *
          c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
        ∑ a ∈ Qidx idx, ∑ κ : Fin s, (sigma a * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
          c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
      have ha_eq : a₁.1 idx = a.1 idx := (Finset.mem_filter.mp ha).2.2
      rw [← ha_eq, Function.update_self]
    have htermV : (∑ a ∈ Vidx idx, ∑ κ : Fin s,
        (sigma a * lam (emb (a.1 idx))
          ((Function.update b.1 (emb (a₁.1 idx)) κ) (emb (a.1 idx)))) ^ (j : ℕ) *
          c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
        ∑ a ∈ Vidx idx, (xVal idx b.1 a) ^ (j : ℕ) *
          ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_ne : a₁.1 idx ≠ a.1 idx := (Finset.mem_filter.mp ha).2
      have hemb_ne : emb (a.1 idx) ≠ emb (a₁.1 idx) := fun h ↦ ha_ne (emb.injective h).symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      simp [xVal, Function.update_of_ne hemb_ne]
    rw [hterm1, htermQ, htermV, ← add_assoc] at hsum_κ
    exact hsum_κ
  have hrecU_eq : ∀ idx b, recU idx b msg =
      fun l : Fin (r - s) ↦
        ∑ κ : Fin s, c (eU l).1 (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
    intro idx b
    have hmul : (rtgeMatV emb lam sigma a₁ idx b.1 fun l ↦ (eU l).1) *ᵥ
        (fun l : Fin (r - s) ↦
          ∑ κ : Fin s, c (eU l).1 (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
        rhsV idx b msg := by
      ext m
      let P := rtgePolyM emb lam sigma a₁ idx m.1
      have hcomb : ∑ j : Fin r, P.coeff (j : ℕ) *
          ((∑ κ : Fin s, (sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
              c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) +
            (∑ a ∈ Qidx idx, ∑ κ : Fin s, (sigma a * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
              c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) +
            (∑ a ∈ Vidx idx, (xVal idx b.1 a) ^ (j : ℕ) *
              ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hpc j idx b, mul_zero]
      have heval_sum : ∀ z : F, (∑ j : Fin r, P.coeff (j : ℕ) * z ^ (j : ℕ)) = P.eval z := by
        intro z
        rw [Polynomial.eval_eq_sum_range' (rtgePolyM_natDegree_lt emb lam sigma a₁ idx m.2 hsr.le),
          Finset.sum_range]
      simp only [mul_add, Finset.sum_add_distrib] at hcomb
      have hs1 : (∑ j : Fin r, P.coeff (j : ℕ) *
          ∑ κ : Fin s, (sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
            c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun κ _ ↦ ?_
        have hfac : (∑ j : Fin r, P.coeff (j : ℕ) *
            ((sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
              c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ))) =
            (∑ j : Fin r, P.coeff (j : ℕ) *
              (sigma a₁ * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ)) *
              c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, heval_sum, rtgePolyM_eval_root, zero_mul]
      have hsQ : (∑ j : Fin r, P.coeff (j : ℕ) *
          ∑ a ∈ Qidx idx, ∑ κ : Fin s, (sigma a * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
            c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ a ∈ (Qidx idx).attach, ∑ κ : Fin s,
            P.eval (sigma a.1 * lam (emb (a₁.1 idx)) κ) * readQ idx a.1 a.2 κ b msg := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_attach (Qidx idx)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hfac : (∑ j : Fin r, P.coeff (j : ℕ) *
            ((sigma a.1 * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
              c a.1 (idx, Function.update b.1 (emb (a₁.1 idx)) κ))) =
            (∑ j : Fin r, P.coeff (j : ℕ) *
              (sigma a.1 * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ)) *
              c a.1 (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, heval_sum, hreadQ idx a.1 a.2]
      have hsV : (∑ j : Fin r, P.coeff (j : ℕ) *
          ∑ a ∈ Vidx idx, (xVal idx b.1 a) ^ (j : ℕ) *
            ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ a ∈ Vidx idx, P.eval (xVal idx b.1 a) *
            ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
        have hpush : (∑ j : Fin r, P.coeff (j : ℕ) *
            ∑ a ∈ Vidx idx, (xVal idx b.1 a) ^ (j : ℕ) *
              ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
            ∑ j : Fin r, ∑ a ∈ Vidx idx, P.coeff (j : ℕ) *
              ((xVal idx b.1 a) ^ (j : ℕ) *
                ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        rw [hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hfac : (∑ j : Fin r, P.coeff (j : ℕ) *
            ((xVal idx b.1 a) ^ (j : ℕ) *
              ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ))) =
            (∑ j : Fin r, P.coeff (j : ℕ) * (xVal idx b.1 a) ^ (j : ℕ)) *
              ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, heval_sum]
      rw [hs1, zero_add, hsQ, hsV, ← sum_sdiff_add_sum_inter (Vidx idx) Dfin, hV_sdiff idx] at hcomb
      have hsVD : (∑ a ∈ Vidx idx ∩ Dfin, P.eval (xVal idx b.1 a) *
          ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ a ∈ (Vidx idx ∩ Dfin).attach,
            P.eval (xVal idx b.1 a.1) * readVD idx a.1 a.2 b msg := by
        rw [← Finset.sum_attach (Vidx idx ∩ Dfin)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hreadVD idx a.1 a.2]
      have hsU : (∑ a ∈ Urem, P.eval (xVal idx b.1 a) *
          ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ((rtgeMatV emb lam sigma a₁ idx b.1 fun l ↦ (eU l).1) *ᵥ fun l : Fin (r - s) ↦
            ∑ κ : Fin s, c (eU l).1 (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) m := by
        rw [← Finset.sum_coe_sort Urem, ← eU.sum_comp]
        simp only [Matrix.mulVec, dotProduct, rtgeMatV, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vandermonde_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P, rtgePolyM, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, xVal]
      rw [hsVD, hsU, add_left_comm] at hcomb
      have hneg := eq_neg_of_add_eq_zero_left hcomb
      simp only [rhsV, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, P] at hneg ⊢
      rw [hneg]
      ring
    change (rtgeMatV emb lam sigma a₁ idx b.1 fun l ↦ (eU l).1)⁻¹ *ᵥ (rhsV idx b msg) = _
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hmatV_unit idx b),
      Matrix.one_mulVec]
  have hrecA_eq : ∀ idx b, recA idx b msg =
      fun κ : Fin s ↦ c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ) := by
    intro idx b
    have hmul : (rtgeMatA emb lam sigma a₁ idx) *ᵥ
        (fun κ : Fin s ↦ c a₁ (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
        rhsA idx b msg := by
      ext j
      have hj := hpc (Fin.castLE hsr.le j) idx b
      simp only [Fin.val_castLE] at hj
      rw [← sum_sdiff_add_sum_inter (Vidx idx) Dfin, hV_sdiff idx] at hj
      have hsQ : (∑ a ∈ Qidx idx, ∑ κ : Fin s, (sigma a * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) *
          c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ a ∈ (Qidx idx).attach, ∑ κ : Fin s,
            (sigma a.1 * lam (emb (a₁.1 idx)) κ) ^ (j : ℕ) * readQ idx a.1 a.2 κ b msg := by
        rw [← Finset.sum_attach (Qidx idx)]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun κ _ ↦ by
          rw [hreadQ idx a.1 a.2]
      have hsVD : (∑ a ∈ Vidx idx ∩ Dfin, (xVal idx b.1 a) ^ (j : ℕ) *
          ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ a ∈ (Vidx idx ∩ Dfin).attach,
            (xVal idx b.1 a.1) ^ (j : ℕ) * readVD idx a.1 a.2 b msg := by
        rw [← Finset.sum_attach (Vidx idx ∩ Dfin)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hreadVD idx a.1 a.2]
      have hsU : (∑ a ∈ Urem, (xVal idx b.1 a) ^ (j : ℕ) *
          ∑ κ : Fin s, c a (idx, Function.update b.1 (emb (a₁.1 idx)) κ)) =
          ∑ l : Fin (r - s), (xVal idx b.1 (eU l).1) ^ (j : ℕ) * recU idx b msg l := by
        rw [← Finset.sum_coe_sort Urem, ← eU.sum_comp]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hrecU_eq]
      rw [hsQ, hsVD, hsU, add_assoc] at hj
      have hneg := eq_neg_of_add_eq_zero_left hj
      simp only [rtgeMatA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.vandermonde_apply, rhsA, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul] at hneg ⊢
      rw [hneg]
      ring
    change (rtgeMatA emb lam sigma a₁ idx)⁻¹ *ᵥ (rhsA idx b msg) = _
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_rtgeMatA emb lam sigma hinj a₁ idx),
      Matrix.one_mulVec]
  ext ⟨idx, u⟩
  simp only [recover, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [hrecA_eq]
  simp only
  have hupd : Function.update (Function.update u (emb (a₁.1 idx)) ⟨0, hs_pos⟩)
      (emb (a₁.1 idx)) (u (emb (a₁.1 idx))) = u := by
    ext i
    by_cases hi : i = emb (a₁.1 idx)
    · subst hi; simp
    · simp [hi]
  rw [hupd]

private def padFinLinearMap {F : Type*} [Semiring F] {m b : ℕ} (_hmb : m ≤ b) :
    (Fin m → F) →ₗ[F] (Fin b → F) where
  toFun w i := if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0
  map_add' w₁ w₂ := by
    ext i
    by_cases hi : (i : ℕ) < m <;> simp [hi]
  map_smul' c w := by
    ext i
    by_cases hi : (i : ℕ) < m <;> simp [hi]

private def truncFinLinearMap {F : Type*} [Semiring F] {m b : ℕ} (hmb : m ≤ b) :
    (Fin b → F) →ₗ[F] (Fin m → F) where
  toFun y j := y ⟨j, Nat.lt_of_lt_of_le j.2 hmb⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Load-balanced `(T, T')`-repair guarantee for `rtgeCode emb lam sigma r` at the true
subpacketization `N * s ^ n`. Every helper sends the exact same number
`b ≤ (1 + ε) * ((N * s ^ n) / s)` of symbols over `F`. -/
theorem balancedTTPrimeRepair_rtgeCode {K F : Type*} [Field K] [Field F] [DecidableEq K]
    {N n k t r s T T' : ℕ} {ε : ℝ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (hN : 1 ≤ N) (hkt : k ≤ t) (htn : t + 1 < n)
    (hr2 : 2 ≤ r) (hr_eq : r = n - k) (hs_eq : s = t - k + 1)
    (hr : r < Fintype.card C_out) (hT : T + n = Fintype.card C_out + t)
    (hε : 0 ≤ ε) (hTT' : T' ≤ T)
    (hT'_eq : T' = Fintype.card C_out -
      (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card)
    (hdist : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤
      (Set.hammingMinDist (C_out : Set (Fin N → K)) : ℝ))
    (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2)) :
    IsMDSArrayCode (rtgeCode emb lam sigma r) (Fintype.card C_out - r) ∧
      ∀ a₁ : C_out, ∃ compulsory : Set C_out, a₁ ∉ compulsory ∧ compulsory.ncard = T' ∧
        ∀ D : Set C_out, a₁ ∉ D → compulsory ⊆ D → D.ncard = T →
          ∃ b : ℕ, HasLinearRepair (rtgeCode emb lam sigma r) a₁ D (fun _ ↦ b) ∧
            (b : ℝ) ≤ (1 + ε) * (((N * s ^ n : ℕ) : ℝ) / (s : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hs_pos : 0 < s := by omega
  have hsr_sub : s - 1 ≤ r - 1 := by omega
  have hr1_posR : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hT_lt : T + 1 < Fintype.card C_out := by omega
  refine ⟨isMDSArrayCode_rtgeCode emb lam sigma hr hinj, fun a₁ ↦ ?_⟩
  let S₀ := compulsoryHelperSet C_out a₁
  have hS₀_card : S₀.ncard = T' - 1 := by
    rw [ncard_compulsoryHelperSet C_out hN a₁, hT'_eq]
  have hT'_pos : 1 ≤ T' := by
    have h0_not_full : (0 : C_out) ∉ Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZeroMemClass.coe_zero,
        hammingNorm_zero]
      omega
    have hlt : (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card <
        (Finset.univ : Finset C_out).card :=
      Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub ↦ h0_not_full (hsub (Finset.mem_univ _))⟩
    rw [Finset.card_univ] at hlt
    omega
  have hcompl_ne : (insert a₁ S₀)ᶜ.Nonempty := by
    rw [← Set.ncard_pos]
    have hsum := Set.ncard_add_ncard_compl (insert a₁ S₀)
    have ha₁_not_S₀ : a₁ ∉ S₀ := fun h ↦ h.1 rfl
    rw [Set.ncard_insert_of_notMem ha₁_not_S₀, hS₀_card, Nat.card_eq_fintype_card] at hsum
    omega
  obtain ⟨x_pad, hx_pad⟩ := hcompl_ne
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hx_pad
  refine ⟨insert x_pad S₀, ?_, ?_, ?_⟩
  · simp [Ne.symm hx_pad.1, show a₁ ∉ S₀ from fun h ↦ h.1 rfl]
  · rw [Set.ncard_insert_of_notMem hx_pad.2, hS₀_card]
    omega
  · intro D ha₁D hsub hD
    have hcomp_D : S₀ ⊆ D := (Set.subset_insert x_pad S₀).trans hsub
    obtain ⟨-, helper, recover, hrec⟩ :=
      singleNodeRepair_rtgeCode emb lam sigma hkt htn hr_eq hs_eq hT hinj a₁ D
        ha₁D hcomp_D hD
    let b : ℕ := Nat.floor ((1 + ε) * (((N * s ^ n : ℕ) : ℝ) / (s : ℝ)))
    have hb_le : (b : ℝ) ≤ (1 + ε) * (((N * s ^ n : ℕ) : ℝ) / (s : ℝ)) := by
      refine Nat.floor_le ?_
      positivity
    have hβ_le : ∀ a : D,
        matchCount a₁.1 a.1.1 * s ^ n + (N - matchCount a₁.1 a.1.1) * s ^ (n - 1) ≤ b := by
      intro a
      refine Nat.le_floor ?_
      have ha_ne : a₁.1 ≠ a.1.1 := fun heq ↦ ha₁D (Subtype.ext heq ▸ a.2)
      have hd_le : Set.hammingMinDist (C_out : Set (Fin N → K)) ≤ hammingDist a₁.1 a.1.1 :=
        Set.hammingMinDist_le a₁.2 a.1.2 ha_ne
      let m := matchCount a₁.1 a.1.1
      have hm_le : m ≤ N := matchCount_le a₁.1 a.1.1
      have hmd : m + hammingDist a₁.1 a.1.1 = N := matchCount_add_hammingDist a₁.1 a.1.1
      have hdist_m : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
        have h1 : (Set.hammingMinDist (C_out : Set (Fin N → K)) : ℝ) ≤
            (hammingDist a₁.1 a.1.1 : ℝ) := by exact_mod_cast hd_le
        have h2 : (m : ℝ) + (hammingDist a₁.1 a.1.1 : ℝ) = (N : ℝ) := by exact_mod_cast hmd
        linarith
      have hm_r : (m : ℝ) * ((r : ℝ) - 1) ≤ ε * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hdist_m hr1_posR.le
        have hdiv_cancel : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) * ((r : ℝ) - 1) =
            ((r : ℝ) - 1 - ε) * (N : ℝ) := by
          field_simp [hr1_posR.ne']
        rw [hdiv_cancel] at hmul
        nlinarith
      have hs1_le : (s : ℝ) - 1 ≤ (r : ℝ) - 1 := by
        have : ((s - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hsr_sub
        rwa [Nat.cast_sub hs_pos, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at this
      have hm_s : (m : ℝ) * ((s : ℝ) - 1) ≤ ε * (N : ℝ) :=
        (mul_le_mul_of_nonneg_left hs1_le (Nat.cast_nonneg m)).trans hm_r
      have hβ_nat : m * s ^ n + (N - m) * s ^ (n - 1) = (m * (s - 1) + N) * s ^ (n - 1) := by
        have hpow : s ^ n = s ^ (n - 1) * s := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        have hs1_id : m * s + (N - m) = m * (s - 1) + N := by
          have : m * s = m * (s - 1) + m := by
            conv_lhs => rw [← Nat.sub_add_cancel hs_pos, Nat.mul_add]
            ring
          omega
        calc
          m * s ^ n + (N - m) * s ^ (n - 1)
              = (m * s + (N - m)) * s ^ (n - 1) := by rw [hpow]; ring
          _ = (m * (s - 1) + N) * s ^ (n - 1) := by rw [hs1_id]
      have hβ_real :
          ((m * s ^ n + (N - m) * s ^ (n - 1) : ℕ) : ℝ) =
            ((m * (s - 1) + N) * s ^ (n - 1) : ℕ) := by
        exact_mod_cast hβ_nat
      rw [hβ_real, ← mul_div_assoc, le_div_iff₀ hs_posR, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hs_pos, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
      have hpowR : (s : ℝ) ^ (n - 1) * (s : ℝ) = (s : ℝ) ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      calc
        (((m : ℝ) * ((s : ℝ) - 1) + (N : ℝ)) * (s : ℝ) ^ (n - 1)) * (s : ℝ)
            = ((m : ℝ) * ((s : ℝ) - 1) + (N : ℝ)) * ((s : ℝ) ^ (n - 1) * (s : ℝ)) := by ring
        _ = ((m : ℝ) * ((s : ℝ) - 1) + (N : ℝ)) * (s : ℝ) ^ n := by rw [hpowR]
        _ ≤ (ε * (N : ℝ) + (N : ℝ)) * (s : ℝ) ^ n := by
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 + ε) * ((N : ℝ) * (s : ℝ) ^ n) := by ring
        _ = (1 + ε) * ((N : ℝ) * ((s ^ n : ℕ) : ℝ)) := by rw [Nat.cast_pow]
    let helperBal : ∀ a : D, (Fin N × (Fin n → Fin s) → F) →ₗ[F] (Fin b → F) := fun a ↦
      (padFinLinearMap (hβ_le a)).comp (helper a)
    let truncAll : (∀ _a : D, Fin b → F) →ₗ[F]
        (∀ a : D, Fin (matchCount a₁.1 a.1.1 * s ^ n +
          (N - matchCount a₁.1 a.1.1) * s ^ (n - 1)) → F) :=
      LinearMap.pi fun a ↦ (truncFinLinearMap (hβ_le a)).comp (LinearMap.proj a)
    refine ⟨b, ⟨ha₁D, helperBal, recover.comp truncAll, fun c hc ↦ ?_⟩, hb_le⟩
    have htrunc_eq : truncAll (fun a ↦ helperBal a (c a.1)) = fun a ↦ helper a (c a.1) := by
      ext a j
      change (if hi : (j : ℕ) < _ then helper a (c a.1) ⟨j, hi⟩ else 0) = helper a (c a.1) j
      simp only [j.2, ↓reduceDIte]
    simp only [LinearMap.comp_apply, htrunc_eq]
    exact hrec c hc

/-- Load-balanced `(T, T')`-repair property `HasBalancedTTPrimeRepair`
for the RTGE--Ye--Barg code. -/
theorem hasBalancedTTPrimeRepair_rtgeCode {K F : Type*} [Field K] [Field F] [DecidableEq K]
    {N n k t r s T T' : ℕ} {ε : ℝ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (hN : 1 ≤ N) (hkt : k ≤ t) (htn : t + 1 < n)
    (hr2 : 2 ≤ r) (hr_eq : r = n - k) (hs_eq : s = t - k + 1)
    (hr : r < Fintype.card C_out) (hT : T + n = Fintype.card C_out + t)
    (hε : 0 ≤ ε) (hTT' : T' ≤ T)
    (hT'_eq : T' = Fintype.card C_out -
      (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card)
    (hdist : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤
      (Set.hammingMinDist (C_out : Set (Fin N → K)) : ℝ))
    (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2)) :
    HasBalancedTTPrimeRepair (rtgeCode emb lam sigma r) (Fintype.card C_out - r) T T' ε := by
  obtain ⟨hmds, hrep⟩ := balancedTTPrimeRepair_rtgeCode emb lam sigma hN hkt htn hr2 hr_eq
    hs_eq hr hT hε hTT' hT'_eq hdist hinj
  have hs_eq' : T - (Fintype.card C_out - r) + 1 = s := by omega
  rw [hasBalancedTTPrimeRepair_def]
  refine ⟨hmds, by omega, by omega, by omega, hTT', hε, ?_⟩
  intro a₁
  obtain ⟨comp, ha₁c, hcc, hD⟩ := hrep a₁
  refine ⟨comp, ha₁c, hcc, fun D ha₁D hsub hDc ↦ ?_⟩
  obtain ⟨b, hlin, hb⟩ := hD D ha₁D hsub hDc
  refine ⟨b, hlin, ?_⟩
  rwa [card_rtgeSubpacket, hs_eq']

/-- General `(T, T')`-repair property `HasTTPrimeRepair` deduced
from `hasBalancedTTPrimeRepair_rtgeCode`. -/
theorem hasTTPrimeRepair_rtgeCode {K F : Type*} [Field K] [Field F] [DecidableEq K]
    {N n k t r s T T' : ℕ} {ε : ℝ} {C_out : LinearCode K (Fin N)} [Fintype C_out]
    (emb : K ↪ Fin n) (lam : Fin n → Fin s → F) (sigma : C_out → F)
    (hN : 1 ≤ N) (hkt : k ≤ t) (htn : t + 1 < n)
    (hr2 : 2 ≤ r) (hr_eq : r = n - k) (hs_eq : s = t - k + 1)
    (hr : r < Fintype.card C_out) (hT : T + n = Fintype.card C_out + t)
    (hε : 0 ≤ ε) (hTT' : T' ≤ T)
    (hT'_eq : T' = Fintype.card C_out -
      (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card)
    (hdist : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤
      (Set.hammingMinDist (C_out : Set (Fin N → K)) : ℝ))
    (hinj : Function.Injective
      (fun p : C_out × Fin n × Fin s ↦ sigma p.1 * lam p.2.1 p.2.2)) :
    HasTTPrimeRepair (rtgeCode emb lam sigma r) (Fintype.card C_out - r) T T' ε :=
  (hasBalancedTTPrimeRepair_rtgeCode emb lam sigma hN hkt htn hr2 hr_eq hs_eq hr hT hε
    hTT' hT'_eq hdist hinj).hasTTPrimeRepair

end Construction

end Papers.arxiv_1807_01166
