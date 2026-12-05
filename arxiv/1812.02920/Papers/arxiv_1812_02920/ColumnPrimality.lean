module

public import Papers.arxiv_1812_02920.Ideals
public import Mathlib.Data.ZMod.Basic

/-!
# Column Primality and Semiprime Annihilator Equalities in a Morita Context

Formalization of Proposition  (including the properness caveat and sharp
characterizations), the `ℤ₈` right-ideal example (lines 366–392), and Lemma
of Calci, Halicioglu, Harmanci, and Ungor (`arXiv:1812.02920`).

## Main declarations

* `Papers.arxiv_1812_02920.forall_op_smul_mem_fstColSubmodule_or_mem`,
  `Papers.arxiv_1812_02920.forall_op_smul_mem_sndColSubmodule_or_mem`,
  `Papers.arxiv_1812_02920.isNoncommPrime_fstColSubmodule_iff_ne_top`,
  `Papers.arxiv_1812_02920.isNoncommPrime_sndColSubmodule_iff_ne_top`,
  `Papers.arxiv_1812_02920.isNoncommPrime_fstColSubmodule_or_sndColSubmodule`,
  `Papers.arxiv_1812_02920.isNoncommPrime_colSubmodules_of_isStrict`,
  `Papers.arxiv_1812_02920.not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat`
* `Papers.arxiv_1812_02920.zmodEightExampleRightIdeal`,
  `Papers.arxiv_1812_02920.not_isNoncommPrime_fstColSubmodule_zmodEightExampleRightIdeal`,
  `Papers.arxiv_1812_02920.not_isNoncommPrime_zmodEightExampleRightIdeal`
* `Papers.arxiv_1812_02920.setOf_forall_fstPairing_mem_fstIdeal_eq`,
  `Papers.arxiv_1812_02920.setOf_forall_fstPairing_mem_right_fstIdeal_eq`,
  `Papers.arxiv_1812_02920.setOf_forall_fstPairing_mem_eq_of_isSemiprime`,
  `Papers.arxiv_1812_02920.setOf_forall_fstPairing_mem_right_eq_of_isSemiprime`

## Source correspondence

* `main.tex` (`arXiv:1812.02920`):
  * : `forall_op_smul_mem_fstColSubmodule_or_mem`,
    `forall_op_smul_mem_sndColSubmodule_or_mem`, `isNoncommPrime_fstColSubmodule_iff_ne_top`,
    `isNoncommPrime_sndColSubmodule_iff_ne_top`,
    `isNoncommPrime_fstColSubmodule_or_sndColSubmodule`,
    `isNoncommPrime_fstColSubmodule_of_one_mem_sndTraceIdeal`,
    `isNoncommPrime_sndColSubmodule_of_one_mem_fstTraceIdeal`,
    `isNoncommPrime_colSubmodules_of_isStrict`,
    `not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat`.
  * Section 2 (example over `ℤ₈`, lines 366–392): `zmodEightExampleRightIdeal`,
    `mem_fstColSubmodule_zmodEightExampleRightIdeal_iff`,
    `not_isNoncommPrime_fstColSubmodule_zmodEightExampleRightIdeal`,
    `not_isNoncommPrime_zmodEightExampleRightIdeal`.
  * : `setOf_forall_fstPairing_mem_fstIdeal_eq`,
    `setOf_forall_fstPairing_mem_right_fstIdeal_eq`,
    `setOf_forall_fstPairing_mem_eq_of_isSemiprime`,
    `setOf_forall_fstPairing_mem_right_eq_of_isSemiprime`.

## Formalization Notes

* In , the source claims that for any prime right ideal `U` of `(R, V, W, S)`,
  both `C₁(U)` and `C₂(U)` are prime submodules of `(R ⊕ W)_R` and `(V ⊕ S)_S`. The proof proves
  sandwich absorption unconditionally but omits properness (`C₁(U) ≠ ⊤`, `C₂(U) ≠ ⊤`). In
  `K_0(ℚ) = centralScale ℚ 0 _`, `{x | x.br = 0}` is a prime right ideal with `C₁(U) = ⊤`
  (`not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat`). Sharp conclusions hold: `C₁(U)` is
  prime iff `C₁(U) ≠ ⊤` (automatic when `1 ∈ C.sndTraceIdeal`), `C₂(U)` is prime iff `C₂(U) ≠ ⊤`
  (automatic when `1 ∈ C.fstTraceIdeal`), at least one of `C₁(U)` or `C₂(U)` is always prime, and
  both are prime whenever `C` is strict.
-/

public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

section ColumnPrimality

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-! ### 1. Primality of column submodules of prime right ideals -/

/-- Sandwich absorption for `C₁(U)` when `U` is a prime right ideal of `C.MatrixRing`: if
`m · (A r) ⊆ C₁(U)`, then `(A × Q) · r ⊆ C₁(U)` or `m ∈ C₁(U)`. -/
theorem forall_op_smul_mem_fstColSubmodule_or_mem
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime)
    {m : A × Q} {r : A} (hm : ∀ a : A, op (a * r) • m ∈ fstColSubmodule C U) :
    (∀ x : A × Q, op r • x ∈ fstColSubmodule C U) ∨ m ∈ fstColSubmodule C U := by
  by_cases hmem : m ∈ fstColSubmodule C U
  · exact Or.inr hmem
  · left
    rintro ⟨a, w⟩
    have hprime := (Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem U).mp hU
    let M : C.MatrixRing := ⟨m.1, 0, m.2, 0⟩
    let X : C.MatrixRing := ⟨a * r, 0, op r • w, 0⟩
    have hMnot : M ∉ U := fun h ↦ hmem ((mk_fstCol_mem_iff_mem_fstColSubmodule C (U := U)).mp h)
    have hsand : ∀ z : C.MatrixRing, M * z * X ∈ U := fun z ↦ by
      let c : A := z.tl * a + C.fstPairing z.tr w
      have hc := mk_fstCol_mem_of_mem_fstColSubmodule C (hm c)
      have heq : M * z * X = ⟨(op (c * r) • m).1, 0, (op (c * r) • m).2, 0⟩ := by
        have htl : (M * z * X).tl = (op (c * r) • m).1 := by
          change (m.1 * z.tl + C.fstPairing 0 z.bl) * (a * r) +
              C.fstPairing (m.1 • z.tr + op z.br • (0 : P)) (op r • w) = m.1 * (c * r)
          rw [map_zero, LinearMap.zero_apply, add_zero, smul_zero, add_zero,
            C.fstPairing_smul_left, C.fstPairing_smul_right]
          simp only [c, add_mul, mul_add, mul_assoc]
        have hbl : (M * z * X).bl = (op (c * r) • m).2 := by
          change op (a * r) • (op z.tl • m.2 + (0 : B) • z.bl) +
              (C.sndPairing m.2 z.tr + 0 * z.br) • (op r • w) = op (c * r) • m.2
          rw [zero_smul, add_zero, zero_mul, add_zero, smul_comm (C.sndPairing m.2 z.tr) (op r) w,
            C.sndPairing_smul_eq_fstPairing, smul_smul, smul_smul, ← op_mul, ← op_mul,
            ← add_smul, ← op_add]
          simp only [c, add_mul, mul_assoc]
        ext
        · exact htl
        · simp [M, X]
        · exact hbl
        · simp [M, X]
      rwa [heq]
    have hX : X ∈ U := (hprime.2 M X hsand).resolve_left hMnot
    have hcol : (a * r, op r • w) ∈ fstColSubmodule C U :=
      (mk_fstCol_mem_iff_mem_fstColSubmodule C (U := U)).mp hX
    simpa [MulOpposite.smul_eq_mul_unop] using hcol

/-- Sandwich absorption for `C₂(U)` when `U` is a prime right ideal of `C.MatrixRing`: if
`m · (B s) ⊆ C₂(U)`, then `(P × B) · s ⊆ C₂(U)` or `m ∈ C₂(U)`. -/
theorem forall_op_smul_mem_sndColSubmodule_or_mem
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime)
    {m : P × B} {s : B} (hm : ∀ b : B, op (b * s) • m ∈ sndColSubmodule C U) :
    (∀ y : P × B, op s • y ∈ sndColSubmodule C U) ∨ m ∈ sndColSubmodule C U := by
  by_cases hmem : m ∈ sndColSubmodule C U
  · exact Or.inr hmem
  · left
    rintro ⟨v, t⟩
    have hprime := (Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem U).mp hU
    let M : C.MatrixRing := ⟨0, m.1, 0, m.2⟩
    let Y : C.MatrixRing := ⟨0, op s • v, 0, t * s⟩
    have hMnot : M ∉ U := fun h ↦ hmem ((mk_sndCol_mem_iff_mem_sndColSubmodule C (U := U)).mp h)
    have hsand : ∀ z : C.MatrixRing, M * z * Y ∈ U := fun z ↦ by
      let c : B := C.sndPairing z.bl v + z.br * t
      have hc := mk_sndCol_mem_of_mem_sndColSubmodule C (hm c)
      have heq : M * z * Y = ⟨0, (op (c * s) • m).1, 0, (op (c * s) • m).2⟩ := by
        have htr : (M * z * Y).tr = (op (c * s) • m).1 := by
          change (0 * z.tl + C.fstPairing m.1 z.bl) • (op s • v) +
              op (t * s) • ((0 : A) • z.tr + op z.br • m.1) = op (c * s) • m.1
          rw [zero_mul, zero_add, zero_smul, zero_add, smul_comm (C.fstPairing m.1 z.bl) (op s) v,
            C.fstPairing_smul_eq_sndPairing, smul_smul, smul_smul, ← op_mul, ← op_mul,
            ← add_smul, ← op_add]
          simp only [c, add_mul, mul_assoc]
        have hbr : (M * z * Y).br = (op (c * s) • m).2 := by
          change C.sndPairing (op z.tl • (0 : Q) + m.2 • z.bl) (op s • v) +
              (C.sndPairing 0 z.tr + m.2 * z.br) * (t * s) = m.2 * (c * s)
          rw [smul_zero, zero_add, map_zero, LinearMap.zero_apply, zero_add,
            C.sndPairing_smul_left, C.sndPairing_smul_right]
          simp only [c, add_mul, mul_add, mul_assoc]
        ext
        · simp [M, Y]
        · exact htr
        · simp [M, Y]
        · exact hbr
      rwa [heq]
    have hY : Y ∈ U := (hprime.2 M Y hsand).resolve_left hMnot
    have hcol : (op s • v, t * s) ∈ sndColSubmodule C U :=
      (mk_sndCol_mem_iff_mem_sndColSubmodule C (U := U)).mp hY
    simpa [MulOpposite.smul_eq_mul_unop] using hcol

/-- Sharp primality criterion for `C₁(U)`: if `U` is a prime right ideal of `C.MatrixRing`, then
`C₁(U)` is a noncommutative prime right `A`-submodule of `A × Q` if and only if `C₁(U) ≠ ⊤`. -/
theorem isNoncommPrime_fstColSubmodule_iff_ne_top
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime) :
    (fstColSubmodule C U).IsNoncommPrime ↔ fstColSubmodule C U ≠ ⊤ := by
  rw [Submodule.isNoncommPrime_op_iff]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun _ _ hm ↦
    forall_op_smul_mem_fstColSubmodule_or_mem C hU hm⟩⟩

/-- Sharp primality criterion for `C₂(U)`: if `U` is a prime right ideal of `C.MatrixRing`, then
`C₂(U)` is a noncommutative prime right `B`-submodule of `P × B` if and only if `C₂(U) ≠ ⊤`. -/
theorem isNoncommPrime_sndColSubmodule_iff_ne_top
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime) :
    (sndColSubmodule C U).IsNoncommPrime ↔ sndColSubmodule C U ≠ ⊤ := by
  rw [Submodule.isNoncommPrime_op_iff]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun _ _ hm ↦
    forall_op_smul_mem_sndColSubmodule_or_mem C hU hm⟩⟩

/-- For any prime right ideal `U` of `C.MatrixRing`, at least one of the two column submodules
`C₁(U)` or `C₂(U)` is a noncommutative prime submodule. -/
theorem isNoncommPrime_fstColSubmodule_or_sndColSubmodule
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime) :
    (fstColSubmodule C U).IsNoncommPrime ∨ (sndColSubmodule C U).IsNoncommPrime := by
  rw [isNoncommPrime_fstColSubmodule_iff_ne_top C hU,
    isNoncommPrime_sndColSubmodule_iff_ne_top C hU, ← not_and_or,
    ← rightIdeal_eq_top_iff_cols_eq_top C U]
  exact hU.ne_top

/-- If `(1 : B) ∈ C.sndTraceIdeal`, then every proper right ideal `U ≠ ⊤` of `C.MatrixRing` has
proper first-column submodule `C₁(U) ≠ ⊤`. -/
theorem fstColSubmodule_ne_top_of_one_mem_sndTraceIdeal
    (h1 : (1 : B) ∈ C.sndTraceIdeal) {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U ≠ ⊤) :
    fstColSubmodule C U ≠ ⊤ := by
  intro htop
  obtain ⟨hdiag, hw⟩ := (fstColSubmodule_eq_top_iff C U).mp htop
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1
  have hsum_mem : ∑ j : Fin m, (⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ : C.MatrixRing) ∈ U :=
    sum_mem fun j _ ↦ by
      have hmul := U.smul_mem (op (⟨0, p j, 0, 0⟩ : C.MatrixRing)) (hw (q j))
      have heq : op (⟨0, p j, 0, 0⟩ : C.MatrixRing) • (⟨0, 0, q j, 0⟩ : C.MatrixRing) =
          ⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ := by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp
      rwa [heq] at hmul
  have hdiagSnd : C.diagSnd ∈ U := by
    have heq : ∑ j : Fin m, (⟨0, 0, 0, C.sndPairing (q j) (p j)⟩ : C.MatrixRing) = C.diagSnd := by
      ext <;> simp [hsum]
    rwa [heq] at hsum_mem
  have hone : (1 : C.MatrixRing) ∈ U := C.diagFst_add_diagSnd ▸ U.add_mem hdiag hdiagSnd
  exact hU (eq_top_iff.mpr fun x _ ↦ by
    simpa [MulOpposite.smul_eq_mul_unop] using U.smul_mem (op x) hone)

/-- If `(1 : A) ∈ C.fstTraceIdeal`, then every proper right ideal `U ≠ ⊤` of `C.MatrixRing` has
proper second-column submodule `C₂(U) ≠ ⊤`. -/
theorem sndColSubmodule_ne_top_of_one_mem_fstTraceIdeal
    (h1 : (1 : A) ∈ C.fstTraceIdeal) {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U ≠ ⊤) :
    sndColSubmodule C U ≠ ⊤ := by
  intro htop
  obtain ⟨hdiag, hv⟩ := (sndColSubmodule_eq_top_iff C U).mp htop
  obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1
  have hsum_mem : ∑ i : Fin n, (⟨C.fstPairing (p i) (q i), 0, 0, 0⟩ : C.MatrixRing) ∈ U :=
    sum_mem fun i _ ↦ by
      have hmul := U.smul_mem (op (⟨0, 0, q i, 0⟩ : C.MatrixRing)) (hv (p i))
      have heq : op (⟨0, 0, q i, 0⟩ : C.MatrixRing) • (⟨0, p i, 0, 0⟩ : C.MatrixRing) =
          ⟨C.fstPairing (p i) (q i), 0, 0, 0⟩ := by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp
      rwa [heq] at hmul
  have hdiagFst : C.diagFst ∈ U := by
    have heq : ∑ i : Fin n, (⟨C.fstPairing (p i) (q i), 0, 0, 0⟩ : C.MatrixRing) = C.diagFst := by
      ext <;> simp [hsum]
    rwa [heq] at hsum_mem
  have hone : (1 : C.MatrixRing) ∈ U := C.diagFst_add_diagSnd ▸ U.add_mem hdiagFst hdiag
  exact hU (eq_top_iff.mpr fun x _ ↦ by
    simpa [MulOpposite.smul_eq_mul_unop] using U.smul_mem (op x) hone)

/-- If `(1 : B) ∈ C.sndTraceIdeal` and `U` is a prime right ideal of `C.MatrixRing`, then `C₁(U)`
is a noncommutative prime right `A`-submodule of `A × Q`. -/
theorem isNoncommPrime_fstColSubmodule_of_one_mem_sndTraceIdeal
    (h1 : (1 : B) ∈ C.sndTraceIdeal) {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    (hU : U.IsNoncommPrime) :
    (fstColSubmodule C U).IsNoncommPrime :=
  (isNoncommPrime_fstColSubmodule_iff_ne_top C hU).mpr
    (fstColSubmodule_ne_top_of_one_mem_sndTraceIdeal C h1 hU.ne_top)

/-- If `(1 : A) ∈ C.fstTraceIdeal` and `U` is a prime right ideal of `C.MatrixRing`, then `C₂(U)`
is a noncommutative prime right `B`-submodule of `P × B`. -/
theorem isNoncommPrime_sndColSubmodule_of_one_mem_fstTraceIdeal
    (h1 : (1 : A) ∈ C.fstTraceIdeal) {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    (hU : U.IsNoncommPrime) :
    (sndColSubmodule C U).IsNoncommPrime :=
  (isNoncommPrime_sndColSubmodule_iff_ne_top C hU).mpr
    (sndColSubmodule_ne_top_of_one_mem_fstTraceIdeal C h1 hU.ne_top)

/-- If `C` is a strict Morita pairing and `U` is a prime right ideal of `C.MatrixRing`, then both
`C₁(U)` and `C₂(U)` are noncommutative prime submodules. -/
theorem isNoncommPrime_colSubmodules_of_isStrict (hC : C.IsStrict)
    {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} (hU : U.IsNoncommPrime) :
    (fstColSubmodule C U).IsNoncommPrime ∧ (sndColSubmodule C U).IsNoncommPrime := by
  obtain ⟨h1, h2⟩ := C.isStrict_iff.mp hC
  exact ⟨isNoncommPrime_fstColSubmodule_of_one_mem_sndTraceIdeal C h2 hU,
    isNoncommPrime_sndColSubmodule_of_one_mem_fstTraceIdeal C h1 hU⟩

/-! ### 2. Annihilator equalities for semiprime two-sided ideals -/

private lemma diagPair_mem_of_semiprime {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsSemiprime)
    (v : P) (w : Q)
    (htl : ∀ m : C.MatrixRing, C.fstPairing v w * m.tl * C.fstPairing v w ∈ fstIdeal C H)
    (htr : ∀ m : C.MatrixRing,
      op (C.sndPairing w v) • (C.fstPairing v w • m.tr) ∈ trSubmodule C H)
    (hbl : ∀ m : C.MatrixRing,
      op (C.fstPairing v w) • (C.sndPairing w v • m.bl) ∈ blSubmodule C H)
    (hbr : ∀ m : C.MatrixRing,
      C.sndPairing w v * m.br * C.sndPairing w v ∈ sndIdeal C H) :
    (⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩ : C.MatrixRing) ∈ H := by
  let x : C.MatrixRing := ⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩
  refine TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hH x fun m ↦ ?_
  rw [mem_twoSidedIdeal_iff_mem_projections]
  have htl' : (x * m * x).tl = C.fstPairing v w * m.tl * C.fstPairing v w := by simp [x]
  have htr' : (x * m * x).tr = op (C.sndPairing w v) • (C.fstPairing v w • m.tr) := by simp [x]
  have hbl' : (x * m * x).bl = op (C.fstPairing v w) • (C.sndPairing w v • m.bl) := by simp [x]
  have hbr' : (x * m * x).br = C.sndPairing w v * m.br * C.sndPairing w v := by simp [x]
  exact ⟨htl' ▸ htl m, htr' ▸ htr m, hbl' ▸ hbl m, hbr' ▸ hbr m⟩

private lemma fst_tr_mem_of_forall_fstPairing_mem {H : TwoSidedIdeal C.MatrixRing}
    {v : P} (hv : ∀ w : Q, C.fstPairing v w ∈ fstIdeal C H) (w : Q) (m : C.MatrixRing) :
    C.fstPairing v w * m.tl * C.fstPairing v w ∈ fstIdeal C H ∧
      op (C.sndPairing w v) • (C.fstPairing v w • m.tr) ∈ trSubmodule C H ∧
      op (C.fstPairing v w) • (C.sndPairing w v • m.bl) ∈ blSubmodule C H := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  refine ⟨(fstIdeal C H).mul_mem_right _ _ ((fstIdeal C H).mul_mem_right _ _ (hv w)),
    hq.op_smul_mem_tr _ (hq.smul_mem_tr_of_mem_fst (hv w) m.tr), ?_⟩
  rw [← smul_comm (C.sndPairing w v) (op (C.fstPairing v w)) m.bl]
  exact (blSubmodule C H).smul_mem _ (hq.op_smul_mem_bl_of_mem_fst m.bl (hv w))

private lemma snd_tr_mem_of_forall_sndPairing_mem {H : TwoSidedIdeal C.MatrixRing}
    {v : P} (hv : ∀ w : Q, C.sndPairing w v ∈ sndIdeal C H) (w : Q) (m : C.MatrixRing) :
    op (C.sndPairing w v) • (C.fstPairing v w • m.tr) ∈ trSubmodule C H ∧
      op (C.fstPairing v w) • (C.sndPairing w v • m.bl) ∈ blSubmodule C H ∧
      C.sndPairing w v * m.br * C.sndPairing w v ∈ sndIdeal C H := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  refine ⟨?_, hq.op_smul_mem_bl _ (hq.smul_mem_bl_of_mem_snd (hv w) m.bl),
    (sndIdeal C H).mul_mem_right _ _ ((sndIdeal C H).mul_mem_right _ _ (hv w))⟩
  rw [← smul_comm (C.fstPairing v w) (op (C.sndPairing w v)) m.tr]
  exact (trSubmodule C H).smul_mem _ (hq.op_smul_mem_tr_of_mem_snd m.tr (hv w))

/-- For any semiprime two-sided ideal `H` of `C.MatrixRing`, the set of elements `v : P` pairing
with all of `Q` into `fstIdeal C H` equals the set of elements `v : P` pairing on the right with
all of `Q` into `sndIdeal C H`. -/
theorem setOf_forall_fstPairing_mem_fstIdeal_eq
    {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsSemiprime) :
    {v : P | ∀ w : Q, C.fstPairing v w ∈ fstIdeal C H} =
      {v : P | ∀ w : Q, C.sndPairing w v ∈ sndIdeal C H} := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  ext v; constructor <;> intro hv w
  · have hmem : (⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩ : C.MatrixRing) ∈ H := by
      refine diagPair_mem_of_semiprime C hH v w
        (fun m ↦ (fst_tr_mem_of_forall_fstPairing_mem C hv w m).1)
        (fun m ↦ (fst_tr_mem_of_forall_fstPairing_mem C hv w m).2.1)
        (fun m ↦ (fst_tr_mem_of_forall_fstPairing_mem C hv w m).2.2) fun m ↦ ?_
      have heq : C.sndPairing w v * m.br * C.sndPairing w v =
          C.sndPairing (op (C.fstPairing v (m.br • w)) • w) v := by
        rw [mul_assoc, ← C.sndPairing_smul_left m.br w v,
          ← C.sndPairing_smul_left (C.sndPairing w v) (m.br • w) v,
          C.sndPairing_smul_eq_fstPairing]
      rw [heq]
      exact hq.sndPairing_mem_of_mem_left (hq.op_smul_mem_bl_of_mem_fst w (hv (m.br • w))) v
    exact ((mem_twoSidedIdeal_iff_mem_projections C H _).mp hmem).2.2.2
  · have hmem : (⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩ : C.MatrixRing) ∈ H := by
      refine diagPair_mem_of_semiprime C hH v w (fun m ↦ ?_)
        (fun m ↦ (snd_tr_mem_of_forall_sndPairing_mem C hv w m).1)
        (fun m ↦ (snd_tr_mem_of_forall_sndPairing_mem C hv w m).2.1)
        (fun m ↦ (snd_tr_mem_of_forall_sndPairing_mem C hv w m).2.2)
      have heq : C.fstPairing v w * m.tl * C.fstPairing v w =
          C.fstPairing (op (C.sndPairing (op m.tl • w) v) • v) w := by
        rw [mul_assoc, ← C.fstPairing_smul_left m.tl v w,
          ← C.fstPairing_smul_left (C.fstPairing v w) (m.tl • v) w,
          C.fstPairing_smul_eq_sndPairing, C.sndPairing_balance]
      rw [heq]
      exact hq.fstPairing_mem_of_mem_left (hq.op_smul_mem_tr_of_mem_snd v (hv (op m.tl • w))) w
    exact ((mem_twoSidedIdeal_iff_mem_projections C H _).mp hmem).1

/-- For any semiprime two-sided ideal `H` of `C.MatrixRing`, the set of elements `w : Q` pairing
with all of `P` into `fstIdeal C H` equals the set of elements `w : Q` pairing on the left with
all of `P` into `sndIdeal C H`. -/
theorem setOf_forall_fstPairing_mem_right_fstIdeal_eq
    {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsSemiprime) :
    {w : Q | ∀ v : P, C.fstPairing v w ∈ fstIdeal C H} =
      {w : Q | ∀ v : P, C.sndPairing w v ∈ sndIdeal C H} := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  ext w; constructor <;> intro hw v
  · have hmem : (⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩ : C.MatrixRing) ∈ H := by
      refine diagPair_mem_of_semiprime C hH v w
        (fun m ↦ (fstIdeal C H).mul_mem_right _ _ ((fstIdeal C H).mul_mem_right _ _ (hw v)))
        (fun m ↦ hq.op_smul_mem_tr _ (hq.smul_mem_tr_of_mem_fst (hw v) m.tr))
        (fun m ↦ by
          rw [← smul_comm (C.sndPairing w v) (op (C.fstPairing v w)) m.bl]
          exact (blSubmodule C H).smul_mem _ (hq.op_smul_mem_bl_of_mem_fst m.bl (hw v)))
        fun m ↦ ?_
      rw [← C.sndPairing_smul_right, ← C.sndPairing_smul_right, ← C.fstPairing_smul_eq_sndPairing]
      exact hq.sndPairing_mem_of_mem_right w (hq.smul_mem_tr_of_mem_fst (hw (op m.br • v)) v)
    exact ((mem_twoSidedIdeal_iff_mem_projections C H _).mp hmem).2.2.2
  · have hmem : (⟨C.fstPairing v w, 0, 0, C.sndPairing w v⟩ : C.MatrixRing) ∈ H := by
      refine diagPair_mem_of_semiprime C hH v w (fun m ↦ ?_)
        (fun m ↦ by
          rw [← smul_comm (C.fstPairing v w) (op (C.sndPairing w v)) m.tr]
          exact (trSubmodule C H).smul_mem _ (hq.op_smul_mem_tr_of_mem_snd m.tr (hw v)))
        (fun m ↦ hq.op_smul_mem_bl _ (hq.smul_mem_bl_of_mem_snd (hw v) m.bl))
        (fun m ↦ (sndIdeal C H).mul_mem_right _ _ ((sndIdeal C H).mul_mem_right _ _ (hw v)))
      rw [← C.fstPairing_smul_right, ← C.fstPairing_smul_right, ← C.sndPairing_smul_eq_fstPairing,
        C.sndPairing_balance]
      exact hq.fstPairing_mem_of_mem_right v (hq.smul_mem_bl_of_mem_snd (hw (m.tl • v)) w)
    exact ((mem_twoSidedIdeal_iff_mem_projections C H _).mp hmem).1

/-- Block-ideal form of the first semiprime annihilator equality: if
`blockTwoSidedIdeal C I V₁ W₁ J h` is semiprime, then
`{v : P | ∀ w : Q, C.fstPairing v w ∈ I} = {v : P | ∀ w : Q, C.sndPairing w v ∈ J}`. -/
theorem setOf_forall_fstPairing_mem_eq_of_isSemiprime
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    {h : IsIdealQuadruple C I V₁ W₁ J} (hH : (blockTwoSidedIdeal C I V₁ W₁ J h).IsSemiprime) :
    {v : P | ∀ w : Q, C.fstPairing v w ∈ I} = {v : P | ∀ w : Q, C.sndPairing w v ∈ J} := by
  simpa using setOf_forall_fstPairing_mem_fstIdeal_eq C hH

/-- Block-ideal form of the second semiprime annihilator equality: if
`blockTwoSidedIdeal C I V₁ W₁ J h` is semiprime, then
`{w : Q | ∀ v : P, C.fstPairing v w ∈ I} = {w : Q | ∀ v : P, C.sndPairing w v ∈ J}`. -/
theorem setOf_forall_fstPairing_mem_right_eq_of_isSemiprime
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    {h : IsIdealQuadruple C I V₁ W₁ J} (hH : (blockTwoSidedIdeal C I V₁ W₁ J h).IsSemiprime) :
    {w : Q | ∀ v : P, C.fstPairing v w ∈ I} = {w : Q | ∀ v : P, C.sndPairing w v ∈ J} := by
  simpa using setOf_forall_fstPairing_mem_right_fstIdeal_eq C hH

end ColumnPrimality

/-! ### 3. Counterexample to unguarded column primality and concrete `ℤ₈` example -/

section Examples

/-- The right ideal `{x | x.br = 0}` of the zero-scaled Morita context `K_0(ℚ)`. -/
def brZeroRightIdealRat :
    Submodule (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRingᵐᵒᵖ
      (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing where
  carrier := {x | x.br = 0}
  add_mem' {x y} hx hy := by change x.br + y.br = 0; rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' y x hx := by
    change (x * y.unop).br = 0
    simp only [MatrixRing.mul_br, centralScale_sndPairing_apply, zero_mul, zero_add]
    rw [hx, zero_mul]

/-- Membership characterization for `brZeroRightIdealRat`. -/
@[simp, grind =]
theorem mem_brZeroRightIdealRat_iff {x : (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing} :
    x ∈ brZeroRightIdealRat ↔ x.br = 0 := Iff.rfl

/-- `brZeroRightIdealRat` is a noncommutative prime right ideal of `K_0(ℚ)`. -/
theorem isNoncommPrime_brZeroRightIdealRat : brZeroRightIdealRat.IsNoncommPrime := by
  rw [Submodule.isNoncommPrime_rightIdeal_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ one_ne_zero (htop ▸ Submodule.mem_top :
      (1 : (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing) ∈ brZeroRightIdealRat),
    fun x y hxy ↦ ?_⟩
  have h1 : (x * 1 * y).br = 0 := hxy 1
  simp only [mul_one, MatrixRing.mul_br, centralScale_sndPairing_apply, zero_mul, zero_add] at h1
  exact mul_eq_zero.mp h1

/-- The first-column submodule of `brZeroRightIdealRat` in `K_0(ℚ)` is improper (`⊤`). -/
theorem fstColSubmodule_brZeroRightIdealRat_eq_top :
    fstColSubmodule (centralScale ℚ 0 (Subring.zero_mem _)) brZeroRightIdealRat = ⊤ :=
  eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ ⟨0, 0, rfl⟩

/-- Consequently, `C₁(brZeroRightIdealRat)` is not a noncommutative prime submodule of
`(ℚ × ℚ)_ℚ`. -/
theorem not_isNoncommPrime_fstColSubmodule_brZeroRightIdealRat :
    ¬ (fstColSubmodule (centralScale ℚ 0 (Subring.zero_mem _))
      brZeroRightIdealRat).IsNoncommPrime := by
  rw [fstColSubmodule_brZeroRightIdealRat_eq_top]; exact Submodule.not_isNoncommPrime_top

/-- Refutation of the unguarded column-primality assertion: in `K_0(ℚ)`, there exists a prime
right ideal `U` whose first-column submodule `C₁(U)` is not a prime right submodule. -/
theorem not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat :
    ∃ U : Submodule (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRingᵐᵒᵖ
        (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing,
      U.IsNoncommPrime ∧
        ¬ (fstColSubmodule (centralScale ℚ 0 (Subring.zero_mem _)) U).IsNoncommPrime :=
  ⟨brZeroRightIdealRat, isNoncommPrime_brZeroRightIdealRat,
    not_isNoncommPrime_fstColSubmodule_brZeroRightIdealRat⟩

/-- The right ideal `(4ℤ₈, 4ℤ₈, ℤ₈, ℤ₈)` of the Morita context `K_1(ℤ₈) = (ℤ₈, ℤ₈, ℤ₈, ℤ₈)`. -/
def zmodEightExampleRightIdeal :
    Submodule (centralScale (ZMod 8) 1 (Subring.one_mem _)).MatrixRingᵐᵒᵖ
      (centralScale (ZMod 8) 1 (Subring.one_mem _)).MatrixRing where
  carrier := blockSet (centralScale (ZMod 8) 1 (Subring.one_mem _))
    (Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) : Set (ZMod 8))
    (Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) : Set (ZMod 8)) Set.univ Set.univ
  add_mem' hx hy := ⟨Ideal.add_mem _ hx.1 hy.1, Ideal.add_mem _ hx.2.1 hy.2.1, trivial, trivial⟩
  zero_mem' := ⟨Ideal.zero_mem _, Ideal.zero_mem _, trivial, trivial⟩
  smul_mem' y x hx := by
    rw [MulOpposite.smul_eq_mul_unop]; refine ⟨?_, ?_, trivial, trivial⟩
    · simp only [MatrixRing.mul_tl, centralScale_fstPairing_apply, one_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx.1) (Ideal.mul_mem_right _ _ hx.2.1)
    · simp only [MatrixRing.mul_tr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx.1) (Ideal.mul_mem_right _ _ hx.2.1)

/-- Membership characterization for `zmodEightExampleRightIdeal`. -/
@[simp, grind =]
theorem mem_zmodEightExampleRightIdeal_iff
    {x : (centralScale (ZMod 8) 1 (Subring.one_mem _)).MatrixRing} :
    x ∈ zmodEightExampleRightIdeal ↔
      x.tl ∈ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) ∧
      x.tr ∈ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) := by
  change x.tl ∈ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) ∧
    x.tr ∈ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) ∧ True ∧ True ↔ _; simp

/-- The first-column submodule of `zmodEightExampleRightIdeal` is `4ℤ₈ × ℤ₈`. -/
theorem mem_fstColSubmodule_zmodEightExampleRightIdeal_iff {x : ZMod 8 × ZMod 8} :
    x ∈ fstColSubmodule (centralScale (ZMod 8) 1 (Subring.one_mem _))
        zmodEightExampleRightIdeal ↔
      x.1 ∈ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) := by
  simp only [mem_fstColSubmodule_iff, mem_zmodEightExampleRightIdeal_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨0, 0, h, Ideal.zero_mem _⟩⟩

private lemma two_notMem_span_four_zmod8 :
    (2 : ZMod 8) ∉ Ideal.span ({(4 : ZMod 8)} : Set (ZMod 8)) := by
  rw [Ideal.mem_span_singleton]; rintro ⟨k, hk⟩; revert k hk; decide

/-- The first-column submodule `4ℤ₈ × ℤ₈` of `zmodEightExampleRightIdeal` is not a noncommutative
prime right `ℤ₈`-submodule of `ℤ₈ × ℤ₈` (witnessed by `r = 2` and `m = (2, 2)`). -/
theorem not_isNoncommPrime_fstColSubmodule_zmodEightExampleRightIdeal :
    ¬ (fstColSubmodule (centralScale (ZMod 8) 1 (Subring.one_mem _))
      zmodEightExampleRightIdeal).IsNoncommPrime := by
  rw [Submodule.isNoncommPrime_op_iff]; rintro ⟨_, hprime⟩
  have h2 : ∀ a : ZMod 8,
      op (a * (2 : ZMod 8)) • ((2 : ZMod 8), (2 : ZMod 8)) ∈
        fstColSubmodule (centralScale (ZMod 8) 1 (Subring.one_mem _))
          zmodEightExampleRightIdeal := fun a ↦ by
    rw [mem_fstColSubmodule_zmodEightExampleRightIdeal_iff, Ideal.mem_span_singleton]
    refine ⟨a, ?_⟩
    simp only [Prod.smul_fst, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  rcases hprime (m := ((2 : ZMod 8), (2 : ZMod 8))) (r := (2 : ZMod 8)) h2 with hall | hm
  · have h10 := hall ((1 : ZMod 8), (0 : ZMod 8))
    rw [mem_fstColSubmodule_zmodEightExampleRightIdeal_iff] at h10
    simp only [Prod.smul_fst, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at h10
    exact two_notMem_span_four_zmod8 h10
  · rw [mem_fstColSubmodule_zmodEightExampleRightIdeal_iff] at hm
    exact two_notMem_span_four_zmod8 hm

/-- The right ideal `(4ℤ₈, 4ℤ₈, ℤ₈, ℤ₈)` is not a prime right ideal of `(ℤ₈, ℤ₈, ℤ₈, ℤ₈)`. -/
theorem not_isNoncommPrime_zmodEightExampleRightIdeal :
    ¬ zmodEightExampleRightIdeal.IsNoncommPrime := by
  intro hU
  have hstrict : (centralScale (ZMod 8) 1 (Subring.one_mem _)).IsStrict :=
    (isStrict_centralScale_iff_isUnit (1 : ZMod 8) (Subring.one_mem _)).mpr isUnit_one
  exact not_isNoncommPrime_fstColSubmodule_zmodEightExampleRightIdeal
    (isNoncommPrime_colSubmodules_of_isStrict (centralScale (ZMod 8) 1 (Subring.one_mem _))
      hstrict hU).1

end Examples

end Papers.arxiv_1812_02920
