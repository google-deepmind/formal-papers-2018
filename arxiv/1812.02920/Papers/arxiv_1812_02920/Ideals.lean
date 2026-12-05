module

public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Submodule.NoncommPrime

/-!
# Ideal Structure of a Morita Context

Foundational ideal theory of a generalized `2 × 2` Morita matrix ring `C.MatrixRing` attached to
an `R`-linear Morita pairing `C : Algebra.MoritaPairing R A B P Q`, formalizing Section 1
(`K_s(R)` and block subsets) and Section 2 ( and ) of
Calci, Halicioglu, Harmanci, and Ungor (`arXiv:1812.02920`).

## Main declarations

* `Papers.arxiv_1812_02920.centralScale`,
  `Papers.arxiv_1812_02920.isStrict_centralScale_iff_isUnit`
* `Papers.arxiv_1812_02920.blockSet`, `Papers.arxiv_1812_02920.fstColSet`,
  `Papers.arxiv_1812_02920.sndColSet`, `Papers.arxiv_1812_02920.fstRowSet`,
  `Papers.arxiv_1812_02920.sndRowSet`
* `Papers.arxiv_1812_02920.fstColSubmodule`, `Papers.arxiv_1812_02920.sndColSubmodule`,
  `Papers.arxiv_1812_02920.mk_fstCol_mem_of_mem_fstColSubmodule`,
  `Papers.arxiv_1812_02920.mk_sndCol_mem_of_mem_sndColSubmodule`,
  `Papers.arxiv_1812_02920.rightIdealOfCols`, `Papers.arxiv_1812_02920.rightIdealOrderIso`,
  `Papers.arxiv_1812_02920.exists_rightIdeal_coe_eq_iff`
* `Papers.arxiv_1812_02920.fstRowSubmodule`, `Papers.arxiv_1812_02920.sndRowSubmodule`,
  `Papers.arxiv_1812_02920.leftIdealOfRows`, `Papers.arxiv_1812_02920.leftIdealOrderIso`,
  `Papers.arxiv_1812_02920.exists_leftIdeal_coe_eq_iff`
* `Papers.arxiv_1812_02920.IsIdealQuadruple`, `Papers.arxiv_1812_02920.blockTwoSidedIdeal`,
  `Papers.arxiv_1812_02920.fstIdeal`, `Papers.arxiv_1812_02920.trSubmodule`,
  `Papers.arxiv_1812_02920.blSubmodule`, `Papers.arxiv_1812_02920.sndIdeal`,
  `Papers.arxiv_1812_02920.twoSidedIdealOrderIso`,
  `Papers.arxiv_1812_02920.exists_twoSidedIdeal_coe_eq_iff`

## Source correspondence

* `main.tex` (`arXiv:1812.02920`):
  * Section 1 (`K_s(R)`, lines 117–140): `centralScale`, `centralScale_fstPairing_apply`,
    `centralScale_sndPairing_apply`, `isStrict_centralScale_iff_isUnit`.
  * Section 1 (block subsets, lines 155–171): `blockSet`, `mem_blockSet_iff`.
  * (1)–(3): `fstColSubmodule`, `sndColSubmodule`, `rightIdealOfCols`,
    `rightIdealOrderIso`, `exists_rightIdeal_coe_eq_iff`, `fstRowSubmodule`, `sndRowSubmodule`,
    `leftIdealOfRows`, `leftIdealOrderIso`, `exists_leftIdeal_coe_eq_iff`, `IsIdealQuadruple`,
    `blockTwoSidedIdeal`, `fstIdeal`, `trSubmodule`, `blSubmodule`, `sndIdeal`,
    `isIdealQuadruple_of_twoSidedIdeal`, `blockTwoSidedIdeal_projections`, `twoSidedIdealOrderIso`,
    `exists_twoSidedIdeal_coe_eq_iff`.
  * (1)–(2): `mk_fstCol_mem_of_mem_fstColSubmodule`,
    `mk_fstCol_mem_iff_mem_fstColSubmodule`, `mk_sndCol_mem_of_mem_sndColSubmodule`,
    `mk_sndCol_mem_iff_mem_sndColSubmodule`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

/-! ### 1. Central-scaled Morita pairing `K_s(R)` -/

section CentralScale

/-- The central-scaled Morita pairing `K_s(R)` over `ℤ` for a unital ring `R` and central element
`s ∈ Subring.center R`, with context pairings `(v, w) ↦ s * (v * w)` and
`(w, v) ↦ s * (w * v)`. -/
def centralScale (R : Type*) [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    MoritaPairing ℤ R R R R where
  fstPairing := LinearMap.mk₂ ℤ (fun v w ↦ s * (v * w))
    (fun _ _ _ ↦ by rw [add_mul, mul_add])
    (fun n v w ↦ by simp only [zsmul_eq_mul, ← mul_assoc, (Int.cast_commute n s).eq])
    (fun _ _ _ ↦ by rw [mul_add, mul_add])
    (fun n v w ↦ by
      simp only [zsmul_eq_mul]
      rw [← mul_assoc v (n : R) w, ← (Int.cast_commute n v).eq, mul_assoc (n : R) v w,
        ← mul_assoc s (n : R) (v * w), ← (Int.cast_commute n s).eq, mul_assoc])
  sndPairing := LinearMap.mk₂ ℤ (fun w v ↦ s * (w * v))
    (fun _ _ _ ↦ by rw [add_mul, mul_add])
    (fun n w v ↦ by simp only [zsmul_eq_mul, ← mul_assoc, (Int.cast_commute n s).eq])
    (fun _ _ _ ↦ by rw [mul_add, mul_add])
    (fun n w v ↦ by
      simp only [zsmul_eq_mul]
      rw [← mul_assoc w (n : R) v, ← (Int.cast_commute n w).eq, mul_assoc (n : R) w v,
        ← mul_assoc s (n : R) (w * v), ← (Int.cast_commute n s).eq, mul_assoc])
  fstPairing_smul_left a p q := by
    have ha : a * s = s * a := Subring.mem_center_iff.mp hs a
    change s * (a * p * q) = a * (s * (p * q))
    rw [← mul_assoc s (a * p) q, ← mul_assoc s a p, ← ha, mul_assoc, mul_assoc]
  fstPairing_smul_right a p q := by
    change s * (p * (q * a)) = s * (p * q) * a; simp only [mul_assoc]
  fstPairing_balance b p q := by
    change s * (p * b * q) = s * (p * (b * q)); simp only [mul_assoc]
  sndPairing_smul_left b q p := by
    have hb : b * s = s * b := Subring.mem_center_iff.mp hs b
    change s * (b * q * p) = b * (s * (q * p))
    rw [← mul_assoc s (b * q) p, ← mul_assoc s b q, ← hb, mul_assoc, mul_assoc]
  sndPairing_smul_right b q p := by
    change s * (q * (p * b)) = s * (q * p) * b; simp only [mul_assoc]
  sndPairing_balance a q p := by
    change s * (q * a * p) = s * (q * (a * p)); simp only [mul_assoc]
  fstPairing_smul_eq_sndPairing p p' q := by
    have hp : p * s = s * p := Subring.mem_center_iff.mp hs p
    change s * (p * q) * p' = p * (s * (q * p'))
    rw [← mul_assoc p s, hp, mul_assoc, mul_assoc, mul_assoc]
  sndPairing_smul_eq_fstPairing q q' p := by
    have hq : q * s = s * q := Subring.mem_center_iff.mp hs q
    change s * (q * p) * q' = q * (s * (p * q'))
    rw [← mul_assoc q s, hq, mul_assoc, mul_assoc, mul_assoc]

/-- Evaluation of the first pairing of `centralScale R s hs`. -/
@[simp, grind =]
theorem centralScale_fstPairing_apply {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R)
    (v w : R) : (centralScale R s hs).fstPairing v w = s * (v * w) := rfl

/-- Evaluation of the second pairing of `centralScale R s hs`. -/
@[simp, grind =]
theorem centralScale_sndPairing_apply {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R)
    (w v : R) : (centralScale R s hs).sndPairing w v = s * (w * v) := rfl

/-- The central-scaled Morita pairing `centralScale R s hs` is strict if and only if `s` is a unit
in `R`. -/
theorem isStrict_centralScale_iff_isUnit {R : Type*} [Ring R] (s : R) (hs : s ∈ Subring.center R) :
    (centralScale R s hs).IsStrict ↔ IsUnit s := by
  rw [isStrict_iff]
  constructor
  · rintro ⟨h1, _⟩
    obtain ⟨n, p, q, hsum⟩ := (centralScale R s hs).mem_fstTraceIdeal_iff.mp h1
    let t : R := ∑ i, p i * q i
    have hst : s * t = 1 := by simpa [t, Finset.mul_sum] using hsum
    exact ⟨⟨s, t, hst, by rw [Subring.mem_center_iff.mp hs t, hst]⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 : (centralScale R (u : R) hs).fstPairing (↑u⁻¹ : R) 1 = 1 := by simp
      exact h1 ▸ (centralScale R (u : R) hs).fstPairing_mem_fstTraceIdeal (↑u⁻¹ : R) 1
    · have h1 : (centralScale R (u : R) hs).sndPairing (↑u⁻¹ : R) 1 = 1 := by simp
      exact h1 ▸ (centralScale R (u : R) hs).sndPairing_mem_sndTraceIdeal (↑u⁻¹ : R) 1

end CentralScale

/-! ### 2. Block subsets, column/row sets, and ideal quadruple predicate -/

section BlockAndQuadrupleDefs

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- The block subset of `C.MatrixRing` with entries in `I`, `V₁`, `W₁`, and `J`. -/
def blockSet (I : Set A) (V₁ : Set P) (W₁ : Set Q) (J : Set B) : Set C.MatrixRing :=
  {x | x.tl ∈ I ∧ x.tr ∈ V₁ ∧ x.bl ∈ W₁ ∧ x.br ∈ J}

/-- Definitional unfolding of `blockSet`. -/
theorem blockSet_def (I : Set A) (V₁ : Set P) (W₁ : Set Q) (J : Set B) :
    blockSet C I V₁ W₁ J = {x | x.tl ∈ I ∧ x.tr ∈ V₁ ∧ x.bl ∈ W₁ ∧ x.br ∈ J} := rfl

/-- Membership characterization for `blockSet`. -/
@[simp, grind =]
theorem mem_blockSet_iff {I : Set A} {V₁ : Set P} {W₁ : Set Q} {J : Set B} {x : C.MatrixRing} :
    x ∈ blockSet C I V₁ W₁ J ↔ x.tl ∈ I ∧ x.tr ∈ V₁ ∧ x.bl ∈ W₁ ∧ x.br ∈ J := Iff.rfl

/-- The set `C₁(U) ⊆ A × Q` of first columns of matrices belonging to `U ⊆ C.MatrixRing`. -/
def fstColSet (U : Set C.MatrixRing) : Set (A × Q) :=
  {x | ∃ (p : P) (b : B), (⟨x.1, p, x.2, b⟩ : C.MatrixRing) ∈ U}

/-- Definitional unfolding of `fstColSet`. -/
theorem fstColSet_def (U : Set C.MatrixRing) :
    fstColSet C U = {x | ∃ (p : P) (b : B), (⟨x.1, p, x.2, b⟩ : C.MatrixRing) ∈ U} := rfl

/-- Membership characterization for `fstColSet`. -/
@[simp, grind =]
theorem mem_fstColSet_iff {U : Set C.MatrixRing} {x : A × Q} :
    x ∈ fstColSet C U ↔ ∃ (p : P) (b : B), (⟨x.1, p, x.2, b⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- The set `C₂(U) ⊆ P × B` of second columns of matrices belonging to `U ⊆ C.MatrixRing`. -/
def sndColSet (U : Set C.MatrixRing) : Set (P × B) :=
  {y | ∃ (a : A) (q : Q), (⟨a, y.1, q, y.2⟩ : C.MatrixRing) ∈ U}

/-- Definitional unfolding of `sndColSet`. -/
theorem sndColSet_def (U : Set C.MatrixRing) :
    sndColSet C U = {y | ∃ (a : A) (q : Q), (⟨a, y.1, q, y.2⟩ : C.MatrixRing) ∈ U} := rfl

/-- Membership characterization for `sndColSet`. -/
@[simp, grind =]
theorem mem_sndColSet_iff {U : Set C.MatrixRing} {y : P × B} :
    y ∈ sndColSet C U ↔ ∃ (a : A) (q : Q), (⟨a, y.1, q, y.2⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- The set `R₁(U) ⊆ A × P` of first rows of matrices belonging to `U ⊆ C.MatrixRing`. -/
def fstRowSet (U : Set C.MatrixRing) : Set (A × P) :=
  {x | ∃ (q : Q) (b : B), (⟨x.1, x.2, q, b⟩ : C.MatrixRing) ∈ U}

/-- Definitional unfolding of `fstRowSet`. -/
theorem fstRowSet_def (U : Set C.MatrixRing) :
    fstRowSet C U = {x | ∃ (q : Q) (b : B), (⟨x.1, x.2, q, b⟩ : C.MatrixRing) ∈ U} := rfl

/-- Membership characterization for `fstRowSet`. -/
@[simp, grind =]
theorem mem_fstRowSet_iff {U : Set C.MatrixRing} {x : A × P} :
    x ∈ fstRowSet C U ↔ ∃ (q : Q) (b : B), (⟨x.1, x.2, q, b⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- The set `R₂(U) ⊆ Q × B` of second rows of matrices belonging to `U ⊆ C.MatrixRing`. -/
def sndRowSet (U : Set C.MatrixRing) : Set (Q × B) :=
  {y | ∃ (a : A) (p : P), (⟨a, p, y.1, y.2⟩ : C.MatrixRing) ∈ U}

/-- Definitional unfolding of `sndRowSet`. -/
theorem sndRowSet_def (U : Set C.MatrixRing) :
    sndRowSet C U = {y | ∃ (a : A) (p : P), (⟨a, p, y.1, y.2⟩ : C.MatrixRing) ∈ U} := rfl

/-- Membership characterization for `sndRowSet`. -/
@[simp, grind =]
theorem mem_sndRowSet_iff {U : Set C.MatrixRing} {y : Q × B} :
    y ∈ sndRowSet C U ↔ ∃ (a : A) (p : P), (⟨a, p, y.1, y.2⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- Compatibility conditions characterizing when `(I, V₁, W₁, J)` forms a two-sided ideal
`blockSet C I V₁ W₁ J` of `C.MatrixRing`. -/
structure IsIdealQuadruple (I : TwoSidedIdeal A) (V₁ : Submodule A P) (W₁ : Submodule B Q)
    (J : TwoSidedIdeal B) : Prop where
  /-- Right `B`-stability of `V₁` (`V₁ S ⊆ V₁`). -/
  op_smul_mem_tr : ∀ (b : B) {p : P}, p ∈ V₁ → op b • p ∈ V₁
  /-- Right `A`-stability of `W₁` (`W₁ R ⊆ W₁`). -/
  op_smul_mem_bl : ∀ (a : A) {q : Q}, q ∈ W₁ → op a • q ∈ W₁
  /-- `V₁ W ⊆ I`. -/
  fstPairing_mem_of_mem_left : ∀ {p : P}, p ∈ V₁ → ∀ q : Q, C.fstPairing p q ∈ I
  /-- `W₁ V ⊆ J`. -/
  sndPairing_mem_of_mem_left : ∀ {q : Q}, q ∈ W₁ → ∀ p : P, C.sndPairing q p ∈ J
  /-- `I V ⊆ V₁`. -/
  smul_mem_tr_of_mem_fst : ∀ {a : A}, a ∈ I → ∀ p : P, a • p ∈ V₁
  /-- `J W ⊆ W₁`. -/
  smul_mem_bl_of_mem_snd : ∀ {b : B}, b ∈ J → ∀ q : Q, b • q ∈ W₁
  /-- `V W₁ ⊆ I`. -/
  fstPairing_mem_of_mem_right : ∀ (p : P) {q : Q}, q ∈ W₁ → C.fstPairing p q ∈ I
  /-- `W V₁ ⊆ J`. -/
  sndPairing_mem_of_mem_right : ∀ (q : Q) {p : P}, p ∈ V₁ → C.sndPairing q p ∈ J
  /-- `V J ⊆ V₁`. -/
  op_smul_mem_tr_of_mem_snd : ∀ (p : P) {b : B}, b ∈ J → op b • p ∈ V₁
  /-- `W I ⊆ W₁`. -/
  op_smul_mem_bl_of_mem_fst : ∀ (q : Q) {a : A}, a ∈ I → op a • q ∈ W₁

/-- Equivalence characterization of `IsIdealQuadruple`. -/
theorem isIdealQuadruple_iff {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q}
    {J : TwoSidedIdeal B} :
    IsIdealQuadruple C I V₁ W₁ J ↔
      (∀ (b : B) {p : P}, p ∈ V₁ → op b • p ∈ V₁) ∧
      (∀ (a : A) {q : Q}, q ∈ W₁ → op a • q ∈ W₁) ∧
      (∀ {p : P}, p ∈ V₁ → ∀ q : Q, C.fstPairing p q ∈ I) ∧
      (∀ {q : Q}, q ∈ W₁ → ∀ p : P, C.sndPairing q p ∈ J) ∧
      (∀ {a : A}, a ∈ I → ∀ p : P, a • p ∈ V₁) ∧
      (∀ {b : B}, b ∈ J → ∀ q : Q, b • q ∈ W₁) ∧
      (∀ (p : P) {q : Q}, q ∈ W₁ → C.fstPairing p q ∈ I) ∧
      (∀ (q : Q) {p : P}, p ∈ V₁ → C.sndPairing q p ∈ J) ∧
      (∀ (p : P) {b : B}, b ∈ J → op b • p ∈ V₁) ∧
      (∀ (q : Q) {a : A}, a ∈ I → op a • q ∈ W₁) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

end BlockAndQuadrupleDefs

/-! ### 3. Right ideals, left ideals, and two-sided ideals in `C.MatrixRing` -/

section IdealStructure

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-! #### 3.1. Right ideals and column submodules -/

/-- The right `A`-submodule `C₁(U) ≤ (A × Q)_A` of first columns of a right ideal `U` of
`C.MatrixRing`. -/
def fstColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) : Submodule Aᵐᵒᵖ (A × Q) where
  carrier := fstColSet C (U : Set C.MatrixRing)
  add_mem' := by
    rintro ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ ⟨p₁, b₁, h₁⟩ ⟨p₂, b₂, h₂⟩; exact ⟨p₁ + p₂, b₁ + b₂, U.add_mem h₁ h₂⟩
  zero_mem' := ⟨0, 0, U.zero_mem⟩
  smul_mem' r := by
    rintro ⟨a, q⟩ ⟨p, b, h⟩; refine ⟨0, 0, ?_⟩
    have hmul := U.smul_mem (op (⟨r.unop, 0, 0, 0⟩ : C.MatrixRing)) h
    rwa [show op (⟨r.unop, 0, 0, 0⟩ : C.MatrixRing) • (⟨a, p, q, b⟩ : C.MatrixRing) =
        ⟨r • a, 0, r • q, 0⟩ by
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ext <;> simp [MulOpposite.smul_eq_mul_unop]] at hmul

/-- Underlying set of `fstColSubmodule`. -/
@[simp, grind =]
theorem coe_fstColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    (fstColSubmodule C U : Set (A × Q)) = fstColSet C (U : Set C.MatrixRing) := rfl

/-- Membership characterization for `fstColSubmodule`. -/
@[simp, grind =]
theorem mem_fstColSubmodule_iff {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} {x : A × Q} :
    x ∈ fstColSubmodule C U ↔ ∃ (p : P) (b : B), (⟨x.1, p, x.2, b⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- The right `B`-submodule `C₂(U) ≤ (P × B)_B` of second columns of a right ideal `U` of
`C.MatrixRing`. -/
def sndColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) : Submodule Bᵐᵒᵖ (P × B) where
  carrier := sndColSet C (U : Set C.MatrixRing)
  add_mem' := by
    rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ ⟨a₁, q₁, h₁⟩ ⟨a₂, q₂, h₂⟩; exact ⟨a₁ + a₂, q₁ + q₂, U.add_mem h₁ h₂⟩
  zero_mem' := ⟨0, 0, U.zero_mem⟩
  smul_mem' s := by
    rintro ⟨p, b⟩ ⟨a, q, h⟩; refine ⟨0, 0, ?_⟩
    have hmul := U.smul_mem (op (⟨0, 0, 0, s.unop⟩ : C.MatrixRing)) h
    rwa [show op (⟨0, 0, 0, s.unop⟩ : C.MatrixRing) • (⟨a, p, q, b⟩ : C.MatrixRing) =
        ⟨0, s • p, 0, s • b⟩ by
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ext <;> simp [MulOpposite.smul_eq_mul_unop]] at hmul

/-- Underlying set of `sndColSubmodule`. -/
@[simp, grind =]
theorem coe_sndColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    (sndColSubmodule C U : Set (P × B)) = sndColSet C (U : Set C.MatrixRing) := rfl

/-- Membership characterization for `sndColSubmodule`. -/
@[simp, grind =]
theorem mem_sndColSubmodule_iff {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing} {y : P × B} :
    y ∈ sndColSubmodule C U ↔ ∃ (a : A) (q : Q), (⟨a, y.1, q, y.2⟩ : C.MatrixRing) ∈ U := Iff.rfl

/-- If `(r, w) ∈ C₁(U)` for a right ideal `U`, then `⟨r, 0, w, 0⟩ ∈ U`. -/
theorem mk_fstCol_mem_of_mem_fstColSubmodule {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    {r : A} {w : Q} (h : (r, w) ∈ fstColSubmodule C U) :
    (⟨r, 0, w, 0⟩ : C.MatrixRing) ∈ U := by
  obtain ⟨v, s, hmem⟩ := h; have hmul := U.smul_mem (op C.diagFst) hmem
  rwa [show op C.diagFst • (⟨r, v, w, s⟩ : C.MatrixRing) = ⟨r, 0, w, 0⟩ by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul

/-- Equivalence between `⟨r, 0, w, 0⟩ ∈ U` and `(r, w) ∈ C₁(U)` for a right ideal `U`. -/
@[simp, grind =]
theorem mk_fstCol_mem_iff_mem_fstColSubmodule {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    {r : A} {w : Q} :
    (⟨r, 0, w, 0⟩ : C.MatrixRing) ∈ U ↔ (r, w) ∈ fstColSubmodule C U :=
  ⟨fun h ↦ ⟨0, 0, h⟩, mk_fstCol_mem_of_mem_fstColSubmodule C⟩

/-- If `(v, s) ∈ C₂(U)` for a right ideal `U`, then `⟨0, v, 0, s⟩ ∈ U`. -/
theorem mk_sndCol_mem_of_mem_sndColSubmodule {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    {v : P} {s : B} (h : (v, s) ∈ sndColSubmodule C U) :
    (⟨0, v, 0, s⟩ : C.MatrixRing) ∈ U := by
  obtain ⟨r, w, hmem⟩ := h; have hmul := U.smul_mem (op C.diagSnd) hmem
  rwa [show op C.diagSnd • (⟨r, v, w, s⟩ : C.MatrixRing) = ⟨0, v, 0, s⟩ by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul

/-- Equivalence between `⟨0, v, 0, s⟩ ∈ U` and `(v, s) ∈ C₂(U)` for a right ideal `U`. -/
@[simp, grind =]
theorem mk_sndCol_mem_iff_mem_sndColSubmodule {U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing}
    {v : P} {s : B} :
    (⟨0, v, 0, s⟩ : C.MatrixRing) ∈ U ↔ (v, s) ∈ sndColSubmodule C U :=
  ⟨fun h ↦ ⟨0, 0, h⟩, mk_sndCol_mem_of_mem_sndColSubmodule C⟩

/-- Compatibility `C₁(U) V ⊆ C₂(U)` for any right ideal `U` of `C.MatrixRing`. -/
theorem smul_sndPairing_mem_sndColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing)
    {x : A × Q} (hx : x ∈ fstColSubmodule C U) (v : P) :
    (x.1 • v, C.sndPairing x.2 v) ∈ sndColSubmodule C U := by
  have hmul := U.smul_mem (op (⟨0, v, 0, 0⟩ : C.MatrixRing))
    (mk_fstCol_mem_of_mem_fstColSubmodule C hx)
  rw [show op (⟨0, v, 0, 0⟩ : C.MatrixRing) • (⟨x.1, 0, x.2, 0⟩ : C.MatrixRing) =
      ⟨0, x.1 • v, 0, C.sndPairing x.2 v⟩ by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul
  exact (mk_sndCol_mem_iff_mem_sndColSubmodule C (U := U)).mp hmul

/-- Compatibility `C₂(U) W ⊆ C₁(U)` for any right ideal `U` of `C.MatrixRing`. -/
theorem fstPairing_smul_mem_fstColSubmodule (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing)
    {y : P × B} (hy : y ∈ sndColSubmodule C U) (w : Q) :
    (C.fstPairing y.1 w, y.2 • w) ∈ fstColSubmodule C U := by
  have hmul := U.smul_mem (op (⟨0, 0, w, 0⟩ : C.MatrixRing))
    (mk_sndCol_mem_of_mem_sndColSubmodule C hy)
  rw [show op (⟨0, 0, w, 0⟩ : C.MatrixRing) • (⟨0, y.1, 0, y.2⟩ : C.MatrixRing) =
      ⟨C.fstPairing y.1 w, 0, y.2 • w, 0⟩ by
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul
  exact (mk_fstCol_mem_iff_mem_fstColSubmodule C (U := U)).mp hmul

/-- Column decomposition of a right ideal `U` of `C.MatrixRing`. -/
theorem mem_rightIdeal_iff_mem_cols (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing)
    (x : C.MatrixRing) :
    x ∈ U ↔ (x.tl, x.bl) ∈ fstColSubmodule C U ∧ (x.tr, x.br) ∈ sndColSubmodule C U := by
  refine ⟨fun hx ↦ ⟨⟨x.tr, x.br, hx⟩, ⟨x.tl, x.bl, hx⟩⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact (show (⟨x.tl, 0, x.bl, 0⟩ : C.MatrixRing) + ⟨0, x.tr, 0, x.br⟩ = x by ext <;> simp) ▸
    U.add_mem (mk_fstCol_mem_of_mem_fstColSubmodule C h₁)
      (mk_sndCol_mem_of_mem_sndColSubmodule C h₂)

/-- Construct the right ideal of `C.MatrixRing` associated to a compatible pair of column
submodules `C₁ ≤ (A × Q)_A` and `C₂ ≤ (P × B)_B` satisfying `C₁ V ⊆ C₂` and `C₂ W ⊆ C₁`. -/
def rightIdealOfCols (C₁ : Submodule Aᵐᵒᵖ (A × Q)) (C₂ : Submodule Bᵐᵒᵖ (P × B))
    (h₁₂ : ∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂)
    (h₂₁ : ∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁) :
    Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing where
  carrier := {x | (x.tl, x.bl) ∈ C₁ ∧ (x.tr, x.br) ∈ C₂}
  add_mem' hx hy := ⟨C₁.add_mem hx.1 hy.1, C₂.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨C₁.zero_mem, C₂.zero_mem⟩
  smul_mem' y x hx := by
    rw [MulOpposite.smul_eq_mul_unop]
    have h1 : ((x * y.unop).tl, (x * y.unop).bl) =
        op y.unop.tl • (x.tl, x.bl) + (C.fstPairing x.tr y.unop.bl, x.br • y.unop.bl) := by
      ext <;> simp [MulOpposite.smul_eq_mul_unop]
    have h2 : ((x * y.unop).tr, (x * y.unop).br) =
        (x.tl • y.unop.tr, C.sndPairing x.bl y.unop.tr) + op y.unop.br • (x.tr, x.br) := by
      ext <;> simp [MulOpposite.smul_eq_mul_unop]
    exact ⟨h1 ▸ C₁.add_mem (C₁.smul_mem (op y.unop.tl) hx.1) (h₂₁ _ hx.2 y.unop.bl),
      h2 ▸ C₂.add_mem (h₁₂ _ hx.1 y.unop.tr) (C₂.smul_mem (op y.unop.br) hx.2)⟩

/-- Definitional unfolding of `rightIdealOfCols`. -/
theorem rightIdealOfCols_def (C₁ : Submodule Aᵐᵒᵖ (A × Q)) (C₂ : Submodule Bᵐᵒᵖ (P × B))
    (h₁₂ : ∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂)
    (h₂₁ : ∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁) :
    (rightIdealOfCols C C₁ C₂ h₁₂ h₂₁ : Set C.MatrixRing) =
      {x | (x.tl, x.bl) ∈ C₁ ∧ (x.tr, x.br) ∈ C₂} := rfl

/-- Membership characterization for `rightIdealOfCols`. -/
@[simp, grind =]
theorem mem_rightIdealOfCols_iff {C₁ : Submodule Aᵐᵒᵖ (A × Q)} {C₂ : Submodule Bᵐᵒᵖ (P × B)}
    {h₁₂ : ∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂}
    {h₂₁ : ∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁} {x : C.MatrixRing} :
    x ∈ rightIdealOfCols C C₁ C₂ h₁₂ h₂₁ ↔ (x.tl, x.bl) ∈ C₁ ∧ (x.tr, x.br) ∈ C₂ := Iff.rfl

/-- First column submodule of `rightIdealOfCols`. -/
@[simp, grind =]
theorem fstColSubmodule_rightIdealOfCols (C₁ : Submodule Aᵐᵒᵖ (A × Q))
    (C₂ : Submodule Bᵐᵒᵖ (P × B))
    (h₁₂ : ∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂)
    (h₂₁ : ∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁) :
    fstColSubmodule C (rightIdealOfCols C C₁ C₂ h₁₂ h₂₁) = C₁ := by
  ext ⟨a, q⟩; simp only [mem_fstColSubmodule_iff, mem_rightIdealOfCols_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨0, 0, h, C₂.zero_mem⟩⟩

/-- Second column submodule of `rightIdealOfCols`. -/
@[simp, grind =]
theorem sndColSubmodule_rightIdealOfCols (C₁ : Submodule Aᵐᵒᵖ (A × Q))
    (C₂ : Submodule Bᵐᵒᵖ (P × B))
    (h₁₂ : ∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂)
    (h₂₁ : ∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁) :
    sndColSubmodule C (rightIdealOfCols C C₁ C₂ h₁₂ h₂₁) = C₂ := by
  ext ⟨p, b⟩; simp only [mem_sndColSubmodule_iff, mem_rightIdealOfCols_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨0, 0, C₁.zero_mem, h⟩⟩

/-- Reconstructing a right ideal `U` from its column submodules `C₁(U)` and `C₂(U)` recovers
`U`. -/
theorem rightIdealOfCols_colSubmodules (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    rightIdealOfCols C (fstColSubmodule C U) (sndColSubmodule C U)
      (fun _ hx v ↦ smul_sndPairing_mem_sndColSubmodule C U hx v)
      (fun _ hy w ↦ fstPairing_smul_mem_fstColSubmodule C U hy w) = U := by
  ext x; exact (mem_rightIdeal_iff_mem_cols C U x).symm

/-- Order isomorphism identifying right ideals of `C.MatrixRing` with compatible pairs of column
submodules `(C₁, C₂)` satisfying `C₁ V ⊆ C₂` and `C₂ W ⊆ C₁`. -/
def rightIdealOrderIso :
    Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing ≃o
      {p : Submodule Aᵐᵒᵖ (A × Q) × Submodule Bᵐᵒᵖ (P × B) //
        (∀ x ∈ p.1, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ p.2) ∧
        (∀ y ∈ p.2, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ p.1)} where
  toFun U := ⟨(fstColSubmodule C U, sndColSubmodule C U),
    fun _ hx v ↦ smul_sndPairing_mem_sndColSubmodule C U hx v,
    fun _ hy w ↦ fstPairing_smul_mem_fstColSubmodule C U hy w⟩
  invFun p := rightIdealOfCols C p.1.1 p.1.2 p.2.1 p.2.2
  left_inv U := rightIdealOfCols_colSubmodules C U
  right_inv p := Subtype.ext <| Prod.ext
    (fstColSubmodule_rightIdealOfCols C p.1.1 p.1.2 p.2.1 p.2.2)
    (sndColSubmodule_rightIdealOfCols C p.1.1 p.1.2 p.2.1 p.2.2)
  map_rel_iff' {U₁ U₂} :=
    ⟨fun ⟨h₁, h₂⟩ x hx ↦ by
      rw [mem_rightIdeal_iff_mem_cols] at hx ⊢; exact ⟨h₁ hx.1, h₂ hx.2⟩,
      fun hle ↦ ⟨fun _ ⟨p, b, hx⟩ ↦ ⟨p, b, hle hx⟩, fun _ ⟨a, q, hx⟩ ↦ ⟨a, q, hle hx⟩⟩⟩

/-- Evaluation of `rightIdealOrderIso`. -/
@[simp, grind =]
theorem rightIdealOrderIso_apply (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    (rightIdealOrderIso C U).1 = (fstColSubmodule C U, sndColSubmodule C U) := rfl

/-- Evaluation of `rightIdealOrderIso.symm`. -/
@[simp, grind =]
theorem rightIdealOrderIso_symm_apply
    (p : {p : Submodule Aᵐᵒᵖ (A × Q) × Submodule Bᵐᵒᵖ (P × B) //
      (∀ x ∈ p.1, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ p.2) ∧
      (∀ y ∈ p.2, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ p.1)}) :
    (rightIdealOrderIso C).symm p = rightIdealOfCols C p.1.1 p.1.2 p.2.1 p.2.2 := rfl

/-- Set-level characterization of right ideals of `C.MatrixRing`. -/
theorem exists_rightIdeal_coe_eq_iff (U : Set C.MatrixRing) :
    (∃ U' : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing, (U' : Set C.MatrixRing) = U) ↔
      ∃ (C₁ : Submodule Aᵐᵒᵖ (A × Q)) (C₂ : Submodule Bᵐᵒᵖ (P × B)),
        (∀ x ∈ C₁, ∀ v : P, (x.1 • v, C.sndPairing x.2 v) ∈ C₂) ∧
        (∀ y ∈ C₂, ∀ w : Q, (C.fstPairing y.1 w, y.2 • w) ∈ C₁) ∧
        U = {x : C.MatrixRing | (x.tl, x.bl) ∈ C₁ ∧ (x.tr, x.br) ∈ C₂} :=
  ⟨fun ⟨U', hU'⟩ ↦ hU' ▸ ⟨fstColSubmodule C U', sndColSubmodule C U',
    fun _ hx v ↦ smul_sndPairing_mem_sndColSubmodule C U' hx v,
    fun _ hy w ↦ fstPairing_smul_mem_fstColSubmodule C U' hy w,
    Set.ext fun x ↦ mem_rightIdeal_iff_mem_cols C U' x⟩,
    fun ⟨C₁, C₂, h₁₂, h₂₁, hU⟩ ↦ ⟨rightIdealOfCols C C₁ C₂ h₁₂ h₂₁, hU.symm⟩⟩

/-- `C₁(U) = ⊤` if and only if `C.diagFst ∈ U` and every `⟨0, 0, w, 0⟩ ∈ U`. -/
theorem fstColSubmodule_eq_top_iff (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    fstColSubmodule C U = ⊤ ↔ C.diagFst ∈ U ∧ ∀ w : Q, (⟨0, 0, w, 0⟩ : C.MatrixRing) ∈ U := by
  have hd : C.diagFst = ⟨1, 0, 0, 0⟩ := by ext <;> simp
  constructor
  · intro htop
    refine ⟨?_, fun w ↦
      (mk_fstCol_mem_iff_mem_fstColSubmodule C (U := U)).mpr (htop ▸ Submodule.mem_top)⟩
    rw [hd]; exact (mk_fstCol_mem_iff_mem_fstColSubmodule C (U := U)).mpr (htop ▸ Submodule.mem_top)
  · rintro ⟨h1, hw⟩; rw [eq_top_iff]; rintro ⟨a, w⟩ _
    rw [← mk_fstCol_mem_iff_mem_fstColSubmodule]
    have ha : (⟨a, 0, 0, 0⟩ : C.MatrixRing) ∈ U := by
      have hmul := U.smul_mem (op (⟨a, 0, 0, 0⟩ : C.MatrixRing)) h1
      rwa [show op (⟨a, 0, 0, 0⟩ : C.MatrixRing) • C.diagFst = ⟨a, 0, 0, 0⟩ by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul
    exact (show (⟨a, 0, 0, 0⟩ : C.MatrixRing) + ⟨0, 0, w, 0⟩ = ⟨a, 0, w, 0⟩ by ext <;> simp) ▸
      U.add_mem ha (hw w)

/-- `C₂(U) = ⊤` if and only if `C.diagSnd ∈ U` and every `⟨0, v, 0, 0⟩ ∈ U`. -/
theorem sndColSubmodule_eq_top_iff (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    sndColSubmodule C U = ⊤ ↔ C.diagSnd ∈ U ∧ ∀ v : P, (⟨0, v, 0, 0⟩ : C.MatrixRing) ∈ U := by
  have hd : C.diagSnd = ⟨0, 0, 0, 1⟩ := by ext <;> simp
  constructor
  · intro htop
    refine ⟨?_, fun v ↦
      (mk_sndCol_mem_iff_mem_sndColSubmodule C (U := U)).mpr (htop ▸ Submodule.mem_top)⟩
    rw [hd]; exact (mk_sndCol_mem_iff_mem_sndColSubmodule C (U := U)).mpr (htop ▸ Submodule.mem_top)
  · rintro ⟨h1, hv⟩; rw [eq_top_iff]; rintro ⟨v, b⟩ _
    rw [← mk_sndCol_mem_iff_mem_sndColSubmodule]
    have hb : (⟨0, 0, 0, b⟩ : C.MatrixRing) ∈ U := by
      have hmul := U.smul_mem (op (⟨0, 0, 0, b⟩ : C.MatrixRing)) h1
      rwa [show op (⟨0, 0, 0, b⟩ : C.MatrixRing) • C.diagSnd = ⟨0, 0, 0, b⟩ by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ext <;> simp] at hmul
    exact (show (⟨0, v, 0, 0⟩ : C.MatrixRing) + ⟨0, 0, 0, b⟩ = ⟨0, v, 0, b⟩ by ext <;> simp) ▸
      U.add_mem (hv v) hb

/-- A right ideal `U` of `C.MatrixRing` equals `⊤` iff both `C₁(U)` and `C₂(U)` equal `⊤`. -/
theorem rightIdeal_eq_top_iff_cols_eq_top (U : Submodule C.MatrixRingᵐᵒᵖ C.MatrixRing) :
    U = ⊤ ↔ fstColSubmodule C U = ⊤ ∧ sndColSubmodule C U = ⊤ := by
  constructor
  · rintro rfl
    exact ⟨eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ ⟨0, 0, Submodule.mem_top⟩,
      eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ ⟨0, 0, Submodule.mem_top⟩⟩
  · rintro ⟨h₁, h₂⟩
    have h1 : (1 : C.MatrixRing) ∈ U := C.diagFst_add_diagSnd ▸ U.add_mem
      ((fstColSubmodule_eq_top_iff C U).mp h₁).1 ((sndColSubmodule_eq_top_iff C U).mp h₂).1
    exact eq_top_iff.mpr fun x _ ↦ by
      simpa [MulOpposite.smul_eq_mul_unop] using U.smul_mem (op x) h1

/-! #### 3.2. Left ideals and row submodules -/

/-- The left `A`-submodule `R₁(L) ≤ _A(A × P)` of first rows of a left ideal `L` of
`C.MatrixRing`. -/
def fstRowSubmodule (L : Ideal C.MatrixRing) : Submodule A (A × P) where
  carrier := fstRowSet C (L : Set C.MatrixRing)
  add_mem' := by
    rintro ⟨a₁, p₁⟩ ⟨a₂, p₂⟩ ⟨q₁, b₁, h₁⟩ ⟨q₂, b₂, h₂⟩; exact ⟨q₁ + q₂, b₁ + b₂, L.add_mem h₁ h₂⟩
  zero_mem' := ⟨0, 0, L.zero_mem⟩
  smul_mem' r := by
    rintro ⟨a, p⟩ ⟨q, b, h⟩; refine ⟨0, 0, ?_⟩
    have hmul := L.mul_mem_left (⟨r, 0, 0, 0⟩ : C.MatrixRing) h
    rwa [show (⟨r, 0, 0, 0⟩ : C.MatrixRing) * ⟨a, p, q, b⟩ = ⟨r * a, r • p, 0, 0⟩ by
      ext <;> simp] at hmul

/-- Underlying set of `fstRowSubmodule`. -/
@[simp, grind =]
theorem coe_fstRowSubmodule (L : Ideal C.MatrixRing) :
    (fstRowSubmodule C L : Set (A × P)) = fstRowSet C (L : Set C.MatrixRing) := rfl

/-- Membership characterization for `fstRowSubmodule`. -/
@[simp, grind =]
theorem mem_fstRowSubmodule_iff {L : Ideal C.MatrixRing} {x : A × P} :
    x ∈ fstRowSubmodule C L ↔ ∃ (q : Q) (b : B), (⟨x.1, x.2, q, b⟩ : C.MatrixRing) ∈ L := Iff.rfl

/-- The left `B`-submodule `R₂(L) ≤ _B(Q × B)` of second rows of a left ideal `L` of
`C.MatrixRing`. -/
def sndRowSubmodule (L : Ideal C.MatrixRing) : Submodule B (Q × B) where
  carrier := sndRowSet C (L : Set C.MatrixRing)
  add_mem' := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ ⟨a₁, p₁, h₁⟩ ⟨a₂, p₂, h₂⟩; exact ⟨a₁ + a₂, p₁ + p₂, L.add_mem h₁ h₂⟩
  zero_mem' := ⟨0, 0, L.zero_mem⟩
  smul_mem' s := by
    rintro ⟨q, b⟩ ⟨a, p, h⟩; refine ⟨0, 0, ?_⟩
    have hmul := L.mul_mem_left (⟨0, 0, 0, s⟩ : C.MatrixRing) h
    rwa [show (⟨0, 0, 0, s⟩ : C.MatrixRing) * ⟨a, p, q, b⟩ = ⟨0, 0, s • q, s * b⟩ by
      ext <;> simp] at hmul

/-- Underlying set of `sndRowSubmodule`. -/
@[simp, grind =]
theorem coe_sndRowSubmodule (L : Ideal C.MatrixRing) :
    (sndRowSubmodule C L : Set (Q × B)) = sndRowSet C (L : Set C.MatrixRing) := rfl

/-- Membership characterization for `sndRowSubmodule`. -/
@[simp, grind =]
theorem mem_sndRowSubmodule_iff {L : Ideal C.MatrixRing} {y : Q × B} :
    y ∈ sndRowSubmodule C L ↔ ∃ (a : A) (p : P), (⟨a, p, y.1, y.2⟩ : C.MatrixRing) ∈ L := Iff.rfl

/-- Equivalence between `⟨r, v, 0, 0⟩ ∈ L` and `(r, v) ∈ R₁(L)` for a left ideal `L`. -/
@[simp, grind =]
theorem mk_fstRow_mem_iff_mem_fstRowSubmodule {L : Ideal C.MatrixRing} {r : A} {v : P} :
    (⟨r, v, 0, 0⟩ : C.MatrixRing) ∈ L ↔ (r, v) ∈ fstRowSubmodule C L := by
  refine ⟨fun h ↦ ⟨0, 0, h⟩, fun ⟨w, s, hmem⟩ ↦ ?_⟩
  have hmul := L.mul_mem_left C.diagFst hmem
  rwa [show C.diagFst * (⟨r, v, w, s⟩ : C.MatrixRing) = ⟨r, v, 0, 0⟩ by ext <;> simp] at hmul

/-- Equivalence between `⟨0, 0, w, s⟩ ∈ L` and `(w, s) ∈ R₂(L)` for a left ideal `L`. -/
@[simp, grind =]
theorem mk_sndRow_mem_iff_mem_sndRowSubmodule {L : Ideal C.MatrixRing} {w : Q} {s : B} :
    (⟨0, 0, w, s⟩ : C.MatrixRing) ∈ L ↔ (w, s) ∈ sndRowSubmodule C L := by
  refine ⟨fun h ↦ ⟨0, 0, h⟩, fun ⟨r, v, hmem⟩ ↦ ?_⟩
  have hmul := L.mul_mem_left C.diagSnd hmem
  rwa [show C.diagSnd * (⟨r, v, w, s⟩ : C.MatrixRing) = ⟨0, 0, w, s⟩ by ext <;> simp] at hmul

/-- Compatibility `V R₂(L) ⊆ R₁(L)` for any left ideal `L` of `C.MatrixRing`. -/
theorem fstPairing_op_smul_mem_fstRowSubmodule (L : Ideal C.MatrixRing) (v : P)
    {y : Q × B} (hy : y ∈ sndRowSubmodule C L) :
    (C.fstPairing v y.1, op y.2 • v) ∈ fstRowSubmodule C L := by
  have hmul := L.mul_mem_left (⟨0, v, 0, 0⟩ : C.MatrixRing)
    ((mk_sndRow_mem_iff_mem_sndRowSubmodule C (L := L)).mpr hy)
  rw [show (⟨0, v, 0, 0⟩ : C.MatrixRing) * ⟨0, 0, y.1, y.2⟩ =
      ⟨C.fstPairing v y.1, op y.2 • v, 0, 0⟩ by ext <;> simp] at hmul
  exact (mk_fstRow_mem_iff_mem_fstRowSubmodule C (L := L)).mp hmul

/-- Compatibility `W R₁(L) ⊆ R₂(L)` for any left ideal `L` of `C.MatrixRing`. -/
theorem op_smul_sndPairing_mem_sndRowSubmodule (L : Ideal C.MatrixRing) (w : Q)
    {x : A × P} (hx : x ∈ fstRowSubmodule C L) :
    (op x.1 • w, C.sndPairing w x.2) ∈ sndRowSubmodule C L := by
  have hmul := L.mul_mem_left (⟨0, 0, w, 0⟩ : C.MatrixRing)
    ((mk_fstRow_mem_iff_mem_fstRowSubmodule C (L := L)).mpr hx)
  rw [show (⟨0, 0, w, 0⟩ : C.MatrixRing) * ⟨x.1, x.2, 0, 0⟩ =
      ⟨0, 0, op x.1 • w, C.sndPairing w x.2⟩ by ext <;> simp] at hmul
  exact (mk_sndRow_mem_iff_mem_sndRowSubmodule C (L := L)).mp hmul

/-- Row decomposition of a left ideal `L` of `C.MatrixRing`. -/
theorem mem_leftIdeal_iff_mem_rows (L : Ideal C.MatrixRing) (x : C.MatrixRing) :
    x ∈ L ↔ (x.tl, x.tr) ∈ fstRowSubmodule C L ∧ (x.bl, x.br) ∈ sndRowSubmodule C L := by
  refine ⟨fun hx ↦ ⟨⟨x.bl, x.br, hx⟩, ⟨x.tl, x.tr, hx⟩⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact (show (⟨x.tl, x.tr, 0, 0⟩ : C.MatrixRing) + ⟨0, 0, x.bl, x.br⟩ = x by ext <;> simp) ▸
    L.add_mem ((mk_fstRow_mem_iff_mem_fstRowSubmodule C (L := L)).mpr h₁)
      ((mk_sndRow_mem_iff_mem_sndRowSubmodule C (L := L)).mpr h₂)

/-- Construct the left ideal of `C.MatrixRing` associated to a compatible pair of row submodules
`R₁ ≤ _A(A × P)` and `R₂ ≤ _B(Q × B)` satisfying `V R₂ ⊆ R₁` and `W R₁ ⊆ R₂`. -/
def leftIdealOfRows (R₁ : Submodule A (A × P)) (R₂ : Submodule B (Q × B))
    (h₂₁ : ∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁)
    (h₁₂ : ∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂) :
    Ideal C.MatrixRing where
  carrier := {x | (x.tl, x.tr) ∈ R₁ ∧ (x.bl, x.br) ∈ R₂}
  add_mem' hx hy := ⟨R₁.add_mem hx.1 hy.1, R₂.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨R₁.zero_mem, R₂.zero_mem⟩
  smul_mem' y x hx := by
    rw [smul_eq_mul]
    have h1 : ((y * x).tl, (y * x).tr) =
        y.tl • (x.tl, x.tr) + (C.fstPairing y.tr x.bl, op x.br • y.tr) := by ext <;> simp
    have h2 : ((y * x).bl, (y * x).br) =
        (op x.tl • y.bl, C.sndPairing y.bl x.tr) + y.br • (x.bl, x.br) := by ext <;> simp
    exact ⟨h1 ▸ R₁.add_mem (R₁.smul_mem y.tl hx.1) (h₂₁ y.tr _ hx.2),
      h2 ▸ R₂.add_mem (h₁₂ y.bl _ hx.1) (R₂.smul_mem y.br hx.2)⟩

/-- Definitional unfolding of `leftIdealOfRows`. -/
theorem leftIdealOfRows_def (R₁ : Submodule A (A × P)) (R₂ : Submodule B (Q × B))
    (h₂₁ : ∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁)
    (h₁₂ : ∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂) :
    (leftIdealOfRows C R₁ R₂ h₂₁ h₁₂ : Set C.MatrixRing) =
      {x | (x.tl, x.tr) ∈ R₁ ∧ (x.bl, x.br) ∈ R₂} := rfl

/-- Membership characterization for `leftIdealOfRows`. -/
@[simp, grind =]
theorem mem_leftIdealOfRows_iff {R₁ : Submodule A (A × P)} {R₂ : Submodule B (Q × B)}
    {h₂₁ : ∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁}
    {h₁₂ : ∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂} {x : C.MatrixRing} :
    x ∈ leftIdealOfRows C R₁ R₂ h₂₁ h₁₂ ↔ (x.tl, x.tr) ∈ R₁ ∧ (x.bl, x.br) ∈ R₂ := Iff.rfl

/-- First row submodule of `leftIdealOfRows`. -/
@[simp, grind =]
theorem fstRowSubmodule_leftIdealOfRows (R₁ : Submodule A (A × P)) (R₂ : Submodule B (Q × B))
    (h₂₁ : ∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁)
    (h₁₂ : ∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂) :
    fstRowSubmodule C (leftIdealOfRows C R₁ R₂ h₂₁ h₁₂) = R₁ := by
  ext ⟨a, p⟩; simp only [mem_fstRowSubmodule_iff, mem_leftIdealOfRows_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨0, 0, h, R₂.zero_mem⟩⟩

/-- Second row submodule of `leftIdealOfRows`. -/
@[simp, grind =]
theorem sndRowSubmodule_leftIdealOfRows (R₁ : Submodule A (A × P)) (R₂ : Submodule B (Q × B))
    (h₂₁ : ∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁)
    (h₁₂ : ∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂) :
    sndRowSubmodule C (leftIdealOfRows C R₁ R₂ h₂₁ h₁₂) = R₂ := by
  ext ⟨q, b⟩; simp only [mem_sndRowSubmodule_iff, mem_leftIdealOfRows_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨0, 0, R₁.zero_mem, h⟩⟩

/-- Reconstructing a left ideal `L` from its row submodules `R₁(L)` and `R₂(L)` recovers `L`. -/
theorem leftIdealOfRows_rowSubmodules (L : Ideal C.MatrixRing) :
    leftIdealOfRows C (fstRowSubmodule C L) (sndRowSubmodule C L)
      (fun v _ hy ↦ fstPairing_op_smul_mem_fstRowSubmodule C L v hy)
      (fun w _ hx ↦ op_smul_sndPairing_mem_sndRowSubmodule C L w hx) = L := by
  ext x; exact (mem_leftIdeal_iff_mem_rows C L x).symm

/-- Order isomorphism identifying left ideals of `C.MatrixRing` with compatible pairs of row
submodules `(R₁, R₂)` satisfying `V R₂ ⊆ R₁` and `W R₁ ⊆ R₂`. -/
def leftIdealOrderIso :
    Ideal C.MatrixRing ≃o
      {p : Submodule A (A × P) × Submodule B (Q × B) //
        (∀ (v : P), ∀ y ∈ p.2, (C.fstPairing v y.1, op y.2 • v) ∈ p.1) ∧
        (∀ (w : Q), ∀ x ∈ p.1, (op x.1 • w, C.sndPairing w x.2) ∈ p.2)} where
  toFun L := ⟨(fstRowSubmodule C L, sndRowSubmodule C L),
    fun v _ hy ↦ fstPairing_op_smul_mem_fstRowSubmodule C L v hy,
    fun w _ hx ↦ op_smul_sndPairing_mem_sndRowSubmodule C L w hx⟩
  invFun p := leftIdealOfRows C p.1.1 p.1.2 p.2.1 p.2.2
  left_inv L := leftIdealOfRows_rowSubmodules C L
  right_inv p := Subtype.ext <| Prod.ext
    (fstRowSubmodule_leftIdealOfRows C p.1.1 p.1.2 p.2.1 p.2.2)
    (sndRowSubmodule_leftIdealOfRows C p.1.1 p.1.2 p.2.1 p.2.2)
  map_rel_iff' {L₁ L₂} :=
    ⟨fun ⟨h₁, h₂⟩ x hx ↦ by
      rw [mem_leftIdeal_iff_mem_rows] at hx ⊢; exact ⟨h₁ hx.1, h₂ hx.2⟩,
      fun hle ↦ ⟨fun _ ⟨q, b, hx⟩ ↦ ⟨q, b, hle hx⟩, fun _ ⟨a, p, hx⟩ ↦ ⟨a, p, hle hx⟩⟩⟩

/-- Evaluation of `leftIdealOrderIso`. -/
@[simp, grind =]
theorem leftIdealOrderIso_apply (L : Ideal C.MatrixRing) :
    (leftIdealOrderIso C L).1 = (fstRowSubmodule C L, sndRowSubmodule C L) := rfl

/-- Evaluation of `leftIdealOrderIso.symm`. -/
@[simp, grind =]
theorem leftIdealOrderIso_symm_apply
    (p : {p : Submodule A (A × P) × Submodule B (Q × B) //
      (∀ (v : P), ∀ y ∈ p.2, (C.fstPairing v y.1, op y.2 • v) ∈ p.1) ∧
      (∀ (w : Q), ∀ x ∈ p.1, (op x.1 • w, C.sndPairing w x.2) ∈ p.2)}) :
    (leftIdealOrderIso C).symm p = leftIdealOfRows C p.1.1 p.1.2 p.2.1 p.2.2 := rfl

/-- Set-level characterization of left ideals of `C.MatrixRing`. -/
theorem exists_leftIdeal_coe_eq_iff (U : Set C.MatrixRing) :
    (∃ L : Ideal C.MatrixRing, (L : Set C.MatrixRing) = U) ↔
      ∃ (R₁ : Submodule A (A × P)) (R₂ : Submodule B (Q × B)),
        (∀ (v : P), ∀ y ∈ R₂, (C.fstPairing v y.1, op y.2 • v) ∈ R₁) ∧
        (∀ (w : Q), ∀ x ∈ R₁, (op x.1 • w, C.sndPairing w x.2) ∈ R₂) ∧
        U = {x : C.MatrixRing | (x.tl, x.tr) ∈ R₁ ∧ (x.bl, x.br) ∈ R₂} :=
  ⟨fun ⟨L, hL⟩ ↦ hL ▸ ⟨fstRowSubmodule C L, sndRowSubmodule C L,
    fun v _ hy ↦ fstPairing_op_smul_mem_fstRowSubmodule C L v hy,
    fun w _ hx ↦ op_smul_sndPairing_mem_sndRowSubmodule C L w hx,
    Set.ext fun x ↦ mem_leftIdeal_iff_mem_rows C L x⟩,
    fun ⟨R₁, R₂, h₂₁, h₁₂, hU⟩ ↦ ⟨leftIdealOfRows C R₁ R₂ h₂₁ h₁₂, hU.symm⟩⟩

/-! #### 3.3. Two-sided ideals and ideal quadruples -/

/-- Construct the two-sided ideal of `C.MatrixRing` from `IsIdealQuadruple C I V₁ W₁ J`. -/
def blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P) (W₁ : Submodule B Q)
    (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    TwoSidedIdeal C.MatrixRing :=
  TwoSidedIdeal.mk' (blockSet C (I : Set A) (V₁ : Set P) (W₁ : Set Q) (J : Set B))
    ⟨I.zero_mem, V₁.zero_mem, W₁.zero_mem, J.zero_mem⟩
    (fun hx hy ↦ ⟨I.add_mem hx.1 hy.1, V₁.add_mem hx.2.1 hy.2.1,
      W₁.add_mem hx.2.2.1 hy.2.2.1, J.add_mem hx.2.2.2 hy.2.2.2⟩)
    (fun hx ↦ ⟨I.neg_mem hx.1, V₁.neg_mem hx.2.1, W₁.neg_mem hx.2.2.1, J.neg_mem hx.2.2.2⟩)
    (fun {y x} hx ↦
      ⟨I.add_mem (I.mul_mem_left y.tl x.tl hx.1) (h.fstPairing_mem_of_mem_right y.tr hx.2.2.1),
        V₁.add_mem (V₁.smul_mem y.tl hx.2.1) (h.op_smul_mem_tr_of_mem_snd y.tr hx.2.2.2),
        W₁.add_mem (h.op_smul_mem_bl_of_mem_fst y.bl hx.1) (W₁.smul_mem y.br hx.2.2.1),
        J.add_mem (h.sndPairing_mem_of_mem_right y.bl hx.2.1) (J.mul_mem_left y.br x.br hx.2.2.2)⟩)
    (fun {x y} hx ↦
      ⟨I.add_mem (I.mul_mem_right x.tl y.tl hx.1) (h.fstPairing_mem_of_mem_left hx.2.1 y.bl),
        V₁.add_mem (h.smul_mem_tr_of_mem_fst hx.1 y.tr) (h.op_smul_mem_tr y.br hx.2.1),
        W₁.add_mem (h.op_smul_mem_bl y.tl hx.2.2.1) (h.smul_mem_bl_of_mem_snd hx.2.2.2 y.bl),
        J.add_mem (h.sndPairing_mem_of_mem_left hx.2.2.1 y.tr)
          (J.mul_mem_right x.br y.br hx.2.2.2)⟩)

/-- Underlying set of `blockTwoSidedIdeal`. -/
theorem coe_blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P) (W₁ : Submodule B Q)
    (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    (blockTwoSidedIdeal C I V₁ W₁ J h : Set C.MatrixRing) =
      blockSet C (I : Set A) (V₁ : Set P) (W₁ : Set Q) (J : Set B) := by
  ext x; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Membership characterization for `blockTwoSidedIdeal`. -/
@[simp, grind =]
theorem mem_blockTwoSidedIdeal_iff {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q}
    {J : TwoSidedIdeal B} {h : IsIdealQuadruple C I V₁ W₁ J} {x : C.MatrixRing} :
    x ∈ blockTwoSidedIdeal C I V₁ W₁ J h ↔ x.tl ∈ I ∧ x.tr ∈ V₁ ∧ x.bl ∈ W₁ ∧ x.br ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- The top-left two-sided ideal `I ◁ A` extracted from a two-sided ideal `H` of `C.MatrixRing`. -/
def fstIdeal (H : TwoSidedIdeal C.MatrixRing) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | (⟨a, 0, 0, 0⟩ : C.MatrixRing) ∈ H} H.zero_mem
    (fun {a₁ a₂} ha₁ ha₂ ↦ by
      change (⟨a₁ + a₂, 0, 0, 0⟩ : C.MatrixRing) ∈ H
      rw [show (⟨a₁ + a₂, 0, 0, 0⟩ : C.MatrixRing) = ⟨a₁, 0, 0, 0⟩ + ⟨a₂, 0, 0, 0⟩ by
        ext <;> simp]
      exact H.add_mem ha₁ ha₂)
    (fun {a} ha ↦ by
      change (⟨-a, 0, 0, 0⟩ : C.MatrixRing) ∈ H
      rw [show (⟨-a, 0, 0, 0⟩ : C.MatrixRing) = -⟨a, 0, 0, 0⟩ by ext <;> simp]
      exact H.neg_mem ha)
    (fun {r a} ha ↦ by
      have hmul := H.mul_mem_left (⟨r, 0, 0, 0⟩ : C.MatrixRing) _ ha
      rwa [show (⟨r, 0, 0, 0⟩ : C.MatrixRing) * ⟨a, 0, 0, 0⟩ = ⟨r * a, 0, 0, 0⟩ by
        ext <;> simp] at hmul)
    (fun {a r} ha ↦ by
      have hmul := H.mul_mem_right _ (⟨r, 0, 0, 0⟩ : C.MatrixRing) ha
      rwa [show (⟨a, 0, 0, 0⟩ : C.MatrixRing) * ⟨r, 0, 0, 0⟩ = ⟨a * r, 0, 0, 0⟩ by
        ext <;> simp] at hmul)

/-- Membership characterization for `fstIdeal`. -/
@[simp, grind =]
theorem mem_fstIdeal_iff {H : TwoSidedIdeal C.MatrixRing} {a : A} :
    a ∈ fstIdeal C H ↔ (⟨a, 0, 0, 0⟩ : C.MatrixRing) ∈ H := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- The top-right left `A`-submodule `V₁ ≤ P` extracted from `H : TwoSidedIdeal C.MatrixRing`. -/
def trSubmodule (H : TwoSidedIdeal C.MatrixRing) : Submodule A P where
  carrier := {p : P | (⟨0, p, 0, 0⟩ : C.MatrixRing) ∈ H}
  add_mem' {p₁ p₂} hp₁ hp₂ := by
    change (⟨0, p₁ + p₂, 0, 0⟩ : C.MatrixRing) ∈ H
    rw [show (⟨0, p₁ + p₂, 0, 0⟩ : C.MatrixRing) = ⟨0, p₁, 0, 0⟩ + ⟨0, p₂, 0, 0⟩ by
      ext <;> simp]
    exact H.add_mem hp₁ hp₂
  zero_mem' := H.zero_mem
  smul_mem' a p hp := by
    have hmul := H.mul_mem_left (⟨a, 0, 0, 0⟩ : C.MatrixRing) _ hp
    rwa [show (⟨a, 0, 0, 0⟩ : C.MatrixRing) * ⟨0, p, 0, 0⟩ = ⟨0, a • p, 0, 0⟩ by
      ext <;> simp] at hmul

/-- Membership characterization for `trSubmodule`. -/
@[simp, grind =]
theorem mem_trSubmodule_iff {H : TwoSidedIdeal C.MatrixRing} {p : P} :
    p ∈ trSubmodule C H ↔ (⟨0, p, 0, 0⟩ : C.MatrixRing) ∈ H := Iff.rfl

/-- The bottom-left left `B`-submodule `W₁ ≤ Q` extracted from `H : TwoSidedIdeal C.MatrixRing`. -/
def blSubmodule (H : TwoSidedIdeal C.MatrixRing) : Submodule B Q where
  carrier := {q : Q | (⟨0, 0, q, 0⟩ : C.MatrixRing) ∈ H}
  add_mem' {q₁ q₂} hq₁ hq₂ := by
    change (⟨0, 0, q₁ + q₂, 0⟩ : C.MatrixRing) ∈ H
    rw [show (⟨0, 0, q₁ + q₂, 0⟩ : C.MatrixRing) = ⟨0, 0, q₁, 0⟩ + ⟨0, 0, q₂, 0⟩ by
      ext <;> simp]
    exact H.add_mem hq₁ hq₂
  zero_mem' := H.zero_mem
  smul_mem' b q hq := by
    have hmul := H.mul_mem_left (⟨0, 0, 0, b⟩ : C.MatrixRing) _ hq
    rwa [show (⟨0, 0, 0, b⟩ : C.MatrixRing) * ⟨0, 0, q, 0⟩ = ⟨0, 0, b • q, 0⟩ by
      ext <;> simp] at hmul

/-- Membership characterization for `blSubmodule`. -/
@[simp, grind =]
theorem mem_blSubmodule_iff {H : TwoSidedIdeal C.MatrixRing} {q : Q} :
    q ∈ blSubmodule C H ↔ (⟨0, 0, q, 0⟩ : C.MatrixRing) ∈ H := Iff.rfl

/-- The bottom-right two-sided ideal `J ◁ B` extracted from `H : TwoSidedIdeal C.MatrixRing`. -/
def sndIdeal (H : TwoSidedIdeal C.MatrixRing) : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {b : B | (⟨0, 0, 0, b⟩ : C.MatrixRing) ∈ H} H.zero_mem
    (fun {b₁ b₂} hb₁ hb₂ ↦ by
      change (⟨0, 0, 0, b₁ + b₂⟩ : C.MatrixRing) ∈ H
      rw [show (⟨0, 0, 0, b₁ + b₂⟩ : C.MatrixRing) = ⟨0, 0, 0, b₁⟩ + ⟨0, 0, 0, b₂⟩ by
        ext <;> simp]
      exact H.add_mem hb₁ hb₂)
    (fun {b} hb ↦ by
      change (⟨0, 0, 0, -b⟩ : C.MatrixRing) ∈ H
      rw [show (⟨0, 0, 0, -b⟩ : C.MatrixRing) = -⟨0, 0, 0, b⟩ by ext <;> simp]
      exact H.neg_mem hb)
    (fun {s b} hb ↦ by
      have hmul := H.mul_mem_left (⟨0, 0, 0, s⟩ : C.MatrixRing) _ hb
      rwa [show (⟨0, 0, 0, s⟩ : C.MatrixRing) * ⟨0, 0, 0, b⟩ = ⟨0, 0, 0, s * b⟩ by
        ext <;> simp] at hmul)
    (fun {b s} hb ↦ by
      have hmul := H.mul_mem_right _ (⟨0, 0, 0, s⟩ : C.MatrixRing) hb
      rwa [show (⟨0, 0, 0, b⟩ : C.MatrixRing) * ⟨0, 0, 0, s⟩ = ⟨0, 0, 0, b * s⟩ by
        ext <;> simp] at hmul)

/-- Membership characterization for `sndIdeal`. -/
@[simp, grind =]
theorem mem_sndIdeal_iff {H : TwoSidedIdeal C.MatrixRing} {b : B} :
    b ∈ sndIdeal C H ↔ (⟨0, 0, 0, b⟩ : C.MatrixRing) ∈ H := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b

/-- The four block projections of `H : TwoSidedIdeal C.MatrixRing` satisfy `IsIdealQuadruple`. -/
theorem isIdealQuadruple_of_twoSidedIdeal (H : TwoSidedIdeal C.MatrixRing) :
    IsIdealQuadruple C (fstIdeal C H) (trSubmodule C H) (blSubmodule C H) (sndIdeal C H) where
  op_smul_mem_tr b {p} hp := by
    rw [mem_trSubmodule_iff] at hp ⊢
    have hmul := H.mul_mem_right _ (⟨0, 0, 0, b⟩ : C.MatrixRing) hp
    rwa [show (⟨0, p, 0, 0⟩ : C.MatrixRing) * ⟨0, 0, 0, b⟩ = ⟨0, op b • p, 0, 0⟩ by
      ext <;> simp] at hmul
  op_smul_mem_bl a {q} hq := by
    rw [mem_blSubmodule_iff] at hq ⊢
    have hmul := H.mul_mem_right _ (⟨a, 0, 0, 0⟩ : C.MatrixRing) hq
    rwa [show (⟨0, 0, q, 0⟩ : C.MatrixRing) * ⟨a, 0, 0, 0⟩ = ⟨0, 0, op a • q, 0⟩ by
      ext <;> simp] at hmul
  fstPairing_mem_of_mem_left {p} hp q := by
    rw [mem_fstIdeal_iff]; rw [mem_trSubmodule_iff] at hp
    have hmul := H.mul_mem_right _ (⟨0, 0, q, 0⟩ : C.MatrixRing) hp
    rwa [show (⟨0, p, 0, 0⟩ : C.MatrixRing) * ⟨0, 0, q, 0⟩ = ⟨C.fstPairing p q, 0, 0, 0⟩ by
      ext <;> simp] at hmul
  sndPairing_mem_of_mem_left {q} hq p := by
    rw [mem_sndIdeal_iff]; rw [mem_blSubmodule_iff] at hq
    have hmul := H.mul_mem_right _ (⟨0, p, 0, 0⟩ : C.MatrixRing) hq
    rwa [show (⟨0, 0, q, 0⟩ : C.MatrixRing) * ⟨0, p, 0, 0⟩ = ⟨0, 0, 0, C.sndPairing q p⟩ by
      ext <;> simp] at hmul
  smul_mem_tr_of_mem_fst {a} ha p := by
    rw [mem_trSubmodule_iff]; rw [mem_fstIdeal_iff] at ha
    have hmul := H.mul_mem_right _ (⟨0, p, 0, 0⟩ : C.MatrixRing) ha
    rwa [show (⟨a, 0, 0, 0⟩ : C.MatrixRing) * ⟨0, p, 0, 0⟩ = ⟨0, a • p, 0, 0⟩ by
      ext <;> simp] at hmul
  smul_mem_bl_of_mem_snd {b} hb q := by
    rw [mem_blSubmodule_iff]; rw [mem_sndIdeal_iff] at hb
    have hmul := H.mul_mem_right _ (⟨0, 0, q, 0⟩ : C.MatrixRing) hb
    rwa [show (⟨0, 0, 0, b⟩ : C.MatrixRing) * ⟨0, 0, q, 0⟩ = ⟨0, 0, b • q, 0⟩ by
      ext <;> simp] at hmul
  fstPairing_mem_of_mem_right p {q} hq := by
    rw [mem_fstIdeal_iff]; rw [mem_blSubmodule_iff] at hq
    have hmul := H.mul_mem_left (⟨0, p, 0, 0⟩ : C.MatrixRing) _ hq
    rwa [show (⟨0, p, 0, 0⟩ : C.MatrixRing) * ⟨0, 0, q, 0⟩ = ⟨C.fstPairing p q, 0, 0, 0⟩ by
      ext <;> simp] at hmul
  sndPairing_mem_of_mem_right q {p} hp := by
    rw [mem_sndIdeal_iff]; rw [mem_trSubmodule_iff] at hp
    have hmul := H.mul_mem_left (⟨0, 0, q, 0⟩ : C.MatrixRing) _ hp
    rwa [show (⟨0, 0, q, 0⟩ : C.MatrixRing) * ⟨0, p, 0, 0⟩ = ⟨0, 0, 0, C.sndPairing q p⟩ by
      ext <;> simp] at hmul
  op_smul_mem_tr_of_mem_snd p {b} hb := by
    rw [mem_trSubmodule_iff]; rw [mem_sndIdeal_iff] at hb
    have hmul := H.mul_mem_left (⟨0, p, 0, 0⟩ : C.MatrixRing) _ hb
    rwa [show (⟨0, p, 0, 0⟩ : C.MatrixRing) * ⟨0, 0, 0, b⟩ = ⟨0, op b • p, 0, 0⟩ by
      ext <;> simp] at hmul
  op_smul_mem_bl_of_mem_fst q {a} ha := by
    rw [mem_blSubmodule_iff]; rw [mem_fstIdeal_iff] at ha
    have hmul := H.mul_mem_left (⟨0, 0, q, 0⟩ : C.MatrixRing) _ ha
    rwa [show (⟨0, 0, q, 0⟩ : C.MatrixRing) * ⟨a, 0, 0, 0⟩ = ⟨0, 0, op a • q, 0⟩ by
      ext <;> simp] at hmul

/-- Block decomposition of a two-sided ideal `H` of `C.MatrixRing`. -/
theorem mem_twoSidedIdeal_iff_mem_projections (H : TwoSidedIdeal C.MatrixRing)
    (x : C.MatrixRing) :
    x ∈ H ↔ x.tl ∈ fstIdeal C H ∧ x.tr ∈ trSubmodule C H ∧ x.bl ∈ blSubmodule C H ∧
      x.br ∈ sndIdeal C H := by
  constructor
  · intro hx; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_fstIdeal_iff]
      have h := H.mul_mem_right _ C.diagFst (H.mul_mem_left C.diagFst x hx)
      rwa [C.diagFst_mul_mul_diagFst] at h
    · rw [mem_trSubmodule_iff]
      have h := H.mul_mem_right _ C.diagSnd (H.mul_mem_left C.diagFst x hx)
      rwa [show C.diagFst * x * C.diagSnd = ⟨0, x.tr, 0, 0⟩ by ext <;> simp] at h
    · rw [mem_blSubmodule_iff]
      have h := H.mul_mem_right _ C.diagFst (H.mul_mem_left C.diagSnd x hx)
      rwa [show C.diagSnd * x * C.diagFst = ⟨0, 0, x.bl, 0⟩ by ext <;> simp] at h
    · rw [mem_sndIdeal_iff]
      have h := H.mul_mem_right _ C.diagSnd (H.mul_mem_left C.diagSnd x hx)
      rwa [C.diagSnd_mul_mul_diagSnd] at h
  · rintro ⟨htl, htr, hbl, hbr⟩
    rw [mem_fstIdeal_iff] at htl; rw [mem_trSubmodule_iff] at htr
    rw [mem_blSubmodule_iff] at hbl; rw [mem_sndIdeal_iff] at hbr
    exact (show (⟨x.tl, 0, 0, 0⟩ : C.MatrixRing) + ⟨0, x.tr, 0, 0⟩ + ⟨0, 0, x.bl, 0⟩ +
        ⟨0, 0, 0, x.br⟩ = x by ext <;> simp) ▸ H.add_mem (H.add_mem (H.add_mem htl htr) hbl) hbr

/-- Top-left ideal projection of `blockTwoSidedIdeal`. -/
@[simp, grind =]
theorem fstIdeal_blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P)
    (W₁ : Submodule B Q) (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    fstIdeal C (blockTwoSidedIdeal C I V₁ W₁ J h) = I := by
  ext a; simp [V₁.zero_mem, W₁.zero_mem, J.zero_mem]

/-- Top-right submodule projection of `blockTwoSidedIdeal`. -/
@[simp, grind =]
theorem trSubmodule_blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P)
    (W₁ : Submodule B Q) (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    trSubmodule C (blockTwoSidedIdeal C I V₁ W₁ J h) = V₁ := by
  ext p; simp [I.zero_mem, W₁.zero_mem, J.zero_mem]

/-- Bottom-left submodule projection of `blockTwoSidedIdeal`. -/
@[simp, grind =]
theorem blSubmodule_blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P)
    (W₁ : Submodule B Q) (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    blSubmodule C (blockTwoSidedIdeal C I V₁ W₁ J h) = W₁ := by
  ext q; simp [I.zero_mem, V₁.zero_mem, J.zero_mem]

/-- Bottom-right ideal projection of `blockTwoSidedIdeal`. -/
@[simp, grind =]
theorem sndIdeal_blockTwoSidedIdeal (I : TwoSidedIdeal A) (V₁ : Submodule A P)
    (W₁ : Submodule B Q) (J : TwoSidedIdeal B) (h : IsIdealQuadruple C I V₁ W₁ J) :
    sndIdeal C (blockTwoSidedIdeal C I V₁ W₁ J h) = J := by
  ext b; simp [I.zero_mem, V₁.zero_mem, W₁.zero_mem]

/-- Reconstructing a two-sided ideal `H` from its four block projections recovers `H`. -/
theorem blockTwoSidedIdeal_projections (H : TwoSidedIdeal C.MatrixRing) :
    blockTwoSidedIdeal C (fstIdeal C H) (trSubmodule C H) (blSubmodule C H) (sndIdeal C H)
      (isIdealQuadruple_of_twoSidedIdeal C H) = H := by
  ext x; rw [mem_blockTwoSidedIdeal_iff, mem_twoSidedIdeal_iff_mem_projections]

/-- A block two-sided ideal `blockTwoSidedIdeal C I V₁ W₁ J h` equals `⊤` iff
`I = ⊤` and `J = ⊤`. -/
theorem blockTwoSidedIdeal_eq_top_iff {I : TwoSidedIdeal A} {V₁ : Submodule A P}
    {W₁ : Submodule B Q} {J : TwoSidedIdeal B} (h : IsIdealQuadruple C I V₁ W₁ J) :
    blockTwoSidedIdeal C I V₁ W₁ J h = ⊤ ↔ I = ⊤ ∧ J = ⊤ := by
  rw [← TwoSidedIdeal.one_mem_iff, ← TwoSidedIdeal.one_mem_iff, ← TwoSidedIdeal.one_mem_iff,
    mem_blockTwoSidedIdeal_iff]; simp [V₁.zero_mem, W₁.zero_mem]

/-- A two-sided ideal `H` of `C.MatrixRing` equals `⊤` iff `fstIdeal C H = ⊤` and
`sndIdeal C H = ⊤`. -/
theorem twoSidedIdeal_eq_top_iff (H : TwoSidedIdeal C.MatrixRing) :
    H = ⊤ ↔ fstIdeal C H = ⊤ ∧ sndIdeal C H = ⊤ := by
  conv_lhs => rw [← blockTwoSidedIdeal_projections C H]
  exact blockTwoSidedIdeal_eq_top_iff C (isIdealQuadruple_of_twoSidedIdeal C H)

/-- Order isomorphism identifying two-sided ideals of `C.MatrixRing` with compatible ideal
quadruples `(I, V₁, W₁, J)`. -/
def twoSidedIdealOrderIso :
    TwoSidedIdeal C.MatrixRing ≃o
      {q : TwoSidedIdeal A × Submodule A P × Submodule B Q × TwoSidedIdeal B //
        IsIdealQuadruple C q.1 q.2.1 q.2.2.1 q.2.2.2} where
  toFun H := ⟨(fstIdeal C H, trSubmodule C H, blSubmodule C H, sndIdeal C H),
    isIdealQuadruple_of_twoSidedIdeal C H⟩
  invFun q := blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2
  left_inv H := blockTwoSidedIdeal_projections C H
  right_inv q := Subtype.ext <| Prod.ext
    (fstIdeal_blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) <|
    Prod.ext (trSubmodule_blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) <|
    Prod.ext (blSubmodule_blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (sndIdeal_blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
  map_rel_iff' {H₁ H₂} :=
    ⟨fun ⟨hI, hV, hW, hJ⟩ x hx ↦ by
      rw [mem_twoSidedIdeal_iff_mem_projections] at hx ⊢
      exact ⟨hI hx.1, hV hx.2.1, hW hx.2.2.1, hJ hx.2.2.2⟩,
      fun hle ↦
        ⟨fun a ha ↦ (mem_fstIdeal_iff C (H := H₂)).mpr (hle ((mem_fstIdeal_iff C (H := H₁)).mp ha)),
          fun p hp ↦ hle hp, fun q hq ↦ hle hq,
          fun b hb ↦
            (mem_sndIdeal_iff C (H := H₂)).mpr (hle ((mem_sndIdeal_iff C (H := H₁)).mp hb))⟩⟩

/-- Evaluation of `twoSidedIdealOrderIso`. -/
@[simp, grind =]
theorem twoSidedIdealOrderIso_apply (H : TwoSidedIdeal C.MatrixRing) :
    (twoSidedIdealOrderIso C H).1 =
      (fstIdeal C H, trSubmodule C H, blSubmodule C H, sndIdeal C H) := rfl

/-- Evaluation of `twoSidedIdealOrderIso.symm`. -/
@[simp, grind =]
theorem twoSidedIdealOrderIso_symm_apply
    (q : {q : TwoSidedIdeal A × Submodule A P × Submodule B Q × TwoSidedIdeal B //
      IsIdealQuadruple C q.1 q.2.1 q.2.2.1 q.2.2.2}) :
    (twoSidedIdealOrderIso C).symm q =
      blockTwoSidedIdeal C q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := rfl

/-- Set-level characterization of two-sided ideals of `C.MatrixRing`. -/
theorem exists_twoSidedIdeal_coe_eq_iff (U : Set C.MatrixRing) :
    (∃ H : TwoSidedIdeal C.MatrixRing, (H : Set C.MatrixRing) = U) ↔
      ∃ (I : TwoSidedIdeal A) (V₁ : Submodule A P) (W₁ : Submodule B Q) (J : TwoSidedIdeal B),
        IsIdealQuadruple C I V₁ W₁ J ∧
          U = blockSet C (I : Set A) (V₁ : Set P) (W₁ : Set Q) (J : Set B) :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ ⟨fstIdeal C H, trSubmodule C H, blSubmodule C H, sndIdeal C H,
    isIdealQuadruple_of_twoSidedIdeal C H,
    Set.ext fun x ↦ mem_twoSidedIdeal_iff_mem_projections C H x⟩,
    fun ⟨I, V₁, W₁, J, hq, hU⟩ ↦
      ⟨blockTwoSidedIdeal C I V₁ W₁ J hq, hU ▸ coe_blockTwoSidedIdeal C I V₁ W₁ J hq⟩⟩

end IdealStructure

end Papers.arxiv_1812_02920
