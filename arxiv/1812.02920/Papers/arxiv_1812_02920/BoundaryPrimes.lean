module

public import Papers.arxiv_1812_02920.PrimeIdeals
public import Mathlib.Data.ZMod.Basic

/-!
# Boundary Prime Ideals and Counterexamples in a Morita Context

Formalization of:
* The `K_0(ℚ)` counterexamples (`not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`,
  `not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`) showing that properness (`C.fstTraceIdeal ≰ I`,
  `fstIdeal C H ≠ ⊤`) is essential in Proposition  and Theorem
   `(1) ⇒ (2)`;
* Existence of boundary prime ideals in `C.MatrixRing` lifting any prime ideal of `A` or `B`
  (`exists_isPrime_fstIdeal_eq`, `exists_isPrime_sndIdeal_eq`), used in Sands's prime radical
  theorem; and
* Example 2.8 over `ℤ₆` (`zmodSixExampleContext`, `not_isPrime_zmodSixExampleIdeal`), showing that
  strictness (`VW = R` and `WV = S`) is essential in Theorem  `(2) ⇒ (1)`.

## Main declarations

* `Papers.arxiv_1812_02920.zeroPairingBrZeroTwoSidedIdeal`,
  `Papers.arxiv_1812_02920.not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`,
  `Papers.arxiv_1812_02920.not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`
* `Papers.arxiv_1812_02920.exists_isPrime_fstIdeal_eq`,
  `Papers.arxiv_1812_02920.exists_isPrime_sndIdeal_eq`
* `Papers.arxiv_1812_02920.zmodSixTwoSubmodule`,
  `Papers.arxiv_1812_02920.zmodSixThreeSubmodule`,
  `Papers.arxiv_1812_02920.zmodSixExampleContext`,
  `Papers.arxiv_1812_02920.zmodSixExampleIdeal`,
  `Papers.arxiv_1812_02920.not_isPrime_zmodSixExampleIdeal`

## Source correspondence

* `main.tex` (`arXiv:1812.02920`):
  * Proposition  & Theorem  `(1) ⇒ (2)` boundary
    counterexamples on `K_0(ℚ)`: `not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`,
    `not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`.
  * Section 2 (example over `ℤ₆`, lines 760–804): `zmodSixExampleContext`,
    `zmodSixExampleIdeal`, `not_isPrime_zmodSixExampleIdeal`.
  * Theorem  (boundary prime liftings): `exists_isPrime_fstIdeal_eq`,
    `exists_isPrime_sndIdeal_eq`.

## Formalization Notes

* In Proposition  and Theorem  `(1) ⇒ (2)`, the
  source states unconditionally that for a prime ideal `I` of `R` (or `(I, V₁, W₁, J)` of `T`),
  `{v ∈ V | vW ⊆ I}` is a prime `R`-submodule of `V` and `I` is a prime ideal of `R`. In the
  zero-pairing context `K_0(ℚ) = centralScale ℚ 0 _`, `{x | x.br = 0}` is a prime two-sided ideal
  whose top-left ideal is `⊤` (hence not prime), while for `I = ⊥` (prime in `ℚ`),
  `{v ∈ V | vW ⊆ ⊥} = ⊤` is improper and hence not a prime submodule
  (`not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`,
  `not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`).
-/

public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

/-! ### 1. `K_0(ℚ)` boundary counterexamples for  and
-/

section ZeroPairingCounterexamples

/-- In the zero-pairing Morita context `K_0(R) = centralScale R 0 _`, `{x | x.br = 0}` is a
two-sided ideal of `(centralScale R 0 _).MatrixRing`. -/
def zeroPairingBrZeroTwoSidedIdeal (R : Type*) [Ring R] :
    TwoSidedIdeal (centralScale R 0 (Subring.zero_mem _)).MatrixRing :=
  TwoSidedIdeal.mk' {x | x.br = 0}
    rfl
    (fun {x y} hx hy ↦ by
      change x.br + y.br = 0
      rw [hx, hy, add_zero])
    (fun {x} hx ↦ by
      change -x.br = 0
      rw [hx, neg_zero])
    (fun {a b} hb ↦ by
      change (a * b).br = 0
      simp only [MatrixRing.mul_br, centralScale_sndPairing_apply, zero_mul, zero_add]
      rw [hb, mul_zero])
    (fun {a b} ha ↦ by
      change (a * b).br = 0
      simp only [MatrixRing.mul_br, centralScale_sndPairing_apply, zero_mul, zero_add]
      rw [ha, zero_mul])

/-- In `K_0(ℚ)`, the zero ideal `⊥ : TwoSidedIdeal ℚ` is prime, yet
`fstAnnSubmodule (centralScale ℚ 0 _) ⊥ = ⊤` is improper and hence not a prime submodule,
refuting the unconstrained claim in Proposition . -/
theorem not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat :
    ∃ I : TwoSidedIdeal ℚ, I.IsPrime ∧
      ¬ (fstAnnSubmodule (centralScale ℚ 0 (Subring.zero_mem _)) I).IsNoncommPrime := by
  let C := centralScale ℚ 0 (Subring.zero_mem _)
  have hbot : (⊥ : TwoSidedIdeal ℚ).IsPrime :=
    (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem).mpr ⟨bot_ne_top, fun a b hab ↦ by
      have h1 := hab 1
      rw [mul_one, TwoSidedIdeal.mem_bot, mul_eq_zero] at h1
      exact h1.imp (TwoSidedIdeal.mem_bot (R := ℚ)).mpr (TwoSidedIdeal.mem_bot (R := ℚ)).mpr⟩
  refine ⟨⊥, hbot, ?_⟩
  rw [isNoncommPrime_fstAnnSubmodule_iff C hbot, not_not, C.fstTraceIdeal_def,
    TwoSidedIdeal.span_le]
  rintro x ⟨p, q, rfl⟩
  simp [C]

/-- In `K_0(ℚ)`, `{x | x.br = 0}` is a prime two-sided ideal whose top-left ideal is `⊤` (hence not
prime), refuting the unconstrained claim in Theorem  `(1) ⇒ (2)`. -/
theorem not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat :
    ∃ H : TwoSidedIdeal (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing,
      H.IsPrime ∧ ¬ (fstIdeal (centralScale ℚ 0 (Subring.zero_mem _)) H).IsPrime := by
  let C := centralScale ℚ 0 (Subring.zero_mem _)
  let H := zeroPairingBrZeroTwoSidedIdeal ℚ
  refine ⟨H, TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mpr ⟨fun htop ↦ ?_, fun x y hxy ↦ ?_⟩,
    fun hI ↦ hI.ne_top (TwoSidedIdeal.eq_top _ ?_)⟩
  · have h1 : (⟨0, 0, 0, 1⟩ : C.MatrixRing) ∈ H := by
      rw [htop]; exact TwoSidedIdeal.mem_top _
    exact one_ne_zero ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1)
  · have h1 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hxy ⟨0, 0, 0, 1⟩)
    change (x * ⟨0, 0, 0, 1⟩ * y).br = 0 at h1
    simp only [MatrixRing.mul_br, MatrixRing.mul_bl,
      centralScale_sndPairing_apply, zero_mul, mul_one, zero_add, mul_eq_zero] at h1
    exact h1.imp (fun hx ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hx)
      (fun hy ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hy)
  · exact (mem_fstIdeal_iff C).mpr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr rfl)

end ZeroPairingCounterexamples

/-! ### 2. Boundary prime ideals lifting prime ideals of `A` or `B` -/

section BoundaryPrimeIdeals

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- Left `B`-submodule `{w : Q | ∀ p : P, C.fstPairing p w ∈ I}` of `Q`. -/
private def fstAnnOpLeftSubmodule (I : TwoSidedIdeal A) : Submodule B Q where
  carrier := {w : Q | ∀ p : P, C.fstPairing p w ∈ I}
  add_mem' {w₁ w₂} h₁ h₂ p := by rw [map_add]; exact I.add_mem (h₁ p) (h₂ p)
  zero_mem' p := by simp [I.zero_mem]
  smul_mem' b {w} hw p := by rw [← C.fstPairing_balance]; exact hw (op b • p)

/-- The left `B`-annihilator `{b : B | ∀ q : Q, b • q ∈ fstAnnOpLeftSubmodule C I}` of
`Q / fstAnnOpLeftSubmodule C I`. -/
private def sndAnnOfFstAnnOp (I : TwoSidedIdeal A) : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {b : B | ∀ q : Q, b • q ∈ fstAnnOpLeftSubmodule C I}
    (fun q _ ↦ by simp [I.zero_mem])
    (fun {b₁ b₂} ha hb q ↦ by
      rw [add_smul]; exact (fstAnnOpLeftSubmodule C I).add_mem (ha q) (hb q))
    (fun {b} ha q ↦ by rw [neg_smul]; exact (fstAnnOpLeftSubmodule C I).neg_mem (ha q))
    (fun {b₁ b₂} hb₂ q p ↦ by
      rw [mul_smul, ← C.fstPairing_balance]
      exact hb₂ q (op b₁ • p))
    (fun {b₁ b₂} hb₁ q ↦ by
      rw [mul_smul]
      exact hb₁ (b₂ • q))

omit [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q] in
/-- Ideal quadruple `(I, fstAnnSubmodule C I, fstAnnOpLeftSubmodule C I, sndAnnOfFstAnnOp C I)`. -/
private lemma annBoundaryQuadruple (I : TwoSidedIdeal A) :
    IsIdealQuadruple C I (fstAnnSubmodule C I) (fstAnnOpLeftSubmodule C I)
      (sndAnnOfFstAnnOp C I) where
  fstPairing_mem_of_mem_left hv w := hv w
  fstPairing_mem_of_mem_right p {q} hw := hw p
  sndPairing_mem_of_mem_left {q} hw p :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun q' p' ↦ by
      rw [C.sndPairing_smul_eq_fstPairing, ← MulOpposite.op_unop (op _), C.fstPairing_smul_right]
      exact I.mul_mem_right _ _ (hw p')
  sndPairing_mem_of_mem_right q {p} hv :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun q' p' ↦ by
      rw [C.sndPairing_smul_eq_fstPairing, ← MulOpposite.op_unop (op _), C.fstPairing_smul_right]
      exact I.mul_mem_left _ _ (hv q')
  smul_mem_tr_of_mem_fst ha p w := by
    rw [C.fstPairing_smul_left]; exact I.mul_mem_right _ _ ha
  op_smul_mem_tr_of_mem_snd p {b} hb w := by
    rw [C.fstPairing_balance]; exact ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b).mp hb) w p
  smul_mem_bl_of_mem_snd {b} hb q := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b).mp hb q
  op_smul_mem_bl_of_mem_fst q {a} ha p := by
    rw [← MulOpposite.op_unop (op _), C.fstPairing_smul_right]
    exact I.mul_mem_left _ _ ha
  op_smul_mem_tr b {p} hp w := by
    rw [C.fstPairing_balance]; exact hp (b • w)
  op_smul_mem_bl a {q} hq p := by
    rw [← MulOpposite.op_unop (op a), C.fstPairing_smul_right]
    exact I.mul_mem_right _ _ (hq p)

/-- When `I` is prime, the boundary block ideal
`blockTwoSidedIdeal C I (fstAnnSubmodule C I) (fstAnnOpLeftSubmodule C I) (sndAnnOfFstAnnOp C I) _`
is a prime two-sided ideal of `C.MatrixRing`. -/
private lemma isPrime_annBoundary {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (blockTwoSidedIdeal C I (fstAnnSubmodule C I) (fstAnnOpLeftSubmodule C I)
      (sndAnnOfFstAnnOp C I) (annBoundaryQuadruple C I)).IsPrime := by
  set V₁ := fstAnnSubmodule C I
  set W₁ := fstAnnOpLeftSubmodule C I
  set J₁ := sndAnnOfFstAnnOp C I
  set H := blockTwoSidedIdeal C I V₁ W₁ J₁ (annBoundaryQuadruple C I)
  have hI_sand := (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2
  have h_of_tl : ∀ {x y : C.MatrixRing}, x.tl ∉ I → (∀ z : C.MatrixRing, x * z * y ∈ H) →
      y ∈ H := by
    intro x y hxtl hxy
    rw [mem_blockTwoSidedIdeal_iff]
    refine ⟨(hI_sand x.tl y.tl fun a ↦ ?_).resolve_left hxtl,
      fun w ↦ (hI_sand x.tl (C.fstPairing y.tr w) fun a ↦ ?_).resolve_left hxtl,
      fun p ↦ (hI_sand x.tl (C.fstPairing p y.bl) fun a ↦ ?_).resolve_left hxtl,
      fun q p ↦ ?_⟩
    · have h1 := ((mem_blockTwoSidedIdeal_iff C).mp (hxy ⟨a, 0, 0, 0⟩)).1
      simpa using h1
    · have h1 := ((mem_blockTwoSidedIdeal_iff C).mp (hxy ⟨a, 0, 0, 0⟩)).2.1 w
      have heq : (x * ⟨a, 0, 0, 0⟩ * y).tr = (x.tl * a) • y.tr := by simp
      rw [heq, C.fstPairing_smul_left] at h1
      exact h1
    · have h1 := ((mem_blockTwoSidedIdeal_iff C).mp (hxy ⟨0, a • p, 0, 0⟩)).1
      have heq : (x * ⟨0, a • p, 0, 0⟩ * y).tl = x.tl * C.fstPairing (a • p) y.bl := by
        simp [C.fstPairing_smul_left]
      rw [heq, C.fstPairing_smul_left, ← mul_assoc] at h1
      exact h1
    · have hmem := (hI_sand x.tl (C.fstPairing p (y.br • q)) fun a ↦ ?_).resolve_left hxtl
      · simpa using hmem
      · have h1 := ((mem_blockTwoSidedIdeal_iff C).mp (hxy ⟨0, a • p, 0, 0⟩)).2.1 q
        simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, mul_zero, op_zero,
          zero_smul, map_zero, add_zero, zero_add] at h1
        rw [C.fstPairing_balance, C.fstPairing_smul_left, C.fstPairing_smul_left, ← mul_assoc] at h1
        exact h1
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ hI.ne_top (TwoSidedIdeal.eq_top I ?_), fun x y hxy ↦ ?_⟩
  · have hmem : (⟨1, 0, 0, 0⟩ : C.MatrixRing) ∈ H := by
      rw [htop]; exact TwoSidedIdeal.mem_top _
    exact ((mem_blockTwoSidedIdeal_iff C).mp hmem).1
  · by_cases hx : x ∈ H
    · exact Or.inl hx
    · right
      rw [mem_blockTwoSidedIdeal_iff] at hx
      by_cases hxtl : x.tl ∈ I
      · by_cases hxtr : x.tr ∈ V₁
        · by_cases hxbl : x.bl ∈ W₁
          · have hxbr : x.br ∉ J₁ := fun hbr ↦ hx ⟨hxtl, hxtr, hxbl, hbr⟩
            have hxbr' : ¬ ∀ (q : Q) (p : P), C.fstPairing p (x.br • q) ∈ I :=
              fun h ↦ hxbr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x.br).mpr h)
            push Not at hxbr'
            obtain ⟨q₀, p₀, hpq⟩ := hxbr'
            refine h_of_tl (x := (⟨0, p₀, 0, 0⟩ : C.MatrixRing) * x * ⟨0, 0, q₀, 0⟩) ?_ fun z ↦ ?_
            · have htl : ((⟨0, p₀, 0, 0⟩ : C.MatrixRing) * x * ⟨0, 0, q₀, 0⟩).tl =
                  C.fstPairing p₀ (x.br • q₀) := by simp [C.fstPairing_balance]
              rwa [htl]
            · have hmem := H.mul_mem_left ⟨0, p₀, 0, 0⟩ _ (hxy (⟨0, 0, q₀, 0⟩ * z))
              simpa [mul_assoc] using hmem
          · have hxbl' : ¬ ∀ p : P, C.fstPairing p x.bl ∈ I := hxbl
            push Not at hxbl'
            obtain ⟨v₀, hv₀⟩ := hxbl'
            refine h_of_tl (x := (⟨0, v₀, 0, 0⟩ : C.MatrixRing) * x) ?_ fun z ↦ ?_
            · simpa using hv₀
            · have hmem := H.mul_mem_left ⟨0, v₀, 0, 0⟩ _ (hxy z)
              simpa [mul_assoc] using hmem
        · rw [mem_fstAnnSubmodule_iff, not_forall] at hxtr
          obtain ⟨w₀, hw₀⟩ := hxtr
          refine h_of_tl (x := x * (⟨0, 0, w₀, 0⟩ : C.MatrixRing)) ?_ fun z ↦ ?_
          · simpa using hw₀
          · have hmem := hxy (⟨0, 0, w₀, 0⟩ * z)
            simpa [mul_assoc] using hmem
      · exact h_of_tl hxtl hxy

/-- Explicit matrix transpose-swap ring isomorphism `C.MatrixRing ≃+* C.symm.MatrixRing`. -/
private def swapMatrixRingEquiv : C.MatrixRing ≃+* C.symm.MatrixRing where
  toFun x := ⟨x.br, x.bl, x.tr, x.tl⟩
  invFun y := ⟨y.br, y.bl, y.tr, y.tl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp [add_comm]
  map_add' _ _ := rfl

/-- Every prime two-sided ideal `I` of `A` is the top-left component `fstIdeal C H` of some prime
two-sided ideal `H` of `C.MatrixRing` whose top-right component is `fstAnnSubmodule C I`. -/
theorem exists_isPrime_fstIdeal_eq {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    ∃ H : TwoSidedIdeal C.MatrixRing,
      H.IsPrime ∧ fstIdeal C H = I ∧ trSubmodule C H = fstAnnSubmodule C I :=
  ⟨blockTwoSidedIdeal C I (fstAnnSubmodule C I) (fstAnnOpLeftSubmodule C I)
    (sndAnnOfFstAnnOp C I) (annBoundaryQuadruple C I),
    isPrime_annBoundary C hI,
    fstIdeal_blockTwoSidedIdeal C _ _ _ _ _,
    trSubmodule_blockTwoSidedIdeal C _ _ _ _ _⟩

/-- Every prime two-sided ideal `J` of `B` is the bottom-right component `sndIdeal C H` of some
prime two-sided ideal `H` of `C.MatrixRing` whose bottom-left component is
`sndAnnSubmodule C J`. -/
theorem exists_isPrime_sndIdeal_eq {J : TwoSidedIdeal B} (hJ : J.IsPrime) :
    ∃ H : TwoSidedIdeal C.MatrixRing,
      H.IsPrime ∧ sndIdeal C H = J ∧ blSubmodule C H = sndAnnSubmodule C J := by
  obtain ⟨H', hH', hfst', htr'⟩ := exists_isPrime_fstIdeal_eq C.symm hJ
  let e := swapMatrixRingEquiv C
  let H : TwoSidedIdeal C.MatrixRing := H'.comap e.toRingHom
  have hH : H.IsPrime :=
    (TwoSidedIdeal.comap_isPrime_iff_of_surjective e.toRingHom e.surjective).mpr hH'
  refine ⟨H, hH, ?_, ?_⟩
  · ext b
    rw [mem_sndIdeal_iff, TwoSidedIdeal.mem_comap]
    have heq : (⟨b, 0, 0, 0⟩ : C.symm.MatrixRing) ∈ H' ↔ b ∈ J := by
      simpa [mem_fstIdeal_iff] using Set.ext_iff.mp (congrArg SetLike.coe hfst') b
    exact heq
  · ext q
    rw [mem_blSubmodule_iff, TwoSidedIdeal.mem_comap]
    have hmem := SetLike.ext_iff.mp htr' q
    rwa [mem_trSubmodule_iff, mem_fstAnnSubmodule_iff, C.symm_fstPairing,
      ← mem_sndAnnSubmodule_iff] at hmem

end BoundaryPrimeIdeals

/-! ### 3. Example 2.8 over `ℤ₆` (`VW = 0`, `WV = 0`) -/

section ZModSixExample

/-- The submodule `2ℤ₆` of `ℤ₆`. -/
def zmodSixTwoSubmodule : Submodule (ZMod 6) (ZMod 6) :=
  Ideal.span {(2 : ZMod 6)}

/-- The submodule `3ℤ₆` of `ℤ₆`. -/
def zmodSixThreeSubmodule : Submodule (ZMod 6) (ZMod 6) :=
  Ideal.span {(3 : ZMod 6)}

/-- Every element of `2ℤ₆` has the form `2 * k` for some `k : ZMod 6`. -/
lemma mem_zmodSixTwoSubmodule_iff {x : ZMod 6} :
    x ∈ zmodSixTwoSubmodule ↔ ∃ k : ZMod 6, x = 2 * k := by
  rw [zmodSixTwoSubmodule, Ideal.mem_span_singleton]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Every element of `3ℤ₆` has the form `3 * k` for some `k : ZMod 6`. -/
lemma mem_zmodSixThreeSubmodule_iff {x : ZMod 6} :
    x ∈ zmodSixThreeSubmodule ↔ ∃ k : ZMod 6, x = 3 * k := by
  rw [zmodSixThreeSubmodule, Ideal.mem_span_singleton]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩

/-- The Morita context `(ℤ₆, 2ℤ₆, 3ℤ₆, ℤ₆)` of Example 2.8 with pairings induced by multiplication
in `ℤ₆`. -/
def zmodSixExampleContext :
    MoritaPairing (ZMod 6) (ZMod 6) (ZMod 6) zmodSixTwoSubmodule zmodSixThreeSubmodule where
  fstPairing := LinearMap.mk₂ (ZMod 6) (fun v w ↦ v.1 * w.1)
    (fun _ _ _ ↦ add_mul _ _ _)
    (fun r v w ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _)
    (fun r v w ↦ by simp [smul_eq_mul]; ring)
  sndPairing := LinearMap.mk₂ (ZMod 6) (fun w v ↦ w.1 * v.1)
    (fun _ _ _ ↦ add_mul _ _ _)
    (fun r w v ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _)
    (fun r w v ↦ by simp [smul_eq_mul]; ring)
  fstPairing_smul_left a p q := by
    change a * p.1 * q.1 = a * (p.1 * q.1); ring
  fstPairing_smul_right a p q := by
    change p.1 * (q.1 * a) = p.1 * q.1 * a; ring
  fstPairing_balance b p q := by
    change p.1 * b * q.1 = p.1 * (b * q.1); ring
  sndPairing_smul_left b q p := by
    change b * q.1 * p.1 = b * (q.1 * p.1); ring
  sndPairing_smul_right b q p := by
    change q.1 * (p.1 * b) = q.1 * p.1 * b; ring
  sndPairing_balance a q p := by
    change q.1 * a * p.1 = q.1 * (a * p.1); ring
  fstPairing_smul_eq_sndPairing p p' q := by
    ext; change p.1 * q.1 * p'.1 = p.1 * (q.1 * p'.1); ring
  sndPairing_smul_eq_fstPairing q q' p := by
    ext; change q.1 * p.1 * q'.1 = q.1 * (p.1 * q'.1); ring

/-- Both pairings of `zmodSixExampleContext` vanish identically because `2 * 3 = 0` in `ℤ₆`. -/
@[simp]
lemma zmodSixExampleContext_fstPairing_eq_zero (v : zmodSixTwoSubmodule)
    (w : zmodSixThreeSubmodule) : zmodSixExampleContext.fstPairing v w = 0 := by
  obtain ⟨a, ha⟩ := mem_zmodSixTwoSubmodule_iff.mp v.2
  obtain ⟨b, hb⟩ := mem_zmodSixThreeSubmodule_iff.mp w.2
  change v.1 * w.1 = 0
  rw [ha, hb]
  have h23 : (2 : ZMod 6) * 3 = 0 := by decide
  calc (2 : ZMod 6) * a * (3 * b) = ((2 : ZMod 6) * 3) * (a * b) := by ring
    _ = 0 := by rw [h23, zero_mul]

/-- Both pairings of `zmodSixExampleContext` vanish identically because `3 * 2 = 0` in `ℤ₆`. -/
@[simp]
lemma zmodSixExampleContext_sndPairing_eq_zero (w : zmodSixThreeSubmodule)
    (v : zmodSixTwoSubmodule) : zmodSixExampleContext.sndPairing w v = 0 := by
  obtain ⟨b, hb⟩ := mem_zmodSixThreeSubmodule_iff.mp w.2
  obtain ⟨a, ha⟩ := mem_zmodSixTwoSubmodule_iff.mp v.2
  change w.1 * v.1 = 0
  rw [hb, ha]
  have h32 : (3 : ZMod 6) * 2 = 0 := by decide
  calc (3 : ZMod 6) * b * (2 * a) = ((3 : ZMod 6) * 2) * (b * a) := by ring
    _ = 0 := by rw [h32, zero_mul]

/-- The ideal `3ℤ₆` as a `TwoSidedIdeal (ZMod 6)`. -/
def zmodSixThreeTwoSidedIdeal : TwoSidedIdeal (ZMod 6) :=
  TwoSidedIdeal.span {(3 : ZMod 6)}

/-- The ideal `2ℤ₆` as a `TwoSidedIdeal (ZMod 6)`. -/
def zmodSixTwoTwoSidedIdeal : TwoSidedIdeal (ZMod 6) :=
  TwoSidedIdeal.span {(2 : ZMod 6)}

/-- Membership in `zmodSixThreeTwoSidedIdeal` is divisibility by `3` in `ℤ₆`. -/
lemma mem_zmodSixThreeTwoSidedIdeal_iff {x : ZMod 6} :
    x ∈ zmodSixThreeTwoSidedIdeal ↔ ∃ k : ZMod 6, x = 3 * k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ TwoSidedIdeal.mul_mem_right _ 3 k
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))⟩
  let I3 : TwoSidedIdeal (ZMod 6) := TwoSidedIdeal.mk' {y : ZMod 6 | ∃ k, y = 3 * k}
    ⟨0, by ring⟩
    (fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [hk₁, hk₂, mul_add]⟩)
    (fun ⟨k, hk⟩ ↦ ⟨-k, by rw [hk, mul_neg]⟩)
    (fun {r _} ⟨k, hk⟩ ↦ ⟨r * k, by rw [hk]; ring⟩)
    (fun {_ r} ⟨k, hk⟩ ↦ ⟨k * r, by rw [hk]; ring⟩)
  have hle : zmodSixThreeTwoSidedIdeal ≤ I3 :=
    TwoSidedIdeal.span_le.mpr
      (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨1, by ring⟩))
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)

/-- Membership in `zmodSixTwoTwoSidedIdeal` is divisibility by `2` in `ℤ₆`. -/
lemma mem_zmodSixTwoTwoSidedIdeal_iff {x : ZMod 6} :
    x ∈ zmodSixTwoTwoSidedIdeal ↔ ∃ k : ZMod 6, x = 2 * k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ TwoSidedIdeal.mul_mem_right _ 2 k
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))⟩
  let I2 : TwoSidedIdeal (ZMod 6) := TwoSidedIdeal.mk' {y : ZMod 6 | ∃ k, y = 2 * k}
    ⟨0, by ring⟩
    (fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [hk₁, hk₂, mul_add]⟩)
    (fun ⟨k, hk⟩ ↦ ⟨-k, by rw [hk, mul_neg]⟩)
    (fun {r _} ⟨k, hk⟩ ↦ ⟨r * k, by rw [hk]; ring⟩)
    (fun {_ r} ⟨k, hk⟩ ↦ ⟨k * r, by rw [hk]; ring⟩)
  have hle : zmodSixTwoTwoSidedIdeal ≤ I2 :=
    TwoSidedIdeal.span_le.mpr
      (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨1, by ring⟩))
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)

/-- `3ℤ₆` is a prime two-sided ideal of `ℤ₆`. -/
lemma isPrime_zmodSixThreeTwoSidedIdeal : zmodSixThreeTwoSidedIdeal.IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 : (1 : ZMod 6) ∈ zmodSixThreeTwoSidedIdeal := by
      rw [htop]; exact TwoSidedIdeal.mem_top (ZMod 6)
    obtain ⟨k, hk⟩ := mem_zmodSixThreeTwoSidedIdeal_iff.mp h1
    revert k hk; decide
  · obtain ⟨k, hk⟩ := mem_zmodSixThreeTwoSidedIdeal_iff.mp (hab 1)
    clear hab
    rw [mem_zmodSixThreeTwoSidedIdeal_iff, mem_zmodSixThreeTwoSidedIdeal_iff]
    revert a b k hk; decide

/-- `2ℤ₆` is a prime two-sided ideal of `ℤ₆`. -/
lemma isPrime_zmodSixTwoTwoSidedIdeal : zmodSixTwoTwoSidedIdeal.IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 : (1 : ZMod 6) ∈ zmodSixTwoTwoSidedIdeal := by
      rw [htop]; exact TwoSidedIdeal.mem_top (ZMod 6)
    obtain ⟨k, hk⟩ := mem_zmodSixTwoTwoSidedIdeal_iff.mp h1
    revert k hk; decide
  · obtain ⟨k, hk⟩ := mem_zmodSixTwoTwoSidedIdeal_iff.mp (hab 1)
    clear hab
    rw [mem_zmodSixTwoTwoSidedIdeal_iff, mem_zmodSixTwoTwoSidedIdeal_iff]
    revert a b k hk; decide

/-- The ideal quadruple `(3ℤ₆, 2ℤ₆, 3ℤ₆, 2ℤ₆)` in `zmodSixExampleContext`. -/
theorem zmodSixExampleQuadruple :
    IsIdealQuadruple zmodSixExampleContext
      zmodSixThreeTwoSidedIdeal ⊤ ⊤ zmodSixTwoTwoSidedIdeal where
  fstPairing_mem_of_mem_left _ _ := by simp [zmodSixThreeTwoSidedIdeal.zero_mem]
  fstPairing_mem_of_mem_right _ _ := by simp [zmodSixThreeTwoSidedIdeal.zero_mem]
  sndPairing_mem_of_mem_left _ _ := by simp [zmodSixTwoTwoSidedIdeal.zero_mem]
  sndPairing_mem_of_mem_right _ _ := by simp [zmodSixTwoTwoSidedIdeal.zero_mem]
  smul_mem_tr_of_mem_fst _ _ := Submodule.mem_top
  op_smul_mem_tr_of_mem_snd _ _ _ := Submodule.mem_top
  smul_mem_bl_of_mem_snd _ _ := Submodule.mem_top
  op_smul_mem_bl_of_mem_fst _ _ _ := Submodule.mem_top
  op_smul_mem_tr := fun _ {_} _ ↦ Submodule.mem_top
  op_smul_mem_bl := fun _ {_} _ ↦ Submodule.mem_top

/-- The two-sided ideal `H = (3ℤ₆, 2ℤ₆, 3ℤ₆, 2ℤ₆)` of Example 2.8. -/
def zmodSixExampleIdeal : TwoSidedIdeal zmodSixExampleContext.MatrixRing :=
  blockTwoSidedIdeal zmodSixExampleContext
    zmodSixThreeTwoSidedIdeal ⊤ ⊤ zmodSixTwoTwoSidedIdeal zmodSixExampleQuadruple

/-- In Example 2.8, `H` satisfies all four conditions of Theorem  `(2)`, yet
`H` is not a prime ideal of `zmodSixExampleContext.MatrixRing`. -/
theorem not_isPrime_zmodSixExampleIdeal :
    (fstIdeal zmodSixExampleContext zmodSixExampleIdeal).IsPrime ∧
    (sndIdeal zmodSixExampleContext zmodSixExampleIdeal).IsPrime ∧
    trSubmodule zmodSixExampleContext zmodSixExampleIdeal =
      fstAnnSubmodule zmodSixExampleContext
        (fstIdeal zmodSixExampleContext zmodSixExampleIdeal) ∧
    blSubmodule zmodSixExampleContext zmodSixExampleIdeal =
      sndAnnSubmodule zmodSixExampleContext
        (sndIdeal zmodSixExampleContext zmodSixExampleIdeal) ∧
    ¬ zmodSixExampleIdeal.IsPrime := by
  dsimp only [zmodSixExampleIdeal]
  refine ⟨?_, ?_, ?_, ?_, fun hprime ↦ ?_⟩
  · rw [fstIdeal_blockTwoSidedIdeal]; exact isPrime_zmodSixThreeTwoSidedIdeal
  · rw [sndIdeal_blockTwoSidedIdeal]; exact isPrime_zmodSixTwoTwoSidedIdeal
  · rw [trSubmodule_blockTwoSidedIdeal]
    ext v; simp [zmodSixThreeTwoSidedIdeal.zero_mem]
  · rw [blSubmodule_blockTwoSidedIdeal]
    ext w; simp [zmodSixTwoTwoSidedIdeal.zero_mem]
  · let x : zmodSixExampleContext.MatrixRing := ⟨3, 0, 0, 3⟩
    let y : zmodSixExampleContext.MatrixRing := ⟨1, 0, 0, 2⟩
    have hsand : ∀ z : zmodSixExampleContext.MatrixRing, x * z * y ∈
        blockTwoSidedIdeal zmodSixExampleContext
          zmodSixThreeTwoSidedIdeal ⊤ ⊤ zmodSixTwoTwoSidedIdeal zmodSixExampleQuadruple := by
      intro z
      rw [mem_blockTwoSidedIdeal_iff]
      refine ⟨?_, Submodule.mem_top, Submodule.mem_top, ?_⟩
      · rw [mem_zmodSixThreeTwoSidedIdeal_iff]
        refine ⟨z.tl, ?_⟩
        simp [x, y]
      · rw [mem_zmodSixTwoTwoSidedIdeal_iff]
        refine ⟨3 * z.br, ?_⟩
        simp [x, y]
        ring
    rcases (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hprime).2 x y hsand with hx | hy
    · have hxbr := ((mem_blockTwoSidedIdeal_iff zmodSixExampleContext).mp hx).2.2.2
      obtain ⟨k, hk⟩ := mem_zmodSixTwoTwoSidedIdeal_iff.mp hxbr
      change (3 : ZMod 6) = 2 * k at hk
      revert k hk; decide
    · have hytl := ((mem_blockTwoSidedIdeal_iff zmodSixExampleContext).mp hy).1
      obtain ⟨k, hk⟩ := mem_zmodSixThreeTwoSidedIdeal_iff.mp hytl
      change (1 : ZMod 6) = 3 * k at hk
      revert k hk; decide

end ZModSixExample

end Papers.arxiv_1812_02920
