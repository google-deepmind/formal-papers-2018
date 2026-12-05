module

public import Papers.arxiv_1812_02920.PrimeIdeals
public import Papers.arxiv_1812_02920.PrimeRadical
public import PaperLib.RingTheory.Submodule.NoncommPrime
public import Mathlib.Data.List.TFAE

/-!
# Prime and Semiprime Morita Contexts

Formalization of Section 2 (Theorems  and ) of Calci,
Halicioglu, Harmanci, and Ungor (*"Prime Structures in a Morita Context"*, `arXiv:1812.02920`),
characterizing when a Morita context `T = (R, V, W, S)` is a prime ring or a semiprime ring,
including the full equivalence under `VW = R` and `WV = S` (`C.IsStrict`).

## Main declarations

* `Papers.arxiv_1812_02920.isPrimeModule_of_isPrimeRing_matrixRing`,
  `Papers.arxiv_1812_02920.isPrimeRing_snd_of_isPrimeRing_fst`,
  `Papers.arxiv_1812_02920.isPrimeRing_matrixRing_of_isPrimeRing_fst`,
  `Papers.arxiv_1812_02920.isPrimeRing_tfae`
* `Papers.arxiv_1812_02920.isSemiprimeRing_fst_and_snd_of_isSemiprimeRing_matrixRing`,
  `Papers.arxiv_1812_02920.isSemiprimeRing_snd_of_isSemiprimeRing_fst`,
  `Papers.arxiv_1812_02920.isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst`,
  `Papers.arxiv_1812_02920.isSemiprimeRing_tfae`
* `Papers.arxiv_1812_02920.isPrimeRing_centralScale_matrix_rat`

## Source correspondence

* `main.tex` (`arXiv:1812.02920`):
  * Theorem  (lines 1095–1254):
    `isPrimeModule_of_isPrimeRing_matrixRing`, `isPrimeRing_snd_of_isPrimeRing_fst`,
    `isPrimeRing_matrixRing_of_isPrimeRing_fst`, `isPrimeRing_tfae`.
  * Theorem  (lines 1256–1290):
    `isSemiprimeRing_fst_and_snd_of_isSemiprimeRing_matrixRing`,
    `isSemiprimeRing_snd_of_isSemiprimeRing_fst`,
    `isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst`, `isSemiprimeRing_tfae`.
  * Noncommutative strict Morita context witness: `isPrimeRing_centralScale_matrix_rat`.

## Formalization Notes

* None for the results in this module.
-/

public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

/-! ### 1. Prime Morita contexts -/

section PrimeMoritaContext

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- Direction `(1) ⇒ (2)` of Theorem : if the Morita context ring
`T = (A, P, Q, B)` is prime (with nonzero diagonal rings `A` and `B`), then `A` and `B` are
prime rings and `P` and `Q` are prime bimodules. -/
theorem isPrimeModule_of_isPrimeRing_matrixRing [Nontrivial A] [Nontrivial B]
    (hT : IsPrimeRing C.MatrixRing) :
    IsPrimeRing A ∧ IsPrimeRing B ∧
      IsPrimeModule A P ∧ IsPrimeModule Bᵐᵒᵖ P ∧
      IsPrimeModule B Q ∧ IsPrimeModule Aᵐᵒᵖ Q := by
  have hTsand := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hT).2
  have hA : IsPrimeRing A := by
    rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
    refine ⟨inferInstance, fun r₁ r₂ hr ↦ ?_⟩
    have h1 := hTsand ⟨r₁, 0, 0, 0⟩ ⟨r₂, 0, 0, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hr z.tl]
    rcases h1 with h | h
    · exact Or.inl (congrArg MatrixRing.tl h)
    · exact Or.inr (congrArg MatrixRing.tl h)
  have hB : IsPrimeRing B := by
    rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
    refine ⟨inferInstance, fun s₁ s₂ hs ↦ ?_⟩
    have h1 := hTsand ⟨0, 0, 0, s₁⟩ ⟨0, 0, 0, s₂⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hs z.br]
    rcases h1 with h | h
    · exact Or.inl (congrArg MatrixRing.br h)
    · exact Or.inr (congrArg MatrixRing.br h)
  have hP_nt : Nontrivial P := by
    refine ⟨⟨0, ?_⟩⟩
    by_contra hsub
    have hP0 : ∀ v : P, v = 0 := fun v ↦ by
      by_contra hv
      exact hsub ⟨v, fun h0 ↦ hv h0.symm⟩
    have h1 := hTsand ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hP0 z.tr]
    rcases h1 with h | h
    · exact one_ne_zero (congrArg MatrixRing.tl h)
    · exact one_ne_zero (congrArg MatrixRing.br h)
  have hQ_nt : Nontrivial Q := by
    refine ⟨⟨0, ?_⟩⟩
    by_contra hsub
    have hQ0 : ∀ w : Q, w = 0 := fun w ↦ by
      by_contra hw
      exact hsub ⟨w, fun h0 ↦ hw h0.symm⟩
    have h1 := hTsand ⟨0, 0, 0, 1⟩ ⟨1, 0, 0, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hQ0 z.bl]
    rcases h1 with h | h
    · exact one_ne_zero (congrArg MatrixRing.br h)
    · exact one_ne_zero (congrArg MatrixRing.tl h)
  have hAP : IsPrimeModule A P := by
    rw [isPrimeModule_iff]
    refine ⟨hP_nt, fun {r v} hr ↦ ?_⟩
    have h1 := hTsand ⟨r, 0, 0, 0⟩ ⟨0, v, 0, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hr z.tl]
    rcases h1 with h | h
    · left; intro x
      have hr0 : r = 0 := congrArg MatrixRing.tl h
      rw [hr0, zero_smul]
    · right; exact congrArg MatrixRing.tr h
  have hBP : IsPrimeModule Bᵐᵒᵖ P := by
    rw [isPrimeModule_op_iff]
    refine ⟨hP_nt, fun {v s} hs ↦ ?_⟩
    have h1 := hTsand ⟨0, v, 0, 0⟩ ⟨0, 0, 0, s⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        ← mul_smul, ← op_mul, hs z.br]
    rcases h1 with h | h
    · right; exact congrArg MatrixRing.tr h
    · left; intro x
      have hs0 : s = 0 := congrArg MatrixRing.br h
      rw [hs0, op_zero, zero_smul]
  have hBQ : IsPrimeModule B Q := by
    rw [isPrimeModule_iff]
    refine ⟨hQ_nt, fun {s w} hs ↦ ?_⟩
    have h1 := hTsand ⟨0, 0, 0, s⟩ ⟨0, 0, w, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hs z.br]
    rcases h1 with h | h
    · left; intro x
      have hs0 : s = 0 := congrArg MatrixRing.br h
      rw [hs0, zero_smul]
    · right; exact congrArg MatrixRing.bl h
  have hAQ : IsPrimeModule Aᵐᵒᵖ Q := by
    rw [isPrimeModule_op_iff]
    refine ⟨hQ_nt, fun {w r} hr ↦ ?_⟩
    have h1 := hTsand ⟨0, 0, w, 0⟩ ⟨r, 0, 0, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        ← mul_smul, ← op_mul, hr z.tl]
    rcases h1 with h | h
    · right; exact congrArg MatrixRing.bl h
    · left; intro x
      have hr0 : r = 0 := congrArg MatrixRing.tl h
      rw [hr0, op_zero, zero_smul]
  exact ⟨hA, hB, hAP, hBP, hBQ, hAQ⟩

omit [SMulCommClass A Bᵐᵒᵖ P] in
/-- In a strict Morita context (`VW = R` and `WV = S`), if `A` is a prime ring then `B` is a prime
ring (Amitsur's theorem, used in `(4) ⇒ (1)` of Theorem ). -/
theorem isPrimeRing_snd_of_isPrimeRing_fst (hC : C.IsStrict) (hA : IsPrimeRing A) :
    IsPrimeRing B := by
  obtain ⟨_, h1B⟩ := C.isStrict_iff.mp hC
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
  have hB_nt : Nontrivial B := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hP0 : ∀ v : P, v = 0 := fun v ↦ by
      calc v = op (1 : B) • v := by rw [op_one, one_smul]
        _ = op (0 : B) • v := by rw [h10]
        _ = 0 := by rw [op_zero, zero_smul]
    have hA_nt : Nontrivial A := hA.instNontrivial
    obtain ⟨h1A, _⟩ := C.isStrict_iff.mp hC
    obtain ⟨n, p', q', hsumA⟩ := C.mem_fstTraceIdeal_iff.mp h1A
    have h1A0 : (1 : A) = 0 := by
      calc (1 : A) = ∑ i : Fin n, C.fstPairing (p' i) (q' i) := hsumA.symm
        _ = ∑ i : Fin n, C.fstPairing 0 (q' i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hP0 (p' i)]
        _ = 0 := by simp
    exact one_ne_zero h1A0
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨hB_nt, fun s₁ s₂ hs ↦ ?_⟩
  have hAsand := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hA).2
  have hmid (v₁ v₂ : P) (w₁ w₂ : Q) :
      C.fstPairing v₁ (s₁ • w₁) = 0 ∨ C.fstPairing v₂ (s₂ • w₂) = 0 := by
    refine hAsand _ _ fun a ↦ ?_
    calc C.fstPairing v₁ (s₁ • w₁) * a * C.fstPairing v₂ (s₂ • w₂)
        = (C.fstPairing v₁ (s₁ • w₁) * a) * C.fstPairing v₂ (s₂ • w₂) := rfl
      _ = C.fstPairing v₁ (op a • (s₁ • w₁)) * C.fstPairing v₂ (s₂ • w₂) := by
          rw [C.fstPairing_smul_right]
      _ = C.fstPairing v₁ (s₁ • (op a • w₁)) * C.fstPairing v₂ (s₂ • w₂) := by
          rw [← smul_comm]
      _ = C.fstPairing (C.fstPairing v₁ (s₁ • (op a • w₁)) • v₂) (s₂ • w₂) := by
          rw [C.fstPairing_smul_left]
      _ = C.fstPairing (op (C.sndPairing (s₁ • (op a • w₁)) v₂) • v₁) (s₂ • w₂) := by
          rw [C.fstPairing_smul_eq_sndPairing]
      _ = C.fstPairing v₁ (C.sndPairing (s₁ • (op a • w₁)) v₂ • (s₂ • w₂)) := by
          rw [C.fstPairing_balance]
      _ = C.fstPairing v₁ ((s₁ * C.sndPairing (op a • w₁) v₂ * s₂) • w₂) := by
          rw [C.sndPairing_smul_left, ← mul_smul]
      _ = 0 := by rw [hs, zero_smul, map_zero]
  have h_ann_eq_zero : ∀ s : B, (∀ (v : P) (w : Q), C.fstPairing v (s • w) = 0) → s = 0 := by
    intro s hall
    calc s = 1 * s * 1 := by rw [one_mul, mul_one]
      _ = (∑ i : Fin m, C.sndPairing (q i) (p i)) * s *
            (∑ j : Fin m, C.sndPairing (q j) (p j)) := by rw [hsum]
      _ = ∑ i : Fin m, ∑ j : Fin m, C.sndPairing (q i) (p i) * s * C.sndPairing (q j) (p j) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          calc C.sndPairing (q i) (p i) * s * C.sndPairing (q j) (p j)
              = C.sndPairing (q i) (p i) * (s * C.sndPairing (q j) (p j)) := mul_assoc _ _ _
            _ = C.sndPairing (q i) (p i) * C.sndPairing (s • q j) (p j) := by
                rw [C.sndPairing_smul_left]
            _ = C.sndPairing (C.sndPairing (q i) (p i) • (s • q j)) (p j) := by
                rw [← C.sndPairing_smul_left]
            _ = C.sndPairing (op (C.fstPairing (p i) (s • q j)) • q i) (p j) := by
                rw [C.sndPairing_smul_eq_fstPairing]
            _ = 0 := by rw [hall, op_zero, zero_smul, map_zero, LinearMap.zero_apply]
  by_cases h1 : ∀ (v₁ : P) (w₁ : Q), C.fstPairing v₁ (s₁ • w₁) = 0
  · exact Or.inl (h_ann_eq_zero s₁ h1)
  · push Not at h1
    obtain ⟨v₁, w₁, hv₁w₁⟩ := h1
    exact Or.inr (h_ann_eq_zero s₂ fun v₂ w₂ ↦ (hmid v₁ v₂ w₁ w₂).resolve_left hv₁w₁)

/-- In a strict Morita context (`VW = R` and `WV = S`), if `A` is a prime ring then
`C.MatrixRing` is a prime ring (`(4) ⇒ (1)` of Theorem ). -/
theorem isPrimeRing_matrixRing_of_isPrimeRing_fst (hC : C.IsStrict) (hA : IsPrimeRing A) :
    IsPrimeRing C.MatrixRing := by
  have hB : IsPrimeRing B := isPrimeRing_snd_of_isPrimeRing_fst C hC hA
  obtain ⟨h1A, h1B⟩ := C.isStrict_iff.mp hC
  have hfstBot : fstIdeal C (⊥ : TwoSidedIdeal C.MatrixRing) = ⊥ := by
    ext a
    rw [mem_fstIdeal_iff, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ congrArg MatrixRing.tl h, fun h ↦ by subst h; rfl⟩
  have hsndBot : sndIdeal C (⊥ : TwoSidedIdeal C.MatrixRing) = ⊥ := by
    ext b
    rw [mem_sndIdeal_iff, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ congrArg MatrixRing.br h, fun h ↦ by subst h; rfl⟩
  have hfstAnn : fstAnnSubmodule C (fstIdeal C (⊥ : TwoSidedIdeal C.MatrixRing)) = ⊥ := by
    rw [hfstBot, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
    calc v = op (1 : B) • v := by rw [op_one, one_smul]
      _ = op (∑ j : Fin m, C.sndPairing (q j) (p j)) • v := by rw [hsum]
      _ = (∑ j : Fin m, op (C.sndPairing (q j) (p j))) • v :=
        congrArg (· • v) (map_sum MulOpposite.opAddEquiv (fun j ↦ C.sndPairing (q j) (p j)) _)
      _ = ∑ j : Fin m, op (C.sndPairing (q j) (p j)) • v := Finset.sum_smul
      _ = ∑ j : Fin m, C.fstPairing v (q j) • p j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (C.fstPairing_smul_eq_sndPairing v (p j) (q j)).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : C.fstPairing v (q j) = 0 := (TwoSidedIdeal.mem_bot _).mp (hv (q j))
        rw [h0, zero_smul]
  have hsndAnn : sndAnnSubmodule C (sndIdeal C (⊥ : TwoSidedIdeal C.MatrixRing)) = ⊥ := by
    rw [hsndBot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
    calc w = op (1 : A) • w := by rw [op_one, one_smul]
      _ = op (∑ i : Fin n, C.fstPairing (p i) (q i)) • w := by rw [hsum]
      _ = (∑ i : Fin n, op (C.fstPairing (p i) (q i))) • w :=
        congrArg (· • w) (map_sum MulOpposite.opAddEquiv (fun i ↦ C.fstPairing (p i) (q i)) _)
      _ = ∑ i : Fin n, op (C.fstPairing (p i) (q i)) • w := Finset.sum_smul
      _ = ∑ i : Fin n, C.sndPairing w (p i) • q i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (C.sndPairing_smul_eq_fstPairing w (q i) (p i)).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : C.sndPairing w (p i) = 0 := (TwoSidedIdeal.mem_bot _).mp (hw (p i))
        rw [h0, zero_smul]
  have htrBot : trSubmodule C (⊥ : TwoSidedIdeal C.MatrixRing) = ⊥ := by
    ext v
    rw [mem_trSubmodule_iff, TwoSidedIdeal.mem_bot, Submodule.mem_bot]
    exact ⟨fun h ↦ congrArg MatrixRing.tr h, fun h ↦ by subst h; rfl⟩
  have hblBot : blSubmodule C (⊥ : TwoSidedIdeal C.MatrixRing) = ⊥ := by
    ext w
    rw [mem_blSubmodule_iff, TwoSidedIdeal.mem_bot, Submodule.mem_bot]
    exact ⟨fun h ↦ congrArg MatrixRing.bl h, fun h ↦ by subst h; rfl⟩
  rw [isPrimeRing_iff_isPrime_bot,
    ← blockTwoSidedIdeal_projections C (⊥ : TwoSidedIdeal C.MatrixRing)]
  exact isPrime_blockTwoSidedIdeal_of_isStrict C hC
    (isIdealQuadruple_of_twoSidedIdeal C ⊥) (hfstBot.symm ▸ hA.isPrime_bot)
    (hsndBot.symm ▸ hB.isPrime_bot) (htrBot.trans hfstAnn.symm) (hblBot.trans hsndAnn.symm)

/-- **Theorem **: for any strict Morita context `T = (A, P, Q, B)`
(`VW = A` and `WV = B`, with nonzero diagonal rings `A` and `B`), the following four conditions are
equivalent:
1. `T` is a prime ring;
2. `A` and `B` are prime rings and `_A P_B`, `_B Q_A` are prime bimodules;
3. `A` and `B` are prime rings;
4. `A` or `B` is a prime ring. -/
theorem isPrimeRing_tfae [Nontrivial A] [Nontrivial B] (hC : C.IsStrict) :
    List.TFAE [
      IsPrimeRing C.MatrixRing,
      IsPrimeRing A ∧ IsPrimeRing B ∧
        IsPrimeModule A P ∧ IsPrimeModule Bᵐᵒᵖ P ∧
        IsPrimeModule B Q ∧ IsPrimeModule Aᵐᵒᵖ Q,
      IsPrimeRing A ∧ IsPrimeRing B,
      IsPrimeRing A ∨ IsPrimeRing B
    ] := by
  tfae_have 1 → 2 := isPrimeModule_of_isPrimeRing_matrixRing C
  tfae_have 2 → 3 := fun h ↦ ⟨h.1, h.2.1⟩
  tfae_have 3 → 4 := fun h ↦ Or.inl h.1
  tfae_have 4 → 1 := by
    rintro (hA | hB)
    · exact isPrimeRing_matrixRing_of_isPrimeRing_fst C hC hA
    · have hTsymm : IsPrimeRing C.symm.MatrixRing :=
        isPrimeRing_matrixRing_of_isPrimeRing_fst C.symm hC.symm hB
      have hcomap : TwoSidedIdeal.comap C.matrixRingSymmRingEquiv.toRingHom ⊥ = ⊥ := by
        ext x
        rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
        exact map_eq_zero_iff C.matrixRingSymmRingEquiv C.matrixRingSymmRingEquiv.injective
      rw [isPrimeRing_iff_isPrime_bot] at hTsymm ⊢
      rw [← hcomap]
      exact (TwoSidedIdeal.comap_isPrime_iff_of_surjective
        C.matrixRingSymmRingEquiv.toRingHom C.matrixRingSymmRingEquiv.surjective).mpr hTsymm
  tfae_finish

end PrimeMoritaContext

/-! ### 2. Semiprime Morita contexts -/

section SemiprimeMoritaContext

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- Direction `(1) ⇒ (2)` of Theorem : if the Morita context ring
`T = (A, P, Q, B)` is semiprime, then `A` and `B` are semiprime rings. -/
theorem isSemiprimeRing_fst_and_snd_of_isSemiprimeRing_matrixRing
    (hT : IsSemiprimeRing C.MatrixRing) :
    IsSemiprimeRing A ∧ IsSemiprimeRing B := by
  have hTsand := isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hT
  refine ⟨?_, ?_⟩
  · rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro r hr
    have h1 := hTsand ⟨r, 0, 0, 0⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hr z.tl]
    exact congrArg MatrixRing.tl h1
  · rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro s hs
    have h1 := hTsand ⟨0, 0, 0, s⟩ fun z ↦ by
      ext <;> simp [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
        hs z.br]
    exact congrArg MatrixRing.br h1

omit [SMulCommClass A Bᵐᵒᵖ P] in
/-- In a strict Morita context (`VW = R` and `WV = S`), if `A` is a semiprime ring then `B` is a
semiprime ring (Amitsur's corollary, used in `(3) ⇒ (1)` of Theorem ). -/
theorem isSemiprimeRing_snd_of_isSemiprimeRing_fst (hC : C.IsStrict) (hA : IsSemiprimeRing A) :
    IsSemiprimeRing B := by
  obtain ⟨_, h1B⟩ := C.isStrict_iff.mp hC
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro s hs
  have hAsand := isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hA
  have hall : ∀ (v : P) (w : Q), C.fstPairing v (s • w) = 0 := by
    intro v w
    refine hAsand (C.fstPairing v (s • w)) fun a ↦ ?_
    calc C.fstPairing v (s • w) * a * C.fstPairing v (s • w)
        = (C.fstPairing v (s • w) * a) * C.fstPairing v (s • w) := rfl
      _ = C.fstPairing v (op a • (s • w)) * C.fstPairing v (s • w) := by
          rw [C.fstPairing_smul_right]
      _ = C.fstPairing v (s • (op a • w)) * C.fstPairing v (s • w) := by
          rw [← smul_comm]
      _ = C.fstPairing (C.fstPairing v (s • (op a • w)) • v) (s • w) := by
          rw [C.fstPairing_smul_left]
      _ = C.fstPairing (op (C.sndPairing (s • (op a • w)) v) • v) (s • w) := by
          rw [C.fstPairing_smul_eq_sndPairing]
      _ = C.fstPairing v (C.sndPairing (s • (op a • w)) v • (s • w)) := by
          rw [C.fstPairing_balance]
      _ = C.fstPairing v ((s * C.sndPairing (op a • w) v * s) • w) := by
          rw [C.sndPairing_smul_left, ← mul_smul]
      _ = 0 := by rw [hs, zero_smul, map_zero]
  calc s = 1 * s * 1 := by rw [one_mul, mul_one]
    _ = (∑ i : Fin m, C.sndPairing (q i) (p i)) * s *
          (∑ j : Fin m, C.sndPairing (q j) (p j)) := by rw [hsum]
    _ = ∑ i : Fin m, ∑ j : Fin m, C.sndPairing (q i) (p i) * s * C.sndPairing (q j) (p j) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        calc C.sndPairing (q i) (p i) * s * C.sndPairing (q j) (p j)
            = C.sndPairing (q i) (p i) * (s * C.sndPairing (q j) (p j)) := mul_assoc _ _ _
          _ = C.sndPairing (q i) (p i) * C.sndPairing (s • q j) (p j) := by
              rw [C.sndPairing_smul_left]
          _ = C.sndPairing (C.sndPairing (q i) (p i) • (s • q j)) (p j) := by
              rw [← C.sndPairing_smul_left]
          _ = C.sndPairing (op (C.fstPairing (p i) (s • q j)) • q i) (p j) := by
              rw [C.sndPairing_smul_eq_fstPairing]
          _ = 0 := by rw [hall, op_zero, zero_smul, map_zero, LinearMap.zero_apply]

/-- In a strict Morita context (`VW = R` and `WV = S`), if `A` is a semiprime ring then
`C.MatrixRing` is a semiprime ring (`(3) ⇒ (1)` of Theorem , proved via
Theorem  as in the paper). -/
theorem isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst (hC : C.IsStrict)
    (hA : IsSemiprimeRing A) : IsSemiprimeRing C.MatrixRing := by
  have hB : IsSemiprimeRing B := isSemiprimeRing_snd_of_isSemiprimeRing_fst C hC hA
  have hPA : (⊥ : TwoSidedIdeal A).primeRadical = ⊥ :=
    isSemiprimeRing_iff_primeRadical_bot_eq_bot.mp hA
  have hPB : (⊥ : TwoSidedIdeal B).primeRadical = ⊥ :=
    isSemiprimeRing_iff_primeRadical_bot_eq_bot.mp hB
  obtain ⟨h1A, h1B⟩ := C.isStrict_iff.mp hC
  have hV0 : fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical = ⊥ := by
    rw [hPA, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
    calc v = op (1 : B) • v := by rw [op_one, one_smul]
      _ = op (∑ j : Fin m, C.sndPairing (q j) (p j)) • v := by rw [hsum]
      _ = (∑ j : Fin m, op (C.sndPairing (q j) (p j))) • v :=
        congrArg (· • v) (map_sum MulOpposite.opAddEquiv (fun j ↦ C.sndPairing (q j) (p j)) _)
      _ = ∑ j : Fin m, op (C.sndPairing (q j) (p j)) • v := Finset.sum_smul
      _ = ∑ j : Fin m, C.fstPairing v (q j) • p j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (C.fstPairing_smul_eq_sndPairing v (p j) (q j)).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : C.fstPairing v (q j) = 0 := (TwoSidedIdeal.mem_bot _).mp (hv (q j))
        rw [h0, zero_smul]
  have hW0 : sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical = ⊥ := by
    rw [hPB, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
    calc w = op (1 : A) • w := by rw [op_one, one_smul]
      _ = op (∑ i : Fin n, C.fstPairing (p i) (q i)) • w := by rw [hsum]
      _ = (∑ i : Fin n, op (C.fstPairing (p i) (q i))) • w :=
        congrArg (· • w) (map_sum MulOpposite.opAddEquiv (fun i ↦ C.fstPairing (p i) (q i)) _)
      _ = ∑ i : Fin n, op (C.fstPairing (p i) (q i)) • w := Finset.sum_smul
      _ = ∑ i : Fin n, C.sndPairing w (p i) • q i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (C.sndPairing_smul_eq_fstPairing w (q i) (p i)).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : C.sndPairing w (p i) = 0 := (TwoSidedIdeal.mem_bot _).mp (hw (p i))
        rw [h0, zero_smul]
  rw [isSemiprimeRing_iff_primeRadical_bot_eq_bot, primeRadical_bot_eq_blockTwoSidedIdeal C]
  ext x
  rw [mem_blockTwoSidedIdeal_iff, hV0, hW0, hPA, hPB, TwoSidedIdeal.mem_bot,
    TwoSidedIdeal.mem_bot, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ by ext <;> assumption,
    fun hx ↦ by subst hx; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Theorem **: for any strict Morita context `T = (A, P, Q, B)`
(`VW = A` and `WV = B`), the following three conditions are equivalent:
1. `T` is a semiprime ring;
2. `A` and `B` are semiprime rings;
3. `A` or `B` is a semiprime ring. -/
theorem isSemiprimeRing_tfae (hC : C.IsStrict) :
    List.TFAE [
      IsSemiprimeRing C.MatrixRing,
      IsSemiprimeRing A ∧ IsSemiprimeRing B,
      IsSemiprimeRing A ∨ IsSemiprimeRing B
    ] := by
  tfae_have 1 → 2 := isSemiprimeRing_fst_and_snd_of_isSemiprimeRing_matrixRing C
  tfae_have 2 → 3 := fun h ↦ Or.inl h.1
  tfae_have 3 → 1 := by
    rintro (hA | hB)
    · exact isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst C hC hA
    · have hTsymm : IsSemiprimeRing C.symm.MatrixRing :=
        isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst C.symm hC.symm hB
      have hcomap : TwoSidedIdeal.comap C.matrixRingSymmRingEquiv.toRingHom ⊥ = ⊥ := by
        ext x
        rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
        exact map_eq_zero_iff C.matrixRingSymmRingEquiv C.matrixRingSymmRingEquiv.injective
      rw [isSemiprimeRing_iff_isSemiprime_bot] at hTsymm ⊢
      rw [← hcomap]
      exact (TwoSidedIdeal.comap_isSemiprime_iff_of_surjective
        C.matrixRingSymmRingEquiv.toRingHom C.matrixRingSymmRingEquiv.surjective).mpr hTsymm
  tfae_finish

end SemiprimeMoritaContext

/-! ### 3. Concrete noncommutative strict prime witness -/

section NoncommutativeWitness

/-- Concrete noncommutative strict Morita context witness:
`centralScale (Matrix (Fin 2) (Fin 2) ℚ) 1 _` is a strict Morita context over the prime ring
`Matrix (Fin 2) (Fin 2) ℚ`, so its matrix ring is prime (and hence semiprime). -/
theorem isPrimeRing_centralScale_matrix_rat :
    IsPrimeRing (centralScale (Matrix (Fin 2) (Fin 2) ℚ) 1 (Subring.one_mem _)).MatrixRing := by
  have hstrict :
      (centralScale (Matrix (Fin 2) (Fin 2) ℚ) 1 (Subring.one_mem _)).IsStrict :=
    (isStrict_centralScale_iff_isUnit (1 : Matrix (Fin 2) (Fin 2) ℚ)
      (Subring.one_mem _)).mpr isUnit_one
  have hprime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    isPrimeRing_iff_isPrime_bot.mpr TwoSidedIdeal.isPrime_bot_matrix_rat
  exact isPrimeRing_matrixRing_of_isPrimeRing_fst _ hstrict hprime

end NoncommutativeWitness

end Papers.arxiv_1812_02920
