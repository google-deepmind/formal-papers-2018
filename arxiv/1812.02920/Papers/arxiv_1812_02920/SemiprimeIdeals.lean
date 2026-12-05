module

public import Papers.arxiv_1812_02920.BoundaryPrimes
public import Papers.arxiv_1812_02920.ColumnPrimality
public import Mathlib.Data.ZMod.Basic

/-!
# Semiprime Two-Sided Ideals in a Morita Context

Formalization of Section 2 (Theorem  and Example 2.12) of Calci, Halicioglu,
Harmanci, and Ungor (*"Prime Structures in a Morita Context"*, `arXiv:1812.02920v1`),
characterizing semiprime two-sided ideals `(I, V₁, W₁, J)` of a general Morita context
`T = (R, V, W, S)` (both under `TwoSidedIdeal.IsSemiprime` and under the proper-ideal convention
`≠ ⊤` of line 68) and verifying that semiprimeness of `I` and `J` cannot be omitted.

## Main declarations

* `Papers.arxiv_1812_02920.isSemiprime_blockTwoSidedIdeal_iff`
* `Papers.arxiv_1812_02920.isSemiprime_iff`
* `Papers.arxiv_1812_02920.isSemiprime_and_ne_top_iff`
* `Papers.arxiv_1812_02920.isSemiprime_and_ne_top_iff_of_isStrict`
* `Papers.arxiv_1812_02920.not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat`
* `Papers.arxiv_1812_02920.zmodFourExampleContext`,
  `Papers.arxiv_1812_02920.zmodFourExampleIdeal`,
  `Papers.arxiv_1812_02920.not_isSemiprime_zmodFourExampleIdeal`

## Source correspondence

* `main.tex` (`arXiv:1812.02920v1`):
  * Theorem  (lines 895–1043, and properness definition at line 68):
    `isSemiprime_blockTwoSidedIdeal_iff`, `isSemiprime_iff`, `isSemiprime_and_ne_top_iff`,
    `isSemiprime_and_ne_top_iff_of_isStrict`,
    `not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat`.
  * Example 2.12 (lines 1049–1089):
    `zmodFourExampleContext`, `zmodFourExampleIdeal`, `not_isSemiprime_zmodFourExampleIdeal`.

## Formalization Notes

* On line 68, the source defines a *semiprime ideal* to be proper (`≠ ⊤`). Under that properness
  convention, Theorem  `(1) ⇒ (2)` admits a boundary counterexample in
  `K_0(ℚ)` (`not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat`): `{x | x.br = 0}` is a proper
  semiprime (indeed prime) ideal whose top-left component equals `⊤`. Allowing improper semiprime
  ideals (`TwoSidedIdeal.IsSemiprime`), `isSemiprime_iff` holds unconditionally; under properness
  (`H ≠ ⊤`), `(1) ↔ (2)` holds verbatim whenever `C.IsStrict`
  (`isSemiprime_and_ne_top_iff_of_isStrict`), and in general `H ≠ ⊤ ∧ H.IsSemiprime` holds iff
  `I.IsSemiprime ∧ J.IsSemiprime ∧ (I ≠ ⊤ ∨ J ≠ ⊤)` together with the annihilator equalities
  (`isSemiprime_and_ne_top_iff`).
-/

public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

/-! ### 1. Characterization of semiprime two-sided ideals -/

section SemiprimeTwoSidedIdeals

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- **Theorem ** (block-ideal form): for any ideal quadruple
`(I, V₁, W₁, J)` in a Morita context `T = (R, V, W, S)`, the two-sided ideal `(I, V₁, W₁, J)` is
semiprime if and only if `I` and `J` are semiprime two-sided ideals of `R` and `S` respectively
and `V₁ = {v ∈ V | vW ⊆ I} = {v ∈ V | Wv ⊆ J}`, `W₁ = {w ∈ W | wV ⊆ J} = {w ∈ W | Vw ⊆ I}`. -/
theorem isSemiprime_blockTwoSidedIdeal_iff
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    (blockTwoSidedIdeal C I V₁ W₁ J hq).IsSemiprime ↔
      I.IsSemiprime ∧ J.IsSemiprime ∧
      V₁ = fstAnnSubmodule C I ∧ (V₁ : Set P) = (sndAnnOpSubmodule C J : Set P) ∧
      W₁ = sndAnnSubmodule C J ∧ (W₁ : Set Q) = (fstAnnOpSubmodule C I : Set Q) := by
  constructor
  · intro hH
    have hI : I.IsSemiprime := by
      rw [TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem]
      intro r hr
      have hmem : (⟨r, 0, 0, 0⟩ : C.MatrixRing) ∈ blockTwoSidedIdeal C I V₁ W₁ J hq := by
        refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hH) ⟨r, 0, 0, 0⟩ fun y ↦ ?_
        rw [mem_blockTwoSidedIdeal_iff]
        simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
          mul_zero, zero_mul, smul_zero, op_zero, zero_smul, map_zero, LinearMap.zero_apply,
          add_zero]
        exact ⟨hr y.tl, V₁.zero_mem, W₁.zero_mem, J.zero_mem⟩
      exact ((mem_blockTwoSidedIdeal_iff C).mp hmem).1
    have hJ : J.IsSemiprime := by
      rw [TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem]
      intro s hs
      have hmem : (⟨0, 0, 0, s⟩ : C.MatrixRing) ∈ blockTwoSidedIdeal C I V₁ W₁ J hq := by
        refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hH) ⟨0, 0, 0, s⟩ fun y ↦ ?_
        rw [mem_blockTwoSidedIdeal_iff]
        simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
          mul_zero, zero_mul, smul_zero, op_zero, zero_smul, map_zero, LinearMap.zero_apply,
          zero_add]
        exact ⟨I.zero_mem, V₁.zero_mem, W₁.zero_mem, hs y.br⟩
      exact ((mem_blockTwoSidedIdeal_iff C).mp hmem).2.2.2
    have hV₁ : V₁ = fstAnnSubmodule C I := by
      refine le_antisymm (fun v hv w ↦ hq.fstPairing_mem_of_mem_left hv w) fun v hv ↦ ?_
      have hmem : (⟨0, v, 0, 0⟩ : C.MatrixRing) ∈ blockTwoSidedIdeal C I V₁ W₁ J hq := by
        refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hH) ⟨0, v, 0, 0⟩ fun y ↦ ?_
        rw [mem_blockTwoSidedIdeal_iff]
        simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
          mul_zero, zero_mul, smul_zero, op_zero, zero_smul, map_zero, LinearMap.zero_apply,
          add_zero, zero_add]
        exact ⟨I.zero_mem, hq.smul_mem_tr_of_mem_fst (hv y.bl) v, W₁.zero_mem, J.zero_mem⟩
      exact ((mem_blockTwoSidedIdeal_iff C).mp hmem).2.1
    have hW₁ : W₁ = sndAnnSubmodule C J := by
      refine le_antisymm (fun w hw v ↦ hq.sndPairing_mem_of_mem_left hw v) fun w hw ↦ ?_
      have hmem : (⟨0, 0, w, 0⟩ : C.MatrixRing) ∈ blockTwoSidedIdeal C I V₁ W₁ J hq := by
        refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hH) ⟨0, 0, w, 0⟩ fun y ↦ ?_
        rw [mem_blockTwoSidedIdeal_iff]
        simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, MatrixRing.mul_bl, MatrixRing.mul_br,
          mul_zero, zero_mul, smul_zero, op_zero, zero_smul, map_zero, LinearMap.zero_apply,
          add_zero, zero_add]
        exact ⟨I.zero_mem, V₁.zero_mem, hq.smul_mem_bl_of_mem_snd (hw y.tr) w, J.zero_mem⟩
      exact ((mem_blockTwoSidedIdeal_iff C).mp hmem).2.2.1
    have hV_eq : (V₁ : Set P) = (sndAnnOpSubmodule C J : Set P) := by
      have heq := setOf_forall_fstPairing_mem_eq_of_isSemiprime C hH
      rw [hV₁]
      exact heq
    have hW_eq : (W₁ : Set Q) = (fstAnnOpSubmodule C I : Set Q) := by
      have heq := setOf_forall_fstPairing_mem_right_eq_of_isSemiprime C hH
      rw [hW₁]
      exact heq.symm
    exact ⟨hI, hJ, hV₁, hV_eq, hW₁, hW_eq⟩
  · rintro ⟨hI, hJ, hV₁, _, hW₁, _⟩
    rw [TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem]
    intro x hx
    rw [mem_blockTwoSidedIdeal_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hI) x.tl fun r ↦ ?_
      have h1 := ((mem_blockTwoSidedIdeal_iff C).mp (hx ⟨r, 0, 0, 0⟩)).1
      simpa [MatrixRing.mul_tl] using h1
    · rw [hV₁]
      intro w
      refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hI)
        (C.fstPairing x.tr w) fun r ↦ ?_
      have h2 := ((mem_blockTwoSidedIdeal_iff C).mp (hx ⟨0, 0, op r • w, 0⟩)).2.1
      simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, mul_zero, smul_zero, op_zero,
        zero_smul, zero_add, add_zero, C.fstPairing_smul_right] at h2
      rw [hV₁] at h2
      have h3 := h2 w
      rwa [C.fstPairing_smul_left] at h3
    · rw [hW₁]
      intro v
      refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hJ)
        (C.sndPairing x.bl v) fun s ↦ ?_
      have h3 := ((mem_blockTwoSidedIdeal_iff C).mp (hx ⟨0, op s • v, 0, 0⟩)).2.2.1
      simp only [MatrixRing.mul_bl, MatrixRing.mul_br, smul_zero, zero_smul, zero_add,
        op_zero, mul_zero, add_zero, C.sndPairing_smul_right] at h3
      rw [hW₁] at h3
      have h4 := h3 v
      rwa [C.sndPairing_smul_left] at h4
    · refine (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hJ) x.br fun s ↦ ?_
      have h4 := ((mem_blockTwoSidedIdeal_iff C).mp (hx ⟨0, 0, 0, s⟩)).2.2.2
      simpa [MatrixRing.mul_br] using h4

/-- **Theorem ** for an arbitrary two-sided ideal `H` of `C.MatrixRing`,
expressed via its projections `(fstIdeal C H, trSubmodule C H, blSubmodule C H, sndIdeal C H)`. -/
theorem isSemiprime_iff (H : TwoSidedIdeal C.MatrixRing) :
    H.IsSemiprime ↔
      (fstIdeal C H).IsSemiprime ∧ (sndIdeal C H).IsSemiprime ∧
      trSubmodule C H = fstAnnSubmodule C (fstIdeal C H) ∧
      (trSubmodule C H : Set P) = (sndAnnOpSubmodule C (sndIdeal C H) : Set P) ∧
      blSubmodule C H = sndAnnSubmodule C (sndIdeal C H) ∧
      (blSubmodule C H : Set Q) = (fstAnnOpSubmodule C (fstIdeal C H) : Set Q) := by
  have hblk := blockTwoSidedIdeal_projections C H
  conv_lhs => rw [← hblk]
  exact isSemiprime_blockTwoSidedIdeal_iff C (isIdealQuadruple_of_twoSidedIdeal C H)

/-- Properness-aware version of Theorem  for an arbitrary Morita context:
a two-sided ideal `H` of `C.MatrixRing` is proper and semiprime (`H ≠ ⊤ ∧ H.IsSemiprime`) if and
only if `fstIdeal C H` and `sndIdeal C H` are semiprime, at least one of them is proper, and
`trSubmodule C H` and `blSubmodule C H` equal the corresponding annihilator submodules. -/
theorem isSemiprime_and_ne_top_iff (H : TwoSidedIdeal C.MatrixRing) :
    H ≠ ⊤ ∧ H.IsSemiprime ↔
      (fstIdeal C H).IsSemiprime ∧ (sndIdeal C H).IsSemiprime ∧
      (fstIdeal C H ≠ ⊤ ∨ sndIdeal C H ≠ ⊤) ∧
      trSubmodule C H = fstAnnSubmodule C (fstIdeal C H) ∧
      (trSubmodule C H : Set P) = (sndAnnOpSubmodule C (sndIdeal C H) : Set P) ∧
      blSubmodule C H = sndAnnSubmodule C (sndIdeal C H) ∧
      (blSubmodule C H : Set Q) = (fstAnnOpSubmodule C (fstIdeal C H) : Set Q) := by
  rw [ne_eq, twoSidedIdeal_eq_top_iff, not_and_or, isSemiprime_iff]
  exact ⟨fun ⟨hne, hI, hJ, hV, hVop, hW, hWop⟩ ↦ ⟨hI, hJ, hne, hV, hVop, hW, hWop⟩,
    fun ⟨hI, hJ, hne, hV, hVop, hW, hWop⟩ ↦ ⟨hne, hI, hJ, hV, hVop, hW, hWop⟩⟩

/-- Under strictness (`C.IsStrict`), the properness-aware equivalence of Theorem
 holds verbatim: `H ≠ ⊤ ∧ H.IsSemiprime` iff both `fstIdeal C H` and
`sndIdeal C H` are proper and semiprime and `trSubmodule C H`, `blSubmodule C H` match the
annihilator submodules. -/
theorem isSemiprime_and_ne_top_iff_of_isStrict (hC : C.IsStrict)
    (H : TwoSidedIdeal C.MatrixRing) :
    H ≠ ⊤ ∧ H.IsSemiprime ↔
      (fstIdeal C H ≠ ⊤ ∧ (fstIdeal C H).IsSemiprime) ∧
      (sndIdeal C H ≠ ⊤ ∧ (sndIdeal C H).IsSemiprime) ∧
      trSubmodule C H = fstAnnSubmodule C (fstIdeal C H) ∧
      (trSubmodule C H : Set P) = (sndAnnOpSubmodule C (sndIdeal C H) : Set P) ∧
      blSubmodule C H = sndAnnSubmodule C (sndIdeal C H) ∧
      (blSubmodule C H : Set Q) = (fstAnnOpSubmodule C (fstIdeal C H) : Set Q) := by
  constructor
  · rintro ⟨hHne, hHsp⟩
    obtain ⟨hIne, hJne⟩ := fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict C hC hHne
    obtain ⟨hI, hJ, hV, hVop, hW, hWop⟩ := (isSemiprime_iff C H).mp hHsp
    exact ⟨⟨hIne, hI⟩, ⟨hJne, hJ⟩, hV, hVop, hW, hWop⟩
  · rintro ⟨⟨hIne, hI⟩, ⟨_, hJ⟩, hV, hVop, hW, hWop⟩
    refine ⟨fun htop ↦ hIne ((twoSidedIdeal_eq_top_iff C H).mp htop).1, ?_⟩
    exact (isSemiprime_iff C H).mpr ⟨hI, hJ, hV, hVop, hW, hWop⟩

end SemiprimeTwoSidedIdeals

section ZeroPairingCounterexample

/-- In `K_0(ℚ)`, `{x | x.br = 0}` is a proper semiprime two-sided ideal whose top-left component
equals `⊤` (so `fstIdeal ≠ ⊤` fails), refuting the properness-aware version of Theorem
 `(1) ⇒ (2)` in an arbitrary Morita context. -/
theorem not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat :
    ∃ H : TwoSidedIdeal (centralScale ℚ 0 (Subring.zero_mem _)).MatrixRing,
      H ≠ ⊤ ∧ H.IsSemiprime ∧ fstIdeal (centralScale ℚ 0 (Subring.zero_mem _)) H = ⊤ := by
  obtain ⟨H, hH, hnI⟩ := not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat
  exact ⟨H, hH.ne_top, hH.isSemiprime,
    (fstIdeal_eq_top_or_isPrime_of_isPrime _ hH).resolve_right hnI⟩

end ZeroPairingCounterexample

/-! ### 2. Example 2.12 (`T = (ℤ₄, 2ℤ₄, 2ℤ₄, ℤ₄)`) -/

section ZModFourExample

/-- The ideal `2ℤ₄` viewed as a `ℤ₄`-submodule of `ℤ₄`. -/
def zmodFourTwoSubmodule : Submodule (ZMod 4) (ZMod 4) :=
  Submodule.span (ZMod 4) {(2 : ZMod 4)}

/-- Membership in `zmodFourTwoSubmodule` is divisibility by `2` in `ℤ₄`. -/
lemma mem_zmodFourTwoSubmodule_iff {x : ZMod 4} :
    x ∈ zmodFourTwoSubmodule ↔ ∃ k : ZMod 4, x = 2 * k := by
  rw [zmodFourTwoSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩

/-- Right `(ZMod 4)ᵐᵒᵖ`-module structure on `zmodFourTwoSubmodule` via multiplication in `ℤ₄`. -/
instance instOpModuleZModFourTwo : Module (ZMod 4)ᵐᵒᵖ zmodFourTwoSubmodule where
  smul r x := ⟨x.1 * r.unop, by
    have h : r.unop • x.1 ∈ zmodFourTwoSubmodule :=
      zmodFourTwoSubmodule.smul_of_tower_mem r.unop x.2
    rwa [smul_eq_mul, mul_comm] at h⟩
  one_smul x := Subtype.ext (mul_one x.1)
  mul_smul r s x := Subtype.ext (mul_assoc x.1 s.unop r.unop).symm
  smul_zero r := Subtype.ext (zero_mul r.unop)
  smul_add r x y := Subtype.ext (add_mul x.1 y.1 r.unop)
  add_smul r s x := Subtype.ext (mul_add x.1 r.unop s.unop)
  zero_smul x := Subtype.ext (mul_zero x.1)

/-- Bimodule commutativity on `zmodFourTwoSubmodule`. -/
instance instSMulCommZModFourTwo : SMulCommClass (ZMod 4) (ZMod 4)ᵐᵒᵖ zmodFourTwoSubmodule where
  smul_comm r s x := Subtype.ext (mul_assoc r x.1 s.unop).symm

/-- The Morita context `T = (ℤ₄, 2ℤ₄, 2ℤ₄, ℤ₄)` of Example 2.12, where both pairings are
multiplication in `ℤ₄`. -/
def zmodFourExampleContext :
    MoritaPairing (ZMod 4) (ZMod 4) (ZMod 4) zmodFourTwoSubmodule zmodFourTwoSubmodule where
  fstPairing :=
    { toFun := fun v ↦
        { toFun := fun w ↦ v.1 * w.1
          map_add' := fun w₁ w₂ ↦ mul_add v.1 w₁.1 w₂.1
          map_smul' := fun r w ↦ by
            change v.1 * (r * w.1) = r * (v.1 * w.1)
            ring }
      map_add' := fun v₁ v₂ ↦ by
        ext w; exact add_mul v₁.1 v₂.1 w.1
      map_smul' := fun r v ↦ by
        ext w
        change (r * v.1) * w.1 = r * (v.1 * w.1)
        ring }
  sndPairing :=
    { toFun := fun w ↦
        { toFun := fun v ↦ w.1 * v.1
          map_add' := fun v₁ v₂ ↦ mul_add w.1 v₁.1 v₂.1
          map_smul' := fun r v ↦ by
            change w.1 * (r * v.1) = r * (w.1 * v.1)
            ring }
      map_add' := fun w₁ w₂ ↦ by
        ext v; exact add_mul w₁.1 w₂.1 v.1
      map_smul' := fun r w ↦ by
        ext v
        change (r * w.1) * v.1 = r * (w.1 * v.1)
        ring }
  fstPairing_smul_left a v w := mul_assoc a v.1 w.1
  fstPairing_smul_right a v w := (mul_assoc v.1 w.1 a).symm
  fstPairing_balance b v w := mul_assoc v.1 b w.1
  sndPairing_smul_left b w v := mul_assoc b w.1 v.1
  sndPairing_smul_right b w v := (mul_assoc w.1 v.1 b).symm
  sndPairing_balance a w v := mul_assoc w.1 a v.1
  fstPairing_smul_eq_sndPairing v₁ v₂ w := Subtype.ext (by
    change (v₁.1 * w.1) * v₂.1 = v₁.1 * (w.1 * v₂.1)
    ring)
  sndPairing_smul_eq_fstPairing w₁ w₂ v := Subtype.ext (by
    change (w₁.1 * v.1) * w₂.1 = w₁.1 * (v.1 * w₂.1)
    ring)

/-- The product of any two elements of `2ℤ₄` vanishes in `ℤ₄`. -/
lemma zmodFourTwo_mul_eq_zero (v w : zmodFourTwoSubmodule) : v.1 * w.1 = 0 := by
  obtain ⟨a, ha⟩ := mem_zmodFourTwoSubmodule_iff.mp v.2
  obtain ⟨b, hb⟩ := mem_zmodFourTwoSubmodule_iff.mp w.2
  rw [ha, hb]
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  calc (2 : ZMod 4) * a * (2 * b) = ((2 : ZMod 4) * 2) * (a * b) := by ring
    _ = 0 := by rw [h22, zero_mul]

/-- The ideal `2ℤ₄` as a `TwoSidedIdeal (ZMod 4)`. -/
def zmodFourTwoTwoSidedIdeal : TwoSidedIdeal (ZMod 4) :=
  TwoSidedIdeal.span {(2 : ZMod 4)}

/-- Membership in `zmodFourTwoTwoSidedIdeal` is divisibility by `2` in `ℤ₄`. -/
lemma mem_zmodFourTwoTwoSidedIdeal_iff {x : ZMod 4} :
    x ∈ zmodFourTwoTwoSidedIdeal ↔ ∃ k : ZMod 4, x = 2 * k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ TwoSidedIdeal.mul_mem_right _ 2 k
    (TwoSidedIdeal.subset_span (Set.mem_singleton _))⟩
  let I2 : TwoSidedIdeal (ZMod 4) := TwoSidedIdeal.mk' {y : ZMod 4 | ∃ k, y = 2 * k}
    ⟨0, by ring⟩
    (fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [hk₁, hk₂, mul_add]⟩)
    (fun ⟨k, hk⟩ ↦ ⟨-k, by rw [hk, mul_neg]⟩)
    (fun {r _} ⟨k, hk⟩ ↦ ⟨r * k, by rw [hk]; ring⟩)
    (fun {_ r} ⟨k, hk⟩ ↦ ⟨k * r, by rw [hk]; ring⟩)
  have hle : zmodFourTwoTwoSidedIdeal ≤ I2 :=
    TwoSidedIdeal.span_le.mpr
      (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨1, by ring⟩))
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)

/-- `2ℤ₄` is a semiprime two-sided ideal of `ℤ₄`. -/
lemma isSemiprime_zmodFourTwoTwoSidedIdeal : zmodFourTwoTwoSidedIdeal.IsSemiprime := by
  rw [TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem]
  intro a ha
  obtain ⟨k, hk⟩ := mem_zmodFourTwoTwoSidedIdeal_iff.mp (ha 1)
  clear ha
  rw [mem_zmodFourTwoTwoSidedIdeal_iff]
  revert a k hk; decide

/-- The ideal quadruple `(2ℤ₄, 2ℤ₄, 2ℤ₄, {0})` in `zmodFourExampleContext`. -/
theorem zmodFourExampleQuadruple :
    IsIdealQuadruple zmodFourExampleContext zmodFourTwoTwoSidedIdeal ⊤ ⊤ ⊥ where
  fstPairing_mem_of_mem_left {v} _ w := by
    change v.1 * w.1 ∈ zmodFourTwoTwoSidedIdeal
    rw [zmodFourTwo_mul_eq_zero]; exact zmodFourTwoTwoSidedIdeal.zero_mem
  fstPairing_mem_of_mem_right v {w} _ := by
    change v.1 * w.1 ∈ zmodFourTwoTwoSidedIdeal
    rw [zmodFourTwo_mul_eq_zero]; exact zmodFourTwoTwoSidedIdeal.zero_mem
  sndPairing_mem_of_mem_left {w} _ v := by
    change w.1 * v.1 ∈ (⊥ : TwoSidedIdeal (ZMod 4))
    rw [zmodFourTwo_mul_eq_zero]; exact (⊥ : TwoSidedIdeal (ZMod 4)).zero_mem
  sndPairing_mem_of_mem_right w {v} _ := by
    change w.1 * v.1 ∈ (⊥ : TwoSidedIdeal (ZMod 4))
    rw [zmodFourTwo_mul_eq_zero]; exact (⊥ : TwoSidedIdeal (ZMod 4)).zero_mem
  smul_mem_tr_of_mem_fst _ _ := Submodule.mem_top
  op_smul_mem_tr_of_mem_snd _ _ _ := Submodule.mem_top
  smul_mem_bl_of_mem_snd _ _ := Submodule.mem_top
  op_smul_mem_bl_of_mem_fst _ _ _ := Submodule.mem_top
  op_smul_mem_tr := fun _ {_} _ ↦ Submodule.mem_top
  op_smul_mem_bl := fun _ {_} _ ↦ Submodule.mem_top

/-- The two-sided ideal `H = (2ℤ₄, 2ℤ₄, 2ℤ₄, {0})` of Example 2.12. -/
def zmodFourExampleIdeal : TwoSidedIdeal zmodFourExampleContext.MatrixRing :=
  blockTwoSidedIdeal zmodFourExampleContext
    zmodFourTwoTwoSidedIdeal ⊤ ⊤ ⊥ zmodFourExampleQuadruple

/-- **Example 2.12**: in `T = (ℤ₄, 2ℤ₄, 2ℤ₄, ℤ₄)`, the two-sided ideal `H = (2ℤ₄, 2ℤ₄, 2ℤ₄, {0})`
satisfies `I = 2ℤ₄` semiprime and the annihilator submodule equalities `V₁ = {v : vW ⊆ I}` and
`W₁ = {w : wV ⊆ J}`, yet `J = {0}` is not semiprime in `ℤ₄` and `H` is not a semiprime ideal of
`T` because `diag(0, 2) * T * diag(0, 2) = {0} ⊆ H` while `diag(0, 2) ∉ H`. -/
theorem not_isSemiprime_zmodFourExampleIdeal :
    (fstIdeal zmodFourExampleContext zmodFourExampleIdeal).IsSemiprime ∧
    trSubmodule zmodFourExampleContext zmodFourExampleIdeal =
      fstAnnSubmodule zmodFourExampleContext
        (fstIdeal zmodFourExampleContext zmodFourExampleIdeal) ∧
    blSubmodule zmodFourExampleContext zmodFourExampleIdeal =
      sndAnnSubmodule zmodFourExampleContext
        (sndIdeal zmodFourExampleContext zmodFourExampleIdeal) ∧
    ¬ (sndIdeal zmodFourExampleContext zmodFourExampleIdeal).IsSemiprime ∧
    ¬ zmodFourExampleIdeal.IsSemiprime := by
  dsimp only [zmodFourExampleIdeal]
  refine ⟨?_, ?_, ?_, ?_, fun hsp ↦ ?_⟩
  · rw [fstIdeal_blockTwoSidedIdeal]; exact isSemiprime_zmodFourTwoTwoSidedIdeal
  · rw [trSubmodule_blockTwoSidedIdeal, fstIdeal_blockTwoSidedIdeal]
    ext v
    simp only [Submodule.mem_top, true_iff]
    intro w
    change v.1 * w.1 ∈ zmodFourTwoTwoSidedIdeal
    rw [zmodFourTwo_mul_eq_zero]
    exact zmodFourTwoTwoSidedIdeal.zero_mem
  · rw [blSubmodule_blockTwoSidedIdeal, sndIdeal_blockTwoSidedIdeal]
    ext w
    simp only [Submodule.mem_top, true_iff]
    intro v
    change w.1 * v.1 ∈ (⊥ : TwoSidedIdeal (ZMod 4))
    rw [zmodFourTwo_mul_eq_zero]
    exact (⊥ : TwoSidedIdeal (ZMod 4)).zero_mem
  · rw [sndIdeal_blockTwoSidedIdeal, TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem, not_forall]
    refine ⟨(2 : ZMod 4), fun h ↦ ?_⟩
    have h2 : (2 : ZMod 4) ∈ (⊥ : TwoSidedIdeal (ZMod 4)) := h fun r ↦ by
      rw [TwoSidedIdeal.mem_bot]
      revert r; decide
    rw [TwoSidedIdeal.mem_bot] at h2
    revert h2; decide
  · let x : zmodFourExampleContext.MatrixRing := ⟨0, 0, 0, 2⟩
    have hsand : ∀ y : zmodFourExampleContext.MatrixRing, x * y * x ∈
        blockTwoSidedIdeal zmodFourExampleContext
          zmodFourTwoTwoSidedIdeal ⊤ ⊤ ⊥ zmodFourExampleQuadruple := by
      intro y
      rw [mem_blockTwoSidedIdeal_iff]
      refine ⟨zmodFourTwoTwoSidedIdeal.zero_mem, Submodule.mem_top, Submodule.mem_top, ?_⟩
      rw [TwoSidedIdeal.mem_bot]
      simp only [x, MatrixRing.mul_br, MatrixRing.mul_bl, map_zero, LinearMap.zero_apply, zero_add]
      have h22 : (2 : ZMod 4) * 2 = 0 := by decide
      calc (2 : ZMod 4) * y.br * 2 = ((2 : ZMod 4) * 2) * y.br := by ring
        _ = 0 := by rw [h22, zero_mul]
    have hx := (TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mp hsp) x hsand
    have hxbr := ((mem_blockTwoSidedIdeal_iff zmodFourExampleContext).mp hx).2.2.2
    have h20 : (2 : ZMod 4) = 0 := by simpa [TwoSidedIdeal.mem_bot] using hxbr
    revert h20; decide

end ZModFourExample

end Papers.arxiv_1812_02920
