module

public import Papers.arxiv_1812_02920.BoundaryPrimes
public import Papers.arxiv_1812_02920.ColumnPrimality
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical

/-!
# Prime Radical and Quotient Contexts in a Morita Context

Formalization of:
* Sands's theorem (, `primeRadical_bot_eq_blockTwoSidedIdeal`) characterizing
  the Baer–McCoy prime radical `P(T)` of a general Morita context `T = (R, V, W, S)` as
  `(P(R), V₀, W₀, P(S))` together with the alternative descriptions of `V₀` and `W₀`
  (`fstAnnSubmodule_primeRadical_coe_eq`, `sndAnnSubmodule_primeRadical_coe_eq`); and
* Proposition 2.10 (`quotientPairing`, `quotientMatrixRingEquiv`, `primeRadicalQuotientRingEquiv`),
  establishing the canonical ring isomorphism `T / P(T) ≃+* (R / P(R), V / V₀, W / W₀, S / P(S))`.

## Main declarations

* `Papers.arxiv_1812_02920.isIdealQuadruple_primeRadical`,
  `Papers.arxiv_1812_02920.primeRadical_bot_eq_blockTwoSidedIdeal`,
  `Papers.arxiv_1812_02920.fstAnnSubmodule_primeRadical_coe_eq`,
  `Papers.arxiv_1812_02920.sndAnnSubmodule_primeRadical_coe_eq`
* `Papers.arxiv_1812_02920.quotientPairing`,
  `Papers.arxiv_1812_02920.quotientMatrixRingEquiv`,
  `Papers.arxiv_1812_02920.primeRadicalQuotientRingEquiv`

## Source correspondence

* `main.tex` (`arXiv:1812.02920`):
  * Theorem  (Sands's theorem): `isIdealQuadruple_primeRadical`,
    `primeRadical_bot_eq_blockTwoSidedIdeal`, `fstAnnSubmodule_primeRadical_coe_eq`,
    `sndAnnSubmodule_primeRadical_coe_eq`.
  * Proposition 2.10 (lines 847–888): `quotientPairing`, `quotientMatrixRingEquiv`,
    `primeRadicalQuotientRingEquiv`.

## Formalization Notes

* None for the results in this module.
-/

public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

/-! ### 1. Sands's theorem on the prime radical of a Morita context -/

section PrimeRadicalTheorem

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-- The radical quadruple `(P(A), V₀, W₀, P(B))` is an `IsIdealQuadruple`. -/
theorem isIdealQuadruple_primeRadical :
    IsIdealQuadruple C
      (⊥ : TwoSidedIdeal A).primeRadical
      (fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical)
      (sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical)
      (⊥ : TwoSidedIdeal B).primeRadical where
  fstPairing_mem_of_mem_left hv w := hv w
  fstPairing_mem_of_mem_right p {q} hw := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro I hI _
    obtain ⟨H, hH, hfst, _⟩ := exists_isPrime_fstIdeal_eq C hI
    have hq := isIdealQuadruple_of_twoSidedIdeal C H
    rw [← hfst]
    refine hq.fstPairing_mem_of_mem_right p ?_
    rw [blSubmodule_eq_sndAnnSubmodule_of_isPrime C hH]
    rcases sndIdeal_eq_top_or_isPrime_of_isPrime C hH with hJtop | hJprime
    · rw [hJtop]; intro _; exact TwoSidedIdeal.mem_top B
    · intro v
      exact (TwoSidedIdeal.mem_primeRadical_iff.mp (hw v)) (sndIdeal C H) hJprime bot_le
  sndPairing_mem_of_mem_left hw v := hw v
  sndPairing_mem_of_mem_right w {p} hv := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro J hJ _
    obtain ⟨H, hH, hsnd, _⟩ := exists_isPrime_sndIdeal_eq C hJ
    have hq := isIdealQuadruple_of_twoSidedIdeal C H
    rw [← hsnd]
    refine hq.sndPairing_mem_of_mem_right w ?_
    rw [trSubmodule_eq_fstAnnSubmodule_of_isPrime C hH]
    rcases fstIdeal_eq_top_or_isPrime_of_isPrime C hH with hItop | hIprime
    · rw [hItop]; intro _; exact TwoSidedIdeal.mem_top A
    · intro q
      exact (TwoSidedIdeal.mem_primeRadical_iff.mp (hv q)) (fstIdeal C H) hIprime bot_le
  smul_mem_tr_of_mem_fst ha p w := by
    rw [C.fstPairing_smul_left]
    exact (⊥ : TwoSidedIdeal A).primeRadical.mul_mem_right _ _ ha
  op_smul_mem_tr_of_mem_snd p {b} hb w := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro I hI _
    obtain ⟨H, hH, _, htr⟩ := exists_isPrime_fstIdeal_eq C hI
    have hq := isIdealQuadruple_of_twoSidedIdeal C H
    have hbH : b ∈ sndIdeal C H := by
      rcases sndIdeal_eq_top_or_isPrime_of_isPrime C hH with hJtop | hJprime
      · rw [hJtop]; exact TwoSidedIdeal.mem_top B
      · exact (TwoSidedIdeal.mem_primeRadical_iff.mp hb) (sndIdeal C H) hJprime bot_le
    have hmem : op b • p ∈ trSubmodule C H := hq.op_smul_mem_tr_of_mem_snd p hbH
    rw [htr] at hmem
    exact hmem w
  smul_mem_bl_of_mem_snd hb q v := by
    rw [C.sndPairing_smul_left]
    exact (⊥ : TwoSidedIdeal B).primeRadical.mul_mem_right _ _ hb
  op_smul_mem_bl_of_mem_fst q {a} ha v := by
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro J hJ _
    obtain ⟨H, hH, _, hbl⟩ := exists_isPrime_sndIdeal_eq C hJ
    have hq := isIdealQuadruple_of_twoSidedIdeal C H
    have haH : a ∈ fstIdeal C H := by
      rcases fstIdeal_eq_top_or_isPrime_of_isPrime C hH with hItop | hIprime
      · rw [hItop]; exact TwoSidedIdeal.mem_top A
      · exact (TwoSidedIdeal.mem_primeRadical_iff.mp ha) (fstIdeal C H) hIprime bot_le
    have hmem : op a • q ∈ blSubmodule C H := hq.op_smul_mem_bl_of_mem_fst q haH
    rw [hbl] at hmem
    exact hmem v
  op_smul_mem_tr b {p} hp w := by
    rw [C.fstPairing_balance]; exact hp (b • w)
  op_smul_mem_bl a {q} hq v := by
    rw [C.sndPairing_balance]; exact hq (a • v)

/-- **Theorem  (Sands's theorem)**: the Baer–McCoy prime radical
`P(T) = (⊥ : TwoSidedIdeal C.MatrixRing).primeRadical` of a Morita context is the block ideal
`(P(A), V₀, W₀, P(B))` where `V₀ = fstAnnSubmodule C P(A)` and `W₀ = sndAnnSubmodule C P(B)`. -/
theorem primeRadical_bot_eq_blockTwoSidedIdeal :
    (⊥ : TwoSidedIdeal C.MatrixRing).primeRadical =
      blockTwoSidedIdeal C
        (⊥ : TwoSidedIdeal A).primeRadical
        (fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical)
        (sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical)
        (⊥ : TwoSidedIdeal B).primeRadical
        (isIdealQuadruple_primeRadical C) := by
  ext x
  rw [TwoSidedIdeal.mem_primeRadical_iff, mem_blockTwoSidedIdeal_iff]
  refine ⟨fun hx ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨hxtl, hxtr, hxbl, hxbr⟩ H hH _ ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro I hI _
    obtain ⟨H, hH, hfst, _⟩ := exists_isPrime_fstIdeal_eq C hI
    rw [← hfst]
    exact ((mem_twoSidedIdeal_iff_mem_projections C H x).mp (hx H hH bot_le)).1
  · intro w
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro I hI _
    obtain ⟨H, hH, _, htr⟩ := exists_isPrime_fstIdeal_eq C hI
    have hmem : x.tr ∈ trSubmodule C H :=
      ((mem_twoSidedIdeal_iff_mem_projections C H x).mp (hx H hH bot_le)).2.1
    rw [htr] at hmem
    exact hmem w
  · intro v
    rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro J hJ _
    obtain ⟨H, hH, _, hbl⟩ := exists_isPrime_sndIdeal_eq C hJ
    have hmem : x.bl ∈ blSubmodule C H :=
      ((mem_twoSidedIdeal_iff_mem_projections C H x).mp (hx H hH bot_le)).2.2.1
    rw [hbl] at hmem
    exact hmem v
  · rw [TwoSidedIdeal.mem_primeRadical_iff]
    intro J hJ _
    obtain ⟨H, hH, hsnd, _⟩ := exists_isPrime_sndIdeal_eq C hJ
    rw [← hsnd]
    exact ((mem_twoSidedIdeal_iff_mem_projections C H x).mp (hx H hH bot_le)).2.2.2
  · rw [mem_twoSidedIdeal_iff_mem_projections]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases fstIdeal_eq_top_or_isPrime_of_isPrime C hH with htop | hprime
      · rw [htop]; exact TwoSidedIdeal.mem_top A
      · exact (TwoSidedIdeal.mem_primeRadical_iff.mp hxtl) (fstIdeal C H) hprime bot_le
    · rw [trSubmodule_eq_fstAnnSubmodule_of_isPrime C hH]
      rcases fstIdeal_eq_top_or_isPrime_of_isPrime C hH with htop | hprime
      · rw [htop]; intro _; exact TwoSidedIdeal.mem_top A
      · intro w
        exact (TwoSidedIdeal.mem_primeRadical_iff.mp (hxtr w)) (fstIdeal C H) hprime bot_le
    · rw [blSubmodule_eq_sndAnnSubmodule_of_isPrime C hH]
      rcases sndIdeal_eq_top_or_isPrime_of_isPrime C hH with htop | hprime
      · rw [htop]; intro _; exact TwoSidedIdeal.mem_top B
      · intro v
        exact (TwoSidedIdeal.mem_primeRadical_iff.mp (hxbl v)) (sndIdeal C H) hprime bot_le
    · rcases sndIdeal_eq_top_or_isPrime_of_isPrime C hH with htop | hprime
      · rw [htop]; exact TwoSidedIdeal.mem_top B
      · exact (TwoSidedIdeal.mem_primeRadical_iff.mp hxbr) (sndIdeal C H) hprime bot_le

/-- The two set-theoretic descriptions of `V₀` in Theorem  coincide:
`{v ∈ P | ∀ w ∈ Q, μ(v, w) ∈ P(A)} = {v ∈ P | ∀ w ∈ Q, τ(w, v) ∈ P(B)}`. -/
theorem fstAnnSubmodule_primeRadical_coe_eq :
    (fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical : Set P) =
      (sndAnnOpSubmodule C (⊥ : TwoSidedIdeal B).primeRadical : Set P) := by
  have hsemiprime :
      (blockTwoSidedIdeal C
        (⊥ : TwoSidedIdeal A).primeRadical
        (fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical)
        (sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical)
        (⊥ : TwoSidedIdeal B).primeRadical
        (isIdealQuadruple_primeRadical C)).IsSemiprime :=
    primeRadical_bot_eq_blockTwoSidedIdeal C ▸ TwoSidedIdeal.instIsSemiprimePrimeRadical ⊥
  exact setOf_forall_fstPairing_mem_eq_of_isSemiprime C hsemiprime

/-- The two set-theoretic descriptions of `W₀` in Theorem  coincide:
`{w ∈ Q | ∀ v ∈ P, τ(w, v) ∈ P(B)} = {w ∈ Q | ∀ v ∈ P, μ(v, w) ∈ P(A)}`. -/
theorem sndAnnSubmodule_primeRadical_coe_eq :
    (sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical : Set Q) =
      (fstAnnOpSubmodule C (⊥ : TwoSidedIdeal A).primeRadical : Set Q) := by
  have hsemiprime :
      (blockTwoSidedIdeal C
        (⊥ : TwoSidedIdeal A).primeRadical
        (fstAnnSubmodule C (⊥ : TwoSidedIdeal A).primeRadical)
        (sndAnnSubmodule C (⊥ : TwoSidedIdeal B).primeRadical)
        (⊥ : TwoSidedIdeal B).primeRadical
        (isIdealQuadruple_primeRadical C)).IsSemiprime :=
    primeRadical_bot_eq_blockTwoSidedIdeal C ▸ TwoSidedIdeal.instIsSemiprimePrimeRadical ⊥
  exact (setOf_forall_fstPairing_mem_right_eq_of_isSemiprime C hsemiprime).symm

end PrimeRadicalTheorem

/-! ### 2. Quotient Morita context and Proposition 2.10
(`T / P(T) ≃+* (R/P(R), V/V₀, W/W₀, S/P(S))`) -/

section QuotientMoritaContext

section QuotientTypes

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]

/-- The quotient module `P ⧸ V₁` equipped with the induced `(A ⧸ I, (B ⧸ J)ᵐᵒᵖ)`-bimodule
structure attached to an ideal quadruple `hq : IsIdealQuadruple C I V₁ W₁ J`. -/
@[ext]
structure QuotientFst (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A} {V₁ : Submodule A P}
    {W₁ : Submodule B Q} {J : TwoSidedIdeal B} (hq : IsIdealQuadruple C I V₁ W₁ J) : Type _ where
  /-- The underlying coset in `P ⧸ V₁`. -/
  toQuotient : P ⧸ V₁

/-- The quotient module `Q ⧸ W₁` equipped with the induced `(B ⧸ J, (A ⧸ I)ᵐᵒᵖ)`-bimodule
structure attached to an ideal quadruple `hq : IsIdealQuadruple C I V₁ W₁ J`. -/
@[ext]
structure QuotientSnd (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A} {V₁ : Submodule A P}
    {W₁ : Submodule B Q} {J : TwoSidedIdeal B} (hq : IsIdealQuadruple C I V₁ W₁ J) : Type _ where
  /-- The underlying coset in `Q ⧸ W₁`. -/
  toQuotient : Q ⧸ W₁

end QuotientTypes

namespace QuotientFst

section Basic

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- Canonical quotient map `P → QuotientFst C hq`. -/
def ofElement (p : P) : QuotientFst C hq :=
  ⟨Submodule.Quotient.mk p⟩

/-- `toQuotient` of `QuotientFst.ofElement p` is `Submodule.Quotient.mk p`. -/
@[simp, grind =]
theorem toQuotient_ofElement (p : P) :
    (ofElement p : QuotientFst C hq).toQuotient = Submodule.Quotient.mk p := by
  rw [ofElement]

@[elab_as_elim]
private theorem induction_on {motive : QuotientFst C hq → Prop} (x : QuotientFst C hq)
    (h : ∀ p : P, motive (ofElement p)) : motive x := by
  rcases x with ⟨y⟩
  induction y using Submodule.Quotient.induction_on with
  | H p => exact h p

/-- Zero coset in `QuotientFst C hq`. -/
instance instZero : Zero (QuotientFst C hq) where
  zero := ⟨0⟩

/-- Addition on `QuotientFst C hq`. -/
instance instAdd : Add (QuotientFst C hq) where
  add x y := ⟨x.toQuotient + y.toQuotient⟩

/-- Negation on `QuotientFst C hq`. -/
instance instNeg : Neg (QuotientFst C hq) where
  neg x := ⟨-x.toQuotient⟩

/-- Subtraction on `QuotientFst C hq`. -/
instance instSub : Sub (QuotientFst C hq) where
  sub x y := ⟨x.toQuotient - y.toQuotient⟩

/-- Additive commutative group structure on `QuotientFst C hq`. -/
instance instAddCommGroup : AddCommGroup (QuotientFst C hq) where
  add_assoc _ _ _ := QuotientFst.ext (add_assoc _ _ _)
  zero_add _ := QuotientFst.ext (zero_add _)
  add_zero _ := QuotientFst.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := QuotientFst.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := QuotientFst.ext (sub_eq_add_neg _ _)
  add_comm _ _ := QuotientFst.ext (add_comm _ _)

/-- Left `(A ⧸ I)`-module structure on `QuotientFst C hq`. -/
instance instModuleLeft : Module (A ⧸ I) (QuotientFst C hq) :=
  let act (a : A) : P ⧸ V₁ →+ P ⧸ V₁ :=
    QuotientAddGroup.lift V₁.toAddSubgroup
      { toFun := fun p ↦ (Submodule.Quotient.mk (a • p) : P ⧸ V₁)
        map_zero' := by rw [smul_zero, Submodule.Quotient.mk_zero]
        map_add' := fun p₁ p₂ ↦ by rw [smul_add, Submodule.Quotient.mk_add] }
      fun p hp ↦ (Submodule.Quotient.mk_eq_zero V₁).mpr (V₁.smul_mem a hp)
  let homA : A →ₙ+* AddMonoid.End (P ⧸ V₁) :=
    { toFun := act
      map_mul' := fun a₁ a₂ ↦ by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk ((a₁ * a₂) • p) : P ⧸ V₁) =
            Submodule.Quotient.mk (a₁ • (a₂ • p))
          rw [mul_smul]
      map_zero' := by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk ((0 : A) • p) : P ⧸ V₁) = 0
          rw [zero_smul, Submodule.Quotient.mk_zero]
      map_add' := fun a₁ a₂ ↦ by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk ((a₁ + a₂) • p) : P ⧸ V₁) =
            Submodule.Quotient.mk (a₁ • p) + Submodule.Quotient.mk (a₂ • p)
          rw [add_smul, Submodule.Quotient.mk_add] }
  let liftHom : A ⧸ I →ₙ+* AddMonoid.End (P ⧸ V₁) :=
    TwoSidedIdeal.Quotient.lift I homA fun a ha ↦ by
      ext y
      induction y using Submodule.Quotient.induction_on with
      | H p =>
        change (Submodule.Quotient.mk (a • p) : P ⧸ V₁) = 0
        exact (Submodule.Quotient.mk_eq_zero V₁).mpr (hq.smul_mem_tr_of_mem_fst ha p)
  { smul := fun qA x ↦ ⟨liftHom qA x.toQuotient⟩
    one_smul := fun x ↦ QuotientFst.ext <| by
      rw [← TwoSidedIdeal.Quotient.mk_one I]
      obtain ⟨y⟩ := x
      induction y using Submodule.Quotient.induction_on with
      | H p =>
        change liftHom (TwoSidedIdeal.Quotient.mk I 1) (Submodule.Quotient.mk p) =
          Submodule.Quotient.mk p
        rw [TwoSidedIdeal.Quotient.lift_mk]
        change (Submodule.Quotient.mk ((1 : A) • p) : P ⧸ V₁) = Submodule.Quotient.mk p
        rw [one_smul]
    mul_smul := fun q₁ q₂ x ↦ QuotientFst.ext <| by
      change liftHom (q₁ * q₂) x.toQuotient = liftHom q₁ (liftHom q₂ x.toQuotient)
      rw [map_mul]; rfl
    smul_zero := fun qA ↦ QuotientFst.ext (liftHom qA).map_zero
    smul_add := fun qA x y ↦ QuotientFst.ext ((liftHom qA).map_add x.toQuotient y.toQuotient)
    add_smul := fun q₁ q₂ x ↦ QuotientFst.ext <| by
      change liftHom (q₁ + q₂) x.toQuotient = liftHom q₁ x.toQuotient + liftHom q₂ x.toQuotient
      rw [map_add]; rfl
    zero_smul := fun x ↦ QuotientFst.ext <| by
      change liftHom 0 x.toQuotient = 0
      rw [map_zero]; rfl }

/-- Right `(B ⧸ J)`-module structure (`Module (B ⧸ J)ᵐᵒᵖ`) on `QuotientFst C hq`. -/
instance instModuleRight : Module (B ⧸ J)ᵐᵒᵖ (QuotientFst C hq) :=
  let act (b : B) : P ⧸ V₁ →+ P ⧸ V₁ :=
    QuotientAddGroup.lift V₁.toAddSubgroup
      { toFun := fun p ↦ (Submodule.Quotient.mk (op b • p) : P ⧸ V₁)
        map_zero' := by rw [smul_zero, Submodule.Quotient.mk_zero]
        map_add' := fun p₁ p₂ ↦ by rw [smul_add, Submodule.Quotient.mk_add] }
      fun p hp ↦ (Submodule.Quotient.mk_eq_zero V₁).mpr (hq.op_smul_mem_tr b hp)
  let homB : B →ₙ+* (AddMonoid.End (P ⧸ V₁))ᵐᵒᵖ :=
    { toFun := fun b ↦ op (act b)
      map_mul' := fun b₁ b₂ ↦ by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk (op (b₁ * b₂) • p) : P ⧸ V₁) =
            Submodule.Quotient.mk (op b₂ • (op b₁ • p))
          rw [op_mul, mul_smul]
      map_zero' := by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk (op (0 : B) • p) : P ⧸ V₁) = 0
          rw [op_zero, zero_smul, Submodule.Quotient.mk_zero]
      map_add' := fun b₁ b₂ ↦ by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H p =>
          change (Submodule.Quotient.mk (op (b₁ + b₂) • p) : P ⧸ V₁) =
            Submodule.Quotient.mk (op b₁ • p) + Submodule.Quotient.mk (op b₂ • p)
          rw [op_add, add_smul, Submodule.Quotient.mk_add] }
  let liftHom : B ⧸ J →ₙ+* (AddMonoid.End (P ⧸ V₁))ᵐᵒᵖ :=
    TwoSidedIdeal.Quotient.lift J homB fun b hb ↦ by
      apply unop_injective
      ext y
      induction y using Submodule.Quotient.induction_on with
      | H p =>
        change (Submodule.Quotient.mk (op b • p) : P ⧸ V₁) = 0
        exact (Submodule.Quotient.mk_eq_zero V₁).mpr (hq.op_smul_mem_tr_of_mem_snd p hb)
  { smul := fun qB x ↦ ⟨(liftHom qB.unop).unop x.toQuotient⟩
    one_smul := fun x ↦ QuotientFst.ext <| by
      have hone : (1 : (B ⧸ J)ᵐᵒᵖ) = op (TwoSidedIdeal.Quotient.mk J 1) := by
        rw [TwoSidedIdeal.Quotient.mk_one]; rfl
      rw [hone]
      obtain ⟨y⟩ := x
      induction y using Submodule.Quotient.induction_on with
      | H p =>
        change (liftHom (TwoSidedIdeal.Quotient.mk J 1)).unop (Submodule.Quotient.mk p) =
          Submodule.Quotient.mk p
        rw [TwoSidedIdeal.Quotient.lift_mk]
        change (Submodule.Quotient.mk (op (1 : B) • p) : P ⧸ V₁) = Submodule.Quotient.mk p
        rw [op_one, one_smul]
    mul_smul := fun q₁ q₂ x ↦ QuotientFst.ext <| by
      change (liftHom (q₂.unop * q₁.unop)).unop x.toQuotient =
        (liftHom q₁.unop).unop ((liftHom q₂.unop).unop x.toQuotient)
      rw [map_mul, unop_mul]; rfl
    smul_zero := fun qB ↦ QuotientFst.ext (liftHom qB.unop).unop.map_zero
    smul_add := fun qB x y ↦
      QuotientFst.ext ((liftHom qB.unop).unop.map_add x.toQuotient y.toQuotient)
    add_smul := fun q₁ q₂ x ↦ QuotientFst.ext <| by
      change (liftHom (q₁.unop + q₂.unop)).unop x.toQuotient =
        (liftHom q₁.unop).unop x.toQuotient + (liftHom q₂.unop).unop x.toQuotient
      rw [map_add, unop_add]; rfl
    zero_smul := fun x ↦ QuotientFst.ext <| by
      change (liftHom 0).unop x.toQuotient = 0
      rw [map_zero, unop_zero]; rfl }

/-- `QuotientFst.ofElement 0 = 0`. -/
@[simp, grind =]
theorem ofElement_zero : (ofElement 0 : QuotientFst C hq) = 0 :=
  QuotientFst.ext (Submodule.Quotient.mk_zero V₁)

/-- `QuotientFst.ofElement p = 0 ↔ p ∈ V₁`. -/
@[simp, grind =]
theorem ofElement_eq_zero (p : P) : (ofElement p : QuotientFst C hq) = 0 ↔ p ∈ V₁ := by
  rw [QuotientFst.ext_iff]
  exact Submodule.Quotient.mk_eq_zero V₁

/-- `QuotientFst.ofElement (p₁ + p₂) = QuotientFst.ofElement p₁ + QuotientFst.ofElement p₂`. -/
@[simp, grind =]
theorem ofElement_add (p₁ p₂ : P) :
    (ofElement (p₁ + p₂) : QuotientFst C hq) = ofElement p₁ + ofElement p₂ :=
  QuotientFst.ext (Submodule.Quotient.mk_add V₁)

/-- `QuotientFst.ofElement (-p) = -QuotientFst.ofElement p`. -/
@[simp, grind =]
theorem ofElement_neg (p : P) : (ofElement (-p) : QuotientFst C hq) = -ofElement p :=
  QuotientFst.ext (Submodule.Quotient.mk_neg V₁)

/-- `QuotientFst.ofElement (p₁ - p₂) = QuotientFst.ofElement p₁ - QuotientFst.ofElement p₂`. -/
@[simp, grind =]
theorem ofElement_sub (p₁ p₂ : P) :
    (ofElement (p₁ - p₂) : QuotientFst C hq) = ofElement p₁ - ofElement p₂ :=
  QuotientFst.ext (Submodule.Quotient.mk_sub V₁)

/-- Left `(A ⧸ I)`-action on `QuotientFst.ofElement p`. -/
@[simp, grind =]
theorem left_smul_ofElement (a : A) (p : P) :
    (TwoSidedIdeal.Quotient.mk I a : A ⧸ I) • (ofElement p : QuotientFst C hq) =
      ofElement (a • p) :=
  QuotientFst.ext <|
    congrFun (congrArg DFunLike.coe (TwoSidedIdeal.Quotient.lift_mk I _ _ a))
      (Submodule.Quotient.mk p)

/-- Right `(B ⧸ J)`-action on `QuotientFst.ofElement p`. -/
@[simp, grind =]
theorem op_smul_ofElement (b : B) (p : P) :
    op (TwoSidedIdeal.Quotient.mk J b : B ⧸ J) • (ofElement p : QuotientFst C hq) =
      ofElement (op b • p) :=
  QuotientFst.ext <|
    congrArg (fun φ : (AddMonoid.End (P ⧸ V₁))ᵐᵒᵖ ↦ φ.unop (Submodule.Quotient.mk p))
      (TwoSidedIdeal.Quotient.lift_mk J _ _ b)

end Basic

section TowerAndComm

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- `R`-module structure on `QuotientFst C hq` inherited from `P ⧸ V₁`. -/
instance instModuleR : Module R (QuotientFst C hq) where
  smul r x := ⟨r • x.toQuotient⟩
  one_smul x := QuotientFst.ext (one_smul R x.toQuotient)
  mul_smul r₁ r₂ x := QuotientFst.ext (mul_smul r₁ r₂ x.toQuotient)
  smul_zero r := QuotientFst.ext (smul_zero r)
  smul_add r x y := QuotientFst.ext (smul_add r x.toQuotient y.toQuotient)
  add_smul r₁ r₂ x := QuotientFst.ext (add_smul r₁ r₂ x.toQuotient)
  zero_smul x := QuotientFst.ext (zero_smul R x.toQuotient)

/-- `QuotientFst.ofElement (r • p) = r • QuotientFst.ofElement p`. -/
@[simp, grind =]
theorem ofElement_smul (r : R) (p : P) :
    (ofElement (r • p) : QuotientFst C hq) = r • ofElement p :=
  QuotientFst.ext (Submodule.Quotient.mk_smul V₁ r p)

/-- Canonical `R`-linear isomorphism `QuotientFst C hq ≃ₗ[R] P ⧸ V₁`. -/
def linearEquivR : QuotientFst C hq ≃ₗ[R] P ⧸ V₁ where
  toFun := toQuotient
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `QuotientFst.linearEquivR` at `QuotientFst.ofElement p`. -/
@[simp, grind =]
theorem linearEquivR_ofElement (p : P) :
    linearEquivR (ofElement p : QuotientFst C hq) = Submodule.Quotient.mk p := by
  rw [linearEquivR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toQuotient_ofElement]

/-- Evaluation of `QuotientFst.linearEquivR.symm` at `Submodule.Quotient.mk p`. -/
@[simp, grind =]
theorem linearEquivR_symm_mk (p : P) :
    (linearEquivR (C := C) (hq := hq)).symm (Submodule.Quotient.mk p) = ofElement p := by
  rw [linearEquivR, LinearEquiv.coe_symm_mk, ofElement]

end TowerAndComm

section BimoduleComm

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- Bimodule commutativity between `A ⧸ I` and `(B ⧸ J)ᵐᵒᵖ` on `QuotientFst C hq`. -/
instance instSMulCommClass : SMulCommClass (A ⧸ I) (B ⧸ J)ᵐᵒᵖ (QuotientFst C hq) where
  smul_comm qA qB x := by
    induction qB using MulOpposite.rec' with
    | h uB =>
      induction qA using TwoSidedIdeal.Quotient.induction_on with
      | h a =>
        induction uB using TwoSidedIdeal.Quotient.induction_on with
        | h b =>
          induction x using QuotientFst.induction_on with
          | h p =>
            rw [op_smul_ofElement, left_smul_ofElement, left_smul_ofElement, op_smul_ofElement,
              smul_comm]

end BimoduleComm

end QuotientFst

namespace QuotientSnd

section Basic

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- Canonical quotient map `Q → QuotientSnd C hq`. -/
def ofElement (q : Q) : QuotientSnd C hq :=
  ⟨Submodule.Quotient.mk q⟩

/-- `toQuotient` of `QuotientSnd.ofElement q` is `Submodule.Quotient.mk q`. -/
@[simp, grind =]
theorem toQuotient_ofElement (q : Q) :
    (ofElement q : QuotientSnd C hq).toQuotient = Submodule.Quotient.mk q := by
  rw [ofElement]

@[elab_as_elim]
private theorem induction_on {motive : QuotientSnd C hq → Prop} (x : QuotientSnd C hq)
    (h : ∀ q : Q, motive (ofElement q)) : motive x := by
  rcases x with ⟨y⟩
  induction y using Submodule.Quotient.induction_on with
  | H q => exact h q

/-- Zero coset in `QuotientSnd C hq`. -/
instance instZero : Zero (QuotientSnd C hq) where
  zero := ⟨0⟩

/-- Addition on `QuotientSnd C hq`. -/
instance instAdd : Add (QuotientSnd C hq) where
  add x y := ⟨x.toQuotient + y.toQuotient⟩

/-- Negation on `QuotientSnd C hq`. -/
instance instNeg : Neg (QuotientSnd C hq) where
  neg x := ⟨-x.toQuotient⟩

/-- Subtraction on `QuotientSnd C hq`. -/
instance instSub : Sub (QuotientSnd C hq) where
  sub x y := ⟨x.toQuotient - y.toQuotient⟩

/-- Additive commutative group structure on `QuotientSnd C hq`. -/
instance instAddCommGroup : AddCommGroup (QuotientSnd C hq) where
  add_assoc _ _ _ := QuotientSnd.ext (add_assoc _ _ _)
  zero_add _ := QuotientSnd.ext (zero_add _)
  add_zero _ := QuotientSnd.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := QuotientSnd.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := QuotientSnd.ext (sub_eq_add_neg _ _)
  add_comm _ _ := QuotientSnd.ext (add_comm _ _)

/-- Left `(B ⧸ J)`-module structure on `QuotientSnd C hq`. -/
instance instModuleLeft : Module (B ⧸ J) (QuotientSnd C hq) :=
  let act (b : B) : Q ⧸ W₁ →+ Q ⧸ W₁ :=
    QuotientAddGroup.lift W₁.toAddSubgroup
      { toFun := fun q ↦ (Submodule.Quotient.mk (b • q) : Q ⧸ W₁)
        map_zero' := by rw [smul_zero, Submodule.Quotient.mk_zero]
        map_add' := fun q₁ q₂ ↦ by rw [smul_add, Submodule.Quotient.mk_add] }
      fun q hqW ↦ (Submodule.Quotient.mk_eq_zero W₁).mpr (W₁.smul_mem b hqW)
  let homB : B →ₙ+* AddMonoid.End (Q ⧸ W₁) :=
    { toFun := act
      map_mul' := fun b₁ b₂ ↦ by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk ((b₁ * b₂) • q) : Q ⧸ W₁) =
            Submodule.Quotient.mk (b₁ • (b₂ • q))
          rw [mul_smul]
      map_zero' := by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk ((0 : B) • q) : Q ⧸ W₁) = 0
          rw [zero_smul, Submodule.Quotient.mk_zero]
      map_add' := fun b₁ b₂ ↦ by
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk ((b₁ + b₂) • q) : Q ⧸ W₁) =
            Submodule.Quotient.mk (b₁ • q) + Submodule.Quotient.mk (b₂ • q)
          rw [add_smul, Submodule.Quotient.mk_add] }
  let liftHom : B ⧸ J →ₙ+* AddMonoid.End (Q ⧸ W₁) :=
    TwoSidedIdeal.Quotient.lift J homB fun b hb ↦ by
      ext y
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        change (Submodule.Quotient.mk (b • q) : Q ⧸ W₁) = 0
        exact (Submodule.Quotient.mk_eq_zero W₁).mpr (hq.smul_mem_bl_of_mem_snd hb q)
  { smul := fun qB x ↦ ⟨liftHom qB x.toQuotient⟩
    one_smul := fun x ↦ QuotientSnd.ext <| by
      rw [← TwoSidedIdeal.Quotient.mk_one J]
      obtain ⟨y⟩ := x
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        change liftHom (TwoSidedIdeal.Quotient.mk J 1) (Submodule.Quotient.mk q) =
          Submodule.Quotient.mk q
        rw [TwoSidedIdeal.Quotient.lift_mk]
        change (Submodule.Quotient.mk ((1 : B) • q) : Q ⧸ W₁) = Submodule.Quotient.mk q
        rw [one_smul]
    mul_smul := fun q₁ q₂ x ↦ QuotientSnd.ext <| by
      change liftHom (q₁ * q₂) x.toQuotient = liftHom q₁ (liftHom q₂ x.toQuotient)
      rw [map_mul]; rfl
    smul_zero := fun qB ↦ QuotientSnd.ext (liftHom qB).map_zero
    smul_add := fun qB x y ↦ QuotientSnd.ext ((liftHom qB).map_add x.toQuotient y.toQuotient)
    add_smul := fun q₁ q₂ x ↦ QuotientSnd.ext <| by
      change liftHom (q₁ + q₂) x.toQuotient = liftHom q₁ x.toQuotient + liftHom q₂ x.toQuotient
      rw [map_add]; rfl
    zero_smul := fun x ↦ QuotientSnd.ext <| by
      change liftHom 0 x.toQuotient = 0
      rw [map_zero]; rfl }

/-- Right `(A ⧸ I)`-module structure (`Module (A ⧸ I)ᵐᵒᵖ`) on `QuotientSnd C hq`. -/
instance instModuleRight : Module (A ⧸ I)ᵐᵒᵖ (QuotientSnd C hq) :=
  let act (a : A) : Q ⧸ W₁ →+ Q ⧸ W₁ :=
    QuotientAddGroup.lift W₁.toAddSubgroup
      { toFun := fun q ↦ (Submodule.Quotient.mk (op a • q) : Q ⧸ W₁)
        map_zero' := by rw [smul_zero, Submodule.Quotient.mk_zero]
        map_add' := fun q₁ q₂ ↦ by rw [smul_add, Submodule.Quotient.mk_add] }
      fun q hqW ↦ (Submodule.Quotient.mk_eq_zero W₁).mpr (hq.op_smul_mem_bl a hqW)
  let homA : A →ₙ+* (AddMonoid.End (Q ⧸ W₁))ᵐᵒᵖ :=
    { toFun := fun a ↦ op (act a)
      map_mul' := fun a₁ a₂ ↦ by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk (op (a₁ * a₂) • q) : Q ⧸ W₁) =
            Submodule.Quotient.mk (op a₂ • (op a₁ • q))
          rw [op_mul, mul_smul]
      map_zero' := by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk (op (0 : A) • q) : Q ⧸ W₁) = 0
          rw [op_zero, zero_smul, Submodule.Quotient.mk_zero]
      map_add' := fun a₁ a₂ ↦ by
        apply unop_injective
        ext y
        induction y using Submodule.Quotient.induction_on with
        | H q =>
          change (Submodule.Quotient.mk (op (a₁ + a₂) • q) : Q ⧸ W₁) =
            Submodule.Quotient.mk (op a₁ • q) + Submodule.Quotient.mk (op a₂ • q)
          rw [op_add, add_smul, Submodule.Quotient.mk_add] }
  let liftHom : A ⧸ I →ₙ+* (AddMonoid.End (Q ⧸ W₁))ᵐᵒᵖ :=
    TwoSidedIdeal.Quotient.lift I homA fun a ha ↦ by
      apply unop_injective
      ext y
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        change (Submodule.Quotient.mk (op a • q) : Q ⧸ W₁) = 0
        exact (Submodule.Quotient.mk_eq_zero W₁).mpr (hq.op_smul_mem_bl_of_mem_fst q ha)
  { smul := fun qA x ↦ ⟨(liftHom qA.unop).unop x.toQuotient⟩
    one_smul := fun x ↦ QuotientSnd.ext <| by
      have hone : (1 : (A ⧸ I)ᵐᵒᵖ) = op (TwoSidedIdeal.Quotient.mk I 1) := by
        rw [TwoSidedIdeal.Quotient.mk_one]; rfl
      rw [hone]
      obtain ⟨y⟩ := x
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        change (liftHom (TwoSidedIdeal.Quotient.mk I 1)).unop (Submodule.Quotient.mk q) =
          Submodule.Quotient.mk q
        rw [TwoSidedIdeal.Quotient.lift_mk]
        change (Submodule.Quotient.mk (op (1 : A) • q) : Q ⧸ W₁) = Submodule.Quotient.mk q
        rw [op_one, one_smul]
    mul_smul := fun q₁ q₂ x ↦ QuotientSnd.ext <| by
      change (liftHom (q₂.unop * q₁.unop)).unop x.toQuotient =
        (liftHom q₁.unop).unop ((liftHom q₂.unop).unop x.toQuotient)
      rw [map_mul, unop_mul]; rfl
    smul_zero := fun qA ↦ QuotientSnd.ext (liftHom qA.unop).unop.map_zero
    smul_add := fun qA x y ↦
      QuotientSnd.ext ((liftHom qA.unop).unop.map_add x.toQuotient y.toQuotient)
    add_smul := fun q₁ q₂ x ↦ QuotientSnd.ext <| by
      change (liftHom (q₁.unop + q₂.unop)).unop x.toQuotient =
        (liftHom q₁.unop).unop x.toQuotient + (liftHom q₂.unop).unop x.toQuotient
      rw [map_add, unop_add]; rfl
    zero_smul := fun x ↦ QuotientSnd.ext <| by
      change (liftHom 0).unop x.toQuotient = 0
      rw [map_zero, unop_zero]; rfl }

/-- `QuotientSnd.ofElement 0 = 0`. -/
@[simp, grind =]
theorem ofElement_zero : (ofElement 0 : QuotientSnd C hq) = 0 :=
  QuotientSnd.ext (Submodule.Quotient.mk_zero W₁)

/-- `QuotientSnd.ofElement q = 0 ↔ q ∈ W₁`. -/
@[simp, grind =]
theorem ofElement_eq_zero (q : Q) : (ofElement q : QuotientSnd C hq) = 0 ↔ q ∈ W₁ := by
  rw [QuotientSnd.ext_iff]
  exact Submodule.Quotient.mk_eq_zero W₁

/-- `QuotientSnd.ofElement (q₁ + q₂) = QuotientSnd.ofElement q₁ + QuotientSnd.ofElement q₂`. -/
@[simp, grind =]
theorem ofElement_add (q₁ q₂ : Q) :
    (ofElement (q₁ + q₂) : QuotientSnd C hq) = ofElement q₁ + ofElement q₂ :=
  QuotientSnd.ext (Submodule.Quotient.mk_add W₁)

/-- `QuotientSnd.ofElement (-q) = -QuotientSnd.ofElement q`. -/
@[simp, grind =]
theorem ofElement_neg (q : Q) : (ofElement (-q) : QuotientSnd C hq) = -ofElement q :=
  QuotientSnd.ext (Submodule.Quotient.mk_neg W₁)

/-- `QuotientSnd.ofElement (q₁ - q₂) = QuotientSnd.ofElement q₁ - QuotientSnd.ofElement q₂`. -/
@[simp, grind =]
theorem ofElement_sub (q₁ q₂ : Q) :
    (ofElement (q₁ - q₂) : QuotientSnd C hq) = ofElement q₁ - ofElement q₂ :=
  QuotientSnd.ext (Submodule.Quotient.mk_sub W₁)

/-- Left `(B ⧸ J)`-action on `QuotientSnd.ofElement q`. -/
@[simp, grind =]
theorem left_smul_ofElement (b : B) (q : Q) :
    (TwoSidedIdeal.Quotient.mk J b : B ⧸ J) • (ofElement q : QuotientSnd C hq) =
      ofElement (b • q) :=
  QuotientSnd.ext <|
    congrFun (congrArg DFunLike.coe (TwoSidedIdeal.Quotient.lift_mk J _ _ b))
      (Submodule.Quotient.mk q)

/-- Right `(A ⧸ I)`-action on `QuotientSnd.ofElement q`. -/
@[simp, grind =]
theorem op_smul_ofElement (a : A) (q : Q) :
    op (TwoSidedIdeal.Quotient.mk I a : A ⧸ I) • (ofElement q : QuotientSnd C hq) =
      ofElement (op a • q) :=
  QuotientSnd.ext <|
    congrArg (fun φ : (AddMonoid.End (Q ⧸ W₁))ᵐᵒᵖ ↦ φ.unop (Submodule.Quotient.mk q))
      (TwoSidedIdeal.Quotient.lift_mk I _ _ a)

end Basic

section TowerAndComm

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [IsScalarTower R B Q] [Module Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- `R`-module structure on `QuotientSnd C hq` inherited from `Q ⧸ W₁`. -/
instance instModuleR : Module R (QuotientSnd C hq) where
  smul r x := ⟨r • x.toQuotient⟩
  one_smul x := QuotientSnd.ext (one_smul R x.toQuotient)
  mul_smul r₁ r₂ x := QuotientSnd.ext (mul_smul r₁ r₂ x.toQuotient)
  smul_zero r := QuotientSnd.ext (smul_zero r)
  smul_add r x y := QuotientSnd.ext (smul_add r x.toQuotient y.toQuotient)
  add_smul r₁ r₂ x := QuotientSnd.ext (add_smul r₁ r₂ x.toQuotient)
  zero_smul x := QuotientSnd.ext (zero_smul R x.toQuotient)

/-- `QuotientSnd.ofElement (r • q) = r • QuotientSnd.ofElement q`. -/
@[simp, grind =]
theorem ofElement_smul (r : R) (q : Q) :
    (ofElement (r • q) : QuotientSnd C hq) = r • ofElement q :=
  QuotientSnd.ext (Submodule.Quotient.mk_smul W₁ r q)

/-- Canonical `R`-linear isomorphism `QuotientSnd C hq ≃ₗ[R] Q ⧸ W₁`. -/
def linearEquivR : QuotientSnd C hq ≃ₗ[R] Q ⧸ W₁ where
  toFun := toQuotient
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `QuotientSnd.linearEquivR` at `QuotientSnd.ofElement q`. -/
@[simp, grind =]
theorem linearEquivR_ofElement (q : Q) :
    linearEquivR (ofElement q : QuotientSnd C hq) = Submodule.Quotient.mk q := by
  rw [linearEquivR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toQuotient_ofElement]

/-- Evaluation of `QuotientSnd.linearEquivR.symm` at `Submodule.Quotient.mk q`. -/
@[simp, grind =]
theorem linearEquivR_symm_mk (q : Q) :
    (linearEquivR (C := C) (hq := hq)).symm (Submodule.Quotient.mk q) = ofElement q := by
  rw [linearEquivR, LinearEquiv.coe_symm_mk, ofElement]

end TowerAndComm

section BimoduleComm

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  {C : MoritaPairing R A B P Q} {I : TwoSidedIdeal A} {V₁ : Submodule A P}
  {W₁ : Submodule B Q} {J : TwoSidedIdeal B} {hq : IsIdealQuadruple C I V₁ W₁ J}

/-- Bimodule commutativity between `B ⧸ J` and `(A ⧸ I)ᵐᵒᵖ` on `QuotientSnd C hq`. -/
instance instSMulCommClass : SMulCommClass (B ⧸ J) (A ⧸ I)ᵐᵒᵖ (QuotientSnd C hq) where
  smul_comm qB qA x := by
    induction qA using MulOpposite.rec' with
    | h uA =>
      induction qB using TwoSidedIdeal.Quotient.induction_on with
      | h b =>
        induction uA using TwoSidedIdeal.Quotient.induction_on with
        | h a =>
          induction x using QuotientSnd.induction_on with
          | h q =>
            rw [op_smul_ofElement, left_smul_ofElement, left_smul_ofElement, op_smul_ofElement,
              smul_comm]

end BimoduleComm

end QuotientSnd

section PairingAndEquiv

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] [Module Bᵐᵒᵖ P]
  [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [IsScalarTower R B Q] [Module Aᵐᵒᵖ Q]
  [SMulCommClass B Aᵐᵒᵖ Q]

private def quotientFstPairing (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    QuotientFst C hq →ₗ[R] QuotientSnd C hq →ₗ[R] A ⧸ I :=
  let mkA : A →ₙ+* A ⧸ I := TwoSidedIdeal.Quotient.mk I
  let halgA (r : R) : mkA (algebraMap R A r) = algebraMap R (A ⧸ I) r :=
    (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk I (algebraMap R A r)).symm
  let μ₀ : P →ₗ[R] Q →ₗ[R] A ⧸ I :=
    { toFun := fun p ↦
        { toFun := fun q ↦ mkA (C.fstPairing p q)
          map_add' := fun q₁ q₂ ↦ by rw [map_add, map_add]
          map_smul' := fun r q ↦ by
            simp only [map_smul, RingHom.id_apply, Algebra.smul_def, map_mul, halgA] }
      map_add' := fun p₁ p₂ ↦ by
        ext q; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun r p ↦ by
        ext q
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Algebra.smul_def, map_mul, halgA] }
  let μ₁ : P →ₗ[R] Q ⧸ W₁ →ₗ[R] A ⧸ I :=
    { toFun := fun p ↦
        { toFun := QuotientAddGroup.lift W₁.toAddSubgroup (μ₀ p).toAddMonoidHom fun q hqW ↦
            TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hq.fstPairing_mem_of_mem_right p hqW)
          map_add' := fun qW₁ qW₂ ↦ map_add _ qW₁ qW₂
          map_smul' := fun r qW ↦ by
            induction qW using Submodule.Quotient.induction_on with
            | H q =>
              change mkA (C.fstPairing p (r • q)) = r • mkA (C.fstPairing p q)
              rw [(C.fstPairing p).map_smul, Algebra.smul_def, map_mul, halgA,
                ← Algebra.smul_def] }
      map_add' := fun p₁ p₂ ↦ by
        ext qW
        induction qW using Submodule.Quotient.induction_on with
        | H q =>
          change mkA (C.fstPairing (p₁ + p₂) q) = mkA (C.fstPairing p₁ q) + mkA (C.fstPairing p₂ q)
          rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r p ↦ by
        ext qW
        induction qW using Submodule.Quotient.induction_on with
        | H q =>
          change mkA (C.fstPairing (r • p) q) = r • mkA (C.fstPairing p q)
          rw [C.fstPairing.map_smul, LinearMap.smul_apply, Algebra.smul_def, map_mul, halgA,
            ← Algebra.smul_def] }
  let μ₂ : P ⧸ V₁ →ₗ[R] Q ⧸ W₁ →ₗ[R] A ⧸ I :=
    { toFun := QuotientAddGroup.lift V₁.toAddSubgroup μ₁.toAddMonoidHom fun p hpV ↦ by
        ext qW
        induction qW using Submodule.Quotient.induction_on with
        | H q =>
          change mkA (C.fstPairing p q) = 0
          exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hq.fstPairing_mem_of_mem_left hpV q)
      map_add' := fun qV₁ qV₂ ↦ map_add _ qV₁ qV₂
      map_smul' := fun r qV ↦ by
        induction qV using Submodule.Quotient.induction_on with
        | H p =>
          change μ₁ (r • p) = r • μ₁ p
          rw [map_smul] }
  { toFun := fun x ↦ (μ₂ x.toQuotient).comp QuotientSnd.linearEquivR.toLinearMap
    map_add' := fun x₁ x₂ ↦ by
      ext y; change μ₂ (x₁.toQuotient + x₂.toQuotient) y.toQuotient = _; rw [map_add]; rfl
    map_smul' := fun r x ↦ by
      ext y; change μ₂ (r • x.toQuotient) y.toQuotient = _; rw [map_smul]; rfl }

private def quotientSndPairing (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    QuotientSnd C hq →ₗ[R] QuotientFst C hq →ₗ[R] B ⧸ J :=
  let mkB : B →ₙ+* B ⧸ J := TwoSidedIdeal.Quotient.mk J
  let halgB (r : R) : mkB (algebraMap R B r) = algebraMap R (B ⧸ J) r :=
    (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk J (algebraMap R B r)).symm
  let τ₀ : Q →ₗ[R] P →ₗ[R] B ⧸ J :=
    { toFun := fun q ↦
        { toFun := fun p ↦ mkB (C.sndPairing q p)
          map_add' := fun p₁ p₂ ↦ by rw [map_add, map_add]
          map_smul' := fun r p ↦ by
            simp only [map_smul, RingHom.id_apply, Algebra.smul_def, map_mul, halgB] }
      map_add' := fun q₁ q₂ ↦ by
        ext p; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun r q ↦ by
        ext p
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Algebra.smul_def, map_mul, halgB] }
  let τ₁ : Q →ₗ[R] P ⧸ V₁ →ₗ[R] B ⧸ J :=
    { toFun := fun q ↦
        { toFun := QuotientAddGroup.lift V₁.toAddSubgroup (τ₀ q).toAddMonoidHom fun p hpV ↦
            TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hq.sndPairing_mem_of_mem_right q hpV)
          map_add' := fun qV₁ qV₂ ↦ map_add _ qV₁ qV₂
          map_smul' := fun r qV ↦ by
            induction qV using Submodule.Quotient.induction_on with
            | H p =>
              change mkB (C.sndPairing q (r • p)) = r • mkB (C.sndPairing q p)
              rw [(C.sndPairing q).map_smul, Algebra.smul_def, map_mul, halgB,
                ← Algebra.smul_def] }
      map_add' := fun q₁ q₂ ↦ by
        ext qV
        induction qV using Submodule.Quotient.induction_on with
        | H p =>
          change mkB (C.sndPairing (q₁ + q₂) p) = mkB (C.sndPairing q₁ p) + mkB (C.sndPairing q₂ p)
          rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r q ↦ by
        ext qV
        induction qV using Submodule.Quotient.induction_on with
        | H p =>
          change mkB (C.sndPairing (r • q) p) = r • mkB (C.sndPairing q p)
          rw [C.sndPairing.map_smul, LinearMap.smul_apply, Algebra.smul_def, map_mul, halgB,
            ← Algebra.smul_def] }
  let τ₂ : Q ⧸ W₁ →ₗ[R] P ⧸ V₁ →ₗ[R] B ⧸ J :=
    { toFun := QuotientAddGroup.lift W₁.toAddSubgroup τ₁.toAddMonoidHom fun q hqW ↦ by
        ext qV
        induction qV using Submodule.Quotient.induction_on with
        | H p =>
          change mkB (C.sndPairing q p) = 0
          exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hq.sndPairing_mem_of_mem_left hqW p)
      map_add' := fun qW₁ qW₂ ↦ map_add _ qW₁ qW₂
      map_smul' := fun r qW ↦ by
        induction qW using Submodule.Quotient.induction_on with
        | H q =>
          change τ₁ (r • q) = r • τ₁ q
          rw [map_smul] }
  { toFun := fun y ↦ (τ₂ y.toQuotient).comp QuotientFst.linearEquivR.toLinearMap
    map_add' := fun y₁ y₂ ↦ by
      ext x; change τ₂ (y₁.toQuotient + y₂.toQuotient) x.toQuotient = _; rw [map_add]; rfl
    map_smul' := fun r y ↦ by
      ext x; change τ₂ (r • y.toQuotient) x.toQuotient = _; rw [map_smul]; rfl }

omit [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q] in
private lemma quotientFstPairing_ofElement (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (p : P) (q : Q) :
    quotientFstPairing C hq (QuotientFst.ofElement p) (QuotientSnd.ofElement q) =
      TwoSidedIdeal.Quotient.mk I (C.fstPairing p q) := by
  rw [quotientFstPairing]
  rfl

omit [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q] in
private lemma quotientSndPairing_ofElement (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (q : Q) (p : P) :
    quotientSndPairing C hq (QuotientSnd.ofElement q) (QuotientFst.ofElement p) =
      TwoSidedIdeal.Quotient.mk J (C.sndPairing q p) := by
  rw [quotientSndPairing]
  rfl

/-- The quotient Morita pairing `(A ⧸ I, P ⧸ V₁, Q ⧸ W₁, B ⧸ J)` attached to any ideal quadruple
`hq : IsIdealQuadruple C I V₁ W₁ J`, with off-diagonal bimodules `QuotientFst C hq` and
`QuotientSnd C hq`. -/
def quotientPairing (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A} {V₁ : Submodule A P}
    {W₁ : Submodule B Q} {J : TwoSidedIdeal B} (hq : IsIdealQuadruple C I V₁ W₁ J) :
    MoritaPairing R (A ⧸ I) (B ⧸ J) (QuotientFst C hq) (QuotientSnd C hq) where
  fstPairing := quotientFstPairing C hq
  sndPairing := quotientSndPairing C hq
  fstPairing_smul_left qA qV qW := by
    induction qA using TwoSidedIdeal.Quotient.induction_on with
    | h a =>
      induction qV using QuotientFst.induction_on with
      | h p =>
        induction qW using QuotientSnd.induction_on with
        | h q =>
          rw [QuotientFst.left_smul_ofElement, quotientFstPairing_ofElement,
            quotientFstPairing_ofElement, C.fstPairing_smul_left, map_mul]
  fstPairing_smul_right qA qV qW := by
    induction qA using TwoSidedIdeal.Quotient.induction_on with
    | h a =>
      induction qV using QuotientFst.induction_on with
      | h p =>
        induction qW using QuotientSnd.induction_on with
        | h q =>
          rw [QuotientSnd.op_smul_ofElement, quotientFstPairing_ofElement,
            quotientFstPairing_ofElement, C.fstPairing_smul_right, map_mul]
  fstPairing_balance qB qV qW := by
    induction qB using TwoSidedIdeal.Quotient.induction_on with
    | h b =>
      induction qV using QuotientFst.induction_on with
      | h p =>
        induction qW using QuotientSnd.induction_on with
        | h q =>
          rw [QuotientFst.op_smul_ofElement, QuotientSnd.left_smul_ofElement,
            quotientFstPairing_ofElement, quotientFstPairing_ofElement, C.fstPairing_balance]
  sndPairing_smul_left qB qW qV := by
    induction qB using TwoSidedIdeal.Quotient.induction_on with
    | h b =>
      induction qW using QuotientSnd.induction_on with
      | h q =>
        induction qV using QuotientFst.induction_on with
        | h p =>
          rw [QuotientSnd.left_smul_ofElement, quotientSndPairing_ofElement,
            quotientSndPairing_ofElement, C.sndPairing_smul_left, map_mul]
  sndPairing_smul_right qB qW qV := by
    induction qB using TwoSidedIdeal.Quotient.induction_on with
    | h b =>
      induction qW using QuotientSnd.induction_on with
      | h q =>
        induction qV using QuotientFst.induction_on with
        | h p =>
          rw [QuotientFst.op_smul_ofElement, quotientSndPairing_ofElement,
            quotientSndPairing_ofElement, C.sndPairing_smul_right, map_mul]
  sndPairing_balance qA qW qV := by
    induction qA using TwoSidedIdeal.Quotient.induction_on with
    | h a =>
      induction qW using QuotientSnd.induction_on with
      | h q =>
        induction qV using QuotientFst.induction_on with
        | h p =>
          rw [QuotientSnd.op_smul_ofElement, QuotientFst.left_smul_ofElement,
            quotientSndPairing_ofElement, quotientSndPairing_ofElement, C.sndPairing_balance]
  fstPairing_smul_eq_sndPairing qV₁ qV₂ qW := by
    induction qV₁ using QuotientFst.induction_on with
    | h p =>
      induction qV₂ using QuotientFst.induction_on with
      | h p' =>
        induction qW using QuotientSnd.induction_on with
        | h q =>
          rw [quotientFstPairing_ofElement, quotientSndPairing_ofElement,
            QuotientFst.left_smul_ofElement, QuotientFst.op_smul_ofElement,
            C.fstPairing_smul_eq_sndPairing]
  sndPairing_smul_eq_fstPairing qW₁ qW₂ qV := by
    induction qW₁ using QuotientSnd.induction_on with
    | h q =>
      induction qW₂ using QuotientSnd.induction_on with
      | h q' =>
        induction qV using QuotientFst.induction_on with
        | h p =>
          rw [quotientSndPairing_ofElement, quotientFstPairing_ofElement,
            QuotientSnd.left_smul_ofElement, QuotientSnd.op_smul_ofElement,
            C.sndPairing_smul_eq_fstPairing]

omit [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q] in
/-- Evaluation of the first pairing of `quotientPairing C hq` on quotient cosets. -/
@[simp, grind =]
theorem quotientPairing_fstPairing_ofElement (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (p : P) (q : Q) :
    (quotientPairing C hq).fstPairing (QuotientFst.ofElement p) (QuotientSnd.ofElement q) =
      TwoSidedIdeal.Quotient.mk I (C.fstPairing p q) := by
  rw [quotientPairing]
  exact quotientFstPairing_ofElement C hq p q

omit [SMulCommClass A Bᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ Q] in
/-- Evaluation of the second pairing of `quotientPairing C hq` on quotient cosets. -/
@[simp, grind =]
theorem quotientPairing_sndPairing_ofElement (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (q : Q) (p : P) :
    (quotientPairing C hq).sndPairing (QuotientSnd.ofElement q) (QuotientFst.ofElement p) =
      TwoSidedIdeal.Quotient.mk J (C.sndPairing q p) := by
  rw [quotientPairing]
  exact quotientSndPairing_ofElement C hq q p

private def quotientMatrixRingHom (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    C.MatrixRing →ₙ+* (quotientPairing C hq).MatrixRing where
  toFun x :=
    ⟨TwoSidedIdeal.Quotient.mk I x.tl, QuotientFst.ofElement x.tr,
      QuotientSnd.ofElement x.bl, TwoSidedIdeal.Quotient.mk J x.br⟩
  map_mul' x y := by
    ext
    · dsimp only
      rw [MatrixRing.mul_tl, map_add, map_mul, MatrixRing.mul_tl,
        quotientPairing_fstPairing_ofElement]
    · dsimp only
      rw [MatrixRing.mul_tr, MatrixRing.mul_tr, QuotientFst.ofElement_add,
        QuotientFst.left_smul_ofElement, QuotientFst.op_smul_ofElement]
    · dsimp only
      rw [MatrixRing.mul_bl, MatrixRing.mul_bl, QuotientSnd.ofElement_add,
        QuotientSnd.op_smul_ofElement, QuotientSnd.left_smul_ofElement]
    · dsimp only
      rw [MatrixRing.mul_br, map_add, map_mul, MatrixRing.mul_br,
        quotientPairing_sndPairing_ofElement]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma quotientMatrixRingHom_surjective (C : MoritaPairing R A B P Q)
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    Function.Surjective (quotientMatrixRingHom C hq) := by
  rintro ⟨qR, qV, qW, qS⟩
  induction qR using TwoSidedIdeal.Quotient.induction_on with
  | h r =>
    induction qV using QuotientFst.induction_on with
    | h v =>
      induction qW using QuotientSnd.induction_on with
      | h w =>
        induction qS using TwoSidedIdeal.Quotient.induction_on with
        | h s => exact ⟨⟨r, v, w, s⟩, by rw [quotientMatrixRingHom]; rfl⟩

private lemma ker_quotientMatrixRingHom (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    TwoSidedIdeal.ker (quotientMatrixRingHom C hq) = blockTwoSidedIdeal C I V₁ W₁ J hq := by
  ext x
  rw [TwoSidedIdeal.mem_ker, mem_blockTwoSidedIdeal_iff, quotientMatrixRingHom]
  refine ⟨fun hx ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (congrArg MoritaPairing.MatrixRing.tl hx)
  · exact (QuotientFst.ofElement_eq_zero x.tr).mp (congrArg MoritaPairing.MatrixRing.tr hx)
  · exact (QuotientSnd.ofElement_eq_zero x.bl).mp (congrArg MoritaPairing.MatrixRing.bl hx)
  · exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (congrArg MoritaPairing.MatrixRing.br hx)
  · ext
    · exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr h1
    · exact congrArg QuotientFst.toQuotient ((QuotientFst.ofElement_eq_zero x.tr).mpr h2)
    · exact congrArg QuotientSnd.toQuotient ((QuotientSnd.ofElement_eq_zero x.bl).mpr h3)
    · exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr h4

/-- Canonical ring isomorphism `C.MatrixRing ⧸ blockTwoSidedIdeal C I V₁ W₁ J hq ≃+*
(quotientPairing C hq).MatrixRing`. -/
noncomputable def quotientMatrixRingEquiv (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    C.MatrixRing ⧸ blockTwoSidedIdeal C I V₁ W₁ J hq ≃+* (quotientPairing C hq).MatrixRing :=
  (TwoSidedIdeal.quotEquivOfEq (ker_quotientMatrixRingHom C hq).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (quotientMatrixRingHom C hq) (quotientMatrixRingHom_surjective C hq))

/-- Evaluation of `quotientMatrixRingEquiv C hq` on a quotient coset. -/
@[simp, grind =]
theorem quotientMatrixRingEquiv_mk (C : MoritaPairing R A B P Q) {I : TwoSidedIdeal A}
    {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (x : C.MatrixRing) :
    quotientMatrixRingEquiv C hq (TwoSidedIdeal.Quotient.mk (blockTwoSidedIdeal C I V₁ W₁ J hq) x) =
      ⟨TwoSidedIdeal.Quotient.mk I x.tl, QuotientFst.ofElement x.tr,
        QuotientSnd.ofElement x.bl, TwoSidedIdeal.Quotient.mk J x.br⟩ := by
  rw [quotientMatrixRingEquiv, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk, quotientMatrixRingHom]
  rfl

/-- **Proposition 2.10**: for any Morita context `T = (R, V, W, S)`, the quotient ring `T / P(T)`
by the Baer–McCoy prime radical is canonically isomorphic as a ring to the matrix ring of the
quotient Morita context `(R / P(R), V / V₀, W / W₀, S / P(S))`. -/
noncomputable def primeRadicalQuotientRingEquiv (C : MoritaPairing R A B P Q) :
    C.MatrixRing ⧸ (⊥ : TwoSidedIdeal C.MatrixRing).primeRadical ≃+*
      (quotientPairing C (isIdealQuadruple_primeRadical C)).MatrixRing :=
  (TwoSidedIdeal.quotEquivOfEq (primeRadical_bot_eq_blockTwoSidedIdeal C)).trans
    (quotientMatrixRingEquiv C (isIdealQuadruple_primeRadical C))

/-- Evaluation of `primeRadicalQuotientRingEquiv C` on a quotient coset. -/
@[simp, grind =]
theorem primeRadicalQuotientRingEquiv_mk (C : MoritaPairing R A B P Q) (x : C.MatrixRing) :
    primeRadicalQuotientRingEquiv C
        (TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal C.MatrixRing).primeRadical x) =
      ⟨TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal A).primeRadical x.tl,
        QuotientFst.ofElement x.tr, QuotientSnd.ofElement x.bl,
        TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal B).primeRadical x.br⟩ := by
  rw [primeRadicalQuotientRingEquiv, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    quotientMatrixRingEquiv_mk]

end PairingAndEquiv

end QuotientMoritaContext

end Papers.arxiv_1812_02920
