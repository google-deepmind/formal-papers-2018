module

public import Papers.arxiv_1812_02920.ColumnPrimality

/-!
# Prime Submodules and Prime Two-Sided Ideals in a Morita Context

Formalization of Proposition  and Theorem  (lines
449–755) of Calci, Halicioglu, Harmanci, and Ungor (`arXiv:1812.02920`).

## Main declarations

* `Papers.arxiv_1812_02920.fstAnnSubmodule`, `Papers.arxiv_1812_02920.sndAnnOpSubmodule`,
  `Papers.arxiv_1812_02920.fstAnnOpSubmodule`, `Papers.arxiv_1812_02920.sndAnnSubmodule`
* `Papers.arxiv_1812_02920.isNoncommPrime_fstAnnSubmodule_iff`,
  `Papers.arxiv_1812_02920.isNoncommPrime_fstAnnSubmodule_of_one_mem_fstTraceIdeal`,
  `Papers.arxiv_1812_02920.isNoncommPrime_sndAnnOpSubmodule_iff`,
  `Papers.arxiv_1812_02920.isNoncommPrime_sndAnnOpSubmodule_of_one_mem_sndTraceIdeal`,
  `Papers.arxiv_1812_02920.isNoncommPrime_fstAnnOpSubmodule_iff`,
  `Papers.arxiv_1812_02920.isNoncommPrime_fstAnnOpSubmodule_of_one_mem_fstTraceIdeal`,
  `Papers.arxiv_1812_02920.isNoncommPrime_sndAnnSubmodule_iff`,
  `Papers.arxiv_1812_02920.isNoncommPrime_sndAnnSubmodule_of_one_mem_sndTraceIdeal`
* `Papers.arxiv_1812_02920.trSubmodule_eq_fstAnnSubmodule_of_isPrime`,
  `Papers.arxiv_1812_02920.trSubmodule_coe_eq_sndAnnOpSubmodule_of_isPrime`,
  `Papers.arxiv_1812_02920.blSubmodule_eq_sndAnnSubmodule_of_isPrime`,
  `Papers.arxiv_1812_02920.blSubmodule_coe_eq_fstAnnOpSubmodule_of_isPrime`,
  `Papers.arxiv_1812_02920.fstIdeal_eq_top_or_isPrime_of_isPrime`,
  `Papers.arxiv_1812_02920.sndIdeal_eq_top_or_isPrime_of_isPrime`,
  `Papers.arxiv_1812_02920.fstIdeal_isPrime_or_sndIdeal_isPrime_of_isPrime`,
  `Papers.arxiv_1812_02920.fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_ne_top`,
  `Papers.arxiv_1812_02920.fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict`,
  `Papers.arxiv_1812_02920.fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_isStrict`,
  `Papers.arxiv_1812_02920.isPrime_iff_fstIdeal_isPrime_of_sndIdeal_eq_top`,
  `Papers.arxiv_1812_02920.isPrime_iff_sndIdeal_isPrime_of_fstIdeal_eq_top`,
  `Papers.arxiv_1812_02920.isPrime_of_isStrict`,
  `Papers.arxiv_1812_02920.isPrime_blockTwoSidedIdeal_of_isStrict`,
  `Papers.arxiv_1812_02920.isPrime_iff_of_isStrict`,
  `Papers.arxiv_1812_02920.isPrime_blockTwoSidedIdeal_iff_of_isStrict`

## Source correspondence

* `main.tex` (`arXiv:1812.02920v1`):
  * (1)–(4): `fstAnnSubmodule`, `sndAnnOpSubmodule`, `fstAnnOpSubmodule`,
    `sndAnnSubmodule`, `isNoncommPrime_fstAnnSubmodule_iff`,
    `isNoncommPrime_fstAnnSubmodule_of_one_mem_fstTraceIdeal`,
    `isNoncommPrime_sndAnnOpSubmodule_iff`,
    `isNoncommPrime_sndAnnOpSubmodule_of_one_mem_sndTraceIdeal`,
    `isNoncommPrime_fstAnnOpSubmodule_iff`,
    `isNoncommPrime_fstAnnOpSubmodule_of_one_mem_fstTraceIdeal`,
    `isNoncommPrime_sndAnnSubmodule_iff`,
    `isNoncommPrime_sndAnnSubmodule_of_one_mem_sndTraceIdeal`.
  * (1)–(2): `trSubmodule_eq_fstAnnSubmodule_of_isPrime`,
    `trSubmodule_coe_eq_sndAnnOpSubmodule_of_isPrime`,
    `blSubmodule_eq_sndAnnSubmodule_of_isPrime`,
    `blSubmodule_coe_eq_fstAnnOpSubmodule_of_isPrime`,
    `fstIdeal_eq_top_or_isPrime_of_isPrime`, `sndIdeal_eq_top_or_isPrime_of_isPrime`,
    `fstIdeal_isPrime_or_sndIdeal_isPrime_of_isPrime`,
    `fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_ne_top`,
    `fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict`,
    `fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_isStrict`,
    `isPrime_iff_fstIdeal_isPrime_of_sndIdeal_eq_top`,
    `isPrime_iff_sndIdeal_isPrime_of_fstIdeal_eq_top`,
    `isPrime_of_isStrict`, `isPrime_blockTwoSidedIdeal_of_isStrict`,
    `isPrime_iff_of_isStrict`, `isPrime_blockTwoSidedIdeal_iff_of_isStrict`.

## Formalization Notes

* In , the source asserts that for prime ideals `I` of `R` and `J` of
  `S`, the four annihilator submodules `{v ∈ V | vW ⊆ I}`, `{v ∈ V | Wv ⊆ J}`,
  `{w ∈ W | Vw ⊆ I}`, and `{w ∈ W | wV ⊆ J}` are always prime submodules. The proof verifies
  sandwich absorption unconditionally but omits properness (`≠ ⊤`). Sharp criteria hold: each
  submodule is noncommutative prime iff `C.fstTraceIdeal ≤ I` (respectively `C.sndTraceIdeal ≤ J`)
  fails, which is automatic when `1 ∈ C.fstTraceIdeal` (respectively `1 ∈ C.sndTraceIdeal`).
* In  `(1) ⇒ (2)`, the source asserts that if `(I, V₁, W₁, J)` is a prime
  ideal of `(R, V, W, S)`, then both `I` and `J` are prime ideals of `R` and `S` without assuming
  `VW = R` and `WV = S`. Unconditionally, at least one of `I` or `J` is prime, each is either `⊤`
  or prime, and both are prime whenever `I ≠ ⊤` and `J ≠ ⊤` (in particular whenever `C` is
  strict); when `J = ⊤`, `H` is prime iff `I` is prime (and symmetrically when `I = ⊤`), while
  under `C.IsStrict` the full equivalence `(1) ↔ (2)` holds (`isPrime_iff_of_isStrict`,
  `isPrime_blockTwoSidedIdeal_iff_of_isStrict`).
-/

@[expose] public section

namespace Papers.arxiv_1812_02920

open Algebra Algebra.MoritaPairing MulOpposite

section AnnihilatorSubmodules

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

/-! ### 1. Annihilator submodules of prime ideals -/

/-- The left `A`-submodule `{v : P | ∀ w : Q, C.fstPairing v w ∈ I}` of `P`. -/
def fstAnnSubmodule (I : TwoSidedIdeal A) : Submodule A P where
  carrier := {v : P | ∀ w : Q, C.fstPairing v w ∈ I}
  add_mem' {v₁ v₂} h₁ h₂ w := by
    rw [map_add, LinearMap.add_apply]; exact I.add_mem (h₁ w) (h₂ w)
  zero_mem' w := by simp [I.zero_mem]
  smul_mem' a {v} hv w := by
    rw [C.fstPairing_smul_left]; exact I.mul_mem_left a _ (hv w)

/-- Membership characterization for `fstAnnSubmodule`. -/
@[simp, grind =]
theorem mem_fstAnnSubmodule_iff {I : TwoSidedIdeal A} {v : P} :
    v ∈ fstAnnSubmodule C I ↔ ∀ w : Q, C.fstPairing v w ∈ I := Iff.rfl

/-- Underlying set of `fstAnnSubmodule`. -/
theorem coe_fstAnnSubmodule (I : TwoSidedIdeal A) :
    (fstAnnSubmodule C I : Set P) = {v : P | ∀ w : Q, C.fstPairing v w ∈ I} := rfl

/-- The right `B`-submodule `{v : P | ∀ w : Q, C.sndPairing w v ∈ J}` of `P`. -/
def sndAnnOpSubmodule (J : TwoSidedIdeal B) : Submodule Bᵐᵒᵖ P where
  carrier := {v : P | ∀ w : Q, C.sndPairing w v ∈ J}
  add_mem' {v₁ v₂} h₁ h₂ w := by
    rw [map_add]; exact J.add_mem (h₁ w) (h₂ w)
  zero_mem' w := by simp [J.zero_mem]
  smul_mem' b {v} hv w := by
    rw [← MulOpposite.op_unop b, C.sndPairing_smul_right]; exact J.mul_mem_right _ b.unop (hv w)

/-- Membership characterization for `sndAnnOpSubmodule`. -/
@[simp, grind =]
theorem mem_sndAnnOpSubmodule_iff {J : TwoSidedIdeal B} {v : P} :
    v ∈ sndAnnOpSubmodule C J ↔ ∀ w : Q, C.sndPairing w v ∈ J := Iff.rfl

/-- Underlying set of `sndAnnOpSubmodule`. -/
theorem coe_sndAnnOpSubmodule (J : TwoSidedIdeal B) :
    (sndAnnOpSubmodule C J : Set P) = {v : P | ∀ w : Q, C.sndPairing w v ∈ J} := rfl

/-- The right `A`-submodule `{w : Q | ∀ v : P, C.fstPairing v w ∈ I}` of `Q`. -/
def fstAnnOpSubmodule (I : TwoSidedIdeal A) : Submodule Aᵐᵒᵖ Q where
  carrier := {w : Q | ∀ v : P, C.fstPairing v w ∈ I}
  add_mem' {w₁ w₂} h₁ h₂ v := by
    rw [map_add]; exact I.add_mem (h₁ v) (h₂ v)
  zero_mem' v := by simp [I.zero_mem]
  smul_mem' a {w} hw v := by
    rw [← MulOpposite.op_unop a, C.fstPairing_smul_right]; exact I.mul_mem_right _ a.unop (hw v)

/-- Membership characterization for `fstAnnOpSubmodule`. -/
@[simp, grind =]
theorem mem_fstAnnOpSubmodule_iff {I : TwoSidedIdeal A} {w : Q} :
    w ∈ fstAnnOpSubmodule C I ↔ ∀ v : P, C.fstPairing v w ∈ I := Iff.rfl

/-- Underlying set of `fstAnnOpSubmodule`. -/
theorem coe_fstAnnOpSubmodule (I : TwoSidedIdeal A) :
    (fstAnnOpSubmodule C I : Set Q) = {w : Q | ∀ v : P, C.fstPairing v w ∈ I} := rfl

/-- The left `B`-submodule `{w : Q | ∀ v : P, C.sndPairing w v ∈ J}` of `Q`. -/
def sndAnnSubmodule (J : TwoSidedIdeal B) : Submodule B Q where
  carrier := {w : Q | ∀ v : P, C.sndPairing w v ∈ J}
  add_mem' {w₁ w₂} h₁ h₂ v := by
    rw [map_add, LinearMap.add_apply]; exact J.add_mem (h₁ v) (h₂ v)
  zero_mem' v := by simp [J.zero_mem]
  smul_mem' b {w} hw v := by
    rw [C.sndPairing_smul_left]; exact J.mul_mem_left b _ (hw v)

/-- Membership characterization for `sndAnnSubmodule`. -/
@[simp, grind =]
theorem mem_sndAnnSubmodule_iff {J : TwoSidedIdeal B} {w : Q} :
    w ∈ sndAnnSubmodule C J ↔ ∀ v : P, C.sndPairing w v ∈ J := Iff.rfl

/-- Underlying set of `sndAnnSubmodule`. -/
theorem coe_sndAnnSubmodule (J : TwoSidedIdeal B) :
    (sndAnnSubmodule C J : Set Q) = {w : Q | ∀ v : P, C.sndPairing w v ∈ J} := rfl

/-- `fstAnnSubmodule C I = ⊤` iff `C.fstTraceIdeal ≤ I`. -/
theorem fstAnnSubmodule_eq_top_iff (I : TwoSidedIdeal A) :
    fstAnnSubmodule C I = ⊤ ↔ C.fstTraceIdeal ≤ I := by
  rw [eq_top_iff, C.fstTraceIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h a ⟨p, q, hpq⟩ ↦ hpq ▸ h Submodule.mem_top q,
    fun h _ _ q ↦ h ⟨_, q, rfl⟩⟩

/-- `sndAnnOpSubmodule C J = ⊤` iff `C.sndTraceIdeal ≤ J`. -/
theorem sndAnnOpSubmodule_eq_top_iff (J : TwoSidedIdeal B) :
    sndAnnOpSubmodule C J = ⊤ ↔ C.sndTraceIdeal ≤ J := by
  rw [eq_top_iff, C.sndTraceIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h b ⟨q, p, hqp⟩ ↦ hqp ▸ h Submodule.mem_top q,
    fun h _ _ q ↦ h ⟨q, _, rfl⟩⟩

/-- `fstAnnOpSubmodule C I = ⊤` iff `C.fstTraceIdeal ≤ I`. -/
theorem fstAnnOpSubmodule_eq_top_iff (I : TwoSidedIdeal A) :
    fstAnnOpSubmodule C I = ⊤ ↔ C.fstTraceIdeal ≤ I := by
  rw [eq_top_iff, C.fstTraceIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h a ⟨p, q, hpq⟩ ↦ hpq ▸ h Submodule.mem_top p,
    fun h _ _ p ↦ h ⟨p, _, rfl⟩⟩

/-- `sndAnnSubmodule C J = ⊤` iff `C.sndTraceIdeal ≤ J`. -/
theorem sndAnnSubmodule_eq_top_iff (J : TwoSidedIdeal B) :
    sndAnnSubmodule C J = ⊤ ↔ C.sndTraceIdeal ≤ J := by
  rw [eq_top_iff, C.sndTraceIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h b ⟨q, p, hqp⟩ ↦ hqp ▸ h Submodule.mem_top p,
    fun h _ _ p ↦ h ⟨_, p, rfl⟩⟩

/-- Sharp primality criterion for `{v : P | ∀ w : Q, C.fstPairing v w ∈ I}` when `I` is prime. -/
theorem isNoncommPrime_fstAnnSubmodule_iff {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (fstAnnSubmodule C I).IsNoncommPrime ↔ ¬ C.fstTraceIdeal ≤ I := by
  rw [Submodule.isNoncommPrime_iff, ne_eq, not_iff_not.mpr (fstAnnSubmodule_eq_top_iff C I)]
  refine and_iff_left_of_imp fun _ ⦃r v⦄ hrv ↦ ?_
  by_cases hv : v ∈ fstAnnSubmodule C I
  · exact Or.inr hv
  · left
    rw [mem_fstAnnSubmodule_iff, not_forall] at hv
    obtain ⟨w₀, hw₀⟩ := hv
    have hr : r ∈ I :=
      ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2 r (C.fstPairing v w₀) fun c ↦ by
        rw [← C.fstPairing_smul_left]
        exact hrv c w₀).resolve_right hw₀
    intro x w
    rw [C.fstPairing_smul_left]
    exact I.mul_mem_right _ _ hr

/-- When `(1 : A) ∈ C.fstTraceIdeal` and `I` is prime, `{v : P | ∀ w : Q, C.fstPairing v w ∈ I}`
is a noncommutative prime left `A`-submodule of `P`. -/
theorem isNoncommPrime_fstAnnSubmodule_of_one_mem_fstTraceIdeal
    (h1 : (1 : A) ∈ C.fstTraceIdeal) {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (fstAnnSubmodule C I).IsNoncommPrime :=
  (isNoncommPrime_fstAnnSubmodule_iff C hI).mpr fun hle ↦
    hI.ne_top (TwoSidedIdeal.eq_top I (hle h1))

/-- Sharp primality criterion for `{v : P | ∀ w : Q, C.sndPairing w v ∈ J}` when `J` is prime. -/
theorem isNoncommPrime_sndAnnOpSubmodule_iff {J : TwoSidedIdeal B} (hJ : J.IsPrime) :
    (sndAnnOpSubmodule C J).IsNoncommPrime ↔ ¬ C.sndTraceIdeal ≤ J := by
  rw [Submodule.isNoncommPrime_op_iff, ne_eq, not_iff_not.mpr (sndAnnOpSubmodule_eq_top_iff C J)]
  refine and_iff_left_of_imp fun _ ⦃v s⦄ hvs ↦ ?_
  by_cases hv : v ∈ sndAnnOpSubmodule C J
  · exact Or.inr hv
  · left
    rw [mem_sndAnnOpSubmodule_iff, not_forall] at hv
    obtain ⟨w₀, hw₀⟩ := hv
    have hs : s ∈ J :=
      ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hJ).2 (C.sndPairing w₀ v) s fun c ↦ by
        rw [mul_assoc, ← C.sndPairing_smul_right]
        exact hvs c w₀).resolve_left hw₀
    intro x w
    rw [C.sndPairing_smul_right]
    exact J.mul_mem_left _ _ hs

/-- When `(1 : B) ∈ C.sndTraceIdeal` and `J` is prime, `{v : P | ∀ w : Q, C.sndPairing w v ∈ J}`
is a noncommutative prime right `B`-submodule of `P`. -/
theorem isNoncommPrime_sndAnnOpSubmodule_of_one_mem_sndTraceIdeal
    (h1 : (1 : B) ∈ C.sndTraceIdeal) {J : TwoSidedIdeal B} (hJ : J.IsPrime) :
    (sndAnnOpSubmodule C J).IsNoncommPrime :=
  (isNoncommPrime_sndAnnOpSubmodule_iff C hJ).mpr fun hle ↦
    hJ.ne_top (TwoSidedIdeal.eq_top J (hle h1))

/-- Sharp primality criterion for `{w : Q | ∀ v : P, C.fstPairing v w ∈ I}` when `I` is prime. -/
theorem isNoncommPrime_fstAnnOpSubmodule_iff {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (fstAnnOpSubmodule C I).IsNoncommPrime ↔ ¬ C.fstTraceIdeal ≤ I := by
  rw [Submodule.isNoncommPrime_op_iff, ne_eq, not_iff_not.mpr (fstAnnOpSubmodule_eq_top_iff C I)]
  refine and_iff_left_of_imp fun _ ⦃w r⦄ hwr ↦ ?_
  by_cases hw : w ∈ fstAnnOpSubmodule C I
  · exact Or.inr hw
  · left
    rw [mem_fstAnnOpSubmodule_iff, not_forall] at hw
    obtain ⟨v₀, hv₀⟩ := hw
    have hr : r ∈ I :=
      ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2 (C.fstPairing v₀ w) r fun c ↦ by
        rw [mul_assoc, ← C.fstPairing_smul_right]
        exact hwr c v₀).resolve_left hv₀
    intro x v
    rw [C.fstPairing_smul_right]
    exact I.mul_mem_left _ _ hr

/-- When `(1 : A) ∈ C.fstTraceIdeal` and `I` is prime, `{w : Q | ∀ v : P, C.fstPairing v w ∈ I}`
is a noncommutative prime right `A`-submodule of `Q`. -/
theorem isNoncommPrime_fstAnnOpSubmodule_of_one_mem_fstTraceIdeal
    (h1 : (1 : A) ∈ C.fstTraceIdeal) {I : TwoSidedIdeal A} (hI : I.IsPrime) :
    (fstAnnOpSubmodule C I).IsNoncommPrime :=
  (isNoncommPrime_fstAnnOpSubmodule_iff C hI).mpr fun hle ↦
    hI.ne_top (TwoSidedIdeal.eq_top I (hle h1))

/-- Sharp primality criterion for `{w : Q | ∀ v : P, C.sndPairing w v ∈ J}` when `J` is prime. -/
theorem isNoncommPrime_sndAnnSubmodule_iff {J : TwoSidedIdeal B} (hJ : J.IsPrime) :
    (sndAnnSubmodule C J).IsNoncommPrime ↔ ¬ C.sndTraceIdeal ≤ J := by
  rw [Submodule.isNoncommPrime_iff, ne_eq, not_iff_not.mpr (sndAnnSubmodule_eq_top_iff C J)]
  refine and_iff_left_of_imp fun _ ⦃s w⦄ hsw ↦ ?_
  by_cases hw : w ∈ sndAnnSubmodule C J
  · exact Or.inr hw
  · left
    rw [mem_sndAnnSubmodule_iff, not_forall] at hw
    obtain ⟨v₀, hv₀⟩ := hw
    have hs : s ∈ J :=
      ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hJ).2 s (C.sndPairing w v₀) fun c ↦ by
        rw [← C.sndPairing_smul_left]
        exact hsw c v₀).resolve_right hv₀
    intro x v
    rw [C.sndPairing_smul_left]
    exact J.mul_mem_right _ _ hs

/-- When `(1 : B) ∈ C.sndTraceIdeal` and `J` is prime, `{w : Q | ∀ v : P, C.sndPairing w v ∈ J}`
is a noncommutative prime left `B`-submodule of `Q`. -/
theorem isNoncommPrime_sndAnnSubmodule_of_one_mem_sndTraceIdeal
    (h1 : (1 : B) ∈ C.sndTraceIdeal) {J : TwoSidedIdeal B} (hJ : J.IsPrime) :
    (sndAnnSubmodule C J).IsNoncommPrime :=
  (isNoncommPrime_sndAnnSubmodule_iff C hJ).mpr fun hle ↦
    hJ.ne_top (TwoSidedIdeal.eq_top J (hle h1))

end AnnihilatorSubmodules

/-! ### 2. Prime ideals of a Morita context -/

section PrimeTwoSidedIdeals

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
  (C : MoritaPairing R A B P Q)

private lemma forall_mul_mul_mem_fstIdeal_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) {r₁ r₂ : A} (hr : ∀ r : A, r₁ * r * r₂ ∈ fstIdeal C H) :
    r₁ ∈ fstIdeal C H ∨ r₂ ∈ fstIdeal C H := by
  have hsand : ∀ z : C.MatrixRing,
      (⟨r₁, 0, 0, 0⟩ : C.MatrixRing) * z * ⟨r₂, 0, 0, 0⟩ ∈ H := fun z ↦ by
    rw [mem_twoSidedIdeal_iff_mem_projections]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hr z.tl
    · simp [(trSubmodule C H).zero_mem]
    · simp [(blSubmodule C H).zero_mem]
    · simp [(sndIdeal C H).zero_mem]
  rcases (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hH).2 _ _ hsand with h1 | h2
  · exact Or.inl ((mem_fstIdeal_iff C).mpr h1)
  · exact Or.inr ((mem_fstIdeal_iff C).mpr h2)

/-- For any prime two-sided ideal `H` of `C.MatrixRing`, `fstIdeal C H` is either `⊤` or prime. -/
theorem fstIdeal_eq_top_or_isPrime_of_isPrime {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsPrime) :
    fstIdeal C H = ⊤ ∨ (fstIdeal C H).IsPrime := by
  by_cases htop : fstIdeal C H = ⊤
  · exact Or.inl htop
  · right
    rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
    exact ⟨htop, fun _ _ hr ↦ forall_mul_mul_mem_fstIdeal_of_isPrime C hH hr⟩

/-- For any prime two-sided ideal `H` of `C.MatrixRing`, `sndIdeal C H` is either `⊤` or prime. -/
theorem sndIdeal_eq_top_or_isPrime_of_isPrime {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsPrime) :
    sndIdeal C H = ⊤ ∨ (sndIdeal C H).IsPrime := by
  by_cases htop : sndIdeal C H = ⊤
  · exact Or.inl htop
  · right
    rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
    refine ⟨htop, fun s₁ s₂ hs ↦ ?_⟩
    have hsand : ∀ z : C.MatrixRing,
        (⟨0, 0, 0, s₁⟩ : C.MatrixRing) * z * ⟨0, 0, 0, s₂⟩ ∈ H := fun z ↦ by
      rw [mem_twoSidedIdeal_iff_mem_projections]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [(fstIdeal C H).zero_mem]
      · simp [(trSubmodule C H).zero_mem]
      · simp [(blSubmodule C H).zero_mem]
      · simpa using hs z.br
    rcases (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hH).2 _ _ hsand with h1 | h2
    · exact Or.inl ((mem_sndIdeal_iff C).mpr h1)
    · exact Or.inr ((mem_sndIdeal_iff C).mpr h2)

/-- For any prime two-sided ideal `H` of `C.MatrixRing`, at least one of `fstIdeal C H` or
`sndIdeal C H` is a prime two-sided ideal. -/
theorem fstIdeal_isPrime_or_sndIdeal_isPrime_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) : (fstIdeal C H).IsPrime ∨ (sndIdeal C H).IsPrime := by
  rcases fstIdeal_eq_top_or_isPrime_of_isPrime C hH with hI | hI
  · right
    rcases sndIdeal_eq_top_or_isPrime_of_isPrime C hH with hJ | hJ
    · exact False.elim (hH.ne_top ((twoSidedIdeal_eq_top_iff C H).mpr ⟨hI, hJ⟩))
    · exact hJ
  · exact Or.inl hI

/-- If `H` is a prime two-sided ideal of `C.MatrixRing` with both `fstIdeal C H ≠ ⊤` and
`sndIdeal C H ≠ ⊤`, then both `fstIdeal C H` and `sndIdeal C H` are prime. -/
theorem fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_ne_top
    {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsPrime)
    (hI : fstIdeal C H ≠ ⊤) (hJ : sndIdeal C H ≠ ⊤) :
    (fstIdeal C H).IsPrime ∧ (sndIdeal C H).IsPrime :=
  ⟨(fstIdeal_eq_top_or_isPrime_of_isPrime C hH).resolve_left hI,
    (sndIdeal_eq_top_or_isPrime_of_isPrime C hH).resolve_left hJ⟩

/-- When `C` is strict (`VW = R` and `WV = S`), every proper two-sided ideal `H ≠ ⊤` of
`C.MatrixRing` has proper diagonal ideals `fstIdeal C H ≠ ⊤` and `sndIdeal C H ≠ ⊤`. -/
theorem fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict (hC : C.IsStrict)
    {H : TwoSidedIdeal C.MatrixRing} (hH : H ≠ ⊤) :
    fstIdeal C H ≠ ⊤ ∧ sndIdeal C H ≠ ⊤ := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  obtain ⟨h1A, h1B⟩ := C.isStrict_iff.mp hC
  refine ⟨fun hItop ↦ ?_, fun hJtop ↦ ?_⟩
  · have hVtop : trSubmodule C H = ⊤ := eq_top_iff.mpr fun p _ ↦ by
      have h1 : (1 : A) ∈ fstIdeal C H := by rw [hItop]; exact TwoSidedIdeal.mem_top A
      have hmem := hq.smul_mem_tr_of_mem_fst h1 p
      rwa [one_smul] at hmem
    have h1J : (1 : B) ∈ sndIdeal C H := by
      obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
      rw [← hsum]
      exact sum_mem fun j _ ↦ hq.sndPairing_mem_of_mem_right (q j) (hVtop ▸ Submodule.mem_top)
    exact hH ((twoSidedIdeal_eq_top_iff C H).mpr ⟨hItop, TwoSidedIdeal.eq_top _ h1J⟩)
  · have hWtop : blSubmodule C H = ⊤ := eq_top_iff.mpr fun q _ ↦ by
      have h1 : (1 : B) ∈ sndIdeal C H := by rw [hJtop]; exact TwoSidedIdeal.mem_top B
      have hmem := hq.smul_mem_bl_of_mem_snd h1 q
      rwa [one_smul] at hmem
    have h1I : (1 : A) ∈ fstIdeal C H := by
      obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
      rw [← hsum]
      exact sum_mem fun i _ ↦ hq.fstPairing_mem_of_mem_right (p i) (hWtop ▸ Submodule.mem_top)
    exact hH ((twoSidedIdeal_eq_top_iff C H).mpr ⟨TwoSidedIdeal.eq_top _ h1I, hJtop⟩)

/-- When `C` is strict (`VW = R` and `WV = S`), every prime two-sided ideal `H` of `C.MatrixRing`
has prime diagonal ideals `fstIdeal C H` and `sndIdeal C H`. -/
theorem fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_isStrict (hC : C.IsStrict)
    {H : TwoSidedIdeal C.MatrixRing} (hH : H.IsPrime) :
    (fstIdeal C H).IsPrime ∧ (sndIdeal C H).IsPrime :=
  let ⟨hI, hJ⟩ := fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict C hC hH.ne_top
  fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_ne_top C hH hI hJ

/-- For any prime two-sided ideal `H` of `C.MatrixRing`,
`trSubmodule C H = fstAnnSubmodule C (fstIdeal C H)`. -/
theorem trSubmodule_eq_fstAnnSubmodule_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) : trSubmodule C H = fstAnnSubmodule C (fstIdeal C H) := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  ext x
  refine ⟨fun hx w ↦ hq.fstPairing_mem_of_mem_left hx w, fun hx ↦ ?_⟩
  rw [mem_trSubmodule_iff]
  refine ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hH).2
      (⟨0, x, 0, 0⟩ : C.MatrixRing) ⟨0, x, 0, 0⟩ fun z ↦ ?_).elim id id
  rw [mem_twoSidedIdeal_iff_mem_projections]
  refine ⟨by simp [(fstIdeal C H).zero_mem], ?_, by simp [(blSubmodule C H).zero_mem],
    by simp [(sndIdeal C H).zero_mem]⟩
  have htr : ((⟨0, x, 0, 0⟩ : C.MatrixRing) * z * ⟨0, x, 0, 0⟩).tr =
      C.fstPairing x z.bl • x := by simp
  rw [htr]
  exact hq.smul_mem_tr_of_mem_fst (hx z.bl) x

/-- Set-level right-annihilator identity for `trSubmodule C H` when `H` is prime. -/
theorem trSubmodule_coe_eq_sndAnnOpSubmodule_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) :
    (trSubmodule C H : Set P) = (sndAnnOpSubmodule C (sndIdeal C H) : Set P) := by
  rw [trSubmodule_eq_fstAnnSubmodule_of_isPrime C hH]
  exact setOf_forall_fstPairing_mem_fstIdeal_eq C hH.isSemiprime

/-- For any prime two-sided ideal `H` of `C.MatrixRing`,
`blSubmodule C H = sndAnnSubmodule C (sndIdeal C H)`. -/
theorem blSubmodule_eq_sndAnnSubmodule_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) : blSubmodule C H = sndAnnSubmodule C (sndIdeal C H) := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  ext x
  refine ⟨fun hx v ↦ hq.sndPairing_mem_of_mem_left hx v, fun hx ↦ ?_⟩
  rw [mem_blSubmodule_iff]
  refine ((TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hH).2
      (⟨0, 0, x, 0⟩ : C.MatrixRing) ⟨0, 0, x, 0⟩ fun z ↦ ?_).elim id id
  rw [mem_twoSidedIdeal_iff_mem_projections]
  refine ⟨by simp [(fstIdeal C H).zero_mem], by simp [(trSubmodule C H).zero_mem], ?_,
    by simp [(sndIdeal C H).zero_mem]⟩
  have hbl : ((⟨0, 0, x, 0⟩ : C.MatrixRing) * z * ⟨0, 0, x, 0⟩).bl =
      C.sndPairing x z.tr • x := by simp
  rw [hbl]
  exact hq.smul_mem_bl_of_mem_snd (hx z.tr) x

/-- Set-level right-annihilator identity for `blSubmodule C H` when `H` is prime. -/
theorem blSubmodule_coe_eq_fstAnnOpSubmodule_of_isPrime {H : TwoSidedIdeal C.MatrixRing}
    (hH : H.IsPrime) :
    (blSubmodule C H : Set Q) = (fstAnnOpSubmodule C (fstIdeal C H) : Set Q) := by
  rw [blSubmodule_eq_sndAnnSubmodule_of_isPrime C hH]
  exact (setOf_forall_fstPairing_mem_right_fstIdeal_eq C hH.isSemiprime).symm

/-- Converse direction `(2) ⇒ (1)` of Theorem  under `C.IsStrict`
(`VW = R` and `WV = S`). -/
theorem isPrime_of_isStrict (hC : C.IsStrict) {H : TwoSidedIdeal C.MatrixRing}
    (hI : (fstIdeal C H).IsPrime) (hJ : (sndIdeal C H).IsPrime)
    (hV : trSubmodule C H = fstAnnSubmodule C (fstIdeal C H))
    (hW : blSubmodule C H = sndAnnSubmodule C (sndIdeal C H)) : H.IsPrime := by
  obtain ⟨h1A, h1B⟩ := C.isStrict_iff.mp hC
  have hVprime : (trSubmodule C H).IsNoncommPrime :=
    hV ▸ isNoncommPrime_fstAnnSubmodule_of_one_mem_fstTraceIdeal C h1A hI
  have hWprime : (blSubmodule C H).IsNoncommPrime :=
    hW ▸ isNoncommPrime_sndAnnSubmodule_of_one_mem_sndTraceIdeal C h1B hJ
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ hI.ne_top (((twoSidedIdeal_eq_top_iff C H).mp htop).1),
    fun x y hxy ↦ ?_⟩
  have htl_all : ∀ z : C.MatrixRing, (x * z * y).tl ∈ fstIdeal C H := fun z ↦
    ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy z)).1
  have htr_all : ∀ z : C.MatrixRing, (x * z * y).tr ∈ trSubmodule C H := fun z ↦
    ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy z)).2.1
  have hbl_all : ∀ z : C.MatrixRing, (x * z * y).bl ∈ blSubmodule C H := fun z ↦
    ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy z)).2.2.1
  have hbr_all : ∀ z : C.MatrixRing, (x * z * y).br ∈ sndIdeal C H := fun z ↦
    ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy z)).2.2.2
  have hV_mem_iff : ∀ p : P, p ∈ trSubmodule C H ↔ ∀ w : Q, C.fstPairing p w ∈ fstIdeal C H :=
    fun p ↦ by rw [hV]; rfl
  have hW_mem_iff : ∀ q : Q, q ∈ blSubmodule C H ↔ ∀ v : P, C.sndPairing q v ∈ sndIdeal C H :=
    fun q ↦ by rw [hW]; rfl
  have hI_sand : ∀ a₁ a₂ : A, (∀ a : A, a₁ * a * a₂ ∈ fstIdeal C H) →
      a₁ ∈ fstIdeal C H ∨ a₂ ∈ fstIdeal C H :=
    (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2
  have hJ_sand : ∀ b₁ b₂ : B, (∀ b : B, b₁ * b * b₂ ∈ sndIdeal C H) →
      b₁ ∈ sndIdeal C H ∨ b₂ ∈ sndIdeal C H :=
    (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hJ).2
  have hVop_sand : ∀ {p₀ : P} {b₀ : B}, (∀ b : B, op (b * b₀) • p₀ ∈ trSubmodule C H) →
      (∀ p : P, op b₀ • p ∈ trSubmodule C H) ∨ p₀ ∈ trSubmodule C H := by
    intro p₀ b₀ hsand
    by_cases hp₀ : p₀ ∈ trSubmodule C H
    · exact Or.inr hp₀
    · left; intro p
      rw [hV_mem_iff] at hp₀ ⊢; push Not at hp₀
      obtain ⟨w₀, hw₀⟩ := hp₀
      intro w
      refine (hI_sand (C.fstPairing p₀ w₀) (C.fstPairing (op b₀ • p) w) fun a ↦ ?_).resolve_left hw₀
      have hmem := (hV_mem_iff _).mp (hsand (C.sndPairing (op a • w₀) p)) w
      rwa [← C.sndPairing_smul_right, ← C.fstPairing_smul_eq_sndPairing,
        C.fstPairing_smul_left, C.fstPairing_smul_right] at hmem
  have hWop_sand : ∀ {q₀ : Q} {a₀ : A}, (∀ a : A, op (a * a₀) • q₀ ∈ blSubmodule C H) →
      (∀ q : Q, op a₀ • q ∈ blSubmodule C H) ∨ q₀ ∈ blSubmodule C H := by
    intro q₀ a₀ hsand
    by_cases hq₀ : q₀ ∈ blSubmodule C H
    · exact Or.inr hq₀
    · left; intro q
      rw [hW_mem_iff] at hq₀ ⊢; push Not at hq₀
      obtain ⟨v₀, hv₀⟩ := hq₀
      intro v
      refine (hJ_sand (C.sndPairing q₀ v₀) (C.sndPairing (op a₀ • q) v) fun b ↦ ?_).resolve_left hv₀
      have hmem := (hW_mem_iff _).mp (hsand (C.fstPairing (op b • v₀) q)) v
      rwa [← C.fstPairing_smul_right, ← C.sndPairing_smul_eq_fstPairing,
        C.sndPairing_smul_left, C.sndPairing_smul_right] at hmem
  have htl_or : x.tl ∈ fstIdeal C H ∨ y.tl ∈ fstIdeal C H :=
    hI_sand x.tl y.tl fun a ↦ by simpa using htl_all ⟨a, 0, 0, 0⟩
  have hy_of_xtl : x.tl ∉ fstIdeal C H → y ∈ H := fun hxtl ↦ by
    rw [mem_twoSidedIdeal_iff_mem_projections]
    have hytl : y.tl ∈ fstIdeal C H := htl_or.resolve_left hxtl
    have hybl : y.bl ∈ blSubmodule C H := by
      have h1_mem : (1 : A) ∈ fstIdeal C H ∨ ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H := by
        by_cases hall : ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H
        · exact Or.inr hall
        · push Not at hall
          obtain ⟨p₀, hp₀⟩ := hall
          refine Or.inl ((hI_sand x.tl (C.fstPairing p₀ y.bl) fun a ↦ ?_).resolve_left hxtl
            |> fun h ↦ False.elim (hp₀ h))
          have h3 := htl_all ⟨0, a • p₀, 0, 0⟩
          simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, mul_zero, zero_mul, op_zero,
            zero_smul, map_zero, add_zero, zero_add, C.fstPairing_smul_left] at h3
          rwa [← mul_assoc] at h3
      have hall_p : ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H :=
        h1_mem.resolve_left fun h1 ↦ hI.ne_top (TwoSidedIdeal.eq_top _ h1)
      rw [hW_mem_iff]
      intro v
      obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
      have h1 : C.sndPairing y.bl v =
          ∑ j : Fin m, C.sndPairing (op (C.fstPairing (p j) y.bl) • q j) v := by
        have hybl_eq : y.bl = ∑ j : Fin m, op (C.fstPairing (p j) y.bl) • q j := by
          calc y.bl = (1 : B) • y.bl := (one_smul B y.bl).symm
            _ = (∑ j : Fin m, C.sndPairing (q j) (p j)) • y.bl := by rw [hsum]
            _ = ∑ j : Fin m, C.sndPairing (q j) (p j) • y.bl := Finset.sum_smul
            _ = ∑ j : Fin m, op (C.fstPairing (p j) y.bl) • q j := by
              refine Finset.sum_congr rfl fun j _ ↦ C.sndPairing_smul_eq_fstPairing (q j) y.bl (p j)
        conv_lhs => rw [hybl_eq, map_sum, LinearMap.sum_apply]
      rw [h1]
      exact sum_mem fun j _ ↦
        hq.sndPairing_mem_of_mem_left (hq.op_smul_mem_bl_of_mem_fst (q j) (hall_p (p j))) v
    have hytr : y.tr ∈ trSubmodule C H := by
      have hsand : ∀ a : A, (x.tl * a) • y.tr ∈ trSubmodule C H := fun a ↦ by
        have h1 := htr_all ⟨a, 0, 0, 0⟩
        simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, smul_zero, map_zero, add_zero,
          op_zero, zero_smul] at h1
        exact h1
      rcases hVprime.mem_or_mem hsand with hall | hytr
      · exfalso; apply hxtl
        obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
        have h1 : x.tl = ∑ i : Fin n, C.fstPairing (x.tl • p i) (q i) := by
          calc x.tl = x.tl * 1 := (mul_one x.tl).symm
            _ = x.tl * ∑ i : Fin n, C.fstPairing (p i) (q i) := by rw [hsum]
            _ = ∑ i : Fin n, x.tl * C.fstPairing (p i) (q i) := Finset.mul_sum _ _ _
            _ = ∑ i : Fin n, C.fstPairing (x.tl • p i) (q i) := by
              refine Finset.sum_congr rfl fun i _ ↦ (C.fstPairing_smul_left x.tl (p i) (q i)).symm
        rw [h1]
        exact sum_mem fun i _ ↦ (hV_mem_iff _).mp (hall (p i)) (q i)
      · exact hytr
    have hybr : y.br ∈ sndIdeal C H := by
      have hall_p : ∀ p : P, op y.br • p ∈ trSubmodule C H := by
        have hsand : ∀ a : A, ∀ p : P, (x.tl * a) • (op y.br • p) ∈ trSubmodule C H :=
          fun a p ↦ by
            have h1 := htr_all ⟨0, a • p, 0, 0⟩
            simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, mul_zero, map_zero, add_zero,
              op_zero, zero_smul, zero_add] at h1
            rw [mul_smul, smul_comm a (op y.br) p, smul_comm x.tl (op y.br) (a • p)]
            exact h1
        intro p
        rcases hVprime.mem_or_mem (fun a ↦ hsand a p) with hall | hp
        · exfalso; apply hxtl
          obtain ⟨n, p', q', hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
          have h1 : x.tl = ∑ i : Fin n, C.fstPairing (x.tl • p' i) (q' i) := by
            calc x.tl = x.tl * 1 := (mul_one x.tl).symm
              _ = x.tl * ∑ i : Fin n, C.fstPairing (p' i) (q' i) := by rw [hsum]
              _ = ∑ i : Fin n, x.tl * C.fstPairing (p' i) (q' i) := Finset.mul_sum _ _ _
              _ = ∑ i : Fin n, C.fstPairing (x.tl • p' i) (q' i) := by
                refine Finset.sum_congr rfl fun i _ ↦
                  (C.fstPairing_smul_left x.tl (p' i) (q' i)).symm
          rw [h1]
          exact sum_mem fun i _ ↦ (hV_mem_iff _).mp (hall (p' i)) (q' i)
        · exact hp
      obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
      have h1 : y.br = ∑ j : Fin m, C.sndPairing (q j) (op y.br • p j) := by
        calc y.br = 1 * y.br := (one_mul y.br).symm
          _ = (∑ j : Fin m, C.sndPairing (q j) (p j)) * y.br := by rw [hsum]
          _ = ∑ j : Fin m, C.sndPairing (q j) (p j) * y.br := Finset.sum_mul _ _ _
          _ = ∑ j : Fin m, C.sndPairing (q j) (op y.br • p j) := by
            refine Finset.sum_congr rfl fun j _ ↦ (C.sndPairing_smul_right y.br (q j) (p j)).symm
      rw [h1]
      exact sum_mem fun j _ ↦ hq.sndPairing_mem_of_mem_right (q j) (hall_p (p j))
    exact ⟨hytl, hytr, hybl, hybr⟩
  have hx_of_ytl : y.tl ∉ fstIdeal C H → x ∈ H := fun hytl ↦ by
    rw [mem_twoSidedIdeal_iff_mem_projections]
    have hxtl : x.tl ∈ fstIdeal C H := htl_or.resolve_right hytl
    have hxtr : x.tr ∈ trSubmodule C H := by
      have h1_mem : (1 : A) ∈ fstIdeal C H ∨ ∀ q : Q, C.fstPairing x.tr q ∈ fstIdeal C H := by
        by_cases hall : ∀ q : Q, C.fstPairing x.tr q ∈ fstIdeal C H
        · exact Or.inr hall
        · push Not at hall
          obtain ⟨q₀, hq₀⟩ := hall
          refine Or.inl ((hI_sand (C.fstPairing x.tr q₀) y.tl fun a ↦ ?_).resolve_right hytl
            |> fun h ↦ False.elim (hq₀ h))
          have h3 := htl_all ⟨0, 0, op a • q₀, 0⟩
          simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, mul_zero, smul_zero, map_zero,
            LinearMap.zero_apply, op_zero, zero_smul, add_zero, zero_add] at h3
          rwa [C.fstPairing_smul_right] at h3
      exact (hV_mem_iff x.tr).mpr
        (h1_mem.resolve_left fun h1 ↦ hI.ne_top (TwoSidedIdeal.eq_top _ h1))
    have hxbl : x.bl ∈ blSubmodule C H := by
      have hsand : ∀ a : A, op (a * y.tl) • x.bl ∈ blSubmodule C H := fun a ↦ by
        have h1 := hbl_all ⟨a, 0, 0, 0⟩
        simp only [MatrixRing.mul_bl, MatrixRing.mul_br, smul_zero, map_zero, mul_zero,
          add_zero, zero_smul] at h1
        rwa [← mul_smul, ← op_mul] at h1
      rcases hWop_sand hsand with hall | hxbl
      · exfalso; apply hytl
        obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
        have h1 : y.tl = ∑ i : Fin n, C.fstPairing (p i) (op y.tl • q i) := by
          calc y.tl = 1 * y.tl := (one_mul y.tl).symm
            _ = (∑ i : Fin n, C.fstPairing (p i) (q i)) * y.tl := by rw [hsum]
            _ = ∑ i : Fin n, C.fstPairing (p i) (q i) * y.tl := Finset.sum_mul _ _ _
            _ = ∑ i : Fin n, C.fstPairing (p i) (op y.tl • q i) := by
              refine Finset.sum_congr rfl fun i _ ↦ (C.fstPairing_smul_right y.tl (p i) (q i)).symm
        rw [h1]
        exact sum_mem fun i _ ↦ hq.fstPairing_mem_of_mem_right (p i) (hall (q i))
      · exact hxbl
    have hxbr : x.br ∈ sndIdeal C H := by
      have hall_q : ∀ q : Q, x.br • q ∈ blSubmodule C H := by
        intro q
        have hsand : ∀ a : A, op (a * y.tl) • (x.br • q) ∈ blSubmodule C H := fun a ↦ by
          have h1 := hbl_all ⟨0, 0, op a • q, 0⟩
          simp only [MatrixRing.mul_bl, MatrixRing.mul_br, mul_zero, map_zero, add_zero,
            zero_smul, op_zero, zero_add] at h1
          rw [← smul_comm x.br (op y.tl) (op a • q), ← mul_smul, ← op_mul,
            smul_comm x.br (op (a * y.tl)) q] at h1
          exact h1
        rcases hWop_sand hsand with hall | hq'
        · exfalso; apply hytl
          obtain ⟨n, p', q', hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
          have h1 : y.tl = ∑ i : Fin n, C.fstPairing (p' i) (op y.tl • q' i) := by
            calc y.tl = 1 * y.tl := (one_mul y.tl).symm
              _ = (∑ i : Fin n, C.fstPairing (p' i) (q' i)) * y.tl := by rw [hsum]
              _ = ∑ i : Fin n, C.fstPairing (p' i) (q' i) * y.tl := Finset.sum_mul _ _ _
              _ = ∑ i : Fin n, C.fstPairing (p' i) (op y.tl • q' i) := by
                refine Finset.sum_congr rfl fun i _ ↦
                  (C.fstPairing_smul_right y.tl (p' i) (q' i)).symm
          rw [h1]
          exact sum_mem fun i _ ↦ hq.fstPairing_mem_of_mem_right (p' i) (hall (q' i))
        · exact hq'
      obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
      have h1 : x.br = ∑ j : Fin m, C.sndPairing (x.br • q j) (p j) := by
        calc x.br = x.br * 1 := (mul_one x.br).symm
          _ = x.br * ∑ j : Fin m, C.sndPairing (q j) (p j) := by rw [hsum]
          _ = ∑ j : Fin m, x.br * C.sndPairing (q j) (p j) := Finset.mul_sum _ _ _
          _ = ∑ j : Fin m, C.sndPairing (x.br • q j) (p j) := by
            refine Finset.sum_congr rfl fun j _ ↦ (C.sndPairing_smul_left x.br (q j) (p j)).symm
      rw [h1]
      exact sum_mem fun j _ ↦ hq.sndPairing_mem_of_mem_left (hall_q (q j)) (p j)
    exact ⟨hxtl, hxtr, hxbl, hxbr⟩
  by_cases hxtl : x.tl ∈ fstIdeal C H
  · by_cases hytl : y.tl ∈ fstIdeal C H
    · have htr_or_bl : x.tr ∈ trSubmodule C H ∨ y.bl ∈ blSubmodule C H := by
        by_cases hxtr : x.tr ∈ trSubmodule C H
        · exact Or.inl hxtr
        · right
          rw [hV_mem_iff, not_forall] at hxtr
          obtain ⟨w₀, hw₀⟩ := hxtr
          have h1_mem : (1 : A) ∈ fstIdeal C H ∨ ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H := by
            by_cases hall : ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H
            · exact Or.inr hall
            · push Not at hall
              obtain ⟨p₀, hp₀⟩ := hall
              refine Or.inl
                ((hI_sand (C.fstPairing x.tr w₀) (C.fstPairing p₀ y.bl) fun a ↦ ?_).resolve_left
                  hw₀ |> fun h ↦ False.elim (hp₀ h))
              have h3 := htl_all ⟨0, 0, 0, C.sndPairing w₀ (a • p₀)⟩
              simp only [MatrixRing.mul_tl, MatrixRing.mul_tr, mul_zero, zero_mul, smul_zero,
                map_zero, add_zero, zero_add] at h3
              rwa [← C.fstPairing_smul_eq_sndPairing,
                C.fstPairing_smul_left, C.fstPairing_smul_left, ← mul_assoc] at h3
          have hall_p : ∀ p : P, C.fstPairing p y.bl ∈ fstIdeal C H :=
            h1_mem.resolve_left fun h1 ↦ hI.ne_top (TwoSidedIdeal.eq_top _ h1)
          rw [hW_mem_iff]
          intro v
          obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
          have h1 : C.sndPairing y.bl v =
              ∑ j : Fin m, C.sndPairing (op (C.fstPairing (p j) y.bl) • q j) v := by
            have hybl_eq : y.bl = ∑ j : Fin m, op (C.fstPairing (p j) y.bl) • q j := by
              calc y.bl = (1 : B) • y.bl := (one_smul B y.bl).symm
                _ = (∑ j : Fin m, C.sndPairing (q j) (p j)) • y.bl := by rw [hsum]
                _ = ∑ j : Fin m, C.sndPairing (q j) (p j) • y.bl := Finset.sum_smul
                _ = ∑ j : Fin m, op (C.fstPairing (p j) y.bl) • q j := by
                  refine Finset.sum_congr rfl fun j _ ↦
                    C.sndPairing_smul_eq_fstPairing (q j) y.bl (p j)
            conv_lhs => rw [hybl_eq, map_sum, LinearMap.sum_apply]
          rw [h1]
          exact sum_mem fun j _ ↦
            hq.sndPairing_mem_of_mem_left (hq.op_smul_mem_bl_of_mem_fst (q j) (hall_p (p j))) v
      have hy_of_not_xtr : x.tr ∉ trSubmodule C H → y.bl ∈ blSubmodule C H → y ∈ H :=
        fun hxtr hybl ↦ by
          rw [mem_twoSidedIdeal_iff_mem_projections]
          refine ⟨hytl, ?_, hybl, ?_⟩
          · by_cases hytr : y.tr ∈ trSubmodule C H
            · exact hytr
            · exfalso; apply hxtr
              rw [hV_mem_iff]
              intro w
              rw [hV_mem_iff, not_forall] at hytr
              obtain ⟨w₁, hw₁⟩ := hytr
              refine (hI_sand (C.fstPairing x.tr w) (C.fstPairing y.tr w₁) fun a ↦ ?_).resolve_right
                hw₁
              have h3 := htr_all ⟨0, 0, op a • w, 0⟩
              simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, mul_zero, smul_zero, op_zero,
                zero_smul, zero_add, add_zero] at h3
              have h4 := hq.fstPairing_mem_of_mem_left h3 w₁
              rwa [C.fstPairing_smul_left, C.fstPairing_smul_right] at h4
          · have hall_p : ∀ p : P, op y.br • p ∈ trSubmodule C H := by
              intro p
              have hsand : ∀ b : B, op (b * y.br) • x.tr ∈ trSubmodule C H := fun b ↦ by
                have h1 := htr_all ⟨0, 0, 0, b⟩
                simp only [MatrixRing.mul_tr, MatrixRing.mul_tl, mul_zero, smul_zero, map_zero,
                  add_zero, zero_smul, zero_add] at h1
                rwa [← mul_smul, ← op_mul] at h1
              rcases hVop_sand hsand with hall | hxtr'
              · exact hall p
              · exact False.elim (hxtr hxtr')
            obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
            have h1 : y.br = ∑ j : Fin m, C.sndPairing (q j) (op y.br • p j) := by
              calc y.br = 1 * y.br := (one_mul y.br).symm
                _ = (∑ j : Fin m, C.sndPairing (q j) (p j)) * y.br := by rw [hsum]
                _ = ∑ j : Fin m, C.sndPairing (q j) (p j) * y.br := Finset.sum_mul _ _ _
                _ = ∑ j : Fin m, C.sndPairing (q j) (op y.br • p j) := by
                  refine Finset.sum_congr rfl fun j _ ↦
                    (C.sndPairing_smul_right y.br (q j) (p j)).symm
            rw [h1]
            exact sum_mem fun j _ ↦ hq.sndPairing_mem_of_mem_right (q j) (hall_p (p j))
      have hx_of_not_ybl : x.tr ∈ trSubmodule C H → y.bl ∉ blSubmodule C H → x ∈ H :=
        fun hxtr hybl ↦ by
          rw [mem_twoSidedIdeal_iff_mem_projections]
          refine ⟨hxtl, hxtr, ?_, ?_⟩
          · by_cases hxbl : x.bl ∈ blSubmodule C H
            · exact hxbl
            · exfalso; apply hybl
              rw [hW_mem_iff]
              intro v
              rw [hW_mem_iff, not_forall] at hxbl
              obtain ⟨v₁, hv₁⟩ := hxbl
              refine (hJ_sand (C.sndPairing x.bl v₁) (C.sndPairing y.bl v) fun b ↦ ?_).resolve_left
                hv₁
              have h3 := hbl_all ⟨0, op b • v₁, 0, 0⟩
              simp only [MatrixRing.mul_bl, MatrixRing.mul_br, smul_zero, zero_smul, zero_add,
                op_zero, mul_zero, add_zero] at h3
              have h4 := hq.sndPairing_mem_of_mem_left h3 v
              rwa [C.sndPairing_smul_right, C.sndPairing_smul_left] at h4
          · have hall_q : ∀ q : Q, x.br • q ∈ blSubmodule C H := by
              intro q
              have hsand : ∀ b : B, (x.br * b) • y.bl ∈ blSubmodule C H := fun b ↦ by
                have h1 := hbl_all ⟨0, 0, 0, b⟩
                simp only [MatrixRing.mul_bl, MatrixRing.mul_br, smul_zero, zero_smul,
                  op_zero, zero_add, map_zero] at h1
                exact h1
              rcases hWprime.mem_or_mem hsand with hall | hybl'
              · exact hall q
              · exact False.elim (hybl hybl')
            obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp h1B
            have h1 : x.br = ∑ j : Fin m, C.sndPairing (x.br • q j) (p j) := by
              calc x.br = x.br * 1 := (mul_one x.br).symm
                _ = x.br * ∑ j : Fin m, C.sndPairing (q j) (p j) := by rw [hsum]
                _ = ∑ j : Fin m, x.br * C.sndPairing (q j) (p j) := Finset.mul_sum _ _ _
                _ = ∑ j : Fin m, C.sndPairing (x.br • q j) (p j) := by
                  refine Finset.sum_congr rfl fun j _ ↦
                    (C.sndPairing_smul_left x.br (q j) (p j)).symm
            rw [h1]
            exact sum_mem fun j _ ↦ hq.sndPairing_mem_of_mem_left (hall_q (q j)) (p j)
      have hytr_of_sndAnn : (∀ w : Q, C.sndPairing w y.tr ∈ sndIdeal C H) →
          y.tr ∈ trSubmodule C H := fun hytr_J ↦ by
        rw [hV_mem_iff]
        intro w
        obtain ⟨n, p, q, hsum⟩ := C.mem_fstTraceIdeal_iff.mp h1A
        have h1 : C.fstPairing y.tr w =
            ∑ i : Fin n, C.fstPairing (op (C.sndPairing (q i) y.tr) • p i) w := by
          have hy_eq : y.tr = ∑ i : Fin n, op (C.sndPairing (q i) y.tr) • p i := by
            calc y.tr = (1 : A) • y.tr := (one_smul A y.tr).symm
              _ = (∑ i : Fin n, C.fstPairing (p i) (q i)) • y.tr := by rw [hsum]
              _ = ∑ i : Fin n, C.fstPairing (p i) (q i) • y.tr := Finset.sum_smul
              _ = ∑ i : Fin n, op (C.sndPairing (q i) y.tr) • p i := by
                refine Finset.sum_congr rfl fun i _ ↦
                  C.fstPairing_smul_eq_sndPairing (p i) y.tr (q i)
          conv_lhs => rw [hy_eq, map_sum, LinearMap.sum_apply]
        rw [h1]
        exact sum_mem fun i _ ↦ hq.fstPairing_mem_of_mem_left
          (hq.op_smul_mem_tr_of_mem_snd (p i) (hytr_J (q i))) w
      by_cases hxtr : x.tr ∈ trSubmodule C H
      · by_cases hybl : y.bl ∈ blSubmodule C H
        · by_cases hybr : y.br ∈ sndIdeal C H
          · by_cases hx : x ∈ H
            · exact Or.inl hx
            · right
              rw [mem_twoSidedIdeal_iff_mem_projections]
              refine ⟨hytl, hytr_of_sndAnn fun w ↦ ?_, hybl, hybr⟩
              by_cases hxbl : x.bl ∈ blSubmodule C H
              · have hxbr : x.br ∉ sndIdeal C H := fun hbr ↦
                  hx ((mem_twoSidedIdeal_iff_mem_projections C H x).mpr ⟨hxtl, hxtr, hxbl, hbr⟩)
                refine (hJ_sand x.br (C.sndPairing w y.tr) fun b ↦ ?_).resolve_left hxbr
                have h3 := hbr_all ⟨0, 0, b • w, 0⟩
                simp only [MatrixRing.mul_br, MatrixRing.mul_bl, mul_zero, op_zero, zero_smul,
                  zero_mul, map_zero, add_zero, zero_add, C.sndPairing_smul_left] at h3
                rwa [← mul_assoc] at h3
              · rw [hW_mem_iff, not_forall] at hxbl
                obtain ⟨v₀, hv₀⟩ := hxbl
                refine (hJ_sand (C.sndPairing x.bl v₀) (C.sndPairing w y.tr)
                  fun b ↦ ?_).resolve_left hv₀
                have h3 := hbr_all ⟨C.fstPairing (op b • v₀) w, 0, 0, 0⟩
                simp only [MatrixRing.mul_br, MatrixRing.mul_bl, smul_zero, mul_zero, zero_mul,
                  add_zero, map_zero] at h3
                rwa [← C.sndPairing_smul_eq_fstPairing,
                  C.sndPairing_smul_left, C.sndPairing_smul_right] at h3
          · left
            rw [mem_twoSidedIdeal_iff_mem_projections]
            refine ⟨hxtl, hxtr, ?_, ?_⟩
            · rw [hW_mem_iff]
              intro v
              refine (hJ_sand (C.sndPairing x.bl v) y.br fun b ↦ ?_).resolve_right hybr
              have h3 := hbr_all ⟨0, op b • v, 0, 0⟩
              simp only [MatrixRing.mul_br, MatrixRing.mul_bl, smul_zero, op_zero, zero_smul,
                mul_zero, map_zero, LinearMap.zero_apply, add_zero, zero_add,
                C.sndPairing_smul_right] at h3
              exact h3
            · refine (hJ_sand x.br y.br fun b ↦ ?_).resolve_right hybr
              have h3 := hbr_all ⟨0, 0, 0, b⟩
              simp only [MatrixRing.mul_br, MatrixRing.mul_bl, smul_zero, op_zero, zero_smul,
                zero_add, map_zero, LinearMap.zero_apply] at h3
              exact h3
        · exact Or.inl (hx_of_not_ybl hxtr hybl)
      · exact Or.inr (hy_of_not_xtr hxtr (htr_or_bl.resolve_left hxtr))
    · exact Or.inl (hx_of_ytl hytl)
  · exact Or.inr (hy_of_xtl hxtl)

/-- Block-ideal form of `(2) ⇒ (1)` in Theorem  under `C.IsStrict`. -/
theorem isPrime_blockTwoSidedIdeal_of_isStrict (hC : C.IsStrict)
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) (hI : I.IsPrime) (hJ : J.IsPrime)
    (hV : V₁ = fstAnnSubmodule C I) (hW : W₁ = sndAnnSubmodule C J) :
    (blockTwoSidedIdeal C I V₁ W₁ J hq).IsPrime :=
  isPrime_of_isStrict C hC
    (by simpa [fstIdeal_blockTwoSidedIdeal] using hI)
    (by simpa [sndIdeal_blockTwoSidedIdeal] using hJ)
    (by simpa [trSubmodule_blockTwoSidedIdeal, fstIdeal_blockTwoSidedIdeal] using hV)
    (by simpa [blSubmodule_blockTwoSidedIdeal, sndIdeal_blockTwoSidedIdeal] using hW)

/-- Boundary characterization for Theorem : when `sndIdeal C H = ⊤`,
`H` is prime in `C.MatrixRing` if and only if `fstIdeal C H` is prime in `A`. -/
theorem isPrime_iff_fstIdeal_isPrime_of_sndIdeal_eq_top {H : TwoSidedIdeal C.MatrixRing}
    (hJ : sndIdeal C H = ⊤) : H.IsPrime ↔ (fstIdeal C H).IsPrime := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  have h1B : (1 : B) ∈ sndIdeal C H := hJ ▸ TwoSidedIdeal.mem_top B
  have hV : trSubmodule C H = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    have hmem := hq.op_smul_mem_tr_of_mem_snd p h1B
    rwa [op_one, one_smul] at hmem
  have hW : blSubmodule C H = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    have hmem := hq.smul_mem_bl_of_mem_snd h1B q
    rwa [one_smul] at hmem
  constructor
  · intro hH
    exact (fstIdeal_eq_top_or_isPrime_of_isPrime C hH).resolve_left fun hI ↦
      hH.ne_top ((twoSidedIdeal_eq_top_iff C H).mpr ⟨hI, hJ⟩)
  · intro hI
    rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
    refine ⟨fun htop ↦ hI.ne_top ((twoSidedIdeal_eq_top_iff C H).mp htop).1, fun x y hxy ↦ ?_⟩
    have hsand : ∀ a : A, x.tl * a * y.tl ∈ fstIdeal C H := fun a ↦ by
      simpa using ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy ⟨a, 0, 0, 0⟩)).1
    rcases (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hI).2 x.tl y.tl hsand with hx | hy
    · exact Or.inl ((mem_twoSidedIdeal_iff_mem_projections C H x).mpr
        ⟨hx, hV ▸ Submodule.mem_top, hW ▸ Submodule.mem_top, hJ ▸ TwoSidedIdeal.mem_top B⟩)
    · exact Or.inr ((mem_twoSidedIdeal_iff_mem_projections C H y).mpr
        ⟨hy, hV ▸ Submodule.mem_top, hW ▸ Submodule.mem_top, hJ ▸ TwoSidedIdeal.mem_top B⟩)

/-- Boundary characterization for Theorem : when `fstIdeal C H = ⊤`,
`H` is prime in `C.MatrixRing` if and only if `sndIdeal C H` is prime in `B`. -/
theorem isPrime_iff_sndIdeal_isPrime_of_fstIdeal_eq_top {H : TwoSidedIdeal C.MatrixRing}
    (hI : fstIdeal C H = ⊤) : H.IsPrime ↔ (sndIdeal C H).IsPrime := by
  have hq := isIdealQuadruple_of_twoSidedIdeal C H
  have h1A : (1 : A) ∈ fstIdeal C H := hI ▸ TwoSidedIdeal.mem_top A
  have hV : trSubmodule C H = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    have hmem := hq.smul_mem_tr_of_mem_fst h1A p
    rwa [one_smul] at hmem
  have hW : blSubmodule C H = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    have hmem := hq.op_smul_mem_bl_of_mem_fst q h1A
    rwa [op_one, one_smul] at hmem
  constructor
  · intro hH
    exact (sndIdeal_eq_top_or_isPrime_of_isPrime C hH).resolve_left fun hJ ↦
      hH.ne_top ((twoSidedIdeal_eq_top_iff C H).mpr ⟨hI, hJ⟩)
  · intro hJ
    rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
    refine ⟨fun htop ↦ hJ.ne_top ((twoSidedIdeal_eq_top_iff C H).mp htop).2, fun x y hxy ↦ ?_⟩
    have hsand : ∀ b : B, x.br * b * y.br ∈ sndIdeal C H := fun b ↦ by
      simpa using ((mem_twoSidedIdeal_iff_mem_projections C H _).mp (hxy ⟨0, 0, 0, b⟩)).2.2.2
    rcases (TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem.mp hJ).2 x.br y.br hsand with hx | hy
    · exact Or.inl ((mem_twoSidedIdeal_iff_mem_projections C H x).mpr
        ⟨hI ▸ TwoSidedIdeal.mem_top A, hV ▸ Submodule.mem_top, hW ▸ Submodule.mem_top, hx⟩)
    · exact Or.inr ((mem_twoSidedIdeal_iff_mem_projections C H y).mpr
        ⟨hI ▸ TwoSidedIdeal.mem_top A, hV ▸ Submodule.mem_top, hW ▸ Submodule.mem_top, hy⟩)

/-- Full equivalence `(1) ↔ (2)` in Theorem  when `C` is strict
(`VW = R` and `WV = S`). -/
theorem isPrime_iff_of_isStrict (hC : C.IsStrict) (H : TwoSidedIdeal C.MatrixRing) :
    H.IsPrime ↔
      (fstIdeal C H).IsPrime ∧ (sndIdeal C H).IsPrime ∧
      trSubmodule C H = fstAnnSubmodule C (fstIdeal C H) ∧
      (trSubmodule C H : Set P) = (sndAnnOpSubmodule C (sndIdeal C H) : Set P) ∧
      blSubmodule C H = sndAnnSubmodule C (sndIdeal C H) ∧
      (blSubmodule C H : Set Q) = (fstAnnOpSubmodule C (fstIdeal C H) : Set Q) := by
  refine ⟨fun hH ↦ ?_, fun ⟨hI, hJ, hV, _, hW, _⟩ ↦ isPrime_of_isStrict C hC hI hJ hV hW⟩
  obtain ⟨hI, hJ⟩ := fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_isStrict C hC hH
  exact ⟨hI, hJ, trSubmodule_eq_fstAnnSubmodule_of_isPrime C hH,
    trSubmodule_coe_eq_sndAnnOpSubmodule_of_isPrime C hH,
    blSubmodule_eq_sndAnnSubmodule_of_isPrime C hH,
    blSubmodule_coe_eq_fstAnnOpSubmodule_of_isPrime C hH⟩

/-- Block-ideal equivalence `(1) ↔ (2)` in Theorem  when `C` is strict
(`VW = R` and `WV = S`). -/
theorem isPrime_blockTwoSidedIdeal_iff_of_isStrict (hC : C.IsStrict)
    {I : TwoSidedIdeal A} {V₁ : Submodule A P} {W₁ : Submodule B Q} {J : TwoSidedIdeal B}
    (hq : IsIdealQuadruple C I V₁ W₁ J) :
    (blockTwoSidedIdeal C I V₁ W₁ J hq).IsPrime ↔
      I.IsPrime ∧ J.IsPrime ∧
      V₁ = fstAnnSubmodule C I ∧ (V₁ : Set P) = (sndAnnOpSubmodule C J : Set P) ∧
      W₁ = sndAnnSubmodule C J ∧ (W₁ : Set Q) = (fstAnnOpSubmodule C I : Set Q) := by
  simpa using isPrime_iff_of_isStrict C hC (blockTwoSidedIdeal C I V₁ W₁ J hq)

end PrimeTwoSidedIdeals

end Papers.arxiv_1812_02920
