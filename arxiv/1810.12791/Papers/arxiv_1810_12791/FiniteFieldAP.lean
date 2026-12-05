module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.GlobalAP
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field $L^p$-Almost-Periodicity and Density Increment

Formalizes Section 3 and Appendix A of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for
Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Subspace $L^p$-almost-periodicity (`almostPeriodicity_subspace`)**: over a finite field $F$
  and a finite-dimensional $F$-vector space $G$, extracting a subspace $V \le G$ of codimension
  $\le C p \varepsilon^{-2} \log(2/\varepsilon)^2 \log(2/\alpha)$ whose elements and uniform
  measure $\mu_V$ are $L^p$-almost-periods of $\mu_A * 1_A$.
- **Finite-field density increment (`densityIncrement_finiteField_lowNorm`,
  `densityIncrement_finiteField_highNorm`, `densityIncrement_finiteField`)**: splitting on
  whether $\|\mu_A * 1_A\|_{L^{2m}(G)} \le 10\alpha$ or $\ge 10\alpha$ yields a subspace
  $V \le G$ of codimension $\le C (\log(2/\alpha))^C \alpha^{-1}$ with
  $\|1_A * \mu_V\|_\infty \ge \frac{5}{4}\alpha$ whenever $T(A) \le \frac{\alpha}{2} |A|^2$.

## Main declarations

- `Papers.arxiv_1810_12791.submoduleFinset`
- `Papers.arxiv_1810_12791.almostPeriodicity_subspace`
- `Papers.arxiv_1810_12791.densityIncrement_finiteField_lowNorm`
- `Papers.arxiv_1810_12791.densityIncrement_finiteField_highNorm`
- `Papers.arxiv_1810_12791.densityIncrement_finiteField`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 3 & Appendix A, Theorem 3.2 (`\label{thm:Lp}`, lines 215–221, 687–704):
  `almostPeriodicity_subspace`.
- Section 3, Lemma 3.3 (`\label{lem-modellow}`, lines 223–253):
  `densityIncrement_finiteField_lowNorm`.
- Section 3, Lemma 3.4 (lines 257–273): `densityIncrement_finiteField_highNorm`.
- Section 3, Theorem 3.1 (`\label{thm:FF}`, lines 205–207): `densityIncrement_finiteField`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-- Underlying `Finset G` of a submodule $V \le G$ in a finite module $G$. -/
noncomputable def submoduleFinset {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [Fintype G] (V : Submodule F G) : Finset G := by
  classical
  exact Finset.univ.filter (· ∈ V)

theorem submoduleFinset_def {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [Fintype G] (V : Submodule F G) :
    submoduleFinset V = by classical exact Finset.univ.filter (· ∈ V) := rfl

@[simp, grind =]
theorem mem_submoduleFinset {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [Fintype G] (V : Submodule F G) (x : G) :
    x ∈ submoduleFinset V ↔ x ∈ V := by
  classical
  simp [submoduleFinset]

/-! ### Section 1: Finite-Field $L^p$-Almost-Periodicity Subspace (`thm:Lp`, Theorem 3.2) -/

private lemma exists_addChar_eq_comp_linearMap {F G : Type*} [Field F] [Finite F]
    [AddCommGroup G] [Module F G] [FiniteDimensional F G] [Finite G] :
    ∃ χ₀ : AddChar F ℂ, ∀ ψ : AddChar G ℂ, ∃ ℓ : Module.Dual F G, ∀ x : G, ψ x = χ₀ (ℓ x) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite G
  have hcardF : 1 < Fintype.card (AddChar F ℂ) := by
    have h1 := Module.finrank_eq_card_basis (AddChar.complexBasis F)
    have h2 := Module.finrank_fintype_fun_eq_card (R := ℂ) (η := F)
    have h3 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have : Nontrivial (AddChar F ℂ) := Fintype.one_lt_card_iff_nontrivial.1 hcardF
  obtain ⟨χ₀, hχ₀⟩ := exists_ne (1 : AddChar F ℂ)
  obtain ⟨a₀, ha₀⟩ := DFunLike.ne_iff.1 hχ₀
  refine ⟨χ₀, fun ψ ↦ ?_⟩
  let toChar : Module.Dual F G → AddChar G ℂ := fun ℓ ↦
    { toFun := fun x ↦ χ₀ (ℓ x)
      map_zero_eq_one' := by simp [χ₀.map_zero_eq_one]
      map_add_eq_mul' := fun x y ↦ by simp [χ₀.map_add_eq_mul] }
  have hinj : Function.Injective toChar := by
    intro ℓ₁ ℓ₂ heq; ext x; by_contra hne
    set d : F := ℓ₁ x - ℓ₂ x
    have hd : d ≠ 0 := sub_ne_zero.2 hne
    have hval := congrArg (fun χ : AddChar G ℂ ↦ χ ((d⁻¹ * a₀) • x)) heq
    have h1 : ℓ₁ ((d⁻¹ * a₀) • x) = ℓ₂ ((d⁻¹ * a₀) • x) + a₀ := by
      simp only [map_smul, smul_eq_mul]
      calc (d⁻¹ * a₀) * ℓ₁ x = (d⁻¹ * a₀) * (ℓ₂ x + d) := by dsimp [d]; ring
        _ = (d⁻¹ * a₀) * ℓ₂ x + (d⁻¹ * d) * a₀ := by ring
        _ = (d⁻¹ * a₀) * ℓ₂ x + a₀ := by rw [inv_mul_cancel₀ hd, one_mul]
    simp only [toChar, AddChar.coe_mk, h1, χ₀.map_add_eq_mul] at hval
    have hu : IsUnit (χ₀ (ℓ₂ ((d⁻¹ * a₀) • x))) :=
      ⟨⟨χ₀ (ℓ₂ ((d⁻¹ * a₀) • x)), χ₀ (-ℓ₂ ((d⁻¹ * a₀) • x)),
        by rw [← χ₀.map_add_eq_mul, add_neg_cancel, χ₀.map_zero_eq_one],
        by rw [← χ₀.map_add_eq_mul, neg_add_cancel, χ₀.map_zero_eq_one]⟩, rfl⟩
    exact ha₀ (hu.mul_left_cancel (hval.trans (mul_one _).symm))
  let b := Module.finBasis F G
  let toChar' : (Fin (Module.finrank F G) → F) → AddChar G ℂ :=
    fun c ↦ toChar (b.dualBasis.equivFun.symm c)
  have hinj' : Function.Injective toChar' := hinj.comp b.dualBasis.equivFun.symm.injective
  have hcardG : Fintype.card (AddChar G ℂ) = Fintype.card G := by
    have h1 := Module.finrank_eq_card_basis (AddChar.complexBasis G)
    have h2 := Module.finrank_fintype_fun_eq_card (R := ℂ) (η := G)
    omega
  have hcard : Fintype.card (Fin (Module.finrank F G) → F) = Fintype.card (AddChar G ℂ) := by
    rw [← Fintype.card_congr b.equivFun.toEquiv, hcardG]
  obtain ⟨c, hc⟩ := ((Fintype.bijective_iff_injective_and_card toChar').2 ⟨hinj', hcard⟩).2 ψ
  exact ⟨b.dualBasis.equivFun.symm c, fun x ↦ DFunLike.congr_fun hc.symm x⟩

private lemma exists_submodule_le_charKernel_largeSpectrum_half {F G : Type*} [Field F] [Finite F]
    [AddCommGroup G] [Module F G] [FiniteDimensional F G] [Fintype G]
    (X : Finset G) (hX : X.Nonempty) :
    ∃ V : Submodule F G,
      (Module.finrank F (G ⧸ V) : ℝ) ≤ 8 * Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) ∧
      ∀ t ∈ V, ∀ ψ ∈ AddChar.largeSpectrum X (1 / 2), ψ t = 1 := by
  classical
  obtain ⟨Λ, hΛsub, hΛcard, hclos⟩ :=
    AddChar.exists_subset_largeSpectrum_closure_sharp X hX (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨χ₀, hlift⟩ := exists_addChar_eq_comp_linearMap (F := F) (G := G)
  choose ℓ hℓ using fun ψ : Λ ↦ hlift ψ.1
  let V : Submodule F G := ⨅ ψ : Λ, LinearMap.ker (ℓ ψ)
  let φ : G →ₗ[F] (Λ → F) :=
    { toFun := fun x ψ ↦ ℓ ψ x
      map_add' := fun x y ↦ by ext ψ; simp
      map_smul' := fun c x ↦ by ext ψ; simp }
  have hker : LinearMap.ker φ = V := by
    ext x; simp [V, φ, Submodule.mem_iInf, funext_iff]
  have hfinrank : Module.finrank F (G ⧸ V) ≤ #Λ := by
    have h1 := LinearEquiv.finrank_eq (hker ▸ φ.quotKerEquivRange)
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    omega
  refine ⟨V, ?_, ?_⟩
  · have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
    have hlog : 0 ≤ Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) :=
      Real.log_nonneg ((one_le_div hXpos).2 (Nat.cast_le.2 (card_le_univ X)))
    have hle : (#Λ : ℝ) ≤ 2 * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) :=
      (Nat.cast_le.2 hΛcard).trans (Nat.floor_le (by positivity))
    have hfr : (Module.finrank F (G ⧸ V) : ℝ) ≤ #Λ := Nat.cast_le.2 hfinrank
    linarith [show 2 * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) =
      8 * Real.log ((Fintype.card G : ℝ) / (#X : ℝ)) by ring]
  · intro t ht ψ hψ
    have hker_V : t ∈ AddChar.charKernel (Λ : Set (AddChar G ℂ)) := by
      rw [AddChar.mem_charKernel_iff]
      intro χ hχ
      have ht0 : ℓ ⟨χ, hχ⟩ t = 0 := (Submodule.mem_iInf _).1 ht ⟨χ, hχ⟩
      rw [hℓ ⟨χ, hχ⟩ t, ht0, χ₀.map_zero_eq_one]
    rw [← AddChar.charKernel_closure, AddChar.mem_charKernel_iff] at hker_V
    exact hker_V ψ (hclos hψ)

private noncomputable def iterConv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => μ
  | m + 1 => addConv (iterConv μ m) μ

private lemma iterConv_nonneg {G : Type*} [AddCommGroup G] [Fintype G] {μ : G → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) : ∀ m x, 0 ≤ iterConv μ m x
  | 0, x => hμ x
  | m + 1, x => addConv_nonneg (iterConv_nonneg hμ m) hμ x

private lemma sum_iterConv_eq_one {G : Type*} [AddCommGroup G] [Fintype G] {μ : G → ℝ}
    (hsum : ∑ x : G, μ x = 1) : ∀ m, ∑ x : G, iterConv μ m x = 1
  | 0 => hsum
  | m + 1 => by
    simp only [iterConv, addConv]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hshift (y : G) : ∑ x : G, μ (x - y) = 1 :=
      (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl).trans hsum
    simp_rw [hshift, mul_one]
    exact sum_iterConv_eq_one hsum m

private lemma normLP_finset_sum_le {G : Type*} [Fintype G] {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    normLP (fun x ↦ ∑ i ∈ s, f i x) univ p ≤ ∑ i ∈ s, normLP (f i) univ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction with
  | empty => simp [normLP_def, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (normLP_add_le (f a) (fun x ↦ ∑ i ∈ s, f i x) univ hp).trans (add_le_add_right ih _)

private lemma normLP_smul_nonneg {G : Type*} [Fintype G] {c : ℝ} (hc : 0 ≤ c) (f : G → ℝ)
    {p : ℝ} (hp : 0 < p) :
    normLP (fun x ↦ c * f x) univ p = c * normLP f univ p := by
  simp only [normLP_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
    Real.mul_rpow hc (abs_nonneg _), ← Finset.mul_expect,
    Real.mul_rpow (Real.rpow_nonneg hc _)
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hc, mul_inv_cancel₀ hp.ne', Real.rpow_one]

private lemma normLP_addConv_sub_le_of_supp {G : Type*} [AddCommGroup G] [Fintype G]
    (g μ : G → ℝ) (S : Finset G) {p η : ℝ} (hp : 1 ≤ p) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y : G, μ y = 1) (hsupp : ∀ y ∉ S, μ y = 0)
    (hη : ∀ s ∈ S, normLP (fun x ↦ g (x - s) - g x) univ p ≤ η) :
    normLP (addConv g μ - g) univ p ≤ η := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hμS : ∑ y ∈ S, μ y = 1 :=
    (Finset.sum_subset (subset_univ S) fun y _ hy ↦ hsupp y hy).trans hμ1
  have hrew : addConv g μ - g = fun x ↦ ∑ y ∈ S, μ y * (g (x - y) - g x) := by
    ext x
    have h1 : addConv g μ x = ∑ y ∈ S, μ y * g (x - y) := by
      rw [addConv_comm, addConv_def,
        ← Finset.sum_subset (subset_univ S) fun y _ hy ↦ by simp [hsupp y hy]]
    have h2 : g x = ∑ y ∈ S, μ y * g x := by rw [← Finset.sum_mul, hμS, one_mul]
    conv_lhs => rw [Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrew]
  calc normLP (fun x ↦ ∑ y ∈ S, μ y * (g (x - y) - g x)) univ p
      ≤ ∑ y ∈ S, normLP (fun x ↦ μ y * (g (x - y) - g x)) univ p := normLP_finset_sum_le S _ hp
    _ = ∑ y ∈ S, μ y * normLP (fun x ↦ g (x - y) - g x) univ p :=
        Finset.sum_congr rfl fun y _ ↦ normLP_smul_nonneg (hμ0 y) _ hp0
    _ ≤ ∑ y ∈ S, μ y * η := Finset.sum_le_sum fun y hy ↦
        mul_le_mul_of_nonneg_left (hη y hy) (hμ0 y)
    _ = η := by rw [← Finset.sum_mul, hμS, one_mul]

private lemma normLP_addConv_iterConv_sub_le {G : Type*} [AddCommGroup G] [Fintype G]
    (g μ : G → ℝ) (S : Finset G) {p η : ℝ} (hp : 1 ≤ p) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y : G, μ y = 1) (hsupp : ∀ y ∉ S, μ y = 0)
    (hη : ∀ s ∈ S, normLP (fun x ↦ g (x - s) - g x) univ p ≤ η) :
    ∀ m : ℕ, normLP (addConv g (iterConv μ m) - g) univ p ≤ (m + 1 : ℕ) * η
  | 0 => by
    dsimp [iterConv]; rw [Nat.cast_one, one_mul]
    exact normLP_addConv_sub_le_of_supp g μ S hp hμ0 hμ1 hsupp hη
  | m + 1 => by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hassoc : addConv g (iterConv μ (m + 1)) - g =
        (addConv (addConv g (iterConv μ m)) μ - addConv g (iterConv μ m)) +
          (addConv g (iterConv μ m) - g) := by
      rw [iterConv, ← addConv_assoc]; ext x; simp
    rw [hassoc]
    have hstep :
        normLP (addConv (addConv g (iterConv μ m)) μ - addConv g (iterConv μ m)) univ p ≤ η := by
      refine normLP_addConv_sub_le_of_supp _ μ S hp hμ0 hμ1 hsupp fun s hs ↦ ?_
      have hdiff : (fun x ↦ addConv g (iterConv μ m) (x - s) - addConv g (iterConv μ m) x) =
          fun x ↦ ∑ y : G, iterConv μ m y * (g ((x - y) - s) - g (x - y)) := by
        ext x; rw [addConv_comm g (iterConv μ m)]
        simp only [addConv_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [show x - s - y = x - y - s by abel]; ring
      rw [hdiff]
      calc normLP (fun x ↦ ∑ y : G, iterConv μ m y * (g ((x - y) - s) - g (x - y))) univ p
          ≤ ∑ y : G, normLP (fun x ↦ iterConv μ m y * (g ((x - y) - s) - g (x - y))) univ p :=
            normLP_finset_sum_le univ _ hp
        _ = ∑ y : G, iterConv μ m y * normLP (fun x ↦ g (x - s) - g x) univ p := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [normLP_smul_nonneg (iterConv_nonneg hμ0 m y) _ hp0]
            congr 1; simp only [normLP_def]; congr 1
            exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
        _ ≤ ∑ y : G, iterConv μ m y * η := Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (hη s hs) (iterConv_nonneg hμ0 m y)
        _ = η := by rw [← Finset.sum_mul, sum_iterConv_eq_one hμ1 m, one_mul]
    have ih := normLP_addConv_iterConv_sub_le g μ S hp hμ0 hμ1 hsupp hη m
    calc normLP ((addConv (addConv g (iterConv μ m)) μ - addConv g (iterConv μ m)) +
          (addConv g (iterConv μ m) - g)) univ p
        ≤ normLP (addConv (addConv g (iterConv μ m)) μ - addConv g (iterConv μ m)) univ p +
            normLP (addConv g (iterConv μ m) - g) univ p := normLP_add_le _ _ univ hp
      _ ≤ η + (m + 1 : ℕ) * η := add_le_add hstep ih
      _ = (m + 1 + 1 : ℕ) * η := by push_cast; ring

private lemma fourierTransform_addConv_real {G : Type*} [AddCommGroup G] [Fintype G]
    (u v : G → ℝ) (χ : AddChar G ℂ) :
    AddChar.fourierTransform (fun x ↦ Complex.ofReal (addConv u v x)) χ =
      (Fintype.card G : ℂ) * AddChar.fourierTransform (fun x ↦ Complex.ofReal (u x)) χ *
        AddChar.fourierTransform (fun x ↦ Complex.ofReal (v x)) χ := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    addConv_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (y : G) :
      (∑ x : G, Complex.ofReal (u y) * Complex.ofReal (v (x - y)) * χ (-x)) =
        Complex.ofReal (u y) * χ (-y) * ∑ z : G, Complex.ofReal (v z) * χ (-z) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
    have hχ : χ (-x) = χ (-y) * χ (-(x - y)) := by rw [← χ.map_add_eq_mul]; congr 1; abel
    simp only [Equiv.subRight_apply, hχ]; ring
  simp_rw [hinner, ← Finset.sum_mul]
  calc (Fintype.card G : ℂ)⁻¹ *
        ((∑ y : G, Complex.ofReal (u y) * χ (-y)) * ∑ z : G, Complex.ofReal (v z) * χ (-z))
      = ((Fintype.card G : ℂ) * (Fintype.card G : ℂ)⁻¹) *
          ((Fintype.card G : ℂ)⁻¹ * ((∑ y : G, Complex.ofReal (u y) * χ (-y)) *
            ∑ z : G, Complex.ofReal (v z) * χ (-z))) := by rw [mul_inv_cancel₀ hG, one_mul]
    _ = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, Complex.ofReal (u y) * χ (-y)) *
          ((Fintype.card G : ℂ)⁻¹ * ∑ z : G, Complex.ofReal (v z) * χ (-z)) := by ring

private lemma norm_fourierTransform_normMeasFn_le_half {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : S.Nonempty) {χ : AddChar G ℂ}
    (hχ : χ ∉ AddChar.largeSpectrum S (1 / 2)) :
    ‖(Fintype.card G : ℂ) *
      AddChar.fourierTransform (fun x ↦ Complex.ofReal (normMeasFn S x)) χ‖ ≤ 1 / 2 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  have hft : (Fintype.card G : ℂ) *
      AddChar.fourierTransform (fun x ↦ Complex.ofReal (normMeasFn S x)) χ =
      (#S : ℂ)⁻¹ * star (χ.charSum S) := by
    rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      mul_inv_cancel_left₀ hG, AddChar.charSum_def, star_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [normMeasFn_def, indFn_of_mem hx, χ.map_neg_eq_conj, div_eq_inv_mul]
    · intro x _ hx; simp [normMeasFn_def, indFn_of_notMem hx]
  rw [hft, norm_mul, norm_inv, Complex.norm_natCast, norm_star, inv_mul_le_iff₀ hSpos]
  have hlt : ‖χ.charSum S‖ < (1 / 2 : ℝ) * #S := by
    by_contra hge; exact hχ (AddChar.mem_largeSpectrum_iff.2 (not_lt.1 hge))
  linarith

private lemma finSupNorm_addConv_iterConv_translate_sub_le {G : Type*} [AddCommGroup G] [Fintype G]
    {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) (m : ℕ) {t : G}
    (ht : ∀ ψ ∈ AddChar.largeSpectrum S (1 / 2), ψ t = 1) :
    finSupNorm (fun x ↦
      addConv (addConv (normMeasFn A) (indFn A)) (iterConv (normMeasFn S) m) (x + t) -
      addConv (addConv (normMeasFn A) (indFn A)) (iterConv (normMeasFn S) m) x) ≤
      2 * (1 / 2 : ℝ) ^ (m + 1) := by
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  set F : G → ℝ := addConv (addConv (normMeasFn A) (indFn A)) (iterConv (normMeasFn S) m)
  refine finSupNorm_le _ (by positivity) fun x ↦ ?_
  have hinv :=
    congrFun (AddChar.invFourierTransform_fourierTransform (fun y ↦ Complex.ofReal (F y)))
  have hdiff : Complex.ofReal (F (x + t) - F x) =
      ∑ χ : AddChar G ℂ,
        AddChar.fourierTransform (fun y ↦ Complex.ofReal (F y)) χ * (χ t - 1) * χ x := by
    rw [Complex.ofReal_sub, ← hinv (x + t), ← hinv x, AddChar.invFourierTransform_apply,
      AddChar.invFourierTransform_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [χ.map_add_eq_mul]; ring
  have hft_g (χ : AddChar G ℂ) :
      ‖AddChar.fourierTransform
          (fun y ↦ Complex.ofReal (addConv (normMeasFn A) (indFn A) y)) χ‖ =
        ‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G) := by
    have hind : AddChar.fourierTransform (fun y ↦ Complex.ofReal (indFn A y)) χ =
        AddChar.fourierTransform (Set.indicator (A : Set G) (1 : G → ℂ)) χ := by
      congr 1; ext y; by_cases hy : y ∈ A <;> simp [hy]
    have hnorm : AddChar.fourierTransform (fun y ↦ Complex.ofReal (normMeasFn A y)) χ =
        (#A : ℂ)⁻¹ * AddChar.fourierTransform (fun y ↦ Complex.ofReal (indFn A y)) χ := by
      simp only [AddChar.fourierTransform_apply, normMeasFn_def, div_eq_inv_mul,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc,
        ← Finset.mul_expect]
    rw [fourierTransform_addConv_real, hnorm, hind]
    simp only [norm_mul, norm_inv, Complex.norm_natCast,
      AddChar.norm_fourierTransform_indicator_eq_norm_charSum_div]
    calc (Fintype.card G : ℝ) * ((#A : ℝ)⁻¹ * (‖χ.charSum A‖ / Fintype.card G)) *
          (‖χ.charSum A‖ / Fintype.card G)
        = ((Fintype.card G : ℝ) / Fintype.card G) *
            (‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G)) := by ring
      _ = ‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G) := by rw [div_self hGpos.ne', one_mul]
  have hft_F (χ : AddChar G ℂ) :
      AddChar.fourierTransform (fun y ↦ Complex.ofReal (F y)) χ =
        AddChar.fourierTransform
            (fun y ↦ Complex.ofReal (addConv (normMeasFn A) (indFn A) y)) χ *
          ((Fintype.card G : ℂ) *
            AddChar.fourierTransform (fun y ↦ Complex.ofReal (normMeasFn S y)) χ) ^
            (m + 1) := by
    dsimp [F]; clear hinv hdiff
    induction m with
    | zero => dsimp [iterConv]; rw [fourierTransform_addConv_real, pow_one]; ring
    | succ k ih =>
      dsimp [iterConv]; rw [← addConv_assoc, fourierTransform_addConv_real, ih, pow_succ]; ring
  rw [← Complex.norm_real, hdiff]
  calc ‖∑ χ : AddChar G ℂ,
          AddChar.fourierTransform (fun y ↦ Complex.ofReal (F y)) χ * (χ t - 1) * χ x‖
      ≤ ∑ χ : AddChar G ℂ,
          ‖AddChar.fourierTransform (fun y ↦ Complex.ofReal (F y)) χ * (χ t - 1) * χ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ χ : AddChar G ℂ,
          2 * (1 / 2 : ℝ) ^ (m + 1) * (‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G)) := by
        refine sum_le_sum fun χ _ ↦ ?_
        rw [norm_mul, norm_mul, χ.norm_apply, mul_one, hft_F, norm_mul, norm_pow, hft_g]
        by_cases hχ : χ ∈ AddChar.largeSpectrum S (1 / 2)
        · rw [ht χ hχ, sub_self, norm_zero, mul_zero]; positivity
        · have h2 : ‖χ t - 1‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [χ.norm_apply, norm_one]; norm_num)
          have hpow := pow_le_pow_left₀ (norm_nonneg _)
            (norm_fourierTransform_normMeasFn_le_half hS hχ) (m + 1)
          have hnn1 : 0 ≤ ‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G) := by positivity
          calc ‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G) *
                ‖(Fintype.card G : ℂ) *
                  AddChar.fourierTransform (fun y ↦ Complex.ofReal (normMeasFn S y)) χ‖ ^
                  (m + 1) * ‖χ t - 1‖
              ≤ ‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G) * (1 / 2 : ℝ) ^ (m + 1) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow hnn1) h2 (norm_nonneg _) (by positivity)
            _ = 2 * (1 / 2 : ℝ) ^ (m + 1) * (‖χ.charSum A‖ ^ 2 / ((#A : ℝ) * Fintype.card G)) := by
                ring
    _ = 2 * (1 / 2 : ℝ) ^ (m + 1) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, AddChar.sum_norm_charSum_sq,
          show (Fintype.card G : ℝ) * (#A : ℝ) = (#A : ℝ) * (Fintype.card G : ℝ) by ring,
          div_self (mul_pos hApos hGpos).ne', mul_one]

private lemma normLP_univ_translate_add_ff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (s : G) (p : ℝ) :
    normLP (fun x ↦ f (x + s)) univ p = normLP f univ p := by
  simp only [normLP_def]
  congr 1; exact Fintype.expect_equiv (Equiv.addRight s) _ _ fun _ ↦ rfl

/-- **Subspace $L^p$-almost-periodicity** (`\label{thm:Lp}`, Theorem 3.2): over a finite field $F$
and finite-dimensional $F$-vector space $G$, any subset $A \subseteq G$ with $|A| \ge \alpha |G|$
admits a subspace $V \le G$ of codimension
$\le C p \varepsilon^{-2} \log(2/\varepsilon)^2 \log(2/\alpha)$ such that both translates by
$t \in V$ and convolution with $\mu_V$ approximate $\mu_A * 1_A$ in $L^p(G)$ within
$\varepsilon \|\mu_A * 1_A\|_{L^{p/2}(G)}^{1/2} + \varepsilon^2$. -/
theorem almostPeriodicity_subspace :
    ∃ C > 0, ∀ {F G : Type*} [Field F] [Finite F]
      [AddCommGroup G] [Module F G] [Fintype G]
      {p ε α : ℝ}, 2 ≤ p → ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (A : Finset G), 0 < α → α * Fintype.card G ≤ #A →
      ∃ V : Submodule F G,
        (Module.finrank F (G ⧸ V) : ℝ) ≤
          C * p / ε ^ 2 * (Real.log (2 / ε)) ^ 2 * Real.log (2 / α) ∧
        (∀ t ∈ V,
          normLP (fun x ↦ addConv (normMeasFn A) (indFn A) (x + t) -
            addConv (normMeasFn A) (indFn A) x) Finset.univ p ≤
            ε * (normLP (addConv (normMeasFn A) (indFn A)) Finset.univ (p / 2)) ^ (1 / 2 : ℝ) +
              ε ^ 2) ∧
        normLP (addConv (addConv (normMeasFn A) (indFn A))
          (normMeasFn (submoduleFinset V)) -
          addConv (normMeasFn A) (indFn A)) Finset.univ p ≤
          ε * (normLP (addConv (normMeasFn A) (indFn A)) Finset.univ (p / 2)) ^ (1 / 2 : ℝ) +
            ε ^ 2 := by
  obtain ⟨C₀, hC₀, hglob⟩ := almostPeriodicity_Lp_global
  refine ⟨512 * (16 * C₀ + 1), by positivity, ?_⟩
  intro F G _ _ _ _ _ p ε α hp hε A hα hA
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hApos : (0 : ℝ) < #A := (mul_pos hα hGpos).trans_le hA
  have hAne : A.Nonempty := card_pos.1 (Nat.cast_pos.1 hApos)
  have hα_le : α ≤ 1 := by
    have hcard : (#A : ℝ) ≤ Fintype.card G := Nat.cast_le.2 (card_le_univ A); nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hε0 : 0 < ε := hε.1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_eps_ge : 1 / 2 < Real.log (2 / ε) :=
    hlog2.trans_le (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hε0]; linarith [hε.2]))
  have hlog_alp_ge : 1 / 2 < Real.log (2 / α) :=
    hlog2.trans_le (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hα]; linarith))
  set k : ℕ := max 1 ⌈4 * Real.log (2 / ε)⌉₊
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hk_ge : 4 * Real.log (2 / ε) ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hk_le : (k : ℝ) ≤ 8 * Real.log (2 / ε) := by
    have hceil_lt : (⌈4 * Real.log (2 / ε)⌉₊ : ℝ) < 4 * Real.log (2 / ε) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hk_cast : (k : ℝ) = max 1 (⌈4 * Real.log (2 / ε)⌉₊ : ℝ) := by exact_mod_cast rfl
    rw [hk_cast, max_le_iff]; exact ⟨by linarith, by linarith⟩
  set ε₁ : ℝ := ε / (4 * k)
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one (by positivity)]; linarith [hε.2]⟩
  obtain ⟨T, hTcard, hTap⟩ := hglob hp hε₁_mem A A hα hA
  have hTpos : (0 : ℝ) < #T := by
    have : 0 < 0.99 * (α / 2) ^ (C₀ * p / ε₁ ^ 2) * Fintype.card G := by positivity
    linarith
  have hTne : T.Nonempty := card_pos.1 (Nat.cast_pos.1 hTpos)
  have hTT_ne : (T - T).Nonempty := hTne.sub hTne
  have hT_le_TT : (#T : ℝ) ≤ #(T - T) := by
    obtain ⟨t₀, ht₀⟩ := hTne
    exact Nat.cast_le.2 (card_le_card_of_injOn (fun t ↦ t - t₀)
      (fun t ht ↦ sub_mem_sub ht ht₀) (fun _ _ _ _ h ↦ sub_left_injective h))
  obtain ⟨V, hVrank, hVker⟩ :=
    exists_submodule_le_charKernel_largeSpectrum_half (F := F) (T - T) hTT_ne
  set g : G → ℝ := addConv (normMeasFn A) (indFn A)
  set η₁ : ℝ := ε₁ * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε₁ ^ 2
  have hpow_half : 2 * (1 / 2 : ℝ) ^ k ≤ ε ^ 2 / 2 := by
    have h1 : Real.log (4 / ε ^ 2) ≤ (k : ℝ) * Real.log 2 := by
      have hlog_sq : Real.log (4 / ε ^ 2) = 2 * Real.log (2 / ε) := by
        rw [show 4 / ε ^ 2 = (2 / ε) ^ 2 by ring, Real.log_pow]; ring
      nlinarith
    have hexp := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by positivity), mul_comm, Real.exp_mul, Real.exp_log zero_lt_two,
      Real.rpow_natCast] at hexp
    rw [one_div, inv_pow, mul_inv_le_iff₀ (pow_pos zero_lt_two k)]
    have hmul := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ ε ^ 2 / 2 by positivity)
    have hsimp : ε ^ 2 / 2 * (4 / ε ^ 2) = 2 := by field_simp [hε0.ne']; norm_num
    linarith only [hmul, hsimp]
  have hstep_g (t : G) (ht : t ∈ V) :
      normLP (fun x ↦ g (x + t) - g x) univ p ≤
        ε * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε ^ 2 := by
    set Gk : G → ℝ := addConv g (iterConv (normMeasFn (T - T)) (k - 1))
    have hGk_err : normLP (Gk - g) univ p ≤ (k : ℝ) * η₁ := by
      have h := normLP_addConv_iterConv_sub_le g (normMeasFn (T - T)) (T - T) hp1
        (normMeasFn_nonneg _) (sum_normMeasFn hTT_ne)
        (fun y hy ↦ by simp [normMeasFn_def, indFn_of_notMem hy])
        (fun s hs ↦ by
          have hneg : -s ∈ T - T := by
            obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hs
            simpa [neg_sub] using sub_mem_sub hb ha
          simpa only [sub_eq_add_neg] using hTap (-s) hneg) (k - 1)
      rwa [Nat.sub_add_cancel hk1] at h
    have hGk_t_err : normLP (fun x ↦ Gk (x + t) - g (x + t)) univ p ≤ (k : ℝ) * η₁ := by
      rw [normLP_univ_translate_add_ff (fun x ↦ Gk x - g x) t p]; exact hGk_err
    have hGk_inv : normLP (fun x ↦ Gk (x + t) - Gk x) univ p ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have hfin := finSupNorm_addConv_iterConv_translate_sub_le hAne hTT_ne (k - 1) (hVker t ht)
      rw [Nat.sub_add_cancel hk1] at hfin
      exact (normLP_le_finSupNorm _ univ_nonempty hp0).trans hfin
    have htri1 : normLP (fun x ↦ g (x + t) - g x) univ p ≤
        normLP (fun x ↦ g (x + t) - Gk (x + t)) univ p +
          normLP (fun x ↦ Gk (x + t) - g x) univ p :=
      normLP_sub_le (fun x ↦ g (x + t)) (fun x ↦ Gk (x + t)) g univ hp1
    have htri2 : normLP (fun x ↦ Gk (x + t) - g x) univ p ≤
        normLP (fun x ↦ Gk (x + t) - Gk x) univ p + normLP (Gk - g) univ p :=
      normLP_sub_le (fun x ↦ Gk (x + t)) Gk g univ hp1
    have hsym_t : normLP (fun x ↦ g (x + t) - Gk (x + t)) univ p =
        normLP (fun x ↦ Gk (x + t) - g (x + t)) univ p := by
      simp only [normLP_def, Real.norm_eq_abs, abs_sub_comm]
    have hsum_k : 2 * ((k : ℝ) * η₁) + 2 * (1 / 2 : ℝ) ^ k ≤
        ε * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε ^ 2 := by
      have hk_η : 2 * ((k : ℝ) * η₁) =
          (ε / 2) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) + ε ^ 2 / (8 * k) := by
        dsimp [η₁, ε₁]; field_simp [hk_pos.ne']; ring
      have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hε_quad : ε ^ 2 / (8 * k) ≤ ε ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith only [hk1_r])
      have h1 : (ε / 2) * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) ≤
          ε * (normLP g univ (p / 2)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε0])
          (Real.rpow_nonneg (normLP_nonneg _ _ _) _)
      linarith only [hk_η, hε_quad, h1, hpow_half]
    linarith only [htri1, htri2, hsym_t, hGk_err, hGk_t_err, hGk_inv, hsum_k]
  refine ⟨V, ?_, hstep_g, ?_⟩
  · have hratio : (Fintype.card G : ℝ) / (#(T - T) : ℝ) ≤ (2 / α) ^ (C₀ * p / ε₁ ^ 2 + 1) := by
      have h1 : (Fintype.card G : ℝ) / (#(T - T) : ℝ) ≤ (Fintype.card G : ℝ) / (#T : ℝ) :=
        div_le_div_of_nonneg_left hGpos.le hTpos hT_le_TT
      have h2 : (Fintype.card G : ℝ) ≤ (#T : ℝ) / (0.99 * (α / 2) ^ (C₀ * p / ε₁ ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hTcard]
      have h3 : (#T : ℝ) / (0.99 * (α / 2) ^ (C₀ * p / ε₁ ^ 2)) / (#T : ℝ) =
          (0.99)⁻¹ * (2 / α) ^ (C₀ * p / ε₁ ^ 2) := by
        have hinv : ((α / 2) ^ (C₀ * p / ε₁ ^ 2))⁻¹ = (2 / α) ^ (C₀ * p / ε₁ ^ 2) := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        calc (#T : ℝ) / (0.99 * (α / 2) ^ (C₀ * p / ε₁ ^ 2)) / (#T : ℝ)
            = ((#T : ℝ) / (#T : ℝ)) * (0.99 : ℝ)⁻¹ * ((α / 2) ^ (C₀ * p / ε₁ ^ 2))⁻¹ := by ring
          _ = (0.99 : ℝ)⁻¹ * (2 / α) ^ (C₀ * p / ε₁ ^ 2) := by
              rw [div_self hTpos.ne', one_mul, hinv]
      have h4 : (0.99 : ℝ)⁻¹ ≤ 2 / α := by
        have : 2 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith only [hα_le]
        linarith only [this, show (0.99 : ℝ)⁻¹ ≤ 2 by norm_num]
      calc (Fintype.card G : ℝ) / (#(T - T) : ℝ)
          ≤ (Fintype.card G : ℝ) / (#T : ℝ) := h1
        _ ≤ (#T : ℝ) / (0.99 * (α / 2) ^ (C₀ * p / ε₁ ^ 2)) / (#T : ℝ) :=
            div_le_div_of_nonneg_right h2 hTpos.le
        _ = (0.99 : ℝ)⁻¹ * (2 / α) ^ (C₀ * p / ε₁ ^ 2) := h3
        _ ≤ (2 / α) * (2 / α) ^ (C₀ * p / ε₁ ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (2 / α) ^ (C₀ * p / ε₁ ^ 2 + 1) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    have hlog_T : Real.log ((Fintype.card G : ℝ) / (#(T - T) : ℝ)) ≤
        (C₀ * p / ε₁ ^ 2 + 1) * Real.log (2 / α) := by
      calc Real.log ((Fintype.card G : ℝ) / (#(T - T) : ℝ))
          ≤ Real.log ((2 / α) ^ (C₀ * p / ε₁ ^ 2 + 1)) :=
            Real.log_le_log (div_pos hGpos (hTpos.trans_le hT_le_TT)) hratio
        _ = (C₀ * p / ε₁ ^ 2 + 1) * Real.log (2 / α) := Real.log_rpow (by positivity) _
    have hexp_eq : C₀ * p / ε₁ ^ 2 + 1 = 16 * C₀ * (k : ℝ) ^ 2 * (p / ε ^ 2) + 1 := by
      dsimp [ε₁]; field_simp [hε0.ne', hk_pos.ne']; ring
    have hk_sq_le : (k : ℝ) ^ 2 ≤ 64 * Real.log (2 / ε) ^ 2 := by
      nlinarith only [hk_pos, hk_le, hlog_eps_ge]
    have hpoly_le : 16 * C₀ * (k : ℝ) ^ 2 * (p / ε ^ 2) + 1 ≤
        (16 * C₀ + 1) * (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) := by
      have hm1 : 16 * C₀ * (k : ℝ) ^ 2 * (p / ε ^ 2) ≤
          16 * C₀ * (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_sq_le (by positivity)) (by positivity)
      have hm2 : (1 : ℝ) ≤ (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) := by
        have hp_eps : (1 : ℝ) ≤ p / ε ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hp, hε.1, hε.2]
        nlinarith only [hp_eps, hlog_eps_ge]
      linarith only [hm1, hm2, show 16 * C₀ * (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) +
        (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) =
        (16 * C₀ + 1) * (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) by ring]
    calc (Module.finrank F (G ⧸ V) : ℝ)
        ≤ 8 * Real.log ((Fintype.card G : ℝ) / (#(T - T) : ℝ)) := hVrank
      _ ≤ 8 * ((16 * C₀ * (k : ℝ) ^ 2 * (p / ε ^ 2) + 1) * Real.log (2 / α)) := by
          rw [← hexp_eq]; gcongr
      _ ≤ 8 * ((16 * C₀ + 1) * (64 * Real.log (2 / ε) ^ 2) * (p / ε ^ 2) * Real.log (2 / α)) := by
          gcongr
      _ = 512 * (16 * C₀ + 1) * p / ε ^ 2 * (Real.log (2 / ε)) ^ 2 * Real.log (2 / α) := by ring
  · set Vf : Finset G := submoduleFinset V
    have hVf_ne : Vf.Nonempty := ⟨0, (mem_submoduleFinset V 0).2 V.zero_mem⟩
    refine normLP_addConv_sub_le_of_supp g (normMeasFn Vf) Vf hp1
      (normMeasFn_nonneg Vf) (sum_normMeasFn hVf_ne)
      (fun y hy ↦ by simp [normMeasFn_def, indFn_of_notMem hy]) fun s hs ↦ ?_
    have hsV : -s ∈ V := V.neg_mem ((mem_submoduleFinset V s).1 hs)
    simpa only [sub_eq_add_neg] using hstep_g (-s) hsV

/-! ### Section 2: Finite-Field Density Increment (`lem-modellow`, Lemma 3.4, `thm:FF`) -/

private lemma innerProd_addConv_indFn_le_threeAPCountSelf {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    innerProd (addConv (indFn A) (indFn A)) (indFn (setDilationTwo A)) ≤ threeAPCountSelf A := by
  classical
  have h1 : innerProd (addConv (indFn A) (indFn A)) (indFn (setDilationTwo A)) =
      ∑ w ∈ setDilationTwo A, ∑ x ∈ A, ∑ z ∈ A, (if x + z = w then (1 : ℝ) else 0) := by
    simp only [innerProd_def, addConv_def, Finset.sum_mul]
    rw [← Finset.sum_subset (subset_univ (setDilationTwo A)) fun w _ hw ↦ by simp [hw]]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [indFn_of_mem hw, mul_one]
    rw [← Finset.sum_subset (subset_univ A) fun x _ hx ↦ by simp [hx]]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [indFn_of_mem hx, one_mul]
    by_cases hmem : w - x ∈ A
    · rw [indFn_of_mem hmem, Finset.sum_eq_single (w - x)]
      · simp [add_sub_cancel]
      · intro z _ hne; split_ifs with heq
        · exfalso; apply hne; rw [← heq]; abel
        · rfl
      · intro hc; exact absurd hmem hc
    · rw [indFn_of_notMem hmem]
      refine (Finset.sum_eq_zero fun z hz ↦ ?_).symm
      split_ifs with heq
      · exfalso; exact hmem ((by rw [← heq]; abel : w - x = z) ▸ hz)
      · rfl
  rw [h1, threeAPCountSelf_def, threeAPCount_def]
  conv_rhs => rw [Finset.sum_comm]
  have hex_y : ∀ w ∈ setDilationTwo A, ∃ y ∈ A, (2 : ℕ) • y = w := fun _ hw ↦
    mem_setDilationTwo_iff.1 hw
  choose f hfA hfw using hex_y
  let S : Finset G := (setDilationTwo A).attach.image fun w ↦ f w.1 w.2
  have hSA : S ⊆ A := by
    intro y hy; obtain ⟨w, _, rfl⟩ := mem_image.1 hy; exact hfA w.1 w.2
  have hinj : Set.InjOn (fun w : {w // w ∈ setDilationTwo A} ↦ f w.1 w.2)
      ((setDilationTwo A).attach : Set {w // w ∈ setDilationTwo A}) := by
    intro w₁ _ w₂ _ heq
    exact Subtype.ext
      ((hfw w₁.1 w₁.2).symm.trans ((congrArg ((2 : ℕ) • ·) heq).trans (hfw w₂.1 w₂.2)))
  calc ∑ w ∈ setDilationTwo A, ∑ x ∈ A, ∑ z ∈ A, (if x + z = w then (1 : ℝ) else 0)
      = ∑ w ∈ (setDilationTwo A).attach,
          ∑ x ∈ A, ∑ z ∈ A, (if x + z = (2 : ℕ) • f w.1 w.2 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_attach (setDilationTwo A)]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [hfw w.1 w.2]
    _ = ∑ y ∈ S, ∑ x ∈ A, ∑ z ∈ A, (if x + z = (2 : ℕ) • y then (1 : ℝ) else 0) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ y ∈ A, ∑ x ∈ A, ∑ z ∈ A, (if x + z = (2 : ℕ) • y then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSA fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma threeAPCountSelf_eq_sq_of_two_eq_zero {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, (2 : ℕ) • x = 0) (A : Finset G) :
    threeAPCountSelf A = (#A : ℝ) ^ 2 := by
  classical
  simp only [threeAPCountSelf_def, threeAPCount_def, h2]
  have hinner (x : G) : (∑ z ∈ A, if x + z = (0 : G) then (1 : ℝ) else 0) =
      if -x ∈ A then 1 else 0 := by
    by_cases hx : -x ∈ A
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Finset.sum_eq_single (-x)]
      · simp
      · intro z _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (eq_neg_of_add_eq_zero_right heq))
      · intro hc; exact absurd hx hc
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      exact Finset.sum_eq_zero fun z hz ↦ ite_eq_right_iff.mpr fun heq ↦
        False.elim (hx (eq_neg_of_add_eq_zero_right heq ▸ hz))
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have hsym : ∑ x ∈ A, (if -x ∈ A then (1 : ℝ) else 0) = #A := by
    have : (A.filter fun x ↦ -x ∈ A) = A := by
      ext x; simp only [mem_filter, and_iff_left_iff_imp]; intro hx
      have hneg : -x = x := by
        have := h2 x; rw [two_nsmul] at this; exact (eq_neg_of_add_eq_zero_left this).symm
      rwa [hneg]
    rw [Finset.sum_boole, this]
  rw [← Finset.mul_sum, hsym]; ring

private lemma conv_submodule_self_eq {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [Fintype G] (V : Submodule F G) :
    addConv (normMeasFn (submoduleFinset V)) (normMeasFn (submoduleFinset V)) =
      normMeasFn (submoduleFinset V) := by
  set Vf : Finset G := submoduleFinset V
  have hVf_ne : Vf.Nonempty := ⟨0, (mem_submoduleFinset V 0).2 V.zero_mem⟩
  have hcard : (0 : ℝ) < #Vf := Nat.cast_pos.2 hVf_ne.card_pos
  ext x; simp only [addConv_def, normMeasFn_def, div_eq_inv_mul]
  have hfactor : (∑ y : G, (#Vf : ℝ)⁻¹ * indFn Vf y * ((#Vf : ℝ)⁻¹ * indFn Vf (x - y))) =
      ((#Vf : ℝ)⁻¹ * (#Vf : ℝ)⁻¹) * ∑ y : G, indFn Vf y * indFn Vf (x - y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfactor]
  by_cases hx : x ∈ Vf
  · have hxV : x ∈ V := (mem_submoduleFinset V x).1 hx
    rw [indFn_of_mem hx, mul_one]
    have hsum : ∑ y : G, indFn Vf y * indFn Vf (x - y) = #Vf := by
      rw [← Finset.sum_subset (subset_univ Vf) fun y _ hy ↦ by simp [hy]]
      have heq : ∀ y ∈ Vf, indFn Vf y * indFn Vf (x - y) = 1 := fun y hy ↦ by
        rw [indFn_of_mem hy, indFn_of_mem ((mem_submoduleFinset V (x - y)).2
          (V.sub_mem hxV ((mem_submoduleFinset V y).1 hy))), mul_one]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]; field_simp [hcard.ne']
  · have hxV : x ∉ V := fun h ↦ hx ((mem_submoduleFinset V x).2 h)
    rw [indFn_of_notMem hx, mul_zero]
    have hsum : ∑ y : G, indFn Vf y * indFn Vf (x - y) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y ∈ Vf
      · have hsub : x - y ∉ Vf := fun h ↦ hxV (by
          have := V.add_mem ((mem_submoduleFinset V (x - y)).1 h) ((mem_submoduleFinset V y).1 hy)
          rwa [sub_add_cancel] at this)
        simp [indFn_of_notMem hsub]
      · simp [indFn_of_notMem hy]
    rw [hsum, mul_zero]

private lemma log_div_sqrt_hundredth_sq_le {α : ℝ} (hα : 0 < α) (hα_le : α ≤ 1) :
    Real.log (2 / (Real.sqrt α / 100)) ^ 2 ≤ 100 * Real.log (2 / α) ^ 2 := by
  set ε : ℝ := Real.sqrt α / 100
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have : Real.sqrt α ≤ 1 := Real.sqrt_le_one.2 hα_le; dsimp [ε]; linarith only [this]
  have h1 : 2 / ε ≤ (2 / α) ^ (10 : ℕ) := by
    have hsqrt_ge : α ≤ Real.sqrt α := Real.le_sqrt_of_sq_le (by nlinarith only [hα, hα_le])
    have h2a_ge : 2 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith only [hα_le]
    have hpow_ge : (2 / α) ^ (10 : ℕ) ≥ 2 ^ 9 * (2 / α) := by
      have : (2 / α) ^ (9 : ℕ) ≥ 2 ^ 9 := pow_le_pow_left₀ zero_le_two h2a_ge 9
      calc 2 ^ 9 * (2 / α) ≤ (2 / α) ^ 9 * (2 / α) := by gcongr
        _ = (2 / α) ^ (10 : ℕ) := by ring
    have hbound : 2 / ε ≤ 200 / α := by
      dsimp [ε]; rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hα]
      nlinarith only [hsqrt_ge, hα]
    have h200 : 200 / α ≤ 2 ^ 9 * (2 / α) := by
      have : 200 / α ≤ 1024 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
      linarith only [this, show (2 : ℝ) ^ 9 * (2 / α) = 1024 / α by ring]
    linarith only [hbound, h200, hpow_ge]
  have hlog_eps : Real.log (2 / ε) ≤ 10 * Real.log (2 / α) := by
    calc Real.log (2 / ε) ≤ Real.log ((2 / α) ^ (10 : ℕ)) := Real.log_le_log (by positivity) h1
      _ = 10 * Real.log (2 / α) := by rw [Real.log_pow]; norm_num
  have hlog_eps_nn : 0 ≤ Real.log (2 / ε) :=
    Real.log_nonneg (by rw [one_le_div hε0]; linarith only [hε1])
  have hlog_alp_nn : 0 ≤ Real.log (2 / α) :=
    Real.log_nonneg (by rw [one_le_div hα]; linarith only [hα_le])
  nlinarith only [hlog_eps, hlog_eps_nn, hlog_alp_nn]

/-- **Finite-field density increment (low-$L^{2m}$ regime)** (`\label{lem-modellow}`, Lemma 3.3). -/
theorem densityIncrement_finiteField_lowNorm :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ {F G : Type*} [Field F] [Finite F]
      [AddCommGroup G] [Module F G] [Fintype G]
      (A : Finset G) {α : ℝ}, 0 < α → (#A : ℝ) = α * Fintype.card G →
      ∀ {m : ℕ}, C₀ * Real.log (2 / α) ≤ m →
      threeAPCountSelf A ≤ α / 2 * (#A : ℝ) ^ 2 →
      normLP (addConv (normMeasFn A) (indFn A)) Finset.univ (2 * m) ≤ 10 * α →
      ∃ V : Submodule F G,
        (Module.finrank F (G ⧸ V) : ℝ) ≤
          C₁ * (m : ℝ) * α⁻¹ * (Real.log (2 / α)) ^ 3 ∧
        5 / 4 * α ≤ finSupNorm (addConv (indFn A) (normMeasFn (submoduleFinset V))) := by
  obtain ⟨C, hC, hsub⟩ := almostPeriodicity_subspace
  refine ⟨2, by norm_num, 40000 * C * 100, by positivity, ?_⟩
  intro F G _ _ _ _ _ A α hα hA m hm h3ap hnorm
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hApos : (0 : ℝ) < #A := by rw [hA]; positivity
  have hα_le : α ≤ 1 := by
    have : (#A : ℝ) ≤ Fintype.card G := Nat.cast_le.2 (card_le_univ A); nlinarith
  have hlog_alp : 1 / 2 < Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hα]; linarith))
  have hm1 : 1 ≤ m := by
    have hm_gt : (1 : ℝ) < m := by nlinarith
    exact_mod_cast hm_gt.le
  by_cases hchar2 : (2 : F) = 0
  · exfalso
    have h2G : ∀ x : G, (2 : ℕ) • x = 0 := fun x ↦ by
      rw [← Nat.cast_smul_eq_nsmul F 2 x, Nat.cast_ofNat, hchar2, zero_smul]
    rw [threeAPCountSelf_eq_sq_of_two_eq_zero h2G A] at h3ap
    nlinarith [sq_pos_of_pos hApos]
  have hinj2 : Function.Injective (fun x : G ↦ (2 : ℕ) • x) := fun x y hxy ↦ by
    dsimp only at hxy
    rw [← Nat.cast_smul_eq_nsmul F 2 x, ← Nat.cast_smul_eq_nsmul F 2 y, Nat.cast_ofNat] at hxy
    exact smul_right_injective G hchar2 hxy
  have hcard_2A : #(setDilationTwo A) = #A := by
    rw [setDilationTwo_def, Finset.card_image_of_injective A hinj2]
  set ε : ℝ := Real.sqrt α / 100
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
    have : Real.sqrt α ≤ 1 := Real.sqrt_le_one.2 hα_le; dsimp [ε]; linarith⟩
  have hp4 : (2 : ℝ) ≤ 4 * (m : ℝ) := by linarith
  obtain ⟨V, hVrank, _, hVconv⟩ := hsub (F := F) hp4 hε_mem A hα (by linarith)
  set Vf : Finset G := submoduleFinset V
  have hVf_ne : Vf.Nonempty := ⟨0, (mem_submoduleFinset V 0).2 V.zero_mem⟩
  refine ⟨V, ?_, ?_⟩
  · have hlog_sq : Real.log (2 / ε) ^ 2 ≤ 100 * Real.log (2 / α) ^ 2 :=
      log_div_sqrt_hundredth_sq_le hα hα_le
    have heps_sq : ε ^ 2 = α / 10000 := by
      dsimp [ε]; rw [div_pow, Real.sq_sqrt hα.le]; ring
    have hpre : C * (4 * (m : ℝ)) / (α / 10000) * (Real.log (2 / ε)) ^ 2 * Real.log (2 / α) =
        40000 * C * (m : ℝ) * α⁻¹ * ((Real.log (2 / ε)) ^ 2 * Real.log (2 / α)) := by
      field_simp [hα.ne']; ring
    rw [heps_sq, hpre] at hVrank
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlog_sq (by linarith only [hlog_alp]))
      (by positivity : 0 ≤ 40000 * C * (m : ℝ) * α⁻¹)
    exact hVrank.trans (h1.trans_eq (by ring))
  · by_contra hlt; push Not at hlt
    have h4m_half : 4 * (m : ℝ) / 2 = 2 * (m : ℝ) := by ring
    rw [h4m_half] at hVconv
    have hV_lp : normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) -
        addConv (normMeasFn A) (indFn A)) univ (4 * (m : ℝ)) ≤ α / 8 := by
      have h1 : (normLP (addConv (normMeasFn A) (indFn A)) univ (2 * (m : ℝ))) ^ (1 / 2 : ℝ) ≤
          Real.sqrt (10 * α) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hnorm
      have h2 : Real.sqrt (10 * α) ≤ 4 * Real.sqrt α := by
        rw [Real.sqrt_mul (by norm_num)]
        have hsqrt16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        nlinarith only [Real.sqrt_le_sqrt (show (10 : ℝ) ≤ 16 by norm_num), hsqrt16,
          Real.sqrt_nonneg α]
      have h3 : ε * Real.sqrt (10 * α) + ε ^ 2 ≤ α / 8 := by
        have hmul := mul_le_mul_of_nonneg_left h2 hε_mem.1.le
        have heps1 : ε * (4 * Real.sqrt α) = 4 * α / 100 := by
          dsimp [ε]
          calc Real.sqrt α / 100 * (4 * Real.sqrt α)
              = 4 * (Real.sqrt α * Real.sqrt α) / 100 := by ring
            _ = 4 * α / 100 := by rw [Real.mul_self_sqrt hα.le]
        have heps2 : ε ^ 2 = α / 10000 := by
          dsimp [ε]; rw [div_pow, Real.sq_sqrt hα.le]; ring
        linarith only [hmul, heps1, heps2, hα]
      exact hVconv.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h1 hε_mem.1.le) _).trans h3)
    set q : ℝ := (4 * (m : ℝ)) / (4 * (m : ℝ) - 1)
    have hconj : (4 * (m : ℝ)).HolderConjugate q := by
      have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      exact Real.HolderConjugate.conjExponent (by linarith only [hm1_r])
    have hhold := abs_expect_mul_le_normLP_mul (addConv (addConv (normMeasFn A) (indFn A))
      (normMeasFn Vf) - addConv (normMeasFn A) (indFn A)) (indFn (setDilationTwo A)) univ hconj
    have hnorm_2A : normLP (indFn (setDilationTwo A)) univ q ≤ α ^ (1 - 1 / (4 * (m : ℝ))) := by
      have hqpos : 0 < q := hconj.symm.pos
      rw [normLP_def, Fintype.expect_eq_sum_div_card]
      have hsum : ∑ x : G, ‖indFn (setDilationTwo A) x‖ ^ q = #(setDilationTwo A) := by
        rw [← Finset.sum_subset (subset_univ (setDilationTwo A)) fun x _ hx ↦ by
          simp [indFn_of_notMem hx, Real.zero_rpow hqpos.ne']]
        have heq1 : ∀ x ∈ setDilationTwo A, ‖indFn (setDilationTwo A) x‖ ^ q = 1 := fun x hx ↦ by
          simp [indFn_of_mem hx, Real.one_rpow]
        rw [Finset.sum_congr rfl heq1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, hcard_2A, hA, mul_div_cancel_right₀ α hGpos.ne', one_div,
        eq_sub_of_add_eq' hconj.inv_add_inv_eq_one]
    have hdiff_inner :
        innerProd (addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf))
          (indFn (setDilationTwo A)) ≤ 3 / 4 * α * (#A : ℝ) ^ 2 := by
      have hscale : innerProd (addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf))
          (indFn (setDilationTwo A)) -
          innerProd (addConv (indFn A) (indFn A)) (indFn (setDilationTwo A)) =
          (#A : ℝ) * (Fintype.card G : ℝ) *
            (𝔼 x : G, (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) -
              addConv (normMeasFn A) (indFn A)) x * indFn (setDilationTwo A) x) := by
        have hconv_sc : addConv (normMeasFn A) (indFn A) =
            fun x ↦ (#A : ℝ)⁻¹ * addConv (indFn A) (indFn A) x := by
          ext x; dsimp only [addConv_def, normMeasFn_def]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        have hconv_sc2 : addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) =
            fun x ↦ (#A : ℝ)⁻¹ * addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x := by
          rw [hconv_sc]; ext x; dsimp only [addConv_def]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hconv_sc2, hconv_sc, Fintype.expect_eq_sum_div_card]
        simp only [innerProd_def, Pi.sub_apply]
        have h1 : (#A : ℝ) * (Fintype.card G : ℝ) *
            ((∑ x : G, ((#A : ℝ)⁻¹ * addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x -
              (#A : ℝ)⁻¹ * addConv (indFn A) (indFn A) x) * indFn (setDilationTwo A) x) /
              (Fintype.card G : ℝ)) =
            ∑ x : G, (addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x *
                indFn (setDilationTwo A) x -
              addConv (indFn A) (indFn A) x * indFn (setDilationTwo A) x) := by
          rw [mul_assoc, mul_div_cancel₀ _ hGpos.ne', Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          calc (#A : ℝ) * (((#A : ℝ)⁻¹ * addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x -
                  (#A : ℝ)⁻¹ * addConv (indFn A) (indFn A) x) * indFn (setDilationTwo A) x)
              = ((#A : ℝ) * (#A : ℝ)⁻¹) *
                  (addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x *
                      indFn (setDilationTwo A) x -
                    addConv (indFn A) (indFn A) x * indFn (setDilationTwo A) x) := by ring
            _ = addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x *
                  indFn (setDilationTwo A) x -
                addConv (indFn A) (indFn A) x * indFn (setDilationTwo A) x := by
                rw [mul_inv_cancel₀ hApos.ne', one_mul]
        rw [h1, Finset.sum_sub_distrib]
      have habs_bd : |𝔼 x : G, (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) -
          addConv (normMeasFn A) (indFn A)) x * indFn (setDilationTwo A) x| ≤
          (α / 8) * α ^ (1 - 1 / (4 * (m : ℝ))) :=
        hhold.trans (mul_le_mul hV_lp hnorm_2A (normLP_nonneg _ _ _) (by positivity))
      have ha_pow : α ^ (1 - 1 / (4 * (m : ℝ))) ≤ 2 * α := by
        rw [Real.rpow_sub hα, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hα _)]
        have hinv_le : (1 : ℝ) ≤ 2 * α ^ (1 / (4 * (m : ℝ))) := by
          have hexp_ge : -(1 / 2 : ℝ) ≤ (1 / (4 * (m : ℝ))) * Real.log α := by
            have hlog_neg : -Real.log (2 / α) ≤ Real.log α := by
              rw [Real.log_div two_ne_zero hα.ne']; linarith only [Real.log_two_gt_d9]
            have h1 : -(2 * (m : ℝ)) ≤ Real.log α := by linarith only [hm, hlog_neg]
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [h1]
          have hex := Real.exp_le_exp.2 hexp_ge
          rw [mul_comm, ← Real.rpow_def_of_pos hα] at hex
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith only [this]
          linarith only [hex, hhalf]
        nlinarith only [hinv_le, hα]
      have hbase := (innerProd_addConv_indFn_le_threeAPCountSelf A).trans h3ap
      have hstep_bd : (#A : ℝ) * (Fintype.card G : ℝ) *
          (𝔼 x : G, (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) -
            addConv (normMeasFn A) (indFn A)) x * indFn (setDilationTwo A) x) ≤
          1 / 4 * α * (#A : ℝ) ^ 2 := by
        calc (#A : ℝ) * (Fintype.card G : ℝ) * _
            ≤ (#A : ℝ) * (Fintype.card G : ℝ) * ((α / 8) * α ^ (1 - 1 / (4 * (m : ℝ)))) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs_bd) (by positivity)
          _ ≤ (#A : ℝ) * (Fintype.card G : ℝ) * ((α / 8) * (2 * α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_pow (by positivity))
                (by positivity)
          _ = 1 / 4 * α * (#A : ℝ) ^ 2 := by rw [hA]; ring
      linarith only [hscale, hbase, hstep_bd]
    let f : G → ℝ := fun x ↦ (5 / 4 * α)⁻¹ * addConv (indFn A) (normMeasFn Vf) x
    have hf0 : ∀ x, 0 ≤ f x := fun x ↦
      mul_nonneg (by positivity) (addConv_indFn_normMeasFn_nonneg A Vf x)
    have hf1 : ∀ x, f x ≤ 1 := fun x ↦ by
      have hle : addConv (indFn A) (normMeasFn Vf) x ≤ 5 / 4 * α :=
        ((le_abs_self _).trans
          (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn Vf)) x)).trans hlt.le
      dsimp [f]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [hle]
    have hf_sum : ∑ x : G, f x = 4 / 5 * Fintype.card G := by
      simp only [f, ← Finset.mul_sum, addConv_def]; rw [Finset.sum_comm]
      have hinner (y : G) : ∑ x : G, indFn A y * normMeasFn Vf (x - y) = indFn A y := by
        rw [← Finset.mul_sum]
        have hsh : ∑ x : G, normMeasFn Vf (x - y) = 1 :=
          (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl).trans (sum_normMeasFn hVf_ne)
        rw [hsh, mul_one]
      simp_rw [hinner, sum_indFn, hA]; field_simp [hα.ne']
    have hpt_low (x : G) : 15 / 16 * α ^ 2 * Fintype.card G ≤
        addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x := by
      have hnonneg : 0 ≤ ∑ y : G, (1 - f y) * (1 - f (x - y)) :=
        sum_nonneg fun y _ ↦ mul_nonneg (sub_nonneg.2 (hf1 y)) (sub_nonneg.2 (hf1 (x - y)))
      have hexp : ∑ y : G, (1 - f y) * (1 - f (x - y)) =
          (Fintype.card G : ℝ) - 2 * ∑ y : G, f y + addConv f f x := by
        have hsh : ∑ y : G, f (x - y) = ∑ y : G, f y :=
          Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
        have h1 : ∑ y : G, (1 - f y) * (1 - f (x - y)) =
            ∑ y : G, (1 - f y - f (x - y) + f y * f (x - y)) :=
          Finset.sum_congr rfl fun y _ ↦ by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsh, addConv_def]; ring
      have hff : addConv f f x =
          ((5 / 4 * α)⁻¹) ^ 2 * addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x := by
        have h1 : addConv f f = fun z ↦ ((5 / 4 * α)⁻¹) ^ 2 *
            addConv (addConv (indFn A) (normMeasFn Vf)) (addConv (indFn A) (normMeasFn Vf)) z := by
          ext z; dsimp only [f, addConv_def]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        have h2 : addConv (addConv (indFn A) (normMeasFn Vf)) (addConv (indFn A) (normMeasFn Vf)) =
            addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) := by
          rw [addConv_assoc, ← addConv_assoc (normMeasFn Vf),
            addConv_comm (normMeasFn Vf) (indFn A), addConv_assoc (indFn A),
            conv_submodule_self_eq V, ← addConv_assoc]
        rw [congrFun h1 x, h2]
      rw [hexp, hf_sum, hff] at hnonneg
      have hmul := mul_le_mul_of_nonneg_left hnonneg (sq_nonneg (5 / 4 * α))
      have hcancel : (5 / 4 * α) ^ 2 * (((5 / 4 * α)⁻¹) ^ 2 *
          addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x) =
          addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x := by field_simp [hα.ne']
      linarith only [hmul, hcancel]
    have hinner_ge : 15 / 16 * α * (#A : ℝ) ^ 2 ≤ innerProd
        (addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf)) (indFn (setDilationTwo A)) := by
      simp only [innerProd_def]
      rw [← Finset.sum_subset (subset_univ (setDilationTwo A)) fun x _ hx ↦ by simp [hx]]
      calc 15 / 16 * α * (#A : ℝ) ^ 2
          = ∑ _x ∈ setDilationTwo A, (15 / 16 * α ^ 2 * Fintype.card G) := by
            rw [Finset.sum_const, hcard_2A, nsmul_eq_mul, hA]; ring
        _ ≤ ∑ x ∈ setDilationTwo A, addConv (addConv (indFn A) (indFn A)) (normMeasFn Vf) x *
              indFn (setDilationTwo A) x :=
            Finset.sum_le_sum fun x hx ↦ by rw [indFn_of_mem hx, mul_one]; exact hpt_low x
    nlinarith only [hdiff_inner, hinner_ge, hα, sq_pos_of_pos hApos]

/-- **Finite-field density increment** (high-$L^{2m}$ regime, Lemma 3.4). -/
theorem densityIncrement_finiteField_highNorm :
    ∃ C > 0, ∀ {F G : Type*} [Field F] [Finite F]
      [AddCommGroup G] [Module F G] [Fintype G]
      (A : Finset G) {α : ℝ}, 0 < α → (#A : ℝ) = α * Fintype.card G →
      ∀ {m : ℕ}, 1 ≤ m →
      10 * α ≤ normLP (addConv (normMeasFn A) (indFn A)) Finset.univ (2 * m) →
      ∃ V : Submodule F G,
        (Module.finrank F (G ⧸ V) : ℝ) ≤
          C * (m : ℝ) * α⁻¹ * (Real.log (2 / α)) ^ 3 ∧
        5 * α ≤ finSupNorm (addConv (indFn A) (normMeasFn (submoduleFinset V))) := by
  obtain ⟨C, hC, hsub⟩ := almostPeriodicity_subspace
  refine ⟨20000 * C * 100, by positivity, ?_⟩
  intro F G _ _ _ _ _ A α hα hA m hm hnorm
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hApos : (0 : ℝ) < #A := by rw [hA]; positivity
  have hAne : A.Nonempty := card_pos.1 (Nat.cast_pos.1 hApos)
  have hα_le : α ≤ 1 := by
    have : (#A : ℝ) ≤ Fintype.card G := Nat.cast_le.2 (card_le_univ A); nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set ε : ℝ := Real.sqrt α / 100
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
    have : Real.sqrt α ≤ 1 := Real.sqrt_le_one.2 hα_le; dsimp [ε]; linarith only [this]⟩
  have hp2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
  obtain ⟨V, hVrank, _, hVconv⟩ := hsub (F := F) hp2 hε_mem A hα (by linarith only [hA])
  set Vf : Finset G := submoduleFinset V
  refine ⟨V, ?_, ?_⟩
  · have hlog_sq : Real.log (2 / ε) ^ 2 ≤ 100 * Real.log (2 / α) ^ 2 :=
      log_div_sqrt_hundredth_sq_le hα hα_le
    have hlog_nn : 0 ≤ Real.log (2 / α) :=
      Real.log_nonneg (by rw [one_le_div hα]; linarith only [hα_le])
    have heps_sq : ε ^ 2 = α / 10000 := by
      dsimp [ε]; rw [div_pow, Real.sq_sqrt hα.le]; ring
    have hpre : C * (2 * (m : ℝ)) / (α / 10000) * (Real.log (2 / ε)) ^ 2 * Real.log (2 / α) =
        20000 * C * (m : ℝ) * α⁻¹ * ((Real.log (2 / ε)) ^ 2 * Real.log (2 / α)) := by
      field_simp [hα.ne']; ring
    rw [heps_sq, hpre] at hVrank
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_sq hlog_nn)
      (by positivity : 0 ≤ 20000 * C * (m : ℝ) * α⁻¹)
    exact hVrank.trans (h1.trans_eq (by ring))
  · have h2m_half : 2 * (m : ℝ) / 2 = (m : ℝ) := by ring
    rw [h2m_half] at hVconv
    set X : ℝ := normLP (addConv (normMeasFn A) (indFn A)) univ (2 * (m : ℝ))
    change 10 * α ≤ X at hnorm
    have hmono : normLP (addConv (normMeasFn A) (indFn A)) univ m ≤ X :=
      normLP_mono _ univ hm_pos (by linarith only [hm_pos])
    have htri := normLP_add_le (addConv (normMeasFn A) (indFn A) -
      addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf))
      (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ
      (by linarith only [hp2] : (1 : ℝ) ≤ 2 * (m : ℝ))
    rw [sub_add_cancel] at htri
    have h1 : (normLP (addConv (normMeasFn A) (indFn A)) univ m) ^ (1 / 2 : ℝ) ≤ Real.sqrt X := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hmono
    have h2 : ε * Real.sqrt X + ε ^ 2 ≤ X / 2 := by
      have hsqrt_le : Real.sqrt α * Real.sqrt X ≤ X := by
        have : Real.sqrt α ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith only [hnorm, hα])
        nlinarith only [this, Real.sqrt_nonneg α, Real.sqrt_nonneg X,
          Real.sq_sqrt (by linarith only [hnorm, hα] : 0 ≤ X)]
      have hmul : ε * Real.sqrt X ≤ X / 100 := by
        dsimp [ε]; rw [div_mul_eq_mul_div]; linarith only [hsqrt_le]
      have heps2 : ε ^ 2 ≤ X / 10000 := by
        have heq : ε ^ 2 = α / 10000 := by
          dsimp [ε]; rw [div_pow, Real.sq_sqrt hα.le]; ring
        rw [heq]; linarith only [hnorm, hα]
      linarith only [hmul, heps2, hnorm, hα]
    have hconv_lp : 5 * α ≤
        normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ (2 * (m : ℝ)) := by
      have hsub_symm : normLP (addConv (normMeasFn A) (indFn A) -
          addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ (2 * (m : ℝ)) =
          normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf) -
            addConv (normMeasFn A) (indFn A)) univ (2 * (m : ℝ)) := by
        simp only [normLP_def, Pi.sub_apply, norm_sub_rev]
      have hsub_le : normLP (addConv (normMeasFn A) (indFn A) -
          addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ (2 * (m : ℝ)) ≤
            X / 2 := by
        rw [hsub_symm]
        exact hVconv.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h1 hε_mem.1.le) _).trans h2)
      have htri' : X ≤
          normLP (addConv (normMeasFn A) (indFn A) -
            addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ (2 * (m : ℝ)) +
          normLP (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) univ (2 * (m : ℝ)) :=
        htri
      linarith only [htri', hsub_le, hnorm, hα]
    have hsup_le : finSupNorm (addConv (addConv (normMeasFn A) (indFn A)) (normMeasFn Vf)) ≤
        finSupNorm (addConv (indFn A) (normMeasFn Vf)) := by
      refine finSupNorm_le _ (finSupNorm_nonneg _) fun x ↦ ?_
      rw [addConv_assoc, Real.norm_eq_abs, abs_of_nonneg (addConv_nonneg (normMeasFn_nonneg A)
        (addConv_indFn_normMeasFn_nonneg A Vf) x)]
      calc addConv (normMeasFn A) (addConv (indFn A) (normMeasFn Vf)) x
          ≤ ∑ y : G, normMeasFn A y * finSupNorm (addConv (indFn A) (normMeasFn Vf)) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              (((le_abs_self _).trans
                (norm_apply_le_finSupNorm (addConv (indFn A) (normMeasFn Vf)) (x - y))))
              (normMeasFn_nonneg A y)
        _ = finSupNorm (addConv (indFn A) (normMeasFn Vf)) := by
            rw [← Finset.sum_mul, sum_normMeasFn hAne, one_mul]
    exact hconv_lp.trans ((normLP_le_finSupNorm _ univ_nonempty (by positivity)).trans hsup_le)

/-- **Finite-field density increment** (`\label{thm:FF}`, Theorem 3.1): if $A \subseteq G$ in a
finite-dimensional vector space $G$ over a finite field $F$ has density $\alpha > 0$ and
$T(A) \le \frac{\alpha}{2} |A|^2$, then there exists a subspace $V \le G$ with codimension
$\le C_1 (\log(2/\alpha))^{C_2} \alpha^{-1}$ such that
$\|1_A * \mu_V\|_\infty \ge \frac{5}{4}\alpha$. -/
theorem densityIncrement_finiteField :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {F G : Type*} [Field F] [Finite F]
      [AddCommGroup G] [Module F G] [Fintype G]
      (A : Finset G) {α : ℝ}, 0 < α → (#A : ℝ) = α * Fintype.card G →
      threeAPCountSelf A ≤ α / 2 * (#A : ℝ) ^ 2 →
      ∃ V : Submodule F G,
        (Module.finrank F (G ⧸ V) : ℝ) ≤ C₁ * (Real.log (2 / α)) ^ C₂ * α⁻¹ ∧
        5 / 4 * α ≤ finSupNorm (addConv (indFn A) (normMeasFn (submoduleFinset V))) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, hlow⟩ := densityIncrement_finiteField_lowNorm
  obtain ⟨C₂, hC₂, hhigh⟩ := densityIncrement_finiteField_highNorm
  refine ⟨max C₁ C₂ * (C₀ + 2), by positivity, 4, by norm_num, ?_⟩
  intro F G _ _ _ _ _ A α hα hA h3ap
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hα_le : α ≤ 1 := by
    have : (#A : ℝ) ≤ Fintype.card G := Nat.cast_le.2 (card_le_univ A); nlinarith
  have hlog_ge : 1 / 2 < Real.log (2 / α) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hα]; linarith only [hα_le]))
  set m : ℕ := max 1 ⌈C₀ * Real.log (2 / α)⌉₊
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_ge : C₀ * Real.log (2 / α) ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hm_le : (m : ℝ) ≤ (C₀ + 2) * Real.log (2 / α) := by
    have hceil_lt : (⌈C₀ * Real.log (2 / α)⌉₊ : ℝ) < C₀ * Real.log (2 / α) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm_cast : (m : ℝ) = max 1 (⌈C₀ * Real.log (2 / α)⌉₊ : ℝ) := by
      simp only [m, Nat.cast_max, Nat.cast_one]
    rw [hm_cast, max_le_iff]
    exact ⟨by nlinarith only [hC₀, hlog_ge], by linarith only [hceil_lt, hlog_ge]⟩
  have hlift {B : ℝ} (hB : B ≤ max C₁ C₂) {V : Submodule F G}
      (hV : (Module.finrank F (G ⧸ V) : ℝ) ≤ B * (m : ℝ) * α⁻¹ * (Real.log (2 / α)) ^ 3) :
      (Module.finrank F (G ⧸ V) : ℝ) ≤
        (max C₁ C₂ * (C₀ + 2)) * (Real.log (2 / α)) ^ (4 : ℕ) * α⁻¹ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    have h1 : B * (m : ℝ) ≤ (max C₁ C₂ * (C₀ + 2)) * Real.log (2 / α) :=
      (mul_le_mul hB hm_le hm_pos.le (by positivity)).trans_eq (by ring)
    calc (Module.finrank F (G ⧸ V) : ℝ)
        ≤ (B * (m : ℝ)) * (Real.log (2 / α)) ^ 3 * α⁻¹ := by linarith [show B * (m : ℝ) * α⁻¹ *
          (Real.log (2 / α)) ^ 3 = (B * (m : ℝ)) * (Real.log (2 / α)) ^ 3 * α⁻¹ by ring]
      _ ≤ ((max C₁ C₂ * (C₀ + 2)) * Real.log (2 / α)) * (Real.log (2 / α)) ^ 3 * α⁻¹ := by gcongr
      _ = (max C₁ C₂ * (C₀ + 2)) * (Real.log (2 / α)) ^ (4 : ℕ) * α⁻¹ := by ring
  by_cases hcase : normLP (addConv (normMeasFn A) (indFn A)) univ (2 * m) ≤ 10 * α
  · obtain ⟨V, hVrank, hVsup⟩ := hlow (F := F) A hα hA hm_ge h3ap hcase
    exact ⟨V, hlift (le_max_left _ _) hVrank, hVsup⟩
  · push Not at hcase
    obtain ⟨V, hVrank, hVsup⟩ := hhigh (F := F) A hα hA hm1 hcase.le
    exact ⟨V, hlift (le_max_right _ _) hVrank, by linarith only [hVsup, hα]⟩

end Papers.arxiv_1810_12791
