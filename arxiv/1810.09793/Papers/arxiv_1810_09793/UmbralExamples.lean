module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Derivative
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.GammaMultiplication

/-!
# Umbral Image Examples, Hypergeometric Series, and Beta Identities

Formalization of Section 2 examples and the Gauss-Legendre Pochhammer multiplication
identities (Section 5.5, Eqs. (84)–(85)) of *Operational Methods in the Study of Sobolev-Jacobi
Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`).

## Main declarations

- `ascPochhammer_eval_eq_Gamma_div`, `umbralEval_pochhammer`, `umbralEval_inv_pochhammer`:
  umbral Pochhammer identities (Eq. (15)).
- `Gamma_mul_eq_prod`, `ascPochhammer_mul_eq_prod`, `Gamma_mul_add_eq_prod`: Gauss-Legendre
  multiplication formula and Pochhammer multiplication (Eqs. (84)–(85)).
- `hypergeomCoeff`, `hypergeomSeries`, `hypergeomCoeff_eq_mul_regularizedHGFunCoeff`,
  `hypergeomSeries_eq_umbralIntPS`, `deriv_hypergeomSeries`, `iter_deriv_hypergeomSeries`:
  formal generalized hypergeometric series `_pF_q`, umbral integral representation (Eq. (17)),
  bridge to `Complex.regularizedHGFunCoeff`, and higher derivatives (L343–352, L455–477).
- `umbralIntSeries_besselJ`, `umbralIntSeries_besselJ_zero`: umbral image representation of the
  cylindrical Bessel functions `J_n(x)` (Eq. (19)).
- `umbralEval_uVar_add_one`, `umbralEval_vVar_add_one`, `umbralEval_deriv_u_pow_counterexample`:
  shift identities (Eq. (20)) and boundary witness for the literal `∂/∂u` term
  (Formalization Note 1).
- `eulerBeta`, `eulerBeta_eq_betaIntegral`, `eulerBeta_eq_add_shifts`, `eulerBeta_eq_umbralEval`,
  `eulerBeta_umbral_add_pow`, `eulerBeta_umbral_sub_pow`: Euler beta umbral tower identities
  (Eqs. (22)–(27b)).

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 2 examples (Eqs. (12)–(30)) and Eqs. (84)–(85).

## Formalization notes

- Note 1 (Eq. (20)): `∂/∂u (u^α) = α u^{α - 1}` has `Î`-image `α Γ(α - 1)` rather than
  `α Γ(α)`; `umbralEval_deriv_u_pow_counterexample` verifies the discrepancy at `α = 3`, while
  `umbralEval_uVar_add_one` proves `Î(u^{α + 1}) = Î(α u^α)` (Euler operator `u ∂/∂u`).
-/

public section

namespace Papers.arxiv_1810_09793

open scoped BigOperators

private lemma eq_of_mem_support_single' {α β : Type*} [Zero β] {a x : α} {b : β}
    (h : x ∈ (Finsupp.single a b).support) : x = a := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
  by_contra hne
  exact h (ite_eq_right (fun heq ↦ hne heq.symm))

/-! ### Pochhammer Symbols and Gauss-Legendre Multiplication (Eq. (15), Eqs. (84)–(85)) -/

/-- Rising Pochhammer evaluation in terms of `Complex.Gamma`:
`(\alpha)_n = \Gamma(\alpha + n) / \Gamma(\alpha)` for `\alpha \notin \mathbb{Z}_{\le 0}`. -/
theorem ascPochhammer_eval_eq_Gamma_div {α : ℂ} (hα : IsNotNonposInt α) (n : ℕ) :
    (ascPochhammer ℂ n).eval α = Complex.Gamma (α + (n : ℂ)) / Complex.Gamma α := by
  induction n with
  | zero =>
    simp [isNotNonposInt_Gamma_ne_zero hα]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Complex.Gamma_add_one _ (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα n))]
    ring

private lemma disjoint_support_single {𝒜 : Type*} {a b : 𝒜} (hab : a ≠ b) (x y : ℂ) :
    Disjoint (Finsupp.single a x).support (Finsupp.single b y).support := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  exact hab ((eq_of_mem_support_single' hc1).symm.trans (eq_of_mem_support_single' hc2))

/-- Umbral Pochhammer identity (Eq. (15)): `Î(u^{α + n} v^α) = (α)_n`. -/
theorem umbralEval_pochhammer {α : ℂ} (hα : IsNotNonposInt α) (n : ℕ) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (α + (n : ℂ)) * vVar () α) =
      (ascPochhammer ℂ n).eval α := by
  have hdisj := disjoint_support_single
    (a := (Sum.inl () : Unit ⊕ Unit ⊕ Empty)) (b := Sum.inr (Sum.inl ()))
    (fun h ↦ by cases h) (α + (n : ℂ)) α
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v,
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα n) h).elim),
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero hα h).elim),
    ← div_eq_mul_inv, ascPochhammer_eval_eq_Gamma_div hα]

/-- Reciprocal umbral Pochhammer identity (Eq. (15)): `Î(u^β v^{β + n}) = 1 / (β)_n`. -/
theorem umbralEval_inv_pochhammer {β : ℂ} (hβ : IsNotNonposInt β) (n : ℕ) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () β * vVar () (β + (n : ℂ))) =
      ((ascPochhammer ℂ n).eval β)⁻¹ := by
  have hdisj := disjoint_support_single
    (a := (Sum.inl () : Unit ⊕ Unit ⊕ Empty)) (b := Sum.inr (Sum.inl ()))
    (fun h ↦ by cases h) β (β + (n : ℂ))
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v,
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero hβ h).elim),
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hβ n) h).elim),
    ascPochhammer_eval_eq_Gamma_div hβ, inv_div, div_eq_mul_inv]

/-- Gauss-Legendre multiplication formula for `Complex.Gamma` (Eq. (84)), directly from
`Complex.prod_range_Gamma_add_div`. -/
theorem Gamma_mul_eq_prod {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    Complex.Gamma ((n : ℂ) * z) =
      (n : ℂ) ^ ((n : ℂ) * z - 1 / 2) * (2 * (Real.pi : ℂ)) ^ (((1 : ℂ) - n) / 2) *
        ∏ j ∈ Finset.range n, Complex.Gamma (z + (j : ℂ) / (n : ℂ)) := by
  have h := Complex.prod_range_Gamma_add_div (show 0 < n by omega) z
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [h]
  have h1 : (2 * (Real.pi : ℂ)) ^ (((1 : ℂ) - n) / 2) *
      (2 * (Real.pi : ℂ)) ^ (((n : ℂ) - 1) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ h2pi0]
    have : ((1 : ℂ) - n) / 2 + ((n : ℂ) - 1) / 2 = 0 := by ring
    rw [this, Complex.cpow_zero]
  have h2 : (n : ℂ) ^ ((n : ℂ) * z - 1 / 2) *
      (n : ℂ) ^ ((1 : ℂ) / 2 - (n : ℂ) * z) = 1 := by
    rw [← Complex.cpow_add _ _ hn0]
    have : (n : ℂ) * z - 1 / 2 + ((1 : ℂ) / 2 - (n : ℂ) * z) = 0 := by ring
    rw [this, Complex.cpow_zero]
  calc Complex.Gamma ((n : ℂ) * z)
      = 1 * 1 * Complex.Gamma ((n : ℂ) * z) := by ring
    _ = ((n : ℂ) ^ ((n : ℂ) * z - 1 / 2) * (n : ℂ) ^ ((1 : ℂ) / 2 - (n : ℂ) * z)) *
          ((2 * (Real.pi : ℂ)) ^ (((1 : ℂ) - n) / 2) *
            (2 * (Real.pi : ℂ)) ^ (((n : ℂ) - 1) / 2)) * Complex.Gamma ((n : ℂ) * z) := by
        rw [h1, h2]
    _ = _ := by ring

private lemma ascPochhammer_eval_eq_prod_range_aux (n : ℕ) (z : ℂ) :
    (ascPochhammer ℂ n).eval z = ∏ j ∈ Finset.range n, (z + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Algebraic Pochhammer multiplication identity:
`(n z)_{n s} = n^{n s} ∏_{j=0}^{n-1} (z + j / n)_s`, valid for all `z : ℂ` and `n ≥ 1`. -/
theorem ascPochhammer_mul_eq_prod {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (n * s)).eval ((n : ℂ) * z) =
      (n : ℂ) ^ (n * s) *
        ∏ j ∈ Finset.range n, (ascPochhammer ℂ s).eval (z + (j : ℂ) / (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, ← ascPochhammer_mul, Polynomial.eval_mul, ih, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      ascPochhammer_eval_eq_prod_range_aux]
    have htail :
        ∏ j ∈ Finset.range n, ((n : ℂ) * z + ((n * s : ℕ) : ℂ) + (j : ℂ)) =
          (n : ℂ) ^ n * ∏ j ∈ Finset.range n, (z + (j : ℂ) / (n : ℂ) + (s : ℂ)) := by
      have hcard : (n : ℂ) ^ n = ∏ _j ∈ Finset.range n, (n : ℂ) := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      field_simp [hn0]
      ring
    rw [htail]
    have hrhs :
        ∏ j ∈ Finset.range n, (ascPochhammer ℂ (s + 1)).eval (z + (j : ℂ) / (n : ℂ)) =
          (∏ j ∈ Finset.range n, (ascPochhammer ℂ s).eval (z + (j : ℂ) / (n : ℂ))) *
            ∏ j ∈ Finset.range n, (z + (j : ℂ) / (n : ℂ) + (s : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ascPochhammer_succ_eval s _
    rw [hrhs, pow_add]
    ring

/-- Variant of the Gauss-Legendre multiplication formula (Eq. (85)):
`Γ(n (s + x)) = n^{s n} Γ(n x) ∏_{j=0}^{n-1} (x + j / n)_s`. -/
theorem Gamma_mul_add_eq_prod {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℂ}
    (hx : IsNotNonposInt ((n : ℂ) * x)) :
    Complex.Gamma ((n : ℂ) * ((s : ℂ) + x)) =
      (n : ℂ) ^ (s * n) * Complex.Gamma ((n : ℂ) * x) *
        ∏ j ∈ Finset.range n, (ascPochhammer ℂ s).eval (x + (j : ℂ) / (n : ℂ)) := by
  have h1 := ascPochhammer_eval_eq_Gamma_div hx (n * s)
  have h2 := ascPochhammer_mul_eq_prod hn s x
  have hGne : Complex.Gamma ((n : ℂ) * x) ≠ 0 := isNotNonposInt_Gamma_ne_zero hx
  have heq : (n : ℂ) * ((s : ℂ) + x) = (n : ℂ) * x + ((n * s : ℕ) : ℂ) := by
    push_cast; ring
  rw [heq]
  have h3 : Complex.Gamma ((n : ℂ) * x + ((n * s : ℕ) : ℂ)) =
      (ascPochhammer ℂ (n * s)).eval ((n : ℂ) * x) * Complex.Gamma ((n : ℂ) * x) := by
    rw [h1, div_mul_cancel₀ _ hGne]
  rw [h3, h2, mul_comm s n]
  ring

/-! ### Formal Generalized Hypergeometric Series (Eqs. (16)–(17), (28)–(30)) -/

/-- The `n`-th coefficient of the generalized hypergeometric formal power series
`_pF_q(a; b; z)` (L343). -/
noncomputable def hypergeomCoeff (a b : List ℂ) (n : ℕ) : ℂ :=
  (a.map fun α ↦ (ascPochhammer ℂ n).eval α).prod /
    ((b.map fun β ↦ (ascPochhammer ℂ n).eval β).prod * (n.factorial : ℂ))

theorem hypergeomCoeff_def (a b : List ℂ) (n : ℕ) :
    hypergeomCoeff a b n =
      (a.map fun α ↦ (ascPochhammer ℂ n).eval α).prod /
        ((b.map fun β ↦ (ascPochhammer ℂ n).eval β).prod * (n.factorial : ℂ)) := by rfl

@[simp]
theorem hypergeomCoeff_zero (a b : List ℂ) : hypergeomCoeff a b 0 = 1 := by
  simp [hypergeomCoeff_def]

/-- Bridge between `hypergeomCoeff` and Mathlib's `Complex.regularizedHGFunCoeff`. -/
theorem hypergeomCoeff_eq_mul_regularizedHGFunCoeff (a b : List ℂ)
    (hb : ∀ β ∈ b, IsNotNonposInt β) (n : ℕ) :
    hypergeomCoeff a b n =
      (b.map Complex.Gamma).prod *
        Complex.regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) n := by
  rw [hypergeomCoeff_def, Complex.regularizedHGFunCoeff]
  have ha : ((a : Multiset ℂ).map (ascPochhammer ℂ n).eval).prod =
      (a.map fun α ↦ (ascPochhammer ℂ n).eval α).prod := by simp
  have hbprod :
      (b.map fun β ↦ (ascPochhammer ℂ n).eval β).prod * (b.map Complex.Gamma).prod =
        (b.map fun β ↦ Complex.Gamma (β + (n : ℂ))).prod := by
    induction b with
    | nil => simp
    | cons β bs ih =>
      have hβ : IsNotNonposInt β := hb β (List.mem_cons_self ..)
      have hbs : ∀ x ∈ bs, IsNotNonposInt x := fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.prod_cons]
      have hGne : Complex.Gamma β ≠ 0 := isNotNonposInt_Gamma_ne_zero hβ
      calc (ascPochhammer ℂ n).eval β * (bs.map fun x ↦ (ascPochhammer ℂ n).eval x).prod *
              (Complex.Gamma β * (bs.map Complex.Gamma).prod)
          = ((ascPochhammer ℂ n).eval β * Complex.Gamma β) *
              ((bs.map fun x ↦ (ascPochhammer ℂ n).eval x).prod * (bs.map Complex.Gamma).prod) := by
            ring
        _ = Complex.Gamma (β + (n : ℂ)) * (bs.map fun x ↦ Complex.Gamma (x + (n : ℂ))).prod := by
            rw [ascPochhammer_eval_eq_Gamma_div hβ, div_mul_cancel₀ _ hGne, ih hbs]
  have hb_ne : (b.map Complex.Gamma).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    rcases List.mem_map.mp h0 with ⟨β, hβ, hG0⟩
    exact isNotNonposInt_Gamma_ne_zero (hb β hβ) hG0
  have hbm : ((b : Multiset ℂ).map (Complex.Gamma <| · + (n : ℂ))).prod =
      (b.map fun β ↦ Complex.Gamma (β + (n : ℂ))).prod := by simp
  rw [ha, hbm, ← hbprod]
  field_simp [hb_ne]

/-- The formal generalized hypergeometric power series `_pF_q(a; b; z)` in `PowerSeries ℂ`
(L343). -/
noncomputable def hypergeomSeries (a b : List ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (hypergeomCoeff a b)

theorem hypergeomSeries_def (a b : List ℂ) :
    hypergeomSeries a b = PowerSeries.mk (hypergeomCoeff a b) := by rfl

@[simp]
theorem coeff_hypergeomSeries (a b : List ℂ) (n : ℕ) :
    PowerSeries.coeff n (hypergeomSeries a b) = hypergeomCoeff a b n := by
  simp [hypergeomSeries_def]

private lemma prod_genMonomial_eq {𝒜 ι : Type*} (s : Finset ι) (f : ι → 𝒜 →₀ ℂ) :
    ∏ k ∈ s, genMonomial (f k) = genMonomial (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, genMonomial_mul]

/-- Umbral integral representation of `_pF_q(a; b; z)` (Eq. (17)): using indexed
variables `u_i, v_i` indexed by `Fin (a.length + b.length)`. -/
theorem hypergeomSeries_eq_umbralIntPS (a b : List ℂ)
    (ha : ∀ α ∈ a, IsNotNonposInt α) (hb : ∀ β ∈ b, IsNotNonposInt β) :
    let m := a.length + b.length
    let pref : AddMonoidAlgebra ℂ ((Fin m ⊕ Fin m ⊕ Empty) →₀ ℂ) :=
      (∏ i : Fin a.length,
          (uVar (Fin.castAdd b.length i) (a.get i) *
            vVar (Fin.castAdd b.length i) (a.get i))) *
        (∏ j : Fin b.length,
          (uVar (Fin.natAdd a.length j) (b.get j) *
            vVar (Fin.natAdd a.length j) (b.get j)))
    let shift : AddMonoidAlgebra ℂ ((Fin m ⊕ Fin m ⊕ Empty) →₀ ℂ) :=
      (∏ i : Fin a.length, uVar (Fin.castAdd b.length i) 1) *
        (∏ j : Fin b.length, vVar (Fin.natAdd a.length j) 1)
    let S : PowerSeries (AddMonoidAlgebra ℂ ((Fin m ⊕ Fin m ⊕ Empty) →₀ ℂ)) :=
      PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) • (pref * shift ^ n)
    InUmbralPSDomain S ∧ umbralEvalPS S = hypergeomSeries a b := by
  intro m pref shift S
  have hterm : ∀ n : ℕ,
      pref * shift ^ n =
        (∏ i : Fin a.length,
          (uVar (𝒱 := Fin m) (𝒳 := Empty) (Fin.castAdd b.length i) (a.get i + (n : ℂ)) *
            vVar (Fin.castAdd b.length i) (a.get i))) *
        (∏ j : Fin b.length,
          (uVar (Fin.natAdd a.length j) (b.get j) *
            vVar (Fin.natAdd a.length j) (b.get j + (n : ℂ)))) := by
    intro n
    dsimp only [pref, shift]
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    calc ((∏ i : Fin a.length,
              uVar (Fin.castAdd b.length i) (a.get i) * vVar (Fin.castAdd b.length i) (a.get i)) *
            (∏ j : Fin b.length,
              uVar (Fin.natAdd a.length j) (b.get j) * vVar (Fin.natAdd a.length j) (b.get j))) *
            ((∏ i : Fin a.length, uVar (Fin.castAdd b.length i) 1 ^ n) *
              (∏ j : Fin b.length, vVar (Fin.natAdd a.length j) 1 ^ n))
        = ((∏ i : Fin a.length,
              uVar (Fin.castAdd b.length i) (a.get i) * vVar (Fin.castAdd b.length i) (a.get i)) *
            (∏ i : Fin a.length, uVar (Fin.castAdd b.length i) 1 ^ n)) *
          ((∏ j : Fin b.length,
              uVar (Fin.natAdd a.length j) (b.get j) * vVar (Fin.natAdd a.length j) (b.get j)) *
            (∏ j : Fin b.length, vVar (Fin.natAdd a.length j) 1 ^ n)) := by ring
      _ = _ := by
          congr 1
          · rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [uVar_pow, mul_one]
            calc uVar (Fin.castAdd b.length i) (a.get i) * vVar (Fin.castAdd b.length i) (a.get i) *
                    uVar (Fin.castAdd b.length i) (n : ℂ)
                = (uVar (Fin.castAdd b.length i) (a.get i) *
                    uVar (Fin.castAdd b.length i) (n : ℂ)) *
                    vVar (Fin.castAdd b.length i) (a.get i) := by ring
              _ = _ := by rw [uVar_mul_uVar]
          · rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [vVar_pow, mul_one, mul_assoc, vVar_mul_vVar]
  let αn (n : ℕ) : (Fin m ⊕ Fin m ⊕ Empty) →₀ ℂ :=
    (∑ i : Fin a.length,
      (Finsupp.single (Sum.inl (Fin.castAdd b.length i)) (a.get i + (n : ℂ)) +
        Finsupp.single (Sum.inr (Sum.inl (Fin.castAdd b.length i))) (a.get i))) +
    (∑ j : Fin b.length,
      (Finsupp.single (Sum.inl (Fin.natAdd a.length j)) (b.get j) +
        Finsupp.single (Sum.inr (Sum.inl (Fin.natAdd a.length j))) (b.get j + (n : ℂ))))
  have hmono : ∀ n : ℕ, pref * shift ^ n = genMonomial (αn n) := by
    intro n
    rw [hterm n]
    simp_rw [uVar_def, vVar_def, genVar_def, genMonomial_mul]
    rw [prod_genMonomial_eq, prod_genMonomial_eq, genMonomial_mul]
  have hαn_u : ∀ (n : ℕ) (k : Fin m),
      αn n (Sum.inl k) =
        if h : k.val < a.length then a.get ⟨k.val, h⟩ + (n : ℂ)
        else b.get ⟨k.val - a.length, by omega⟩ := by
    intro n k
    let ev : (Fin m ⊕ Fin m ⊕ Empty →₀ ℂ) →+ ℂ := Finsupp.applyAddHom (Sum.inl k)
    change ev (αn n) = _
    simp only [αn, map_add, map_sum, ev, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    have hright : ∀ (x : Fin m), ¬ (Sum.inr (Sum.inl x) = (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty)) :=
      fun _ h ↦ by cases h
    simp only [hright, ↓reduceIte, add_zero]
    split_ifs with h
    · have h1 : (∑ i : Fin a.length,
          if Sum.inl (Fin.castAdd b.length i) = (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty)
          then a.get i + (n : ℂ) else 0) = a.get ⟨k.val, h⟩ + (n : ℂ) := by
        rw [Finset.sum_eq_single ⟨k.val, h⟩]
        · simp
        · intro i _ hi
          rw [ite_eq_right]
          intro heq
          exfalso
          apply hi
          have hval : i.val = k.val := congrArg Fin.val (Sum.inl.inj heq)
          exact Fin.ext hval
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have h2 : (∑ j : Fin b.length,
          if Sum.inl (Fin.natAdd a.length j) = (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty)
          then b.get j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ ?_
        have := congrArg Fin.val (Sum.inl.inj heq)
        simp only [Fin.val_natAdd] at this
        omega
      rw [h1, h2, add_zero]
    · have h1 : (∑ i : Fin a.length,
          if Sum.inl (Fin.castAdd b.length i) = (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty)
          then a.get i + (n : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ ?_
        have := congrArg Fin.val (Sum.inl.inj heq)
        simp only [Fin.val_castAdd] at this
        omega
      have h2 : (∑ j : Fin b.length,
          if Sum.inl (Fin.natAdd a.length j) = (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty)
          then b.get j else 0) = b.get ⟨k.val - a.length, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨k.val - a.length, by omega⟩]
        · have heq : Sum.inl (Fin.natAdd a.length ⟨k.val - a.length, by omega⟩) =
              (Sum.inl k : Fin m ⊕ Fin m ⊕ Empty) := by
            congr 1; apply Fin.ext; simp; omega
          simp only [heq, ↓reduceIte]
        · intro j _ hj
          rw [ite_eq_right]
          intro heq
          exfalso
          apply hj
          have := congrArg Fin.val (Sum.inl.inj heq)
          simp only [Fin.val_natAdd] at this
          apply Fin.ext; simp; omega
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [h1, h2, zero_add]
  have hαn_v : ∀ (n : ℕ) (k : Fin m),
      αn n (Sum.inr (Sum.inl k)) =
        if h : k.val < a.length then a.get ⟨k.val, h⟩
        else b.get ⟨k.val - a.length, by omega⟩ + (n : ℂ) := by
    intro n k
    let ev : (Fin m ⊕ Fin m ⊕ Empty →₀ ℂ) →+ ℂ := Finsupp.applyAddHom (Sum.inr (Sum.inl k))
    change ev (αn n) = _
    simp only [αn, map_add, map_sum, ev, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    have hleft : ∀ (x : Fin m), ¬ (Sum.inl x = (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty)) :=
      fun _ h ↦ by cases h
    simp only [hleft, ↓reduceIte, zero_add]
    split_ifs with h
    · have h1 : (∑ i : Fin a.length,
          if Sum.inr (Sum.inl (Fin.castAdd b.length i)) =
              (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty)
          then a.get i else 0) = a.get ⟨k.val, h⟩ := by
        rw [Finset.sum_eq_single ⟨k.val, h⟩]
        · simp
        · intro i _ hi
          rw [ite_eq_right]
          intro heq
          exfalso
          apply hi
          have hval : i.val = k.val := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
          exact Fin.ext hval
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have h2 : (∑ j : Fin b.length,
          if Sum.inr (Sum.inl (Fin.natAdd a.length j)) =
              (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty)
          then b.get j + (n : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ ?_
        have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
        simp only [Fin.val_natAdd] at this
        omega
      rw [h1, h2, add_zero]
    · have h1 : (∑ i : Fin a.length,
          if Sum.inr (Sum.inl (Fin.castAdd b.length i)) =
              (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty)
          then a.get i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun heq ↦ ?_
        have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
        simp only [Fin.val_castAdd] at this
        omega
      have h2 : (∑ j : Fin b.length,
          if Sum.inr (Sum.inl (Fin.natAdd a.length j)) =
              (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty)
          then b.get j + (n : ℂ) else 0) = b.get ⟨k.val - a.length, by omega⟩ + (n : ℂ) := by
        rw [Finset.sum_eq_single ⟨k.val - a.length, by omega⟩]
        · have heq : Sum.inr (Sum.inl (Fin.natAdd a.length ⟨k.val - a.length, by omega⟩)) =
              (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty) := by
            congr 2; apply Fin.ext; simp; omega
          simp only [heq, ↓reduceIte]
        · intro j _ hj
          rw [ite_eq_right]
          intro heq
          exfalso
          apply hj
          have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
          simp only [Fin.val_natAdd] at this
          apply Fin.ext; simp; omega
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [h1, h2, zero_add]
  constructor
  · rw [inUmbralPSDomain_iff]
    intro n
    rw [inUmbralDomain_iff]
    intro α hα
    rw [isAdmissibleExp_iff]
    intro k _
    have hcoeff : PowerSeries.coeff n S = ((n.factorial : ℂ)⁻¹) • genMonomial (αn n) := by
      simp [S, hmono n]
    rw [hcoeff, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul] at hα
    have hmem : α ∈ (genMonomial (αn n)).coeff.support :=
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hα)
    rw [genMonomial_def, AddMonoidAlgebra.coeff_single] at hmem
    have hαeq := eq_of_mem_support_single' hmem
    subst hαeq
    rw [hαn_u n k]
    split_ifs with h
    · exact isNotNonposInt_add_nat (ha _ (List.get_mem ..)) n
    · exact hb _ (List.get_mem ..)
  · ext n
    rw [coeff_umbralEvalPS, coeff_hypergeomSeries, hypergeomCoeff_def]
    have hcoeff : PowerSeries.coeff n S = ((n.factorial : ℂ)⁻¹) • genMonomial (αn n) := by
      simp [S, hmono n]
    rw [hcoeff, map_smul, umbralEval_genMonomial, smul_eq_mul]
    have hsupp : (αn n).support = Finset.univ.image Sum.inl ∪
        Finset.univ.image (fun k : Fin m ↦ Sum.inr (Sum.inl k)) := by
      ext e
      simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      cases e with
      | inl k =>
        constructor
        · intro _; exact Or.inl ⟨k, rfl⟩
        · intro _
          rw [hαn_u n k]
          split_ifs with h
          · exact isNotNonposInt_ne_zero (isNotNonposInt_add_nat (ha _ (List.get_mem ..)) n)
          · exact isNotNonposInt_ne_zero (hb _ (List.get_mem ..))
      | inr e' =>
        cases e' with
        | inl k =>
          constructor
          · intro _; exact Or.inr ⟨k, rfl⟩
          · intro _
            rw [hαn_v n k]
            split_ifs with h
            · exact isNotNonposInt_ne_zero (ha _ (List.get_mem ..))
            · exact isNotNonposInt_ne_zero (isNotNonposInt_add_nat (hb _ (List.get_mem ..)) n)
        | inr e'' => exact Empty.elim e''
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Fin m ⊕ Empty))
        (Finset.univ.image (fun k : Fin m ↦ (Sum.inr (Sum.inl k) : Fin m ⊕ Fin m ⊕ Empty))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h
    rw [umbralMonomialWeight_def, hsupp, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
    simp only [hαn_u, hαn_v]
    rw [← Finset.prod_mul_distrib]
    have hsplit_fin :
        (∏ k : Fin m,
            Complex.Gamma (if h : k.val < a.length then a.get ⟨k.val, h⟩ + (n : ℂ)
              else b.get ⟨k.val - a.length, by omega⟩) *
            (Complex.Gamma (if h : k.val < a.length then a.get ⟨k.val, h⟩
              else b.get ⟨k.val - a.length, by omega⟩ + (n : ℂ)))⁻¹) =
          (∏ i : Fin a.length, (ascPochhammer ℂ n).eval (a.get i)) *
            (∏ j : Fin b.length, ((ascPochhammer ℂ n).eval (b.get j))⁻¹) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
        rw [← div_eq_mul_inv, ascPochhammer_eval_eq_Gamma_div (ha _ (List.get_mem ..))]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ a.length + j.val < a.length := by omega
        simp only [Fin.val_natAdd, hj, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        rw [ascPochhammer_eval_eq_Gamma_div (hb _ (List.get_mem ..)), inv_div, div_eq_mul_inv]
    rw [hsplit_fin, Finset.prod_inv_distrib, ← List.prod_ofFn, ← List.prod_ofFn]
    have hlist_a : List.ofFn (fun i : Fin a.length ↦ (ascPochhammer ℂ n).eval (a.get i)) =
        a.map (fun α ↦ (ascPochhammer ℂ n).eval α) := by
      apply List.ext_getElem <;> simp
    have hlist_b : List.ofFn (fun j : Fin b.length ↦ (ascPochhammer ℂ n).eval (b.get j)) =
        b.map (fun β ↦ (ascPochhammer ℂ n).eval β) := by
      apply List.ext_getElem <;> simp
    rw [hlist_a, hlist_b]
    ring

private lemma list_prod_ascPochhammer_succ (l : List ℂ) (n : ℕ) :
    (l.map fun α ↦ (ascPochhammer ℂ (n + 1)).eval α).prod =
      l.prod * ((l.map (· + 1)).map fun α ↦ (ascPochhammer ℂ n).eval α).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons, List.map_cons, List.map_cons,
      List.prod_cons, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    ring

/-- First derivative of a formal generalized hypergeometric series (L471):
`d/dz _pF_q(a; b; z) = (∏ a_i / ∏ b_j) _pF_q(a + 1; b + 1; z)`. -/
theorem deriv_hypergeomSeries (a b : List ℂ) (hb : ∀ β ∈ b, β ≠ 0) :
    PowerSeries.derivative (hypergeomSeries a b) =
      (a.prod / b.prod) • hypergeomSeries (a.map (· + 1)) (b.map (· + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_hypergeomSeries, map_smul, coeff_hypergeomSeries,
    smul_eq_mul, hypergeomCoeff_def, hypergeomCoeff_def,
    list_prod_ascPochhammer_succ a n, list_prod_ascPochhammer_succ b n, Nat.factorial_succ]
  have hbne : b.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ hb 0 h0 rfl
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp [hbne, hn1]

private lemma iter_deriv_smul (c : ℂ) (S : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.derivative^[k] (c • S) = c • PowerSeries.derivative^[k] S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext n
    simp [PowerSeries.coeff_derivative]

/-- Higher derivatives of a formal generalized hypergeometric series (L476):
`(d/dz)^k _pF_q(a; b; z) = (∏ (a_i)_k / ∏ (b_j)_k) _pF_q(a + k; b + k; z)`. -/
theorem iter_deriv_hypergeomSeries (a b : List ℂ) (hb : ∀ β ∈ b, IsNotNonposInt β) (k : ℕ) :
    PowerSeries.derivative^[k] (hypergeomSeries a b) =
      ((a.map fun α ↦ (ascPochhammer ℂ k).eval α).prod /
        (b.map fun β ↦ (ascPochhammer ℂ k).eval β).prod) •
        hypergeomSeries (a.map (· + (k : ℂ))) (b.map (· + (k : ℂ))) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,
      deriv_hypergeomSeries a b (fun β hβ ↦ isNotNonposInt_ne_zero (hb β hβ)),
      iter_deriv_smul,
      ih (a.map (· + 1)) (b.map (· + 1)) (fun β hβ ↦ by
        rcases List.mem_map.mp hβ with ⟨β₀, hβ₀, rfl⟩
        simpa using isNotNonposInt_add_nat (hb β₀ hβ₀) 1),
      smul_smul]
    have hmap : ∀ l : List ℂ,
        (l.map (· + 1)).map (· + (k : ℂ)) = l.map (· + ((k + 1 : ℕ) : ℂ)) := fun l ↦ by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [hmap a, hmap b, div_mul_div_comm, ← list_prod_ascPochhammer_succ a k,
      ← list_prod_ascPochhammer_succ b k]

/-! ### Cylindrical Bessel Functions (Eqs. (18a)–(19)) -/

/-- Umbral image representation of the `n`-th order cylindrical Bessel function `J_n(x)`
(Eq. (19)):
`Î(v (v x / 2)^n exp(-v (x / 2)^2)) = ∑_{r=0}^∞ ((-1)^r / ((n + r)! r!)) (x / 2)^{n + 2r} =
J_n(x)`. -/
theorem umbralIntSeries_besselJ (n : ℕ) (x : ℂ) :
    let f : ℕ → AddMonoidAlgebra ℂ ((Empty ⊕ Unit ⊕ Empty) →₀ ℂ) :=
      fun r ↦ (((-1 : ℂ) ^ r / (r.factorial : ℂ)) * (x / 2) ^ (n + 2 * r)) •
        vVar (𝒰 := Empty) (𝒱 := Unit) (𝒳 := Empty) () ((n + r + 1 : ℕ) : ℂ)
    InUmbralSeriesDomain emptyAlgHom f ∧
      umbralIntSeries emptyAlgHom f = Complex.besselJ (n : ℂ) x := by
  intro f
  have hterm : ∀ r : ℕ, emptyAlgHom (umbralInt (f r)) =
      (-1 : ℂ) ^ r * (x / 2) ^ (2 * r + n) / ((r.factorial : ℂ) * ((r + n).factorial : ℂ)) := by
    intro r
    rw [← umbralEval_def]
    dsimp only [f]
    rw [map_smul, umbralEval_vVar () (by exact_mod_cast Nat.succ_ne_zero (n + r)), smul_eq_mul,
      Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial, add_comm n r]
    ring
  have hsum : HasSum (fun r : ℕ ↦ emptyAlgHom (umbralInt (f r))) (Complex.besselJ (n : ℂ) x) := by
    simp_rw [hterm]
    exact Complex.hasSum_besselJ_natCast n x
  refine ⟨?_, ?_⟩
  · rw [inUmbralSeriesDomain_iff]
    refine ⟨fun r ↦ (inUmbralDomain_iff _).mpr fun α _ ↦
      (isAdmissibleExp_iff _).mpr fun u _ ↦ Empty.elim u, hsum.summable⟩
  · rw [umbralIntSeries_def, hsum.tsum_eq]

/-- Special case `n = 0` (`J_0(x)`, L357–361). -/
theorem umbralIntSeries_besselJ_zero (x : ℂ) :
    let f : ℕ → AddMonoidAlgebra ℂ ((Empty ⊕ Unit ⊕ Empty) →₀ ℂ) :=
      fun r ↦ (((-1 : ℂ) ^ r / (r.factorial : ℂ)) * (x / 2) ^ (2 * r)) •
        vVar (𝒰 := Empty) (𝒱 := Unit) (𝒳 := Empty) () ((r + 1 : ℕ) : ℂ)
    umbralIntSeries emptyAlgHom f = Complex.besselJ 0 x := by
  simpa using (umbralIntSeries_besselJ 0 x).2

/-! ### Auxiliary Shift Identities and Euler Beta (Eqs. (20)–(27b)) -/

/-- Auxiliary shift identity for `u` (Eq. (20)):
`Î(u^{α+1}) = Î(α u^α)` for `α ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem umbralEval_uVar_add_one {α : ℂ} (hα : IsNotNonposInt α) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () (α + 1)) =
      umbralEval (α • uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () α) := by
  rw [map_smul, smul_eq_mul,
    umbralEval_uVar () (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_add_nat hα 1)),
    umbralEval_uVar () (isNotNonposInt_ne_zero hα),
    Complex.Gamma_add_one _ (isNotNonposInt_ne_zero hα)]

/-- Auxiliary shift identity for `v` (Eq. (20)):
`Î(v^{β+1}) = Î((1 / β) v^β)` for `β ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem umbralEval_vVar_add_one {β : ℂ} (hβ : IsNotNonposInt β) :
    umbralEval (vVar (𝒰 := Empty) (𝒱 := Unit) (𝒳 := Empty) () (β + 1)) =
      umbralEval (β⁻¹ • vVar (𝒰 := Empty) (𝒱 := Unit) (𝒳 := Empty) () β) := by
  rw [map_smul, smul_eq_mul,
    umbralEval_vVar () (isNotNonposInt_ne_zero (by simpa using isNotNonposInt_add_nat hβ 1)),
    umbralEval_vVar () (isNotNonposInt_ne_zero hβ),
    Complex.Gamma_add_one _ (isNotNonposInt_ne_zero hβ), mul_inv]

/-- Formalization Note 1 witness (Eq. (20)): the literal derivative
`∂/∂u (u^α) = α u^{α - 1}` evaluated at `α = 3` gives `Î(3 u^2) = 3 Γ(2) = 3 ≠ 6 = Î(u^4)`.
The intended operator is the Euler operator `u ∂/∂u`. -/
theorem umbralEval_deriv_u_pow_counterexample :
    umbralEval ((3 : ℂ) • uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () ((3 : ℂ) - 1)) ≠
      umbralEval (uVar (𝒰 := Unit) (𝒱 := Empty) (𝒳 := Empty) () ((3 : ℂ) + 1)) := by
  rw [map_smul, smul_eq_mul, umbralEval_uVar () (by norm_num), umbralEval_uVar () (by norm_num)]
  have h1 : ((3 : ℂ) - 1) = ((1 : ℕ) : ℂ) + 1 := by norm_num
  have h2 : ((3 : ℂ) + 1) = ((3 : ℕ) : ℂ) + 1 := by norm_num
  rw [h1, h2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
  norm_num

/-- Euler's beta function `B(α, β) = Γ(α) Γ(β) / Γ(α + β)` (Eq. (22)). -/
noncomputable def eulerBeta (α β : ℂ) : ℂ :=
  Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)

theorem eulerBeta_def (α β : ℂ) :
    eulerBeta α β = Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) := by rfl

/-- Bridge between `eulerBeta` and Mathlib's `Complex.betaIntegral` for `Re(α), Re(β) > 0`. -/
theorem eulerBeta_eq_betaIntegral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    eulerBeta α β = Complex.betaIntegral α β := by
  rw [eulerBeta_def, Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ,
    mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]

/-- Recurrence `B(α, β) = B(α + 1, β) + B(α, β + 1)` (Eq. (23)). -/
theorem eulerBeta_eq_add_shifts {α β : ℂ}
    (hα : IsNotNonposInt α) (hβ : IsNotNonposInt β) (hαβ : IsNotNonposInt (α + β)) :
    eulerBeta α β = eulerBeta (α + 1) β + eulerBeta α (β + 1) := by
  have hα0 : α ≠ 0 := isNotNonposInt_ne_zero hα
  have hβ0 : β ≠ 0 := isNotNonposInt_ne_zero hβ
  have hαβ0 : α + β ≠ 0 := isNotNonposInt_ne_zero hαβ
  have hGαβ : Complex.Gamma (α + β) ≠ 0 := isNotNonposInt_Gamma_ne_zero hαβ
  rw [eulerBeta_def, eulerBeta_def, eulerBeta_def,
    show α + 1 + β = (α + β) + 1 by ring,
    show α + (β + 1) = (α + β) + 1 by ring,
    Complex.Gamma_add_one α hα0, Complex.Gamma_add_one β hβ0,
    Complex.Gamma_add_one (α + β) hαβ0]
  field_simp [hαβ0, hGαβ]

/-- Umbral representation `B(α, β) = Î(u₁^α u₂^β v^{α+β})` (Eq. (22)). -/
theorem eulerBeta_eq_umbralEval {α β : ℂ}
    (hα : IsNotNonposInt α) (hβ : IsNotNonposInt β) (hαβ : IsNotNonposInt (α + β)) :
    eulerBeta α β =
      umbralEval
        (uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 α * uVar 1 β * vVar () (α + β)) := by
  have h12 := disjoint_support_single
    (a := (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit ⊕ Empty)) (b := Sum.inl 1)
    (fun h ↦ absurd (Sum.inl.inj h) (by decide)) α β
  have h123 : Disjoint
      (Finsupp.single (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit ⊕ Empty) α +
        Finsupp.single (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Unit ⊕ Empty) β).support
      (Finsupp.single (Sum.inr (Sum.inl ()) : Fin 2 ⊕ Unit ⊕ Empty) (α + β)).support := by
    rw [Finsupp.support_add_eq h12, Finset.disjoint_union_left]
    exact ⟨disjoint_support_single (fun h ↦ by cases h) α (α + β),
      disjoint_support_single (fun h ↦ by cases h) β (α + β)⟩
  rw [uVar_def, uVar_def, vVar_def, genVar_def, genVar_def, genVar_def,
    genMonomial_mul, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint h123, umbralMonomialWeight_add_of_disjoint h12,
    umbralMonomialWeight_single_u, umbralMonomialWeight_single_u, umbralMonomialWeight_single_v,
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero hα h).elim),
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero hβ h).elim),
    ite_eq_right (fun h ↦ (isNotNonposInt_ne_zero hαβ h).elim),
    eulerBeta_def, div_eq_mul_inv]

/-- Infinite tower of Euler beta umbral identities (L432):
`B(α, β) = Î(u₁^α u₂^β v^{α+β+n} (u₁ + u₂)^n)` for all `n : ℕ`. -/
theorem eulerBeta_umbral_add_pow {α β : ℂ}
    (hα : IsNotNonposInt α) (hβ : IsNotNonposInt β) (hαβ : IsNotNonposInt (α + β)) (n : ℕ) :
    eulerBeta α β =
      umbralEval
        (uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 α * uVar 1 β *
          vVar () (α + β + (n : ℂ)) * (uVar 0 1 + uVar 1 1) ^ n) := by
  induction n generalizing α β with
  | zero =>
    simp [eulerBeta_eq_umbralEval hα hβ hαβ]
  | succ n ih =>
    have hα1 := isNotNonposInt_add_nat hα 1
    have hβ1 := isNotNonposInt_add_nat hβ 1
    have hαβ1 := isNotNonposInt_add_nat hαβ 1
    rw [eulerBeta_eq_add_shifts hα hβ hαβ,
      ih (by simpa using hα1) hβ (by convert hαβ1 using 1; push_cast; ring),
      ih hα (by simpa using hβ1) (by convert hαβ1 using 1; push_cast; ring), ← map_add]
    congr 1
    have hpow : (uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 1 + uVar 1 1) ^ (n + 1) =
        (uVar 0 1 + uVar 1 1) * (uVar 0 1 + uVar 1 1) ^ n := pow_succ' _ n
    rw [hpow]
    have hsum1 : α + 1 + β + (n : ℂ) = α + β + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    have hsum2 : α + (β + 1) + (n : ℂ) = α + β + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hsum1, hsum2, ← uVar_mul_uVar 0 α 1, ← uVar_mul_uVar 1 β 1]
    ring

/-- Key Euler beta difference-tower identity (Eq. (27b)):
`B(α, β + n) = Î(u₁^α u₂^β v^{α+β} (1 - u₁ v)^n)` for all `n : ℕ`. -/
theorem eulerBeta_umbral_sub_pow {α β : ℂ}
    (hα : IsNotNonposInt α) (hβ : IsNotNonposInt β) (hαβ : IsNotNonposInt (α + β)) (n : ℕ) :
    eulerBeta α (β + (n : ℂ)) =
      umbralEval
        (uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 α * uVar 1 β *
          vVar () (α + β) * (1 - uVar 0 1 * vVar () 1) ^ n) := by
  induction n generalizing α β with
  | zero =>
    simp [eulerBeta_eq_umbralEval hα hβ hαβ]
  | succ n ih =>
    have hα1 : IsNotNonposInt (α + 1) := by simpa using isNotNonposInt_add_nat hα 1
    have hαβ1 : IsNotNonposInt (α + β + 1) := by simpa using isNotNonposInt_add_nat hαβ 1
    have hstep : eulerBeta α (β + ((n + 1 : ℕ) : ℂ)) =
        eulerBeta α (β + (n : ℂ)) - eulerBeta (α + 1) (β + (n : ℂ)) := by
      have h := eulerBeta_eq_add_shifts hα (isNotNonposInt_add_nat hβ n)
        (by convert isNotNonposInt_add_nat hαβ n using 1; ring)
      have hadd : β + (n : ℂ) + 1 = β + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hadd] at h
      linear_combination -h
    rw [hstep, ih hα hβ hαβ,
      ih hα1 hβ (by convert hαβ1 using 1; ring), ← map_sub]
    congr 1
    have hpow : (1 - uVar (𝒰 := Fin 2) (𝒱 := Unit) (𝒳 := Empty) 0 1 * vVar () 1) ^ (n + 1) =
        (1 - uVar 0 1 * vVar () 1) * (1 - uVar 0 1 * vVar () 1) ^ n := pow_succ' _ n
    rw [hpow, show α + 1 + β = (α + β) + 1 by ring, ← uVar_mul_uVar 0 α 1,
      ← vVar_mul_vVar () (α + β) 1]
    ring

end Papers.arxiv_1810_09793
