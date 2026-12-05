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
public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import Papers.arxiv_1810_09793.SJSeriesTransform
public import Papers.arxiv_1810_09793.SJConnectionGen
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Lacunary Generating Functions of Sobolev-Jacobi Polynomials and Pochhammer Proliferation

Formalization of Section 5.5 of *Operational Methods in the Study of
Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved under
standard Lean axioms.

## Main declarations

- `sjLacunaryEGF`, `sjLacunaryHermiteUM`, `inUmbralPSDomain_sjLacunaryHermiteUM`,
  `sjLacunaryEGF_eq_umbralEvalPS`: Corollary 1 (Eq. (87)).
- `lacunaryCoeff_diagonal_sum_ne`, `sjLacunaryCoeff`, `hermiteLacunaryCoeffUM`,
  `sjLacunaryCoeff_eq_umbralEval`: witness for the diagonal `(r, m)` reindexing in
  Eqs. (86) and (88) (Note 5) and its repaired degree-indexed form.
- `pplUpper`, `pplLower`, `pplUmbralSeries`, `inUmbralPSDomain_pplUmbralSeries`,
  `hypergeomCoeff_ppl`, `umbralEvalPS_pplUmbralSeries`: Lemma 4 ("Pochhammer
  proliferation", Eq. (89)).
- `sjShiftLacunaryEGF`, `sjShiftExpFactorUM`, `sjShiftHermiteFactorUM`, `sjShiftLacunaryUM`,
  `sjShiftLacunaryUM_eq_coeff`: shift-EGF generating identity (Theorem 2, Eqs. (90)–(91)).
- `sjLacunaryEvenUpper`, `sjLacunaryEvenLower`, `sjLacunaryEvenTerm`,
  `sjLacunaryEGF_even_paper_counterexample`, `coeff_sjLacunaryEGF_even`, `sjLacunaryEGF_even`,
  `sjLacunaryOddUpper`, `sjLacunaryOddLower`, `sjLacunaryOddTerm`,
  `sjLacunaryEGF_odd_paper_counterexample`, `coeff_sjLacunaryEGF_odd`, `sjLacunaryEGF_odd`:
  Theorem 2 (Eqs. (92)–(93)) with Notes 6–7 witnesses and repaired identities.

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.5 (Corollary 1, Lemma 4, Theorem 2, Eqs. (84)–(97)).

## Formalization notes

- Note 5 (Corollary 1, Eqs. (86) and (88)): summing `x^r λ^{r+m}` over `r, m ≥ 0` forces
  `deg_x ≤ deg_λ`, differing from `𝒢_{K,L}` for every `(K, L) ≠ (1, 0)`
  (`lacunaryCoeff_diagonal_sum_ne`); repaired by indexing coefficients directly by `(n, r)`
  (`sjLacunaryCoeff_eq_umbralEval`).
- Note 6 (Theorem 2, Eq. (92)): prints `2s + (2m - β - 1)/K` instead of `2s + (2m - 2β - 1)/K`
  (at `K = 4, x = 1, λ^2`, the full literal sum gives `-2/33 = -26/429` vs true total `0`,
  with the single `(β = 1, s = 1)` summand giving `-32/143` vs `-70/429`) and omits the
  support guard `2β ≤ Ks` (`s ≥ 1` for `β ≥ 1`).
- Note 7 (Theorem 2, Eq. (93)): starts the outer sum at `β = 1` instead of `β = 0`
  (omitting the `β = 0` term for every `T ≥ 0`, giving `0 ≠ 1` at `λ^0`), and omits the
  support guard `2β ≤ Ks`.
- Minor prose typos (no mathematical impact): L997 swaps `(λ; x)` and `(λ; x, z)` between `ℋ_{K,L}`
  and `𝒢_{K,L}`; L1035–1042 prints `(b_q)_m` for `(b_ℓ)_m`; L1144 prints `𝒢_{K,L}(λ; x, y)` for
  `𝒢_{K,L}(λ; x)`.
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open Finset PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

local notation "UmbralUV" => AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)

private lemma coeff_subst_C_mul_X_pow {K : Type*} [Field K] (f : PowerSeries K) (d : K)
    {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    coeff m (f.subst (C d * X ^ k)) = if k ∣ m then d ^ (m / k) * coeff (m / k) f else 0 := by
  have harg : C d * X ^ k = (d • X : PowerSeries K).subst (X ^ k) := by
    rw [subst_smul (HasSubst.X_pow hk), subst_X (HasSubst.X_pow hk), smul_eq_C_mul]
  rw [harg, ← subst_comp_subst_apply (HasSubst.smul_X' d) (HasSubst.X_pow hk), ← rescale_eq_subst,
    coeff_subst_X_pow hk]; split_ifs <;> simp [coeff_rescale]

private lemma coeff_C_mul_X_pow_mul_subst (a d : ℂ) (s : ℕ) {p : ℕ} (hp : p ≠ 0)
    (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (C a * X ^ s * f.subst (C d * X ^ p)) =
      if s ≤ n ∧ p ∣ (n - s) then a * d ^ ((n - s) / p) * coeff ((n - s) / p) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hs : s ≤ n
  · rw [ite_eq_left hs, coeff_subst_C_mul_X_pow f d hp]
    by_cases hd : p ∣ (n - s)
    · rw [ite_eq_left hd, ite_eq_left ⟨hs, hd⟩]; ring
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd h.2), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs h.1), mul_zero]

private lemma tsum_coeff_of_vanish {f : ℕ → PowerSeries ℂ}
    (hf : ∀ s n, n < s → coeff n (f s) = 0) (n : ℕ) :
    coeff n (∑' s, f s) = ∑ s ∈ range (n + 1), coeff n (f s) := by
  have hfin : ∀ m, ∀ s ∉ range (m + 1), coeff m (f s) = 0 := fun m s hs ↦
    hf s m (by rw [mem_range] at hs; omega)
  have hsum : Summable f := (WithPiTopology.summable_iff_summable_coeff ℂ).mpr fun m ↦
    summable_of_ne_finset_zero (s := range (m + 1)) (hfin m)
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff ℂ n),
    tsum_eq_sum (s := range (n + 1)) (hfin n)]

/-! ### Corollary 1 (Eqs. (86)–(88)) and Formalization Note 5 -/

/-- The `(K, L)`-lacunary exponential generating function `𝒢_{K,L}(λ; x)` of `\tilde{P}_n^{(-1,-1)}`
(Corollary 1). -/
def sjLacunaryEGF (K L : ℕ) (x : ℂ) : PowerSeries ℂ :=
  lacunaryEGF K L fun n ↦ (sjPolyMM ℂ 0 n).eval x

@[simp]
theorem coeff_sjLacunaryEGF (K L : ℕ) (x : ℂ) (n : ℕ) :
    coeff n (sjLacunaryEGF K L x) = (sjPolyMM ℂ 0 (K * n + L)).eval x / (n.factorial : ℂ) := by
  simp [sjLacunaryEGF, div_eq_inv_mul]

theorem sjLacunaryEGF_one_zero (x : ℂ) : sjLacunaryEGF 1 0 x = sjEGF x := by
  ext n; simp [div_eq_inv_mul]

/-- Umbral power series `(uv)^{L - 1/2} ℋ_{K,L}(λ (uv)^K; x, -1/(4u))` (Eq. (87)). -/
def sjLacunaryHermiteUM (K L : ℕ) (x : ℂ) : PowerSeries UmbralUV :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) •
    ((uVar () ((L : ℂ) - 1 / 2) * vVar () ((L : ℂ) - 1 / 2)) *
      ((uVar () ((K * n : ℕ) : ℂ) * vVar () ((K * n : ℕ) : ℂ)) *
        bivHermite (K * n + L) (x • (1 : UmbralUV)) ((-(1 / 4 : ℂ)) • uVar () (-1))))

theorem coeff_sjLacunaryHermiteUM (K L : ℕ) (x : ℂ) (n : ℕ) :
    coeff n (sjLacunaryHermiteUM K L x) = ((n.factorial : ℂ)⁻¹) • sjHermiteUmbralPoly (K * n + L) x
    := by
  rw [sjLacunaryHermiteUM, coeff_mk, sjHermiteUmbralPoly_def]
  congr 1; rw [← mul_assoc]
  congr 1
  calc uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((L : ℂ) - 1 / 2) *
          vVar () ((L : ℂ) - 1 / 2) * (uVar () ((K * n : ℕ) : ℂ) * vVar () ((K * n : ℕ) : ℂ))
      = (uVar () ((L : ℂ) - 1 / 2) * uVar () ((K * n : ℕ) : ℂ)) *
          (vVar () ((L : ℂ) - 1 / 2) * vVar () ((K * n : ℕ) : ℂ)) := by ring
    _ = _ := by
      rw [uVar_mul_uVar, vVar_mul_vVar]
      have hcast : ((L : ℂ) - 1 / 2) + ((K * n : ℕ) : ℂ) = ((K * n + L : ℕ) : ℂ) - 1 / 2 := by
        push_cast; ring
      rw [hcast]

theorem inUmbralPSDomain_sjLacunaryHermiteUM (K L : ℕ) (x : ℂ) :
    InUmbralPSDomain (sjLacunaryHermiteUM K L x) := by
  rw [inUmbralPSDomain_iff]; intro n; rw [coeff_sjLacunaryHermiteUM]
  exact inUmbralDomain_smul _ (inUmbralDomain_sjHermiteUmbralPoly (K * n + L) x)

/-- Corollary 1 (Eq. (87)):
`𝒢_{K,L}(λ; x) = Î((uv)^{L - 1/2} ℋ_{K,L}(λ (uv)^K; x, -1/(4u)))`. -/
theorem sjLacunaryEGF_eq_umbralEvalPS (K L : ℕ) (x : ℂ) :
    sjLacunaryEGF K L x = umbralEvalPS (sjLacunaryHermiteUM K L x) := by
  ext n
  rw [coeff_umbralEvalPS, coeff_sjLacunaryHermiteUM, map_smul, smul_eq_mul,
    ← eval_sjPolyMM_zero_eq_umbralEval, coeff_sjLacunaryEGF]; ring

/-- Formalization Note 5 witness (Corollary 1, Eqs. (86) and (88)): for every `(K, L)` with
`K > 1` or `L > 0`, no array `g r m` in the diagonal expansion
`∑_{r≥0} x^r ∑_{m≥0} λ^{r+m}/(r+m)! g r m` can equal `𝒢_{K,L}(λ; x)`, since the `λ^n`
coefficient of the diagonal expansion has `x`-degree `≤ n` while `deg_x \tilde{P}_{Kn+L} = Kn + L`.
Concrete instances `(K, L) = (2, 0)` (`n = 1`) and `(1, 1)` (`n = 0`) are included. -/
theorem lacunaryCoeff_diagonal_sum_ne {K L : ℕ} (hKL : 1 < K ∨ 0 < L) (g : ℕ → ℕ → ℂ) :
    ∃ n : ℕ, ∃ x : ℂ,
      ∑ r ∈ range (n + 1), x ^ r * (g r (n - r) / (n.factorial : ℂ)) ≠
        coeff n (sjLacunaryEGF K L x) := by
  let n : ℕ := if 1 < K then 1 else 0
  have hd : n < K * n + L := by dsimp only [n]; split_ifs <;> omega
  let P : Polynomial ℂ := ∑ r ∈ range (n + 1), Polynomial.C (g r (n - r)) * Polynomial.X ^ r
  have hPcoeff : P.coeff (K * n + L) = 0 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact sum_eq_zero fun r hr ↦ ite_eq_right fun h ↦ by rw [mem_range] at hr; omega
  have hSJcoeff : (sjPolyMM ℂ 0 (K * n + L)).coeff (K * n + L) = 1 := by
    simpa [natDegree_sjPolyMM] using (monic_sjPolyMM ℂ 0 (K * n + L)).coeff_natDegree
  have hne : P ≠ sjPolyMM ℂ 0 (K * n + L) := fun heq ↦ by
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (K * n + L)) heq
    rw [hPcoeff, hSJcoeff] at hc; exact zero_ne_one hc
  have hfun : ∃ x : ℂ, P.eval x ≠ (sjPolyMM ℂ 0 (K * n + L)).eval x := by
    by_contra h; push Not at h; exact hne (Polynomial.funext h)
  obtain ⟨x, hx⟩ := hfun
  refine ⟨n, x, ?_⟩
  rw [coeff_sjLacunaryEGF]
  have hPeval : ∑ r ∈ range (n + 1), x ^ r * (g r (n - r) / (n.factorial : ℂ)) =
      P.eval x / (n.factorial : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum, sum_div]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring
  rw [hPeval]
  intro heq
  exact hx (mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
    (by simpa [div_eq_mul_inv] using heq))

/-- Repaired coefficient `g̃^{(K,L)}_{n,r}` of `x^r λ^n / n!` in `𝒢_{K,L}(λ; x)`. -/
def sjLacunaryCoeff (K L n r : ℕ) : ℂ := (sjPolyMM ℂ 0 (K * n + L)).coeff r

/-- Repaired umbral coefficient `(uv)^{Kn + L - 1/2} h̃^{(K,L)}_{n,r}(-1/(4u))`. -/
def hermiteLacunaryCoeffUM (K L n r : ℕ) : UmbralUV :=
  (uVar () (((K * n + L : ℕ) : ℂ) - 1 / 2) * vVar () (((K * n + L : ℕ) : ℂ) - 1 / 2)) *
    ((bivHermitePoly (K * n + L) ((-(1 / 4 : ℂ)) • uVar () (-1))).coeff r)

/-- Repaired degree-indexed expansion of `𝒢_{K,L}(λ; x)` (refining Eq. (86)). -/
theorem coeff_sjLacunaryEGF_eq_sum_deg (K L : ℕ) (x : ℂ) (n : ℕ) :
    coeff n (sjLacunaryEGF K L x) =
      ((n.factorial : ℂ)⁻¹) *
        ∑ r ∈ range (K * n + L + 1), x ^ r * sjLacunaryCoeff K L n r := by
  rw [coeff_sjLacunaryEGF, div_eq_inv_mul]; congr 1
  conv_lhs => rw [Polynomial.eval_eq_sum_range, natDegree_sjPolyMM]
  exact sum_congr rfl fun r _ ↦ by simp [sjLacunaryCoeff, mul_comm]

/-- Repaired coefficient identity (Eq. (88) refined):
`g̃^{(K,L)}_{n,r} = Î((uv)^{Kn+L-1/2} h̃^{(K,L)}_{n,r}(-1/(4u)))`. -/
theorem sjLacunaryCoeff_eq_umbralEval (K L n r : ℕ) :
    sjLacunaryCoeff K L n r = umbralEval (hermiteLacunaryCoeffUM K L n r) := by
  have hpoly := (sjPolyMM_zero_eq_umbralEval_poly (K * n + L)).1.trans
    (sjPolyMM_zero_eq_umbralEval_poly (K * n + L)).2
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff r) hpoly
  rw [coeff_umbralEvalPoly, Polynomial.coeff_C_mul] at hc
  exact hc

/-! ### Lemma 4: Pochhammer Proliferation (Eq. (89)) -/

/-- Augmented upper hypergeometric parameters `(a_j)_{j}, ((α + k)/r)_{0 ≤ k < r}` (Eq. (89)). -/
def pplUpper (a : List ℂ) (α : ℂ) (r : ℕ) : List ℂ :=
  a ++ (List.range r).map fun (k : ℕ) ↦ (α + (k : ℂ)) / (r : ℂ)

/-- Augmented lower hypergeometric parameters `(b_ℓ)_{ℓ}, ((β + t)/s)_{0 ≤ t < s}` (Eq. (89)). -/
def pplLower (b : List ℂ) (β : ℂ) (s : ℕ) : List ℂ :=
  b ++ (List.range s).map fun (t : ℕ) ↦ (β + (t : ℂ)) / (s : ℂ)

/-- Umbral power series `u^α v^β _pF_q(a; b; z u^r v^s)` in Eq. (89). -/
def pplUmbralSeries (a b : List ℂ) (α β z : ℂ) (r s : ℕ) : PowerSeries UmbralUV :=
  PowerSeries.mk fun m ↦ (hypergeomCoeff a b m * z ^ m) •
    (uVar () (α + (m * r : ℕ)) * vVar () (β + (m * s : ℕ)))

theorem coeff_pplUmbralSeries (a b : List ℂ) (α β z : ℂ) (r s m : ℕ) :
    coeff m (pplUmbralSeries a b α β z r s) = (hypergeomCoeff a b m * z ^ m) •
      (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (α + (m * r : ℕ)) *
        vVar () (β + (m * s : ℕ))) := by
  simp [pplUmbralSeries]

theorem inUmbralPSDomain_pplUmbralSeries (a b : List ℂ) {α : ℂ} (hα : IsNotNonposInt α)
    (β z : ℂ) (r s : ℕ) : InUmbralPSDomain (pplUmbralSeries a b α β z r s) := by
  rw [inUmbralPSDomain_iff]; intro m; rw [coeff_pplUmbralSeries]
  exact inUmbralDomain_smul _ (inUmbralDomain_uVar_mul_vVar (isNotNonposInt_add_nat hα (m * r)))

/-- Coefficient-level Pochhammer proliferation identity (Eq. (85) + Lemma 4). -/
theorem hypergeomCoeff_ppl (a b : List ℂ) {α β : ℂ} (hα : IsNotNonposInt α)
    (hβ : IsNotNonposInt β) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m : ℕ) :
    hypergeomCoeff a b m *
        (Complex.Gamma (α + (m * r : ℕ)) / Complex.Gamma (β + (m * s : ℕ))) =
      (Complex.Gamma α / Complex.Gamma β) *
        hypergeomCoeff (pplUpper a α r) (pplLower b β s) m *
        ((r : ℂ) ^ r / (s : ℂ) ^ s) ^ m := by
  have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_eq : ∀ (n : ℕ) (γ : ℂ), (1 ≤ n) →
      (((List.range n).map fun (k : ℕ) ↦ (γ + (k : ℂ)) / (n : ℂ)).map
        fun c ↦ (ascPochhammer ℂ m).eval c).prod =
      (ascPochhammer ℂ (n * m)).eval γ / (n : ℂ) ^ (n * m) := fun n γ hn ↦ by
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := ascPochhammer_mul_eq_prod hn m (γ / (n : ℂ))
    rw [mul_div_cancel₀ γ hnc] at hmul
    rw [List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range, hmul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hnc)]
    exact prod_congr rfl fun k _ ↦ by simp only [Function.comp_apply, add_div]
  have hU : (ascPochhammer ℂ (r * m)).eval α =
      (Complex.Gamma (α + (m * r : ℕ))) / Complex.Gamma α := by
    rw [ascPochhammer_eval_eq_Gamma_div hα (r * m), mul_comm r m]
  have hL : (ascPochhammer ℂ (s * m)).eval β =
      (Complex.Gamma (β + (m * s : ℕ))) / Complex.Gamma β := by
    rw [ascPochhammer_eval_eq_Gamma_div hβ (s * m), mul_comm s m]
  have hpU := hprod_eq r α hr
  have hpL := hprod_eq s β hs
  rw [hU] at hpU; rw [hL] at hpL
  have hLne : (ascPochhammer ℂ (s * m)).eval β / (s : ℂ) ^ (s * m) ≠ 0 := by
    rw [hL]
    exact div_ne_zero (div_ne_zero (isNotNonposInt_Gamma_ne_zero (isNotNonposInt_add_nat hβ _))
      (isNotNonposInt_Gamma_ne_zero hβ)) (pow_ne_zero _ hsc)
  rw [hypergeomCoeff_def, hypergeomCoeff_def, pplUpper, pplLower, List.map_append, List.map_append,
    List.prod_append, List.prod_append, hpU, hpL, div_pow, ← pow_mul, ← pow_mul, mul_comm m r,
    mul_comm m s]
  field_simp [isNotNonposInt_Gamma_ne_zero hα, isNotNonposInt_Gamma_ne_zero hβ,
    isNotNonposInt_Gamma_ne_zero (isNotNonposInt_add_nat hβ (s * m)),
    pow_ne_zero (r * m) hrc, pow_ne_zero (s * m) hsc, Nat.cast_ne_zero.mpr m.factorial_ne_zero]

/-- Lemma 4 (Eq. (89)):
`Î(u^α v^β _pF_q(a; b; z u^r v^s))` equals
`(Γ(α)/Γ(β)) _{p+r}F_{q+s}(a, (α+k)/r; b, (β+t)/s; z r^r / s^s)`. -/
theorem umbralEvalPS_pplUmbralSeries (a b : List ℂ) {α β : ℂ} (hα : IsNotNonposInt α)
    (hβ : IsNotNonposInt β) (z : ℂ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    umbralEvalPS (pplUmbralSeries a b α β z r s) =
      (Complex.Gamma α / Complex.Gamma β) •
        (hypergeomSeries (pplUpper a α r) (pplLower b β s)).subst
          (C (z * (r : ℂ) ^ r / (s : ℂ) ^ s) * X) := by
  ext m
  rw [coeff_umbralEvalPS, coeff_pplUmbralSeries, map_smul, smul_eq_mul,
    umbralEval_uVar_mul_vVar (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα (m * r)))
      (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hβ (m * s))),
    map_smul, smul_eq_mul,
    show C (z * (r : ℂ) ^ r / (s : ℂ) ^ s) * X = C (z * (r : ℂ) ^ r / (s : ℂ) ^ s) * X ^ 1 by
      rw [pow_one],
    coeff_subst_C_mul_X_pow _ _ one_ne_zero]
  simp only [one_dvd, ↓reduceIte, Nat.div_one, coeff_hypergeomSeries, mul_pow, div_pow]
  have hid := congrArg (· * z ^ m) (hypergeomCoeff_ppl a b hα hβ hr hs m)
  rw [div_pow] at hid; linear_combination hid

/-! ### Theorem 2: Shift EGF (Eq. (91)), Even/Odd Closed Forms (Eqs. (92)–(93)), Notes 6–7 -/

/-- Generating function of lacunary shifts `𝒢_K(μ; λ; x) = ∑_{L≥0} (μ^L / L!) 𝒢_{K,L}(λ; x)`
(Eq. (90); `μ` outer, `λ` inner). -/
def sjShiftLacunaryEGF (K : ℕ) (x : ℂ) : PowerSeries (PowerSeries ℂ) :=
  egfOfSeq fun L ↦ sjLacunaryEGF K L x

@[simp]
theorem coeff_coeff_sjShiftLacunaryEGF (K : ℕ) (x : ℂ) (L n : ℕ) :
    coeff n (coeff L (sjShiftLacunaryEGF K x)) =
      (sjPolyMM ℂ 0 (K * n + L)).eval x / ((L.factorial : ℂ) * (n.factorial : ℂ)) := by
  rw [sjShiftLacunaryEGF, coeff_egfOfSeq, map_smul, coeff_sjLacunaryEGF, smul_eq_mul]; ring

/-- Umbral Gaussian-Hermite shift factor `e^{μ u v x - μ^2 u v^2 / 4}` in `μ` (Eq. (91)). -/
def sjShiftExpFactorUM (x : ℂ) : PowerSeries UmbralUV :=
  (exp UmbralUV).subst
    (C (x • (uVar () 1 * vVar () 1)) * X + C ((-(1 / 4 : ℂ)) • (uVar () 1 * vVar () 2)) * X ^ 2)

/-- Swapped bivariate factor `ℋ_{K,0}(λ (uv)^K; x - μ v / 2, -1/(4u))` (`μ` outer, `λ` inner). -/
def sjShiftHermiteFactorUM (K : ℕ) (x : ℂ) : PowerSeries (PowerSeries UmbralUV) :=
  psSwap (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) •
    (C (uVar () ((K * n : ℕ) : ℂ) * vVar () ((K * n : ℕ) : ℂ)) *
      bivHermite (K * n) (C (x • (1 : UmbralUV)) + C ((-(1 / 2 : ℂ)) • vVar () 1) * X)
        (C ((-(1 / 4 : ℂ)) • uVar () (-1)))))

/-- Combined umbral shift EGF `(uv)^{-1/2} e^{μ u v x - μ^2 u v^2 / 4}
ℋ_{K,0}(λ (uv)^K; x - μ v / 2, -1/(4u))` (Eq. (91)). -/
def sjShiftLacunaryUM (K : ℕ) (x : ℂ) : PowerSeries (PowerSeries UmbralUV) :=
  map C (C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) * sjShiftExpFactorUM x) *
    sjShiftHermiteFactorUM K x

private lemma deriv_exp_subst_quad_umbral (x₀ z₀ : UmbralUV) :
    derivative ((exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2)) =
      (exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2) * (C x₀ + 2 * C z₀ * X) := by
  have h0 : HasSubst (C x₀ * X + C z₀ * X ^ 2) :=
    HasSubst.of_constantCoeff_zero' (by simp [map_add, map_mul, map_pow])
  rw [derivative_subst h0, derivative_exp, map_add, derivative.leibniz, derivative.leibniz,
    derivative_C, derivative_C, derivative_X, derivative_pow, derivative_X]
  simp only [smul_eq_mul, mul_one, Nat.cast_ofNat]; ring

private lemma hermiteMatchingCoeff_mul_sub' {k j : ℕ} (hj : 2 * j ≤ k) :
    hermiteMatchingCoeff (k + 1) j * (k + 1 - 2 * j) = (k + 1) * hermiteMatchingCoeff k j := by
  refine Nat.cast_injective (R := ℚ) ?_; push_cast
  rw [hermiteMatchingCoeff_cast (by omega), hermiteMatchingCoeff_cast hj,
    show k + 1 - 2 * j = (k - 2 * j) + 1 by omega, Nat.factorial_succ (k - 2 * j),
    Nat.factorial_succ k]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (k - 2 * j).factorial_ne_zero,
    Nat.cast_ne_zero.mpr j.factorial_ne_zero]

private lemma deriv_bivHermite_C (g : PowerSeries UmbralUV) (c : UmbralUV) (m : ℕ) :
    derivative (bivHermite m g (C c)) =
      (m : PowerSeries UmbralUV) * bivHermite (m - 1) g (C c) * derivative g := by
  cases m with
  | zero => simp
  | succ k =>
    rw [bivHermite_eq_sum_matchingCoeff, bivHermite_eq_sum_matchingCoeff, Nat.add_sub_cancel,
      map_sum]
    have hterm : ∀ j ∈ range ((k + 1) / 2 + 1),
        derivative (((hermiteMatchingCoeff (k + 1) j : ℕ) : PowerSeries UmbralUV) *
          g ^ (k + 1 - 2 * j) * (C c) ^ j) =
        ((k + 1 : ℕ) : PowerSeries UmbralUV) *
          (((hermiteMatchingCoeff k j : ℕ) : PowerSeries UmbralUV) *
            g ^ (k - 2 * j) * (C c) ^ j) * derivative g := fun j hj ↦ by
      rw [mem_range] at hj
      by_cases h2 : 2 * j ≤ k
      · have hsub : k + 1 - 2 * j = (k - 2 * j) + 1 := by omega
        have hc_eq : ((hermiteMatchingCoeff (k + 1) j : ℕ) : PowerSeries UmbralUV) *
            g ^ (k + 1 - 2 * j) * (C c) ^ j =
            C ((hermiteMatchingCoeff (k + 1) j : UmbralUV) * c ^ j) * g ^ (k + 1 - 2 * j) := by
          rw [map_mul, map_pow, map_natCast]; ring
        rw [hc_eq, derivative.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, hsub,
          derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hmul := congrArg (fun n : ℕ ↦ (n : PowerSeries UmbralUV))
          (hermiteMatchingCoeff_mul_sub' h2)
        push_cast at hmul
        calc C ((hermiteMatchingCoeff (k + 1) j : UmbralUV) * c ^ j) *
              (((k - 2 * j : ℕ) + 1 : PowerSeries UmbralUV) * g ^ (k - 2 * j) * derivative g)
            = (((hermiteMatchingCoeff (k + 1) j : PowerSeries UmbralUV) *
                ((k + 1 - 2 * j : ℕ) : PowerSeries UmbralUV)) *
                g ^ (k - 2 * j) * (C c) ^ j) * derivative g := by
              rw [map_mul, map_pow, map_natCast, hsub]; push_cast; ring
          _ = _ := by rw [hmul]; push_cast; ring
      · have heq : 2 * j = k + 1 := by omega
        have h0 : k + 1 - 2 * j = 0 := by omega
        rw [h0, pow_zero, mul_one,
          show ((hermiteMatchingCoeff (k + 1) j : ℕ) : PowerSeries UmbralUV) * (C c) ^ j =
            C ((hermiteMatchingCoeff (k + 1) j : UmbralUV) * c ^ j) by
              rw [map_mul, map_pow, map_natCast],
          derivative_C, hermiteMatchingCoeff_of_gt (by omega)]
        simp
    rw [sum_congr rfl hterm, ← sum_mul, ← mul_sum]
    congr 1; congr 1
    refine (sum_subset (range_mono (show k / 2 + 1 ≤ (k + 1) / 2 + 1 by omega))
      fun j hj hnot ↦ ?_).symm
    rw [mem_range] at hj hnot
    rw [hermiteMatchingCoeff_of_gt (by omega)]
    simp

private lemma hermitePS_umbral_eq (x₀ z₀ : UmbralUV) (n : ℕ) :
    coeff n ((exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2)) =
      ((n.factorial : ℂ)⁻¹) • bivHermite n x₀ z₀ := by
  let F : PowerSeries UmbralUV := PowerSeries.mk fun k ↦ ((k.factorial : ℂ)⁻¹) • bivHermite k x₀ z₀
  let G : PowerSeries UmbralUV := (exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2)
  have h0 : MvPowerSeries.constantCoeff (C x₀ * X + C z₀ * X ^ 2) = 0 := by
    change PowerSeries.constantCoeff (C x₀ * X + C z₀ * X ^ 2) = 0
    simp [map_add, map_mul, map_pow]
  have hF : derivative F = F * (C x₀ + 2 * C z₀ * X) := by
    ext m
    have hrec := congrArg (Polynomial.eval x₀) (bivHermitePoly_succ m z₀)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      bivHermitePoly_eval, derivative_bivHermitePoly, nsmul_eq_mul, Polynomial.eval_natCast] at hrec
    conv_rhs =>
      rw [mul_add, map_add, mul_comm F (C x₀), coeff_C_mul,
        show F * (2 * C z₀ * X) = C (2 * z₀) * (X * F) by rw [map_mul, map_ofNat]; ring,
        coeff_C_mul]
    rw [coeff_derivative]
    cases m with
    | zero => simp [F, coeff_zero_X_mul]
    | succ k =>
      rw [Nat.add_sub_cancel] at hrec; rw [coeff_succ_X_mul]
      simp only [F, coeff_mk, hrec, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [show (((k + 1 : ℕ) : UmbralUV) + 1) = (((k + 2 : ℕ) : UmbralUV)) by push_cast; ring,
        mul_comm _ (((k + 2 : ℕ) : UmbralUV)), ← map_natCast (algebraMap ℂ UmbralUV),
        ← Algebra.smul_def, smul_smul,
        show ((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) * ((k + 1) * k.factorial) : ℕ) : ℂ)⁻¹ =
          (((k + 1) * k.factorial : ℕ) : ℂ)⁻¹ by push_cast; field_simp [hk2, hk1, hkf],
        smul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
      congr 1
      rw [show (2 * z₀) * (((k + 1 : ℕ) : UmbralUV) * bivHermite k x₀ z₀) =
          (((k + 1 : ℕ) : ℂ)) • ((2 * z₀) * bivHermite k x₀ z₀) by
        rw [Algebra.smul_def, map_natCast]; ring, smul_smul]
      congr 1; push_cast; field_simp [hk1, hkf]
  have hFG : ∀ k, coeff k F = coeff k G := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
        rw [coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, bivHermite_zero,
          coeff_zero_eq_constantCoeff_apply]
        change _ = MvPowerSeries.constantCoeff _
        rw [constantCoeff_subst_of_constantCoeff_zero h0, Algebra.algebraMap_self,
          RingHom.id_apply, constantCoeff_exp]
      | succ m =>
        have hdm : coeff m (derivative F) = coeff m (derivative G) := by
          rw [hF, deriv_exp_subst_quad_umbral, coeff_mul, coeff_mul]
          exact sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal] at hp; rw [ih p.1 (by omega)]
        rw [coeff_derivative, coeff_derivative] at hdm
        have hcancel : ∀ a : UmbralUV, (((m : ℂ) + 1)⁻¹) • (a * ((m : UmbralUV) + 1)) = a :=
          fun a ↦ by
            rw [mul_comm, show ((m : UmbralUV) + 1) * a = ((m : ℂ) + 1) • a by
              rw [Algebra.smul_def, map_add, map_natCast, map_one], smul_smul,
              inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), one_smul]
        simpa [hcancel] using congrArg (fun a : UmbralUV ↦ (((m : ℂ) + 1)⁻¹) • a) hdm
  simpa [F] using (hFG n).symm

private lemma iter_deriv_exp_subst_quad_umbral (x₀ z₀ : UmbralUV) (m : ℕ) :
    derivative^[m] ((exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2)) =
      (exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2) *
        bivHermite m (C x₀ + 2 * C z₀ * X) (C z₀) := by
  let g : PowerSeries UmbralUV := C x₀ + 2 * C z₀ * X
  have hg' : derivative g = C (2 * z₀) := by
    rw [show g = C x₀ + C (2 * z₀) * X by simp [g, map_mul, map_ofNat], map_add, derivative_C,
      zero_add, derivative.leibniz, derivative_C, derivative_X]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := congrArg (Polynomial.eval g) (bivHermitePoly_succ m (C z₀))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      bivHermitePoly_eval, derivative_bivHermitePoly, nsmul_eq_mul, Polynomial.eval_natCast] at hrec
    rw [Function.iterate_succ_apply', ih, derivative.leibniz, deriv_exp_subst_quad_umbral,
      deriv_bivHermite_C, hg', hrec]
    simp only [g, smul_eq_mul, map_mul, map_ofNat]; ring

private lemma bivHermite_homog {R : Type*} [CommRing R] (n : ℕ) (a z s : R) :
    bivHermite n (a * s) (z * s ^ 2) = s ^ n * bivHermite n a z := by
  rw [bivHermite_eq_sum_matchingCoeff, bivHermite_eq_sum_matchingCoeff, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by rw [mem_range] at hm; omega
  rw [mul_pow, mul_pow, ← pow_mul]
  calc ↑(hermiteMatchingCoeff n m) * (a ^ (n - 2 * m) * s ^ (n - 2 * m)) *
        (z ^ m * s ^ (2 * m))
      = (s ^ (n - 2 * m) * s ^ (2 * m)) *
          (↑(hermiteMatchingCoeff n m) * a ^ (n - 2 * m) * z ^ m) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]

private lemma rescale_C_apply {R : Type*} [CommSemiring R] (a c : R) : rescale a (C c) = C c := by
  ext n; cases n <;> simp [coeff_rescale]

/-- Coefficientwise admissibility and exact equality for the shift-EGF identity (Eq. (91))
(L1060–1061, L1108–1142): `𝒢_K(μ; λ; x)` equals
`Î((uv)^{-1/2} e^{μ u v x - μ^2 u v^2 / 4} ℋ_{K,0}(λ (uv)^K; x - μ v / 2, -1/(4u)))`. -/
theorem sjShiftLacunaryUM_eq_coeff (K : ℕ) (x : ℂ) (L n : ℕ) :
    InUmbralDomain (coeff n (coeff L (sjShiftLacunaryUM K x))) ∧
      umbralEval (coeff n (coeff L (sjShiftLacunaryUM K x))) =
        coeff n (coeff L (sjShiftLacunaryEGF K x)) := by
  let x₀ : UmbralUV := x • (1 : UmbralUV)
  let z₀ : UmbralUV := (-(1 / 4 : ℂ)) • uVar () (-1)
  let σ : UmbralUV := uVar () 1 * vVar () 1
  have hxz : x • (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () 1 * vVar () 1) = x₀ * σ ∧
      (-(1 / 4 : ℂ)) • (uVar () 1 * vVar () 2) = z₀ * σ ^ 2 ∧
      (-(1 / 2 : ℂ)) • vVar () 1 = 2 * z₀ * σ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [x₀, σ]
    · simp only [z₀, σ, mul_pow, uVar_pow, vVar_pow, mul_one, Algebra.smul_mul_assoc]
      congr 1; rw [← mul_assoc, uVar_mul_uVar, show (-1 : ℂ) + ((2 : ℕ) : ℂ) = 1 by norm_num,
        show ((2 : ℕ) : ℂ) = 2 by norm_num]
    · simp only [z₀, σ, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      rw [show (2 : UmbralUV) * uVar () (-1) * (uVar () 1 * vVar () 1) =
          (2 : UmbralUV) * ((uVar () (-1) * uVar () 1) * vVar () 1) by ring,
        uVar_mul_uVar, neg_add_cancel, uVar_zero, one_mul,
        show (2 : UmbralUV) * vVar () 1 = (2 : ℂ) • vVar () 1 by
          rw [Algebra.smul_def, map_ofNat],
        smul_smul]; norm_num
  have hF_coeff : ∀ p, coeff p (sjShiftExpFactorUM x) =
      ((p.factorial : ℂ)⁻¹) • (σ ^ p * bivHermite p x₀ z₀) := fun p ↦ by
    rw [sjShiftExpFactorUM, hxz.1, hxz.2.1, hermitePS_umbral_eq, bivHermite_homog]
  have huv_kn : uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((K * n : ℕ) : ℂ) *
      vVar () ((K * n : ℕ) : ℂ) = σ ^ (K * n) := by
    simp [σ, mul_pow]
  have hH_coeff : ∀ q, coeff q (bivHermite (K * n) (C x₀ + C (2 * z₀ * σ) * X) (C z₀)) =
      σ ^ q * coeff q (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀)) := fun q ↦ by
    have hres : bivHermite (K * n) (C x₀ + C (2 * z₀ * σ) * X) (C z₀) =
        rescale σ (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀)) := by
      have harg : C x₀ + C (2 * z₀ * σ) * X = rescale σ (C x₀ + 2 * C z₀ * X) := by
        simp only [map_add, map_mul, map_ofNat, rescale_C_apply, rescale_X]; ring
      rw [harg, bivHermite_eq_sum_matchingCoeff, bivHermite_eq_sum_matchingCoeff, map_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      simp only [map_mul, map_pow, map_natCast, rescale_C_apply]
    rw [hres, coeff_rescale]
  have hL : coeff n (coeff L (sjShiftLacunaryUM K x)) =
      ((L.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹) • sjHermiteUmbralPoly (K * n + L) x := by
    let F : PowerSeries UmbralUV := (exp UmbralUV).subst (C x₀ * X + C z₀ * X ^ 2)
    have hid := congrArg (coeff L) (iter_deriv_exp_subst_quad_umbral x₀ z₀ (K * n))
    rw [coeff_iterate_derivative, hermitePS_umbral_eq, add_comm L (K * n), coeff_mul] at hid
    have hfac : (((L + 1).ascFactorial (K * n) : ℕ) : UmbralUV) *
        ((((K * n + L).factorial : ℂ)⁻¹) • bivHermite (K * n + L) x₀ z₀) =
        ((L.factorial : ℂ)⁻¹) • bivHermite (K * n + L) x₀ z₀ := by
      have h1 : (L.factorial : ℂ) * ((L + 1).ascFactorial (K * n) : ℂ) =
          ((K * n + L).factorial : ℂ) := by
        rw [add_comm (K * n) L]; exact_mod_cast Nat.factorial_mul_ascFactorial L (K * n)
      rw [← map_natCast (algebraMap ℂ UmbralUV), ← Algebra.smul_def, smul_smul]
      congr 1; field_simp [Nat.cast_ne_zero.mpr L.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (K * n + L).factorial_ne_zero]; linear_combination h1
    rw [hfac] at hid
    have hsum : ∑ p ∈ antidiagonal L,
        coeff p.1 F * coeff p.2 (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀)) =
        ((L.factorial : ℂ)⁻¹) • bivHermite (K * n + L) x₀ z₀ := hid.symm
    have hσL : (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (-(1 / 2 : ℂ)) *
          vVar () (-(1 / 2 : ℂ))) * σ ^ (K * n + L) =
        uVar () (((K * n + L : ℕ) : ℂ) - 1 / 2) *
          vVar () (((K * n + L : ℕ) : ℂ) - 1 / 2) := by
      simp only [σ, mul_pow, uVar_pow, vVar_pow, mul_one]
      calc (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
            (uVar () ((K * n + L : ℕ) : ℂ) * vVar () ((K * n + L : ℕ) : ℂ))
          = (uVar () (-(1 / 2 : ℂ)) * uVar () ((K * n + L : ℕ) : ℂ)) *
              (vVar () (-(1 / 2 : ℂ)) * vVar () ((K * n + L : ℕ) : ℂ)) := by ring
        _ = _ := by
          rw [uVar_mul_uVar, vVar_mul_vVar,
            show -(1 / 2 : ℂ) + ((K * n + L : ℕ) : ℂ) =
              ((K * n + L : ℕ) : ℂ) - 1 / 2 by ring]
    rw [sjShiftLacunaryUM, coeff_mul, map_sum]
    calc ∑ p ∈ antidiagonal L,
          coeff n (coeff p.1 (map C (C (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ))) *
            sjShiftExpFactorUM x)) * coeff p.2 (sjShiftHermiteFactorUM K x))
        = ∑ p ∈ antidiagonal L, ((n.factorial : ℂ)⁻¹) •
            ((uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ)) * σ ^ (K * n + L)) *
              (coeff p.1 F * coeff p.2 (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀)))) := by
          refine sum_congr rfl fun p hp ↦ ?_
          have hadd : p.1 + p.2 = L := mem_antidiagonal.mp hp
          have hx₀ : x • (1 : UmbralUV) = x₀ := rfl
          have hz₀ : (-(1 / 4 : ℂ)) • uVar () (-1) = z₀ := rfl
          rw [coeff_map, coeff_C_mul, coeff_C_mul, sjShiftHermiteFactorUM, coeff_coeff_psSwap,
            coeff_mk, PowerSeries.coeff_smul, coeff_C_mul, hF_coeff, ← Algebra.mul_smul_comm,
            ← hermitePS_umbral_eq x₀ z₀ p.1, hx₀, hz₀, hxz.2.2, huv_kn, hH_coeff]
          simp only [Algebra.mul_smul_comm]
          have hσ : σ ^ p.1 * (σ ^ (K * n) * σ ^ p.2) = σ ^ (K * n + L) := by
            rw [← hadd, ← pow_add, ← pow_add]; congr 1; omega
          congr 1; calc
            _ = (uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ)) *
                  (σ ^ p.1 * (σ ^ (K * n) * σ ^ p.2))) *
                  (coeff p.1 F * coeff p.2 (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀))) := by
                ring
            _ = _ := by rw [hσ]
      _ = ((n.factorial : ℂ)⁻¹) •
            ((uVar () (-(1 / 2 : ℂ)) * vVar () (-(1 / 2 : ℂ)) * σ ^ (K * n + L)) *
              ∑ p ∈ antidiagonal L, coeff p.1 F *
                coeff p.2 (bivHermite (K * n) (C x₀ + 2 * C z₀ * X) (C z₀))) := by
          rw [← smul_sum, ← mul_sum]
      _ = _ := by
          rw [hsum, hσL, Algebra.mul_smul_comm, smul_smul, sjHermiteUmbralPoly_def]
          dsimp only [x₀, z₀]
          rw [mul_comm (n.factorial : ℂ)⁻¹]
  constructor
  · rw [hL]; exact inUmbralDomain_smul _ (inUmbralDomain_sjHermiteUmbralPoly _ x)
  · rw [hL, map_smul, smul_eq_mul, ← eval_sjPolyMM_zero_eq_umbralEval,
      coeff_coeff_sjShiftLacunaryEGF]; ring

/-! #### Closed Forms for Even `K = 2T` and Odd `K = 2T + 1` (Theorem 2) -/

/-- Upper hypergeometric parameters in the repaired Eq. (92) (`2m - 2β - 1`). -/
def sjLacunaryEvenUpper (T β s : ℕ) : List ℂ :=
  hermiteLacunaryEvenUpper (2 * T) s ++
    (List.range T).map fun (m : ℕ) ↦
      2 * (s : ℂ) + (2 * (m : ℂ) - 2 * (β : ℂ) - 1) / ((2 * T : ℕ) : ℂ)

theorem sjLacunaryEvenUpper_def (T β s : ℕ) :
    sjLacunaryEvenUpper T β s =
      hermiteLacunaryEvenUpper (2 * T) s ++
        (List.range T).map fun (m : ℕ) ↦
          2 * (s : ℂ) + (2 * (m : ℂ) - 2 * (β : ℂ) - 1) / ((2 * T : ℕ) : ℂ) := by rfl

/-- Lower hypergeometric parameters in Eq. (92). -/
def sjLacunaryEvenLower (T β s : ℕ) : List ℂ :=
  hermiteLacunaryLower T β ++
    (List.range (2 * T)).map fun (t : ℕ) ↦ (s : ℂ) + (2 * (t : ℂ) - 1) / ((4 * T : ℕ) : ℂ)

theorem sjLacunaryEvenLower_def (T β s : ℕ) :
    sjLacunaryEvenLower T β s =
      hermiteLacunaryLower T β ++
        (List.range (2 * T)).map fun (t : ℕ) ↦
          (s : ℂ) + (2 * (t : ℂ) - 1) / ((4 * T : ℕ) : ℂ) := by rfl

/-- Repaired `(β, s)` summand power series of `𝒢_{2T,0}(λ; x)` (Eq. (92)). -/
def sjLacunaryEvenTerm (T : ℕ) (x : ℂ) (β s : ℕ) : PowerSeries ℂ :=
  if 2 * β ≤ 2 * T * s then
    C ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
        (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
        (Complex.Gamma (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) /
          Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
      (hypergeomSeries (sjLacunaryEvenUpper T β s) (sjLacunaryEvenLower T β s)).subst
        (C ((-(1 / 4 : ℂ)) ^ T) * X)
  else 0

theorem sjLacunaryEvenTerm_def (T : ℕ) (x : ℂ) (β s : ℕ) :
    sjLacunaryEvenTerm T x β s =
      if 2 * β ≤ 2 * T * s then
        C ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
            (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
            (Complex.Gamma (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
          (hypergeomSeries (sjLacunaryEvenUpper T β s) (sjLacunaryEvenLower T β s)).subst
            (C ((-(1 / 4 : ℂ)) ^ T) * X)
      else 0 := by rfl

theorem coeff_sjLacunaryEvenTerm (T : ℕ) (x : ℂ) (β s n : ℕ) :
    coeff n (sjLacunaryEvenTerm T x β s) = if 2 * β ≤ 2 * T * s ∧ s ≤ n then
        (s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
          (Complex.Gamma (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2)) *
          ((-(1 / 4 : ℂ)) ^ T) ^ (n - s) *
          hypergeomCoeff (sjLacunaryEvenUpper T β s) (sjLacunaryEvenLower T β s) (n - s)
      else 0 := by
  by_cases hle : 2 * β ≤ 2 * T * s
  · rw [sjLacunaryEvenTerm, ite_eq_left hle,
      show C ((-(1 / 4 : ℂ)) ^ T) * X = C ((-(1 / 4 : ℂ)) ^ T) * X ^ 1 by rw [pow_one],
      coeff_C_mul_X_pow_mul_subst _ _ _ one_ne_zero]
    simp only [one_dvd, and_true, Nat.div_one, coeff_hypergeomSeries, hle, true_and]
  · rw [sjLacunaryEvenTerm, ite_eq_right hle, map_zero, ite_eq_right fun h ↦ hle h.1]

/-- Literal paper upper parameters at L1073 (`2m - β - 1` instead of `2m - 2β - 1`). -/
def sjLacunaryEvenUpperPaper (T β s : ℕ) : List ℂ :=
  hermiteLacunaryEvenUpper (2 * T) s ++
    (List.range T).map fun (m : ℕ) ↦ 2 * (s : ℂ) + (2 * (m : ℂ) - (β : ℂ) - 1) / ((2 * T : ℕ) : ℂ)

/-- Formalization Note 6 witness (Theorem 2, Eq. (92)): at `K = 4 (T = 2)`, `x = 1`, and `λ^2`,
using `2m - β - 1` makes the full literal sum evaluate to `-2/33` (`-26/429`) whereas the true
`λ^2`-coefficient of `𝒢_{4,0}(λ; 1)` is `0 = \tilde{P}_8^{(-1,-1)}(1)/2` (with the single
`(β = 1, s = 1)` `x^2 λ^2` summand evaluating to `-32/143` instead of `-70/429`). -/
theorem sjLacunaryEGF_even_paper_counterexample :
    coeff 2 (∑ β ∈ range 2, ∑' s : ℕ,
      C ((s.factorial : ℂ)⁻¹ * (1 : ℂ) ^ (4 * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff (4 * s) β : ℂ) *
          (Complex.Gamma (((4 * s : ℕ) : ℂ) - (β : ℂ) - 1 / 2) /
            Complex.Gamma (((4 * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
        (hypergeomSeries (sjLacunaryEvenUpperPaper 2 β s) (sjLacunaryEvenLower 2 β s)).subst
          (C ((-(1 / 4 : ℂ)) ^ 2) * X)) ≠ coeff 2 (sjLacunaryEGF 4 0 1) := by
  let term : ℕ → ℕ → PowerSeries ℂ := fun β s ↦
    C ((s.factorial : ℂ)⁻¹ * (1 : ℂ) ^ (4 * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
        (hermiteMatchingCoeff (4 * s) β : ℂ) *
        (Complex.Gamma (((4 * s : ℕ) : ℂ) - (β : ℂ) - 1 / 2) /
          Complex.Gamma (((4 * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
      (hypergeomSeries (sjLacunaryEvenUpperPaper 2 β s) (sjLacunaryEvenLower 2 β s)).subst
        (C ((-(1 / 4 : ℂ)) ^ 2) * X)
  have hc_lhs : coeff 2 (∑ β ∈ range 2, ∑' s : ℕ, term β s) =
      ∑ β ∈ range 2, ∑ s ∈ range 3,
        (s.factorial : ℂ)⁻¹ * (-(1 / 4 : ℂ)) ^ β * (hermiteMatchingCoeff (4 * s) β : ℂ) *
          (Complex.Gamma (((4 * s : ℕ) : ℂ) - (β : ℂ) - 1 / 2) /
            Complex.Gamma (((4 * s : ℕ) : ℂ) - 1 / 2)) *
          ((-(1 / 4 : ℂ)) ^ 2) ^ (2 - s) *
          hypergeomCoeff (sjLacunaryEvenUpperPaper 2 β s) (sjLacunaryEvenLower 2 β s) (2 - s) := by
    rw [map_sum]; refine sum_congr rfl fun β _ ↦ ?_
    rw [tsum_coeff_of_vanish (f := term β) (fun s m hm ↦ by
      dsimp only [term]
      rw [show C ((-(1 / 4 : ℂ)) ^ 2) * X = C ((-(1 / 4 : ℂ)) ^ 2) * X ^ 1 by rw [pow_one],
        coeff_C_mul_X_pow_mul_subst _ _ _ one_ne_zero]
      exact ite_eq_right fun h ↦ by omega)]
    refine sum_congr rfl fun s hs ↦ ?_; rw [mem_range] at hs
    dsimp only [term]
    rw [one_pow, mul_one,
      show C ((-(1 / 4 : ℂ)) ^ 2) * X = C ((-(1 / 4 : ℂ)) ^ 2) * X ^ 1 by rw [pow_one],
      coeff_C_mul_X_pow_mul_subst _ _ _ one_ne_zero]
    simp [show s ≤ 2 by omega]
  have hGamma : ∀ m k : ℕ, Complex.Gamma (((m : ℕ) : ℂ) - 1 / 2) /
      Complex.Gamma (((m + k : ℕ) : ℂ) - 1 / 2) =
      ((ascPochhammer ℂ k).eval ((m : ℂ) - 1 / 2))⁻¹ := fun m k ↦ by
    have h := ascPochhammer_eval_eq_Gamma_div (isNotNonposInt_sub_half (m : ℤ)) k
    norm_cast at h
    rw [h, inv_div,
      show (m : ℂ) - 1 / 2 + (k : ℂ) = ((m + k : ℕ) : ℂ) - 1 / 2 by push_cast; ring]
  have hdiv_neg_half :
      Complex.Gamma (-(1 / 2 : ℂ)) / Complex.Gamma (-(1 / 2 : ℂ)) = 1 :=
    div_self (isNotNonposInt_Gamma_ne_zero (by simpa using isNotNonposInt_sub_half 0))
  have hdiv_7_2 : Complex.Gamma (7 / 2 : ℂ) / Complex.Gamma (7 / 2 : ℂ) = 1 :=
    div_self (isNotNonposInt_Gamma_ne_zero (by
      rw [show (7 / 2 : ℂ) = ((4 : ℤ) : ℂ) - 1 / 2 by norm_num]
      exact isNotNonposInt_sub_half 4))
  have hdiv_15_2 : Complex.Gamma (15 / 2 : ℂ) / Complex.Gamma (15 / 2 : ℂ) = 1 :=
    div_self (isNotNonposInt_Gamma_ne_zero (by
      rw [show (15 / 2 : ℂ) = ((8 : ℤ) : ℂ) - 1 / 2 by norm_num]
      exact isNotNonposInt_sub_half 8))
  have hdiv_5_7 : Complex.Gamma (5 / 2 : ℂ) / Complex.Gamma (7 / 2 : ℂ) = 2 / 5 := by
    have h := hGamma 3 1
    rw [ascPochhammer_one, show ((3 : ℕ) : ℂ) - 1 / 2 = 5 / 2 by norm_num,
      show ((3 + 1 : ℕ) : ℂ) - 1 / 2 = 7 / 2 by norm_num] at h
    exact h.trans (by norm_num)
  have hdiv_13_15 : Complex.Gamma (13 / 2 : ℂ) / Complex.Gamma (15 / 2 : ℂ) = 2 / 13 := by
    have h := hGamma 7 1
    rw [ascPochhammer_one, show ((7 : ℕ) : ℂ) - 1 / 2 = 13 / 2 by norm_num,
      show ((7 + 1 : ℕ) : ℂ) - 1 / 2 = 15 / 2 by norm_num] at h
    exact h.trans (by norm_num)
  have hdiv_11_15 :
      Complex.Gamma (11 / 2 : ℂ) / Complex.Gamma (15 / 2 : ℂ) = 4 / (11 * 13) := by
    have h := hGamma 6 2
    rw [ascPochhammer_succ_eval, ascPochhammer_one,
      show ((6 : ℕ) : ℂ) - 1 / 2 = 11 / 2 by norm_num,
      show ((6 + 2 : ℕ) : ℂ) - 1 / 2 = 15 / 2 by norm_num] at h
    exact h.trans (by norm_num)
  have hdiv_9_15 :
      Complex.Gamma (9 / 2 : ℂ) / Complex.Gamma (15 / 2 : ℂ) = 8 / (9 * 11 * 13) := by
    have h := hGamma 5 3
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one,
      show ((5 : ℕ) : ℂ) - 1 / 2 = 9 / 2 by norm_num,
      show ((5 + 3 : ℕ) : ℂ) - 1 / 2 = 15 / 2 by norm_num] at h
    exact h.trans (by norm_num)
  have hdiv_7_15 :
      Complex.Gamma (7 / 2 : ℂ) / Complex.Gamma (15 / 2 : ℂ) = 16 / (7 * 9 * 11 * 13) := by
    have h := hGamma 4 4
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_one, show ((4 : ℕ) : ℂ) - 1 / 2 = 7 / 2 by norm_num,
      show ((4 + 4 : ℕ) : ℂ) - 1 / 2 = 15 / 2 by norm_num] at h
    exact h.trans (by norm_num)
  have hEL0 : hermiteLacunaryEvenUpper 4 0 = [1 / 4, 1 / 2, 3 / 4] := by
    rw [hermiteLacunaryEvenUpper_def]; norm_num [List.range_succ]
  have hEL1 : hermiteLacunaryEvenUpper 4 1 = [5 / 4, 3 / 2, 7 / 4] := by
    rw [hermiteLacunaryEvenUpper_def]; norm_num [List.range_succ]
  have hLL0 : hermiteLacunaryLower 2 0 = [1 / 2] := by
    rw [hermiteLacunaryLower_def]; norm_num [List.range_succ]
  have hLL1 : hermiteLacunaryLower 2 1 = [3 / 2] := by
    rw [hermiteLacunaryLower_def]; norm_num [List.range_succ]
  change coeff 2 (∑ β ∈ range 2, ∑' s : ℕ, term β s) ≠ _
  rw [hc_lhs, coeff_sjLacunaryEGF, show 4 * 2 + 0 = 8 by norm_num, sjPolyMM_zero_eq_sum_Gamma 8]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_ofNat,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, mul_zero,
    sjLacunaryEvenUpperPaper, sjLacunaryEvenLower, hEL0, hEL1, hLL0, hLL1,
    hypergeomCoeff_def, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
    List.nil_append, List.cons_append, ascPochhammer_zero, ascPochhammer_one,
    ascPochhammer_succ_eval, Polynomial.eval_one, Polynomial.eval_X]
  norm_num [Nat.factorial]
  rw [hermiteMatchingCoeff_of_le (by omega), hermiteMatchingCoeff_of_le (by omega),
    hermiteMatchingCoeff_of_le (by omega), hermiteMatchingCoeff_of_le (by omega),
    hermiteMatchingCoeff_of_le (by omega), hermiteMatchingCoeff_of_le (by omega),
    hermiteMatchingCoeff_of_le (by omega), hermiteMatchingCoeff_of_le (by omega),
    hdiv_neg_half, hdiv_7_2, hdiv_15_2, hdiv_5_7, hdiv_13_15, hdiv_11_15, hdiv_9_15, hdiv_7_15]
  norm_num [Nat.factorial]

private lemma coeff_bivHermitePolyZ_eq (N : ℕ) (x : ℂ) (m : ℕ) :
    (bivHermitePolyZ N x).coeff m =
      (hermiteMatchingCoeff N m : ℂ) * x ^ (N - 2 * m) := by
  have heq : bivHermitePolyZ N x = ∑ k ∈ range (N / 2 + 1),
      Polynomial.C ((hermiteMatchingCoeff N k : ℂ) * x ^ (N - 2 * k)) * Polynomial.X ^ k :=
    Polynomial.funext fun z ↦ by
      rw [bivHermitePolyZ_eval, bivHermite_eq_sum_matchingCoeff, ← Polynomial.coe_evalRingHom,
        map_sum]
      exact sum_congr rfl fun _ _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
  rw [heq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ N / 2
  · rw [sum_eq_single m (fun _ _ hne ↦ ite_eq_right hne.symm)
      (fun hn ↦ (hn (mem_range.mpr (by omega))).elim), ite_eq_left rfl]
  · rw [sum_eq_zero fun k hk ↦ by rw [mem_range] at hk; exact ite_eq_right (by omega),
      hermiteMatchingCoeff_of_gt (by omega), Nat.cast_zero, zero_mul]

private lemma hermite_even_term_coeff_eq {T : ℕ} (hT : 1 ≤ T) (x : ℂ) {n β s : ℕ}
    (hβ : β < T) (hs : s ≤ n) :
    (s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
        ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s) *
        hypergeomCoeff (hermiteLacunaryEvenUpper (2 * T) s) (hermiteLacunaryLower T β) (n - s) =
      (n.factorial : ℂ)⁻¹ * (hermiteMatchingCoeff (2 * T * n) (β + T * (n - s)) : ℂ) *
        x ^ (2 * T * n - 2 * (β + T * (n - s))) := by
  let P_lhs : Polynomial ℂ := Polynomial.C ((n.factorial : ℂ)⁻¹) * bivHermitePolyZ (2 * T * n) x
  let P_rhs : Polynomial ℂ := ∑ β' ∈ range T, ∑ s' ∈ range (n + 1),
    Polynomial.C ((s'.factorial : ℂ)⁻¹ * x ^ (2 * T * s' - 2 * β') *
      (hermiteMatchingCoeff (2 * T * s') β' : ℂ) * ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s') *
      hypergeomCoeff (hermiteLacunaryEvenUpper (2 * T) s') (hermiteLacunaryLower T β') (n - s')) *
      Polynomial.X ^ (β' + T * (n - s'))
  have hpoly : P_rhs = P_lhs := Polynomial.funext fun z ↦ by
    have hev := (coeff_hermiteLacunaryEGF_even hT x z n).symm
    rw [coeff_hermiteLacunaryEGF, add_zero, div_eq_inv_mul, ← bivHermitePolyZ_eval] at hev
    dsimp only [P_lhs, P_rhs]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    conv_lhs => rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom z) _ _]
    refine (sum_congr rfl fun β' _ ↦ ?_).trans hev
    rw [map_sum (Polynomial.evalRingHom z) _ _]
    refine sum_congr rfl fun s' hs' ↦ ?_
    rw [mem_range] at hs'
    rw [Polynomial.coe_evalRingHom, coeff_hermiteLacunaryEvenTerm,
      ite_eq_left (by omega : s' ≤ n)]
    have hzpow : z ^ (β' + T * (n - s')) = z ^ β' * (z ^ T) ^ (n - s') := by
      rw [pow_add, pow_mul]
    have hbase : ((2 * z * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s') =
        (z ^ T) ^ (n - s') * ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s') := by
      rw [← mul_pow]; congr 1; ring
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hzpow, hbase]
    ring
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (β + T * (n - s))) hpoly
  have hinj : ∀ β' ∈ range T, ∀ s' ∈ range (n + 1),
      β' + T * (n - s') = β + T * (n - s) → β' = β ∧ s' = s := by
    intro β' hβ' s' hs' heq
    rw [mem_range] at hβ' hs'
    have hq : T * (n - s') + β' = T * (n - s) + β := by omega
    have hmod := congrArg (· % T) hq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ', Nat.mod_eq_of_lt hβ] at hmod
    subst hmod
    have hdiv : n - s' = n - s := Nat.mul_left_cancel hT (by omega)
    exact ⟨rfl, by omega⟩
  dsimp only [P_rhs, P_lhs] at hc
  rw [Polynomial.finsetSum_coeff, sum_eq_single β] at hc
  · rw [Polynomial.finsetSum_coeff, sum_eq_single s] at hc
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C_mul,
        coeff_bivHermitePolyZ_eq] at hc
      simpa [mul_assoc] using hc
    · intro s' hs' hne
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right fun heq ↦ hne (hinj β (mem_range.mpr hβ) s' hs' heq.symm).2
    · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_of_le hs))).elim
  · intro β' hβ' hne
    rw [Polynomial.finsetSum_coeff]
    exact sum_eq_zero fun s' hs' ↦ by
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right fun heq ↦ hne (hinj β' hβ' s' hs' heq.symm).1
  · intro hn; exact (hn (mem_range.mpr hβ)).elim

private lemma coeff_sjLacunaryEvenTerm_eq {T : ℕ} (hT : 1 ≤ T) (x : ℂ) {n β s : ℕ}
    (hβ : β < T) (hs : s ≤ n) :
    coeff n (sjLacunaryEvenTerm T x β s) = if 2 * β ≤ 2 * T * s then
        (n.factorial : ℂ)⁻¹ *
          (hermiteMatchingCoeff (2 * T * n) (β + T * (n - s)) : ℂ) *
          x ^ (2 * T * n - 2 * (β + T * (n - s))) *
          (-(1 / 4 : ℂ)) ^ (β + T * (n - s)) *
          (Complex.Gamma (((2 * T * n - (β + T * (n - s)) : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma (((2 * T * n : ℕ) : ℂ) - 1 / 2))
      else 0 := by
  by_cases hle : 2 * β ≤ 2 * T * s
  · rw [coeff_sjLacunaryEvenTerm, ite_eq_left ⟨hle, hs⟩, ite_eq_left hle]
    have hupper : sjLacunaryEvenUpper T β s =
        pplUpper (hermiteLacunaryEvenUpper (2 * T) s)
          (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) T := by
      rw [sjLacunaryEvenUpper, pplUpper]; congr 1
      refine List.map_congr_left fun m _ ↦ ?_
      have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : β ≤ 2 * T * s)]
      push_cast; field_simp [hTc]; ring
    have hlower : sjLacunaryEvenLower T β s =
        pplLower (hermiteLacunaryLower T β) (((2 * T * s : ℕ) : ℂ) - 1 / 2) (2 * T) := by
      rw [sjLacunaryEvenLower, pplLower]; congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hTc]; ring
    have hα : IsNotNonposInt (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) :=
      isNotNonposInt_sub_half _
    have hβ' : IsNotNonposInt (((2 * T * s : ℕ) : ℂ) - 1 / 2) :=
      isNotNonposInt_sub_half _
    have hppl := hypergeomCoeff_ppl (hermiteLacunaryEvenUpper (2 * T) s)
      (hermiteLacunaryLower T β) hα hβ' hT (by omega : 1 ≤ 2 * T) (n - s)
    rw [← hupper, ← hlower] at hppl
    have hadd1 : (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) + (((n - s) * T : ℕ) : ℂ) =
        ((2 * T * n - (β + T * (n - s)) : ℕ) : ℂ) - 1 / 2 := by
      have hle1 : β ≤ 2 * T * s := by omega
      have hsub : (n - s) + s = n := Nat.sub_add_cancel hs
      have hle2 : β + T * (n - s) ≤ 2 * T * n := by nlinarith
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]; push_cast; rw [Nat.cast_sub hs]; ring
    have hadd2 : (((2 * T * s : ℕ) : ℂ) - 1 / 2) + (((n - s) * (2 * T) : ℕ) : ℂ) =
        ((2 * T * n : ℕ) : ℂ) - 1 / 2 := by
      push_cast; rw [Nat.cast_sub hs]; ring
    rw [hadd1, hadd2] at hppl
    have hpow1 : (-(1 / 4 : ℂ)) ^ T * (2 * ((2 * T : ℕ) : ℂ)) ^ T = (-(T : ℂ)) ^ T := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hpow2 : (-(1 / 4 : ℂ)) ^ T =
        (-(T : ℂ)) ^ T * ((T : ℂ) ^ T / ((2 * T : ℕ) : ℂ) ^ (2 * T)) := by
      have h2Tc : ((2 * T : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ h2Tc), ← mul_pow,
        show ((2 * T : ℕ) : ℂ) ^ (2 * T) = (((2 * T : ℕ) : ℂ) ^ 2) ^ T by rw [← pow_mul],
        ← mul_pow]
      congr 1; push_cast; ring
    have hherm := hermite_even_term_coeff_eq hT x hβ hs
    have hpow_lhs : ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s) * (-(1 / 4 : ℂ)) ^ (β + T * (n - s)) =
        (-(1 / 4 : ℂ)) ^ β * (-(T : ℂ)) ^ (T * (n - s)) := by
      rw [pow_add, pow_mul, pow_mul, ← hpow1]; ring
    have hpow_rhs : ((-(1 / 4 : ℂ)) ^ T) ^ (n - s) =
        (-(T : ℂ)) ^ (T * (n - s)) *
          ((T : ℂ) ^ T / ((2 * T : ℕ) : ℂ) ^ (2 * T)) ^ (n - s) := by
      rw [pow_mul, ← mul_pow]; congr 1
    calc (s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
          (Complex.Gamma (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2)) *
          ((-(1 / 4 : ℂ)) ^ T) ^ (n - s) *
          hypergeomCoeff (sjLacunaryEvenUpper T β s) (sjLacunaryEvenLower T β s) (n - s)
        = ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) *
            (hermiteMatchingCoeff (2 * T * s) β : ℂ)) * (-(1 / 4 : ℂ)) ^ β *
            (-(T : ℂ)) ^ (T * (n - s)) *
            ((Complex.Gamma (((2 * T * s - β : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2)) *
              hypergeomCoeff (sjLacunaryEvenUpper T β s) (sjLacunaryEvenLower T β s) (n - s) *
              ((T : ℂ) ^ T / ((2 * T : ℕ) : ℂ) ^ (2 * T)) ^ (n - s)) := by
          rw [hpow_rhs]; ring
      _ = ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) *
            (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
            ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s) *
            hypergeomCoeff (hermiteLacunaryEvenUpper (2 * T) s) (hermiteLacunaryLower T β)
              (n - s)) *
            (-(1 / 4 : ℂ)) ^ (β + T * (n - s)) *
            (Complex.Gamma (((2 * T * n - (β + T * (n - s)) : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((2 * T * n : ℕ) : ℂ) - 1 / 2)) := by
          rw [← hppl]
          have hm : (-(1 / 4 : ℂ)) ^ β * (-(T : ℂ)) ^ (T * (n - s)) =
              ((2 * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s) * (-(1 / 4 : ℂ)) ^ (β + T * (n - s)) :=
            hpow_lhs.symm
          linear_combination ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) *
            (hermiteMatchingCoeff (2 * T * s) β : ℂ) *
            hypergeomCoeff (hermiteLacunaryEvenUpper (2 * T) s) (hermiteLacunaryLower T β)
              (n - s) *
            (Complex.Gamma (((2 * T * n - (β + T * (n - s)) : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((2 * T * n : ℕ) : ℂ) - 1 / 2))) * hm
      _ = _ := by rw [hherm]
  · rw [coeff_sjLacunaryEvenTerm, ite_eq_right (fun h ↦ hle h.1), ite_eq_right hle]

/-- Coefficient-level form of the repaired Eq. (92) (Theorem 2) for
`K = 2T`, `T ≥ 1`. -/
theorem coeff_sjLacunaryEGF_even {T : ℕ} (hT : 1 ≤ T) (x : ℂ) (n : ℕ) :
    coeff n (sjLacunaryEGF (2 * T) 0 x) =
      ∑ β ∈ range T, ∑ s ∈ range (n + 1), coeff n (sjLacunaryEvenTerm T x β s) := by
  have hhalf : (2 * T * n) / 2 = T * n := by
    rw [show 2 * T * n = 2 * (T * n) by ring, Nat.mul_div_right _ two_pos]
  rw [coeff_sjLacunaryEGF, add_zero, sjPolyMM_zero_eq_sum_Gamma, ← Polynomial.coe_evalRingHom,
    map_sum, div_eq_inv_mul, mul_sum, hhalf, ← sum_product']
  rw [← sum_subset (filter_subset (fun q : ℕ × ℕ ↦ 2 * q.1 ≤ 2 * T * q.2)
      ((range T) ×ˢ (range (n + 1)))) (fun q hq hnot ↦ by
        simp only [mem_filter, hq, true_and] at hnot
        rw [coeff_sjLacunaryEvenTerm, ite_eq_right (fun h ↦ hnot h.1)])]
  refine sum_nbij' (fun k ↦ (k % T, n - k / T)) (fun q ↦ q.1 + T * (n - q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk
    have hkn : k / T ≤ n := Nat.div_le_of_le_mul (by linarith)
    have hsub : k / T + (n - k / T) = n := Nat.add_sub_of_le hkn
    have hmod := Nat.div_add_mod k T
    have h2 : 2 * (k % T) ≤ 2 * T * (n - k / T) := by nlinarith
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt k (by omega)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n _))⟩, h2⟩
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    have hsub : q.2 + (n - q.2) = n := Nat.add_sub_of_le (by omega)
    rw [mem_range]; nlinarith
  · intro k hk; rw [mem_range] at hk
    have hkn : k / T ≤ n := Nat.div_le_of_le_mul (by linarith)
    rw [Nat.sub_sub_self hkn, add_comm, Nat.div_add_mod]
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    ext
    · rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.1.1]
    · rw [add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq.1.1, add_zero]; omega
  · intro k hk; rw [mem_range] at hk
    have hkn : k / T ≤ n := Nat.div_le_of_le_mul (by linarith)
    have hsub : k / T + (n - k / T) = n := Nat.add_sub_of_le hkn
    have hmod := Nat.div_add_mod k T
    have h2 : 2 * (k % T) ≤ 2 * T * (n - k / T) := by nlinarith
    have heq : k % T + T * (n - (n - k / T)) = k := by
      rw [Nat.sub_sub_self hkn, add_comm, Nat.div_add_mod]
    rw [coeff_sjLacunaryEvenTerm_eq hT x (Nat.mod_lt k (by omega)) (Nat.sub_le n _),
      ite_eq_left h2, heq]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Formal power series form of the repaired Eq. (92) (Theorem 2) for
`K = 2T`, `T ≥ 1`. -/
theorem sjLacunaryEGF_even {T : ℕ} (hT : 1 ≤ T) (x : ℂ) :
    sjLacunaryEGF (2 * T) 0 x = ∑ β ∈ range T, ∑' s : ℕ, sjLacunaryEvenTerm T x β s := by
  ext n; rw [coeff_sjLacunaryEGF_even hT, map_sum]
  exact sum_congr rfl fun β _ ↦ (tsum_coeff_of_vanish (f := sjLacunaryEvenTerm T x β)
    (fun s m hm ↦ by rw [coeff_sjLacunaryEvenTerm, ite_eq_right fun h ↦ by omega]) n).symm

/-- Upper hypergeometric parameters in Eq. (93) (`K = 2T + 1`). -/
def sjLacunaryOddUpper (T β s : ℕ) : List ℂ :=
  hermiteLacunaryOddUpper (2 * T + 1) s ++
    (List.range (2 * T + 1)).map fun (m : ℕ) ↦
      (s : ℂ) + (2 * (m : ℂ) - 2 * (β : ℂ) - 1) / (2 * ((2 * T + 1 : ℕ) : ℂ))

theorem sjLacunaryOddUpper_def (T β s : ℕ) :
    sjLacunaryOddUpper T β s =
      hermiteLacunaryOddUpper (2 * T + 1) s ++
        (List.range (2 * T + 1)).map fun (m : ℕ) ↦
          (s : ℂ) + (2 * (m : ℂ) - 2 * (β : ℂ) - 1) / (2 * ((2 * T + 1 : ℕ) : ℂ)) := by rfl

/-- Lower hypergeometric parameters in Eq. (93) (`K = 2T + 1`). -/
def sjLacunaryOddLower (T β s : ℕ) : List ℂ :=
  hermiteLacunaryLower (2 * T + 1) β ++
    (List.range (2 * (2 * T + 1))).map fun (t : ℕ) ↦
      (s : ℂ) / 2 + (2 * (t : ℂ) - 1) / (4 * ((2 * T + 1 : ℕ) : ℂ))

theorem sjLacunaryOddLower_def (T β s : ℕ) :
    sjLacunaryOddLower T β s =
      hermiteLacunaryLower (2 * T + 1) β ++
        (List.range (2 * (2 * T + 1))).map fun (t : ℕ) ↦
          (s : ℂ) / 2 + (2 * (t : ℂ) - 1) / (4 * ((2 * T + 1 : ℕ) : ℂ)) := by rfl

/-- Repaired `(β, s)` summand power series of `𝒢_{2T+1,0}(λ; x)` (Eq. (93)). -/
def sjLacunaryOddTerm (T : ℕ) (x : ℂ) (β s : ℕ) : PowerSeries ℂ :=
  if 2 * β ≤ (2 * T + 1) * s then
    C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
        (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
        (Complex.Gamma ((((2 * T + 1) * s - β : ℕ) : ℂ) - 1 / 2) /
          Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
      (hypergeomSeries (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s)).subst
        (C (-(1 / (4 : ℂ) ^ (2 * T + 2))) * X ^ 2)
  else 0

theorem sjLacunaryOddTerm_def (T : ℕ) (x : ℂ) (β s : ℕ) :
    sjLacunaryOddTerm T x β s =
      if 2 * β ≤ (2 * T + 1) * s then
        C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
            (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
            (Complex.Gamma ((((2 * T + 1) * s - β : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
          (hypergeomSeries (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s)).subst
            (C (-(1 / (4 : ℂ) ^ (2 * T + 2))) * X ^ 2)
      else 0 := by rfl

theorem coeff_sjLacunaryOddTerm (T : ℕ) (x : ℂ) (β s n : ℕ) :
    coeff n (sjLacunaryOddTerm T x β s) = if 2 * β ≤ (2 * T + 1) * s ∧ s ≤ n ∧ 2 ∣ (n - s) then
        (s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
          (Complex.Gamma ((((2 * T + 1) * s - β : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2)) *
          (-(1 / (4 : ℂ) ^ (2 * T + 2))) ^ ((n - s) / 2) *
          hypergeomCoeff (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s) ((n - s) / 2)
      else 0 := by
  by_cases hle : 2 * β ≤ (2 * T + 1) * s
  · rw [sjLacunaryOddTerm, ite_eq_left hle, coeff_C_mul_X_pow_mul_subst _ _ _ two_ne_zero]
    simp only [coeff_hypergeomSeries, hle, true_and]
  · rw [sjLacunaryOddTerm, ite_eq_right hle, map_zero, ite_eq_right fun h ↦ hle h.1]

/-- Formalization Note 7 witness (Theorem 2, Eq. (93)): starting the sum at `β = 1`, not `0`,
omits the leading `β = 0` term for every `T : ℕ`, giving constant term `0 ≠ 1` at `λ^0`. -/
theorem sjLacunaryEGF_odd_paper_counterexample (T : ℕ) (x : ℂ) :
    coeff 0 (∑ β ∈ Ico 1 (2 * T + 1), ∑' s : ℕ,
      C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
          (Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - (β : ℂ) - 1 / 2) /
            Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
        (hypergeomSeries (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s)).subst
          (C (-(1 / (4 : ℂ) ^ (2 * T + 2))) * X ^ 2)) ≠
      coeff 0 (sjLacunaryEGF (2 * T + 1) 0 x) := by
  let term : ℕ → ℕ → PowerSeries ℂ := fun β s ↦
    C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
        (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
        (Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - (β : ℂ) - 1 / 2) /
          Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2))) * X ^ s *
      (hypergeomSeries (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s)).subst
        (C (-(1 / (4 : ℂ) ^ (2 * T + 2))) * X ^ 2)
  have hlhs : coeff 0 (∑ β ∈ Ico 1 (2 * T + 1), ∑' s : ℕ, term β s) = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun β hβ ↦ ?_
    rw [mem_Ico] at hβ
    rw [tsum_coeff_of_vanish (f := term β) (fun s m hm ↦ by
      dsimp only [term]
      rw [coeff_C_mul_X_pow_mul_subst _ _ _ two_ne_zero]
      exact ite_eq_right fun h ↦ by omega)]
    rw [sum_range_one]
    dsimp only [term]
    rw [coeff_C_mul_X_pow_mul_subst _ _ _ two_ne_zero, ite_eq_left ⟨le_rfl, dvd_zero 2⟩,
      mul_zero, hermiteMatchingCoeff_of_gt (by omega)]
    simp
  change coeff 0 (∑ β ∈ Ico 1 (2 * T + 1), ∑' s : ℕ, term β s) ≠ _
  rw [hlhs, coeff_sjLacunaryEGF]
  simp

private lemma hermite_odd_term_coeff_eq (T : ℕ) (x : ℂ) {n β s : ℕ}
    (hβ : β < 2 * T + 1) (hs : s ≤ n) (hd : 2 ∣ (n - s)) :
    (s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) *
        (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
        (((4 * ((2 * T + 1 : ℕ) : ℂ)) ^ (2 * T + 1) / 4) ^ ((n - s) / 2)) *
        hypergeomCoeff (hermiteLacunaryOddUpper (2 * T + 1) s)
          (hermiteLacunaryLower (2 * T + 1) β) ((n - s) / 2) =
      (n.factorial : ℂ)⁻¹ *
        (hermiteMatchingCoeff ((2 * T + 1) * n) (β + (2 * T + 1) * ((n - s) / 2)) : ℂ) *
        x ^ ((2 * T + 1) * n - 2 * (β + (2 * T + 1) * ((n - s) / 2))) := by
  let K := 2 * T + 1
  have hK : K = 2 * T + 1 := rfl
  let P_lhs : Polynomial ℂ := Polynomial.C ((n.factorial : ℂ)⁻¹) * bivHermitePolyZ (K * n) x
  let P_rhs : Polynomial ℂ := ∑ β' ∈ range K, ∑ s' ∈ range (n + 1),
    if 2 ∣ (n - s') then
      Polynomial.C ((s'.factorial : ℂ)⁻¹ * x ^ (K * s' - 2 * β') *
        (hermiteMatchingCoeff (K * s') β' : ℂ) *
        (((4 * (K : ℂ)) ^ K / 4) ^ ((n - s') / 2)) *
        hypergeomCoeff (hermiteLacunaryOddUpper K s') (hermiteLacunaryLower K β')
          ((n - s') / 2)) *
        Polynomial.X ^ (β' + K * ((n - s') / 2))
    else 0
  have hpoly : P_rhs = P_lhs := Polynomial.funext fun z ↦ by
    have hev := (coeff_hermiteLacunaryEGF_odd T x z n).symm
    rw [coeff_hermiteLacunaryEGF, add_zero, div_eq_inv_mul, ← bivHermitePolyZ_eval] at hev
    dsimp only [P_lhs, P_rhs, K]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    conv_lhs => rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom z) _ _]
    refine (sum_congr rfl fun β' _ ↦ ?_).trans hev
    rw [map_sum (Polynomial.evalRingHom z) _ _]
    refine sum_congr rfl fun s' hs' ↦ ?_
    rw [mem_range] at hs'
    rw [Polynomial.coe_evalRingHom, coeff_hermiteLacunaryOddTerm]
    by_cases h2 : 2 ∣ (n - s')
    · rw [ite_eq_left h2, ite_eq_left ⟨Nat.lt_succ_iff.mp hs', h2⟩]
      have hzpow : z ^ (β' + (2 * T + 1) * ((n - s') / 2)) =
          z ^ β' * (z ^ (2 * T + 1)) ^ ((n - s') / 2) := by rw [pow_add, pow_mul]
      have hbase : ((4 * z * ((2 * T + 1 : ℕ) : ℂ)) ^ (2 * T + 1) / 4) ^ ((n - s') / 2) =
          (z ^ (2 * T + 1)) ^ ((n - s') / 2) *
            ((4 * ((2 * T + 1 : ℕ) : ℂ)) ^ (2 * T + 1) / 4) ^ ((n - s') / 2) := by
        rw [← mul_pow]; congr 1; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hzpow, hbase]
      ring
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), Polynomial.eval_zero]
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (β + K * ((n - s) / 2))) hpoly
  have hinj : ∀ β' ∈ range K, ∀ s' ∈ range (n + 1), 2 ∣ (n - s') →
      β' + K * ((n - s') / 2) = β + K * ((n - s) / 2) → β' = β ∧ s' = s := by
    intro β' hβ' s' hs' h2' heq
    rw [mem_range] at hβ' hs'
    have hq : K * ((n - s') / 2) + β' = K * ((n - s) / 2) + β := by omega
    have hmod := congrArg (· % K) hq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ', Nat.mod_eq_of_lt hβ] at hmod
    subst hmod
    have hdiv : (n - s') / 2 = (n - s) / 2 := by
      have : K * ((n - s') / 2) = K * ((n - s) / 2) := by omega
      exact Nat.mul_left_cancel (by omega : 0 < K) this
    obtain ⟨r', hr'⟩ := h2'; obtain ⟨r, hr⟩ := hd
    rw [hr', Nat.mul_div_right _ two_pos, hr, Nat.mul_div_right _ two_pos] at hdiv
    subst hdiv; exact ⟨rfl, by omega⟩
  dsimp only [P_rhs, P_lhs] at hc
  rw [Polynomial.finsetSum_coeff, sum_eq_single β] at hc
  · rw [Polynomial.finsetSum_coeff, sum_eq_single s] at hc
    · rw [ite_eq_left hd, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C_mul,
        coeff_bivHermitePolyZ_eq] at hc
      simpa [mul_assoc, K] using hc
    · intro s' hs' hne
      by_cases h2' : 2 ∣ (n - s')
      · rw [ite_eq_left h2', Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right fun heq ↦ hne (hinj β (mem_range.mpr hβ) s' hs' h2' heq.symm).2
      · rw [ite_eq_right h2', Polynomial.coeff_zero]
    · intro hn; exact (hn (mem_range.mpr (Nat.lt_succ_of_le hs))).elim
  · intro β' hβ' hne
    rw [Polynomial.finsetSum_coeff]
    exact sum_eq_zero fun s' hs' ↦ by
      by_cases h2' : 2 ∣ (n - s')
      · rw [ite_eq_left h2', Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right fun heq ↦ hne (hinj β' hβ' s' hs' h2' heq.symm).1
      · rw [ite_eq_right h2', Polynomial.coeff_zero]
  · intro hn; exact (hn (mem_range.mpr hβ)).elim

private lemma coeff_sjLacunaryOddTerm_eq (T : ℕ) (x : ℂ) {n β s : ℕ}
    (hβ : β < 2 * T + 1) (hs : s ≤ n) (hd : 2 ∣ (n - s)) :
    coeff n (sjLacunaryOddTerm T x β s) = if 2 * β ≤ (2 * T + 1) * s then
        (n.factorial : ℂ)⁻¹ *
          (hermiteMatchingCoeff ((2 * T + 1) * n) (β + (2 * T + 1) * ((n - s) / 2)) : ℂ) *
          x ^ ((2 * T + 1) * n - 2 * (β + (2 * T + 1) * ((n - s) / 2))) *
          (-(1 / 4 : ℂ)) ^ (β + (2 * T + 1) * ((n - s) / 2)) *
          (Complex.Gamma
            ((((2 * T + 1) * n - (β + (2 * T + 1) * ((n - s) / 2)) : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma ((((2 * T + 1) * n : ℕ) : ℂ) - 1 / 2))
      else 0 := by
  let K := 2 * T + 1
  by_cases hle : 2 * β ≤ K * s
  · rw [coeff_sjLacunaryOddTerm, ite_eq_left ⟨hle, hs, hd⟩, ite_eq_left hle]
    have hKc : ((2 * T + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hupper : sjLacunaryOddUpper T β s =
        pplUpper (hermiteLacunaryOddUpper K s) (((K * s - β : ℕ) : ℂ) - 1 / 2) K := by
      rw [sjLacunaryOddUpper, pplUpper]; congr 1
      refine List.map_congr_left fun m _ ↦ ?_
      rw [Nat.cast_sub (by omega : β ≤ K * s), Nat.cast_mul,
        show (K : ℂ) = ((2 * T + 1 : ℕ) : ℂ) from rfl]
      field_simp [hKc]; ring
    have hlower : sjLacunaryOddLower T β s =
        pplLower (hermiteLacunaryLower K β) (((K * s : ℕ) : ℂ) - 1 / 2) (2 * K) := by
      rw [sjLacunaryOddLower, pplLower]; congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      rw [Nat.cast_mul, show (K : ℂ) = ((2 * T + 1 : ℕ) : ℂ) from rfl,
        show ((2 * (2 * T + 1) : ℕ) : ℂ) = 2 * ((2 * T + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hKc]; ring
    have hα : IsNotNonposInt (((K * s - β : ℕ) : ℂ) - 1 / 2) := isNotNonposInt_sub_half _
    have hβ' : IsNotNonposInt (((K * s : ℕ) : ℂ) - 1 / 2) := isNotNonposInt_sub_half _
    have hppl := hypergeomCoeff_ppl (hermiteLacunaryOddUpper K s)
      (hermiteLacunaryLower K β) hα hβ' (by omega : 1 ≤ K) (by omega : 1 ≤ 2 * K) ((n - s) / 2)
    rw [← hupper, ← hlower] at hppl
    obtain ⟨r, hr⟩ := hd
    have h2r : (n - s) / 2 = r := by rw [hr, Nat.mul_div_right _ two_pos]
    have hsr : s + 2 * r = n := by omega
    have hadd1 : (((K * s - β : ℕ) : ℂ) - 1 / 2) + ((((n - s) / 2) * K : ℕ) : ℂ) =
        ((K * n - (β + K * ((n - s) / 2)) : ℕ) : ℂ) - 1 / 2 := by
      have hle1 : β ≤ K * s := by omega
      have hle2 : β + K * ((n - s) / 2) ≤ K * n := by
        rw [h2r]; nlinarith [show s + r ≤ n by omega]
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2, h2r]; push_cast
      rw [show (n : ℂ) = (s : ℂ) + 2 * (r : ℂ) by exact_mod_cast hsr.symm]; ring
    have hadd2 : (((K * s : ℕ) : ℂ) - 1 / 2) + ((((n - s) / 2) * (2 * K) : ℕ) : ℂ) =
        ((K * n : ℕ) : ℂ) - 1 / 2 := by
      rw [h2r]; push_cast
      rw [show (n : ℂ) = (s : ℂ) + 2 * (r : ℂ) by exact_mod_cast hsr.symm]; ring
    rw [hadd1, hadd2] at hppl
    have hpow1 : (-(1 / 4 : ℂ)) ^ K * ((4 * (K : ℂ)) ^ K / 4) = -((K : ℂ) ^ K) / 4 := by
      rw [← mul_div_assoc, ← mul_pow, show -(1 / 4 : ℂ) * (4 * (K : ℂ)) = -(K : ℂ) by ring,
        neg_pow, show K = 2 * T + 1 from rfl, Odd.neg_one_pow ⟨T, rfl⟩]; ring
    have hKpow : (K : ℂ) ^ K * (K : ℂ) ^ K = (K : ℂ) ^ (2 * K) := by
      rw [← pow_add (K : ℂ) K K, two_mul]
    have h2Kpow : ((2 * K : ℕ) : ℂ) ^ (2 * K) = (4 : ℂ) ^ K * (K : ℂ) ^ (2 * K) := by
      rw [show ((2 * K : ℕ) : ℂ) = 2 * (K : ℂ) by push_cast; ring, mul_pow,
        pow_mul (2 : ℂ) 2 K, show (2 : ℂ) ^ 2 = 4 by norm_num]
    have hpow2 : -(1 / (4 : ℂ) ^ (K + 1)) =
        (-((K : ℂ) ^ K) / 4) * ((K : ℂ) ^ K / ((2 * K : ℕ) : ℂ) ^ (2 * K)) := by
      rw [h2Kpow, eq_comm, div_mul_div_comm, neg_mul, hKpow]
      field_simp [pow_ne_zero (2 * K) hKc, pow_ne_zero K (by norm_num : (4 : ℂ) ≠ 0)]
      rw [pow_succ']
    rw [h2r] at hppl ⊢
    have hpow_lhs : (-(1 / 4 : ℂ)) ^ β * (-((K : ℂ) ^ K) / 4) ^ r =
        (((4 * (K : ℂ)) ^ K / 4) ^ r) * (-(1 / 4 : ℂ)) ^ (β + K * r) := by
      calc (-(1 / 4 : ℂ)) ^ β * (-((K : ℂ) ^ K) / 4) ^ r
          = (-(1 / 4 : ℂ)) ^ β * ((-(1 / 4 : ℂ)) ^ K * ((4 * (K : ℂ)) ^ K / 4)) ^ r := by
            rw [hpow1]
        _ = (-(1 / 4 : ℂ)) ^ β * ((-(1 / 4 : ℂ)) ^ (K * r) * ((4 * (K : ℂ)) ^ K / 4) ^ r) := by
            rw [mul_pow, ← pow_mul (-(1 / 4 : ℂ)) K r]
        _ = (((4 * (K : ℂ)) ^ K / 4) ^ r) *
              ((-(1 / 4 : ℂ)) ^ β * (-(1 / 4 : ℂ)) ^ (K * r)) := by ring
        _ = _ := by rw [← pow_add (-(1 / 4 : ℂ)) β (K * r)]
    have hpow_rhs : (-(1 / (4 : ℂ) ^ (2 * T + 2))) ^ r =
        (-((K : ℂ) ^ K) / 4) ^ r *
          ((K : ℂ) ^ K / ((2 * K : ℕ) : ℂ) ^ (2 * K)) ^ r := by
      rw [show 2 * T + 2 = K + 1 from rfl, ← mul_pow, ← hpow2]
    have hherm := hermite_odd_term_coeff_eq T x hβ hs ⟨r, hr⟩
    rw [h2r] at hherm
    calc (s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
          (hermiteMatchingCoeff (K * s) β : ℂ) *
          (Complex.Gamma (((K * s - β : ℕ) : ℂ) - 1 / 2) /
            Complex.Gamma (((K * s : ℕ) : ℂ) - 1 / 2)) *
          (-(1 / (4 : ℂ) ^ (2 * T + 2))) ^ r *
          hypergeomCoeff (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s) r
        = ((s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) * (hermiteMatchingCoeff (K * s) β : ℂ)) *
            (-(1 / 4 : ℂ)) ^ β * (-((K : ℂ) ^ K) / 4) ^ r *
            ((Complex.Gamma (((K * s - β : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((K * s : ℕ) : ℂ) - 1 / 2)) *
              hypergeomCoeff (sjLacunaryOddUpper T β s) (sjLacunaryOddLower T β s) r *
              ((K : ℂ) ^ K / ((2 * K : ℕ) : ℂ) ^ (2 * K)) ^ r) := by
          rw [hpow_rhs]; ring
      _ = ((s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) * (hermiteMatchingCoeff (K * s) β : ℂ) *
            (((4 * (K : ℂ)) ^ K / 4) ^ r) *
            hypergeomCoeff (hermiteLacunaryOddUpper K s) (hermiteLacunaryLower K β) r) *
            (-(1 / 4 : ℂ)) ^ (β + K * r) *
            (Complex.Gamma (((K * n - (β + K * r) : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((K * n : ℕ) : ℂ) - 1 / 2)) := by
          rw [← hppl]
          linear_combination ((s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) *
            (hermiteMatchingCoeff (K * s) β : ℂ) *
            hypergeomCoeff (hermiteLacunaryOddUpper K s) (hermiteLacunaryLower K β) r *
            (Complex.Gamma (((K * n - (β + K * r) : ℕ) : ℂ) - 1 / 2) /
              Complex.Gamma (((K * n : ℕ) : ℂ) - 1 / 2))) * hpow_lhs
      _ = _ := by rw [hherm]
  · rw [coeff_sjLacunaryOddTerm, ite_eq_right (fun h ↦ hle h.1), ite_eq_right hle]

/-- Coefficient-level form of the repaired Eq. (93) (Theorem 2) for
`K = 2T + 1`, holding for all `T : ℕ` (including `T = 0`). -/
theorem coeff_sjLacunaryEGF_odd (T : ℕ) (x : ℂ) (n : ℕ) :
    coeff n (sjLacunaryEGF (2 * T + 1) 0 x) =
      ∑ β ∈ range (2 * T + 1), ∑ s ∈ range (n + 1), coeff n (sjLacunaryOddTerm T x β s) := by
  let K := 2 * T + 1
  rw [coeff_sjLacunaryEGF, add_zero, sjPolyMM_zero_eq_sum_Gamma, ← Polynomial.coe_evalRingHom,
    map_sum, div_eq_inv_mul, mul_sum, ← sum_product']
  rw [← sum_subset (filter_subset (fun q : ℕ × ℕ ↦ 2 ∣ (n - q.2) ∧ 2 * q.1 ≤ K * q.2)
      ((range K) ×ˢ (range (n + 1)))) (fun q hq hnot ↦ by
        simp only [mem_filter, hq, true_and] at hnot
        rw [coeff_sjLacunaryOddTerm]
        by_cases h2 : 2 * q.1 ≤ K * q.2
        · exact ite_eq_right fun h ↦ hnot ⟨h.2.2, h2⟩
        · exact ite_eq_right fun h ↦ h2 h.1)]
  refine sum_nbij' (fun k ↦ (k % K, n - 2 * (k / K))) (fun q ↦ q.1 + K * ((n - q.2) / 2))
    ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk
    have h2k : 2 * k ≤ K * n := calc
      2 * k ≤ 2 * ((K * n) / 2) := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hk)
      _ ≤ K * n := Nat.mul_div_le (K * n) 2
    have hpr : 2 * (k / K) ≤ n :=
      Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_div_le k K]) (by omega : 0 < 2 * K)
    have hsub : 2 * (k / K) + (n - 2 * (k / K)) = n := Nat.add_sub_of_le hpr
    have h2 : 2 * (k % K) ≤ K * (n - 2 * (k / K)) := by
      have := Nat.div_add_mod k K; nlinarith
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt k (by omega)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n _))⟩, ⟨⟨k / K, Nat.sub_sub_self hpr⟩, h2⟩⟩
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    obtain ⟨r, hr⟩ := hq.2.1; rw [hr, Nat.mul_div_right r two_pos, mem_range]
    have h2 : 2 * (q.1 + K * r) ≤ K * n := by nlinarith [hq.2.2, show q.2 + 2 * r = n by omega]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le two_pos).mpr (by rw [mul_comm]; exact h2))
  · intro k hk; rw [mem_range] at hk
    have h2k : 2 * k ≤ K * n := calc
      2 * k ≤ 2 * ((K * n) / 2) := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hk)
      _ ≤ K * n := Nat.mul_div_le (K * n) 2
    have hpr : 2 * (k / K) ≤ n :=
      Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_div_le k K]) (by omega : 0 < 2 * K)
    rw [Nat.sub_sub_self hpr, Nat.mul_div_right _ two_pos, add_comm, Nat.div_add_mod]
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    obtain ⟨r, hr⟩ := hq.2.1; rw [hr, Nat.mul_div_right r two_pos]
    ext
    · rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.1.1]
    · rw [add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq.1.1, add_zero]; omega
  · intro k hk; rw [mem_range] at hk
    have h2k : 2 * k ≤ K * n := calc
      2 * k ≤ 2 * ((K * n) / 2) := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hk)
      _ ≤ K * n := Nat.mul_div_le (K * n) 2
    have hpr : 2 * (k / K) ≤ n :=
      Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_div_le k K]) (by omega : 0 < 2 * K)
    have hsub : 2 * (k / K) + (n - 2 * (k / K)) = n := Nat.add_sub_of_le hpr
    have h2 : 2 * (k % K) ≤ K * (n - 2 * (k / K)) := by
      have := Nat.div_add_mod k K; nlinarith
    have heq : k % K + K * ((n - (n - 2 * (k / K))) / 2) = k := by
      rw [Nat.sub_sub_self hpr, Nat.mul_div_right _ two_pos, add_comm, Nat.div_add_mod]
    rw [coeff_sjLacunaryOddTerm_eq T x (Nat.mod_lt k (by omega)) (Nat.sub_le n _)
        ⟨k / K, Nat.sub_sub_self hpr⟩, ite_eq_left h2, heq]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Formal power series form of the repaired Eq. (93) (Theorem 2) for
`K = 2T + 1`, holding for all `T : ℕ`. -/
theorem sjLacunaryEGF_odd (T : ℕ) (x : ℂ) :
    sjLacunaryEGF (2 * T + 1) 0 x =
      ∑ β ∈ range (2 * T + 1), ∑' s : ℕ, sjLacunaryOddTerm T x β s := by
  ext n; rw [coeff_sjLacunaryEGF_odd, map_sum]
  exact sum_congr rfl fun β _ ↦ (tsum_coeff_of_vanish (f := sjLacunaryOddTerm T x β)
    (fun s m hm ↦ by rw [coeff_sjLacunaryOddTerm, ite_eq_right fun h ↦ by omega]) n).symm

end Papers.arxiv_1810_09793

