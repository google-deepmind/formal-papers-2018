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

public import Papers.arxiv_1810_09793.LacunarySJ
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Table A2 Explicit Lacunary Generating Functions

Formal verification of every entry of Table A2 of *Operational Methods
in the Study of Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`,
`umbral-SJ-BDDLP-arXivV2.tex`), proved under standard Lean axioms.

## Main declarations

- `sjLacunaryEGF_one_zero_hypergeom`: `\mathcal{G}_{1,0}(\lambda; x)` (L1408–1414).
- `sjLacunaryEGF_two_zero_hypergeom`: `\mathcal{G}_{2,0}(\lambda; x)` (L1415).
- `sjLacunaryEGF_two_one_hypergeom`: `\mathcal{G}_{2,1}(\lambda; x)` (L1416–1423).
- `sjLacunaryEGF_three_zero_hypergeom`: `\mathcal{G}_{3,0}(\lambda; x)` (L1425–1429).
- `sjLacunaryEGF_four_zero_hypergeom`: `\mathcal{G}_{4,0}(\lambda; x)` (L1432–1435).
- `sjLacunaryEGF_five_zero_hypergeom`: `\mathcal{G}_{5,0}(\lambda; x)` (L1437–1445).
- `sjLacunaryEGF_six_zero_hypergeom`: `\mathcal{G}_{6,0}(\lambda; x)` (L1447–1451).
- `sjLacunaryEGF_eight_zero_hypergeom`: `\mathcal{G}_{8,0}(\lambda; x)` (L1453–1459).

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Appendix A, Table A2.
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open Finset PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

private lemma coeff_subst_C_mul_X_pow_tbl (f : PowerSeries ℂ) (d : ℂ) {k : ℕ} (hk : k ≠ 0)
    (m : ℕ) :
    coeff m (f.subst (C d * X ^ k)) = if k ∣ m then d ^ (m / k) * coeff (m / k) f else 0 := by
  have harg : C d * X ^ k = (d • X : PowerSeries ℂ).subst (X ^ k) := by
    rw [subst_smul (HasSubst.X_pow hk), subst_X (HasSubst.X_pow hk), smul_eq_C_mul]
  rw [harg, ← subst_comp_subst_apply (HasSubst.smul_X' d) (HasSubst.X_pow hk), ← rescale_eq_subst,
    coeff_subst_X_pow hk]
  split_ifs <;> simp [coeff_rescale]

private lemma coeff_C_mul_X_pow_mul_subst_tbl (a d : ℂ) (s : ℕ) {p : ℕ} (hp : p ≠ 0)
    (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (C a * X ^ s * f.subst (C d * X ^ p)) =
      if s ≤ n ∧ p ∣ (n - s) then a * d ^ ((n - s) / p) * coeff ((n - s) / p) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hs : s ≤ n
  · rw [ite_eq_left hs, coeff_subst_C_mul_X_pow_tbl f d hp]
    by_cases hd : p ∣ (n - s)
    · rw [ite_eq_left hd, ite_eq_left ⟨hs, hd⟩]; ring
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd h.2), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs h.1), mul_zero]

private lemma tsum_coeff_of_vanish_tbl {f : ℕ → PowerSeries ℂ}
    (hf : ∀ s n, n < s → coeff n (f s) = 0) (n : ℕ) :
    coeff n (∑' s, f s) = ∑ s ∈ range (n + 1), coeff n (f s) := by
  have hfin : ∀ m, ∀ s ∉ range (m + 1), coeff m (f s) = 0 := fun m s hs ↦
    hf s m (by rw [mem_range] at hs; omega)
  have hsum : Summable f := (WithPiTopology.summable_iff_summable_coeff ℂ).mpr fun m ↦
    summable_of_ne_finset_zero (s := range (m + 1)) (hfin m)
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff ℂ n),
    tsum_eq_sum (s := range (n + 1)) (hfin n)]

private lemma tsum_shift_of_vanish {f : ℕ → PowerSeries ℂ} (k : ℕ)
    (hf0 : ∀ s < k, f s = 0) (hfv : ∀ s n, n < s → coeff n (f s) = 0) :
    (∑' s : ℕ, f s) = ∑' s : ℕ, f (s + k) := by
  ext n
  rw [tsum_coeff_of_vanish_tbl hfv n,
    tsum_coeff_of_vanish_tbl (fun s m hm ↦ hfv (s + k) m (by omega)) n]
  have hext : ∑ s ∈ range (n + 1), coeff n (f s) =
      ∑ s ∈ range (k + (n + 1)), coeff n (f s) :=
    sum_subset (range_mono (by omega)) fun s hs hnot ↦
      hfv s n (by rw [mem_range] at hnot; omega)
  rw [hext, sum_range_add,
    sum_eq_zero (fun s hs ↦ by rw [hf0 s (mem_range.mp hs), map_zero]), zero_add]
  exact sum_congr rfl fun s _ ↦ by rw [add_comm k s]

private lemma prefactor_eq_table {K β k : ℕ} (s : ℕ) (h2 : 2 * β ≤ K * (s + k)) (x : ℂ) :
    ((s + k).factorial : ℂ)⁻¹ * x ^ (K * (s + k) - 2 * β) * (-(1 / 4 : ℂ)) ^ β *
        (hermiteMatchingCoeff (K * (s + k)) β : ℂ) *
        (Complex.Gamma (((K * (s + k) - β : ℕ) : ℂ) - 1 / 2) /
          Complex.Gamma (((K * (s + k) : ℕ) : ℂ) - 1 / 2)) =
      (-1 : ℂ) ^ β * (((s + k).factorial : ℂ)⁻¹ * x ^ (K * (s + k) - 2 * β)) *
        (Complex.Gamma ((K * ((s : ℂ) + (k : ℂ))) - ((2 * (β : ℂ) + 1) / 2)) /
          ((4 : ℂ) ^ β * Complex.Gamma ((K * ((s : ℂ) + (k : ℂ))) - 1 / 2))) *
        (((K * (s + k)).factorial : ℂ) /
          ((β.factorial : ℂ) * ((K * (s + k) - 2 * β).factorial : ℂ))) := by
  rw [hermiteMatchingCoeff_cast h2, Nat.cast_sub (by omega : β ≤ K * (s + k)),
    show (-(1 / 4 : ℂ)) ^ β = (-1 : ℂ) ^ β / (4 : ℂ) ^ β by
      rw [← div_pow]; congr 1; ring]
  push_cast
  have h1 : (K : ℂ) * ((s : ℂ) + (k : ℂ)) - (β : ℂ) - 1 / 2 =
      (K : ℂ) * ((s : ℂ) + (k : ℂ)) - (2 * (β : ℂ) + 1) / 2 := by ring
  rw [h1]; ring

private lemma even_term_vanish (T : ℕ) (x : ℂ) (β s n : ℕ) (hn : n < s) :
    coeff n (sjLacunaryEvenTerm T x β s) = 0 := by
  rw [coeff_sjLacunaryEvenTerm, ite_eq_right fun h ↦ by omega]

private lemma odd_term_vanish (T : ℕ) (x : ℂ) (β s n : ℕ) (hn : n < s) :
    coeff n (sjLacunaryOddTerm T x β s) = 0 := by
  rw [coeff_sjLacunaryOddTerm, ite_eq_right fun h ↦ by omega]

private lemma even_term_zero_of_lt (T : ℕ) (x : ℂ) (β : ℕ) {k : ℕ}
    (h : ∀ s < k, ¬ (2 * β ≤ 2 * T * s)) (s : ℕ) (hs : s < k) :
    sjLacunaryEvenTerm T x β s = 0 := by
  rw [sjLacunaryEvenTerm_def, ite_eq_right (h s hs)]

private lemma odd_term_zero_of_lt (T : ℕ) (x : ℂ) (β : ℕ) {k : ℕ}
    (h : ∀ s < k, ¬ (2 * β ≤ (2 * T + 1) * s)) (s : ℕ) (hs : s < k) :
    sjLacunaryOddTerm T x β s = 0 := by
  rw [sjLacunaryOddTerm_def, ite_eq_right (h s hs)]

private lemma hermiteLacunaryLower_filter_range (m β : ℕ) (L : List ℕ)
    (hL : (List.range m).filter (· ≠ m - 1 - β) = L) :
    hermiteLacunaryLower m β = L.map fun (ℓ : ℕ) ↦ ((β : ℂ) + (ℓ : ℂ) + 1) / (m : ℂ) := by
  rw [hermiteLacunaryLower_def, hL]

private lemma hermiteLacunaryOddUpper_filter_range (K s : ℕ) (L : List ℕ)
    (hL : (List.range (2 * K - 1)).filter (· ≠ K - 1) = L) :
    hermiteLacunaryOddUpper K s =
      L.map fun (j : ℕ) ↦ (s : ℂ) / 2 + ((j : ℂ) + 1) / (2 * (K : ℂ)) := by
  rw [hermiteLacunaryOddUpper_def, hL]

private lemma sjLacunaryEvenTerm_zero (T : ℕ) (x : ℂ) (s : ℕ) :
    sjLacunaryEvenTerm T x 0 s =
      C ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s)) * X ^ s *
        (hypergeomSeries (sjLacunaryEvenUpper T 0 s) (sjLacunaryEvenLower T 0 s)).subst
          (C ((-(1 / 4 : ℂ)) ^ T) * X) := by
  rw [sjLacunaryEvenTerm_def, ite_eq_left (Nat.zero_le _),
    hermiteMatchingCoeff_of_le (k := 0) (by omega)]
  simp only [mul_zero, Nat.sub_zero, Nat.factorial_zero, mul_one, pow_zero]
  have hG : Complex.Gamma (((2 * T * s : ℕ) : ℂ) - 1 / 2) ≠ 0 := by
    convert isNotNonposInt_Gamma_ne_zero (isNotNonposInt_sub_half (2 * T * s : ℕ)) using 2
  rw [Nat.div_self (Nat.factorial_pos _), div_self hG]
  simp

private lemma sjLacunaryOddTerm_zero (T : ℕ) (x : ℂ) (s : ℕ) :
    sjLacunaryOddTerm T x 0 s =
      C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s)) * X ^ s *
        (hypergeomSeries (sjLacunaryOddUpper T 0 s) (sjLacunaryOddLower T 0 s)).subst
          (C (-(1 / (4 : ℂ) ^ (2 * T + 2))) * X ^ 2) := by
  rw [sjLacunaryOddTerm_def, ite_eq_left (Nat.zero_le _),
    hermiteMatchingCoeff_of_le (k := 0) (by omega)]
  simp only [mul_zero, Nat.sub_zero, Nat.factorial_zero, mul_one, pow_zero]
  have hG : Complex.Gamma ((((2 * T + 1) * s : ℕ) : ℂ) - 1 / 2) ≠ 0 := by
    convert isNotNonposInt_Gamma_ne_zero (isNotNonposInt_sub_half ((2 * T + 1) * s : ℕ)) using 2
  rw [Nat.div_self (Nat.factorial_pos _), div_self hG]
  simp

private lemma mul_subst_hypergeom_eq {c₁ c₂ : ℂ} {p b : PowerSeries ℂ} {u₁ u₂ l₁ l₂ : List ℂ}
    (hc : c₁ = c₂) (hu : u₁ = u₂) (hl : l₁ = l₂) :
    C c₁ * p * (hypergeomSeries u₁ l₁).subst b =
      C c₂ * p * (hypergeomSeries u₂ l₂).subst b := by
  rw [hc, hu, hl]

private lemma mul_subst_hypergeom_eq_neg {c₁ c₂ : ℂ} {p b : PowerSeries ℂ} {u₁ u₂ l₁ l₂ : List ℂ}
    (hc : c₁ = -c₂) (hu : u₁ = u₂) (hl : l₁ = l₂) :
    C c₁ * p * (hypergeomSeries u₁ l₁).subst b =
      -(C c₂ * p * (hypergeomSeries u₂ l₂).subst b) := by
  rw [hc, map_neg, neg_mul, neg_mul, hu, hl]

/-! ### Table A2 Entries -/

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{1,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_one_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 1 0 x = ∑' s : ℕ,
      C ((s.factorial : ℂ)⁻¹ * x ^ s) * X ^ s *
        (hypergeomSeries [(s : ℂ) - 1 / 2] [(s : ℂ) / 2 - 1 / 4, (s : ℂ) / 2 + 1 / 4]).subst
          (C (-(1 / 16 : ℂ)) * X ^ 2) := by
  rw [sjLacunaryEGF_odd 0 x, range_one, sum_singleton]
  refine tsum_congr fun s ↦ ?_
  rw [sjLacunaryOddTerm_zero, mul_zero, zero_add, one_mul,
    show -(1 / (4 : ℂ) ^ (0 + 2)) = -(1 / 16 : ℂ) by norm_num]
  have hU : sjLacunaryOddUpper 0 0 s = [(s : ℂ) - 1 / 2] := by
    rw [sjLacunaryOddUpper_def, hermiteLacunaryOddUpper_filter_range 1 s [] (by decide),
      show (List.range (2 * 0 + 1) : List ℕ) = [0] by decide]
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true]
    push_cast; ring
  have hL : sjLacunaryOddLower 0 0 s = [(s : ℂ) / 2 - 1 / 4, (s : ℂ) / 2 + 1 / 4] := by
    rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 1 0 [] (by decide),
      show (List.range (2 * (2 * 0 + 1)) : List ℕ) = [0, 1] by decide]
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true]
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  rw [hU, hL]

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{2,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_two_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 2 0 x = ∑' s : ℕ,
      C ((s.factorial : ℂ)⁻¹ * x ^ (2 * s)) * X ^ s *
        (hypergeomSeries [(s : ℂ) + 1 / 2, 2 * (s : ℂ) - 1 / 2]
          [(s : ℂ) - 1 / 4, (s : ℂ) + 1 / 4]).subst (C (-(1 / 4 : ℂ)) * X) := by
  conv_lhs => rw [show (2 : ℕ) = 2 * 1 by norm_num, sjLacunaryEGF_even (T := 1) le_rfl x]
  rw [range_one, sum_singleton]
  refine tsum_congr fun s ↦ ?_
  rw [sjLacunaryEvenTerm_zero, pow_one, show 2 * 1 * s = 2 * s by ring]
  have hU : sjLacunaryEvenUpper 1 0 s = [(s : ℂ) + 1 / 2, 2 * (s : ℂ) - 1 / 2] := by
    rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def,
      show (List.range (2 * 1 - 1) : List ℕ) = [0] by decide]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq, and_true]
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  have hL : sjLacunaryEvenLower 1 0 s = [(s : ℂ) - 1 / 4, (s : ℂ) + 1 / 4] := by
    rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 1 0 [] (by decide),
      show (List.range (2 * 1) : List ℕ) = [0, 1] by decide]
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true]
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  rw [hU, hL]

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{2,1}(\lambda; x)`. -/
theorem sjLacunaryEGF_two_one_hypergeom (x : ℂ) :
    sjLacunaryEGF 2 1 x = ∑' s : ℕ,
      C ((s.factorial : ℂ)⁻¹ * x ^ (2 * s + 1)) * X ^ s *
        (hypergeomSeries [(s : ℂ) + 3 / 2, 2 * (s : ℂ) + 1 / 2]
          [(s : ℂ) + 1 / 4, (s : ℂ) + 3 / 4]).subst (C (-(1 / 4 : ℂ)) * X) := by
  let term : ℕ → PowerSeries ℂ := fun s ↦
    C ((s.factorial : ℂ)⁻¹ * x ^ (2 * s + 1)) * X ^ s *
      (hypergeomSeries [(s : ℂ) + 3 / 2, 2 * (s : ℂ) + 1 / 2]
        [(s : ℂ) + 1 / 4, (s : ℂ) + 3 / 4]).subst (C (-(1 / 4 : ℂ)) * X)
  have hterm : ∀ s n, coeff n (term s) = if s ≤ n then
      (s.factorial : ℂ)⁻¹ * x ^ (2 * s + 1) * (-(1 / 4 : ℂ)) ^ (n - s) *
        hypergeomCoeff [(s : ℂ) + 3 / 2, 2 * (s : ℂ) + 1 / 2]
          [(s : ℂ) + 1 / 4, (s : ℂ) + 3 / 4] (n - s) else 0 := fun s n ↦ by
    dsimp only [term]
    rw [show C (-(1 / 4 : ℂ)) * X = C (-(1 / 4 : ℂ)) * X ^ 1 by rw [pow_one],
      coeff_C_mul_X_pow_mul_subst_tbl _ _ _ one_ne_zero]
    simp only [one_dvd, and_true, Nat.div_one, coeff_hypergeomSeries]
  ext n
  rw [tsum_coeff_of_vanish_tbl (fun s m hm ↦ by rw [hterm, ite_eq_right (by omega)]),
    coeff_sjLacunaryEGF, sjPolyMM_zero_eq_sum_Gamma, ← Polynomial.coe_evalRingHom, map_sum,
    show (2 * n + 1) / 2 + 1 = n + 1 by omega, div_eq_inv_mul, mul_sum,
    ← sum_range_reflect]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mem_range] at hs
  have hsn : s ≤ n := by omega
  rw [hterm s n, ite_eq_left hsn]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, show n + 1 - 1 - s = n - s by omega,
    show 2 * n + 1 - 2 * (n - s) = 2 * s + 1 by omega]
  have hz0 : IsNotNonposInt (((2 * s : ℕ) : ℂ) + 1 / 2) := by
    convert isNotNonposInt_sub_half (2 * (s : ℤ) + 1) using 1; push_cast; ring
  have hG1 : Complex.Gamma (((2 * n + 1 - (n - s) : ℕ) : ℂ) - 1 / 2) =
      (ascPochhammer ℂ (n - s)).eval (2 * (s : ℂ) + 1 / 2) *
        Complex.Gamma (2 * (s : ℂ) + 1 / 2) := by
    have h := ascPochhammer_eval_eq_Gamma_div hz0 (n - s)
    push_cast at h
    rw [eq_div_iff (by convert isNotNonposInt_Gamma_ne_zero hz0 using 2; push_cast; ring)] at h
    rw [h]
    congr 2; rw [Nat.cast_sub (by omega)]; push_cast; rw [Nat.cast_sub hsn]; ring
  have hG2 : Complex.Gamma (((2 * n + 1 : ℕ) : ℂ) - 1 / 2) =
      (4 : ℂ) ^ (n - s) * (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1 / 4) *
        (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 3 / 4) *
        Complex.Gamma (2 * (s : ℂ) + 1 / 2) := by
    have h := ascPochhammer_eval_eq_Gamma_div hz0 (2 * (n - s))
    have hm := ascPochhammer_mul_eq_prod (n := 2) (by omega) (n - s) ((s : ℂ) + 1 / 4)
    push_cast at hm
    rw [show (2 : ℂ) * ((s : ℂ) + 1 / 4) = ((2 * s : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
      prod_range_succ, prod_range_one] at hm
    have heq : Complex.Gamma (((2 * n + 1 : ℕ) : ℂ) - 1 / 2) =
        Complex.Gamma (((2 * s : ℕ) : ℂ) + 1 / 2 + ((2 * (n - s) : ℕ) : ℂ)) := by
      congr 2; push_cast; rw [Nat.cast_sub hsn]; ring
    rw [eq_div_iff (isNotNonposInt_Gamma_ne_zero hz0)] at h
    rw [heq, ← h, hm]
    have h4 : (2 : ℂ) ^ (2 * (n - s)) = (4 : ℂ) ^ (n - s) := by
      rw [pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
    rw [h4, show (s : ℂ) + 1 / 4 + ((0 : ℕ) : ℂ) / 2 = (s : ℂ) + 1 / 4 by push_cast; ring,
      show (s : ℂ) + 1 / 4 + ((1 : ℕ) : ℂ) / 2 = (s : ℂ) + 3 / 4 by push_cast; ring]
    push_cast; ring
  have hfac_n : (n.factorial : ℂ) =
      (s.factorial : ℂ) * (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1) := by
    have h := factorial_mul_ascPochhammer ℂ s (n - s)
    rw [Nat.add_sub_of_le hsn] at h; exact_mod_cast h.symm
  have hfac_2n1 : ((2 * n + 1).factorial : ℂ) =
      ((2 * s + 1).factorial : ℂ) * (4 : ℂ) ^ (n - s) *
        (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1) *
        (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 3 / 2) := by
    have h := factorial_mul_ascPochhammer ℂ (2 * s + 1) (2 * (n - s))
    rw [show 2 * s + 1 + 2 * (n - s) = 2 * n + 1 by omega] at h
    have hm := ascPochhammer_mul_eq_prod (n := 2) (by omega) (n - s) ((s : ℂ) + 1)
    push_cast at hm
    rw [show (2 : ℂ) * ((s : ℂ) + 1) = ((2 * s + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      prod_range_succ, prod_range_one] at hm
    have h' : ((2 * n + 1).factorial : ℂ) =
        ((2 * s + 1).factorial : ℂ) * (ascPochhammer ℂ (2 * (n - s))).eval
          (((2 * s + 1 : ℕ) : ℂ) + 1) := by exact_mod_cast h.symm
    rw [h', hm, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num,
      show (s : ℂ) + 1 + (0 : ℕ) / 2 = (s : ℂ) + 1 by ring,
      show (s : ℂ) + 1 + (1 : ℕ) / 2 = (s : ℂ) + 3 / 2 by ring]
    ring
  have hpoch_ne : ∀ r : ℝ, 0 < r →
      (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + (r : ℂ)) ≠ 0 := fun r hr ↦ by
    have hne : IsNotNonposInt ((s : ℂ) + (r : ℂ)) := isNotNonposInt_of_re_pos (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) s])
    rw [ascPochhammer_eval_eq_Gamma_div hne]
    exact div_ne_zero (isNotNonposInt_Gamma_ne_zero (isNotNonposInt_add_nat hne _))
      (isNotNonposInt_Gamma_ne_zero hne)
  rw [hermiteMatchingCoeff_cast (by omega : 2 * (n - s) ≤ 2 * n + 1),
    show 2 * n + 1 - 2 * (n - s) = 2 * s + 1 by omega, hypergeomCoeff_def,
    List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, hG1, hG2, hfac_n, hfac_2n1]
  have h4ne : (4 : ℂ) ^ (n - s) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hGne : Complex.Gamma (2 * (s : ℂ) + 1 / 2) ≠ 0 := by
    convert isNotNonposInt_Gamma_ne_zero hz0 using 2; push_cast; ring
  have hp1 : (ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1) ≠ 0 := by
    simpa using hpoch_ne 1 (by norm_num)
  have h2s1ne : ((2 * s + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * s + 1).factorial_ne_zero
  have hrhs_eq : ∀ a : ℂ, a = a *
      (((ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1) *
          ((ascPochhammer ℂ (n - s)).eval ((s : ℂ) + 1))⁻¹) *
        (((2 * s + 1).factorial : ℂ) * ((2 * s + 1).factorial : ℂ)⁻¹) *
        ((4 : ℂ) ^ (n - s) * ((4 : ℂ) ^ (n - s))⁻¹) *
        (Complex.Gamma (2 * (s : ℂ) + 1 / 2) *
          (Complex.Gamma (2 * (s : ℂ) + 1 / 2))⁻¹)) := fun a ↦ by
    rw [mul_inv_cancel₀ hp1, mul_inv_cancel₀ h2s1ne, mul_inv_cancel₀ h4ne, mul_inv_cancel₀ hGne]
    ring
  refine Eq.trans ?_ (hrhs_eq _).symm
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{3,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_three_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 3 0 x =
      (∑' s : ℕ, C ((s.factorial : ℂ)⁻¹ * x ^ (3 * s)) * X ^ s *
        (hypergeomSeries
          [(s : ℂ) / 2 + 1 / 6, (s : ℂ) / 2 + 1 / 3, (s : ℂ) / 2 + 2 / 3,
           (s : ℂ) / 2 + 5 / 6, (s : ℂ) - 1 / 6, (s : ℂ) + 1 / 6, (s : ℂ) + 1 / 2]
          [1 / 3, 2 / 3, (s : ℂ) / 2 - 1 / 12, (s : ℂ) / 2 + 1 / 12, (s : ℂ) / 2 + 1 / 4,
           (s : ℂ) / 2 + 5 / 12, (s : ℂ) / 2 + 7 / 12, (s : ℂ) / 2 + 3 / 4]).subst
          (C (-(1 / 256 : ℂ)) * X ^ 2)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (3 * (s + 1) - 2) *
          (Complex.Gamma (3 * ((s : ℂ) + 1) - 3 / 2) /
            (4 * Complex.Gamma (3 * ((s : ℂ) + 1) - 1 / 2))) *
          (((3 * (s + 1)).factorial : ℂ) / ((3 * (s + 1) - 2).factorial : ℂ))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) / 2 + 1 / 6, ((s : ℂ) + 1) / 2 + 1 / 3, ((s : ℂ) + 1) / 2 + 2 / 3,
           ((s : ℂ) + 1) / 2 + 5 / 6, ((s : ℂ) + 1) - 1 / 2, ((s : ℂ) + 1) - 1 / 6,
           ((s : ℂ) + 1) + 1 / 6]
          [2 / 3, 4 / 3, ((s : ℂ) + 1) / 2 - 1 / 12, ((s : ℂ) + 1) / 2 + 1 / 12,
           ((s : ℂ) + 1) / 2 + 1 / 4, ((s : ℂ) + 1) / 2 + 5 / 12, ((s : ℂ) + 1) / 2 + 7 / 12,
           ((s : ℂ) + 1) / 2 + 3 / 4]).subst (C (-(1 / 256 : ℂ)) * X ^ 2)) +
      (∑' s : ℕ, C (((s + 2).factorial : ℂ)⁻¹ * x ^ (3 * (s + 2) - 4) *
          (Complex.Gamma (3 * ((s : ℂ) + 2) - 5 / 2) /
            (16 * Complex.Gamma (3 * ((s : ℂ) + 2) - 1 / 2))) *
          (((3 * (s + 2)).factorial : ℂ) /
            ((2 : ℂ) * ((3 * (s + 2) - 4).factorial : ℂ)))) * X ^ (s + 2) *
        (hypergeomSeries
          [((s : ℂ) + 2) / 2 + 1 / 6, ((s : ℂ) + 2) / 2 + 1 / 3, ((s : ℂ) + 2) / 2 + 2 / 3,
           ((s : ℂ) + 2) / 2 + 5 / 6, ((s : ℂ) + 2) - 5 / 6, ((s : ℂ) + 2) - 1 / 2,
           ((s : ℂ) + 2) - 1 / 6]
          [4 / 3, 5 / 3, ((s : ℂ) + 2) / 2 - 1 / 12, ((s : ℂ) + 2) / 2 + 1 / 12,
           ((s : ℂ) + 2) / 2 + 1 / 4, ((s : ℂ) + 2) / 2 + 5 / 12, ((s : ℂ) + 2) / 2 + 7 / 12,
           ((s : ℂ) + 2) / 2 + 3 / 4]).subst (C (-(1 / 256 : ℂ)) * X ^ 2)) := by
  conv_lhs => rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, sjLacunaryEGF_odd 1 x]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [sub_eq_add_neg]
  have harg : -(1 / (4 : ℂ) ^ (2 * 1 + 2)) = -(1 / 256 : ℂ) := by norm_num
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_zero, harg]
    refine mul_subst_hypergeom_eq (by rw [show (2 * 1 + 1) * s = 3 * s by ring]) ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 3 s [0, 1, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 3 0 [0, 1] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (odd_term_zero_of_lt 1 x 1 fun s hs ↦ by omega)
        (odd_term_vanish 1 x 1), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 3) (β := 1) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by
        (conv_lhs => norm_num [Nat.factorial])
        (conv_rhs => norm_num [Nat.factorial])
        ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 3 (s + 1) [0, 1, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 3 1 [0, 2] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 2 (odd_term_zero_of_lt 1 x 2 fun s hs ↦ by omega)
        (odd_term_vanish 1 x 2)]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 3) (β := 2) (k := 2) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 3 (s + 2) [0, 1, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 3 2 [1, 2] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{4,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_four_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 4 0 x =
      (∑' s : ℕ, C ((s.factorial : ℂ)⁻¹ * x ^ (4 * s)) * X ^ s *
        (hypergeomSeries
          [(s : ℂ) + 1 / 4, (s : ℂ) + 1 / 2, (s : ℂ) + 3 / 4,
           2 * (s : ℂ) - 1 / 4, 2 * (s : ℂ) + 1 / 4]
          [1 / 2, (s : ℂ) - 1 / 8, (s : ℂ) + 1 / 8, (s : ℂ) + 3 / 8,
           (s : ℂ) + 5 / 8]).subst (C (1 / 16 : ℂ) * X)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (4 * (s + 1) - 2) *
          (Complex.Gamma (4 * ((s : ℂ) + 1) - 3 / 2) /
            (4 * Complex.Gamma (4 * ((s : ℂ) + 1) - 1 / 2))) *
          (((4 * (s + 1)).factorial : ℂ) / ((4 * (s + 1) - 2).factorial : ℂ))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 1 / 2, ((s : ℂ) + 1) + 3 / 4,
           2 * ((s : ℂ) + 1) - 3 / 4, 2 * ((s : ℂ) + 1) - 1 / 4]
          [3 / 2, ((s : ℂ) + 1) - 1 / 8, ((s : ℂ) + 1) + 1 / 8, ((s : ℂ) + 1) + 3 / 8,
           ((s : ℂ) + 1) + 5 / 8]).subst (C (1 / 16 : ℂ) * X)) := by
  conv_lhs => rw [show (4 : ℕ) = 2 * 2 by norm_num, sjLacunaryEGF_even (T := 2) (by omega) x]
  rw [sum_range_succ, sum_range_one, sub_eq_add_neg]
  have harg : (-(1 / 4 : ℂ)) ^ 2 = (1 / 16 : ℂ) := by norm_num
  refine congrArg₂ (· + ·) ?_ ?_
  · refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_zero, harg]
    refine mul_subst_hypergeom_eq (by rw [show 2 * 2 * s = 4 * s by ring]) ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 2 0 [0] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 2 x 1 fun s hs ↦ by omega)
        (even_term_vanish 2 x 1), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 4) (β := 1) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by
        (conv_lhs => norm_num [Nat.factorial])
        (conv_rhs => norm_num [Nat.factorial]))
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 2 1 [1] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{5,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_five_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 5 0 x =
      (∑' s : ℕ, C ((s.factorial : ℂ)⁻¹ * x ^ (5 * s)) * X ^ s *
        (hypergeomSeries
          [(s : ℂ) / 2 + 1 / 10, (s : ℂ) / 2 + 1 / 5, (s : ℂ) / 2 + 3 / 10,
           (s : ℂ) / 2 + 2 / 5, (s : ℂ) / 2 + 3 / 5, (s : ℂ) / 2 + 7 / 10,
           (s : ℂ) / 2 + 4 / 5, (s : ℂ) / 2 + 9 / 10, (s : ℂ) - 1 / 10, (s : ℂ) + 1 / 10,
           (s : ℂ) + 3 / 10, (s : ℂ) + 1 / 2, (s : ℂ) + 7 / 10]
          [1 / 5, 2 / 5, 3 / 5, 4 / 5, (s : ℂ) / 2 - 1 / 20, (s : ℂ) / 2 + 1 / 20,
           (s : ℂ) / 2 + 3 / 20, (s : ℂ) / 2 + 1 / 4, (s : ℂ) / 2 + 7 / 20,
           (s : ℂ) / 2 + 9 / 20, (s : ℂ) / 2 + 11 / 20, (s : ℂ) / 2 + 13 / 20,
           (s : ℂ) / 2 + 3 / 4, (s : ℂ) / 2 + 17 / 20]).subst (C (-(1 / 4096 : ℂ)) * X ^ 2)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (5 * (s + 1) - 2) *
          (Complex.Gamma (5 * ((s : ℂ) + 1) - 3 / 2) /
            (4 * Complex.Gamma (5 * ((s : ℂ) + 1) - 1 / 2))) *
          (((5 * (s + 1)).factorial : ℂ) / ((5 * (s + 1) - 2).factorial : ℂ))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) / 2 + 1 / 10, ((s : ℂ) + 1) / 2 + 1 / 5, ((s : ℂ) + 1) / 2 + 3 / 10,
           ((s : ℂ) + 1) / 2 + 2 / 5, ((s : ℂ) + 1) / 2 + 3 / 5, ((s : ℂ) + 1) / 2 + 7 / 10,
           ((s : ℂ) + 1) / 2 + 4 / 5, ((s : ℂ) + 1) / 2 + 9 / 10, ((s : ℂ) + 1) - 3 / 10,
           ((s : ℂ) + 1) - 1 / 10, ((s : ℂ) + 1) + 1 / 10, ((s : ℂ) + 1) + 3 / 10,
           ((s : ℂ) + 1) + 1 / 2]
          [2 / 5, 3 / 5, 4 / 5, 6 / 5, ((s : ℂ) + 1) / 2 - 1 / 20, ((s : ℂ) + 1) / 2 + 1 / 20,
           ((s : ℂ) + 1) / 2 + 3 / 20, ((s : ℂ) + 1) / 2 + 1 / 4, ((s : ℂ) + 1) / 2 + 7 / 20,
           ((s : ℂ) + 1) / 2 + 9 / 20, ((s : ℂ) + 1) / 2 + 11 / 20, ((s : ℂ) + 1) / 2 + 13 / 20,
           ((s : ℂ) + 1) / 2 + 3 / 4, ((s : ℂ) + 1) / 2 + 17 / 20]).subst
          (C (-(1 / 4096 : ℂ)) * X ^ 2)) +
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (5 * (s + 1) - 4) *
          (Complex.Gamma (5 * ((s : ℂ) + 1) - 5 / 2) /
            (16 * Complex.Gamma (5 * ((s : ℂ) + 1) - 1 / 2))) *
          (((5 * (s + 1)).factorial : ℂ) /
            ((2 : ℂ) * ((5 * (s + 1) - 4).factorial : ℂ)))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) / 2 + 1 / 10, ((s : ℂ) + 1) / 2 + 1 / 5, ((s : ℂ) + 1) / 2 + 3 / 10,
           ((s : ℂ) + 1) / 2 + 2 / 5, ((s : ℂ) + 1) / 2 + 3 / 5, ((s : ℂ) + 1) / 2 + 7 / 10,
           ((s : ℂ) + 1) / 2 + 4 / 5, ((s : ℂ) + 1) / 2 + 9 / 10, ((s : ℂ) + 1) - 1 / 2,
           ((s : ℂ) + 1) - 3 / 10, ((s : ℂ) + 1) - 1 / 10, ((s : ℂ) + 1) + 1 / 10,
           ((s : ℂ) + 1) + 3 / 10]
          [3 / 5, 4 / 5, 6 / 5, 7 / 5, ((s : ℂ) + 1) / 2 - 1 / 20, ((s : ℂ) + 1) / 2 + 1 / 20,
           ((s : ℂ) + 1) / 2 + 3 / 20, ((s : ℂ) + 1) / 2 + 1 / 4, ((s : ℂ) + 1) / 2 + 7 / 20,
           ((s : ℂ) + 1) / 2 + 9 / 20, ((s : ℂ) + 1) / 2 + 11 / 20, ((s : ℂ) + 1) / 2 + 13 / 20,
           ((s : ℂ) + 1) / 2 + 3 / 4, ((s : ℂ) + 1) / 2 + 17 / 20]).subst
          (C (-(1 / 4096 : ℂ)) * X ^ 2)) -
      (∑' s : ℕ, C (((s + 2).factorial : ℂ)⁻¹ * x ^ (5 * (s + 2) - 6) *
          (Complex.Gamma (5 * ((s : ℂ) + 2) - 7 / 2) /
            (64 * Complex.Gamma (5 * ((s : ℂ) + 2) - 1 / 2))) *
          (((5 * (s + 2)).factorial : ℂ) /
            ((6 : ℂ) * ((5 * (s + 2) - 6).factorial : ℂ)))) * X ^ (s + 2) *
        (hypergeomSeries
          [((s : ℂ) + 2) / 2 + 1 / 10, ((s : ℂ) + 2) / 2 + 1 / 5, ((s : ℂ) + 2) / 2 + 3 / 10,
           ((s : ℂ) + 2) / 2 + 2 / 5, ((s : ℂ) + 2) / 2 + 3 / 5, ((s : ℂ) + 2) / 2 + 7 / 10,
           ((s : ℂ) + 2) / 2 + 4 / 5, ((s : ℂ) + 2) / 2 + 9 / 10, ((s : ℂ) + 2) - 7 / 10,
           ((s : ℂ) + 2) - 1 / 2, ((s : ℂ) + 2) - 3 / 10, ((s : ℂ) + 2) - 1 / 10,
           ((s : ℂ) + 2) + 1 / 10]
          [4 / 5, 6 / 5, 7 / 5, 8 / 5, ((s : ℂ) + 2) / 2 - 1 / 20, ((s : ℂ) + 2) / 2 + 1 / 20,
           ((s : ℂ) + 2) / 2 + 3 / 20, ((s : ℂ) + 2) / 2 + 1 / 4, ((s : ℂ) + 2) / 2 + 7 / 20,
           ((s : ℂ) + 2) / 2 + 9 / 20, ((s : ℂ) + 2) / 2 + 11 / 20, ((s : ℂ) + 2) / 2 + 13 / 20,
           ((s : ℂ) + 2) / 2 + 3 / 4, ((s : ℂ) + 2) / 2 + 17 / 20]).subst
          (C (-(1 / 4096 : ℂ)) * X ^ 2)) +
      (∑' s : ℕ, C (((s + 2).factorial : ℂ)⁻¹ * x ^ (5 * (s + 2) - 8) *
          (Complex.Gamma (5 * ((s : ℂ) + 2) - 9 / 2) /
            (256 * Complex.Gamma (5 * ((s : ℂ) + 2) - 1 / 2))) *
          (((5 * (s + 2)).factorial : ℂ) /
            ((24 : ℂ) * ((5 * (s + 2) - 8).factorial : ℂ)))) * X ^ (s + 2) *
        (hypergeomSeries
          [((s : ℂ) + 2) / 2 + 1 / 10, ((s : ℂ) + 2) / 2 + 1 / 5, ((s : ℂ) + 2) / 2 + 3 / 10,
           ((s : ℂ) + 2) / 2 + 2 / 5, ((s : ℂ) + 2) / 2 + 3 / 5, ((s : ℂ) + 2) / 2 + 7 / 10,
           ((s : ℂ) + 2) / 2 + 4 / 5, ((s : ℂ) + 2) / 2 + 9 / 10, ((s : ℂ) + 2) - 9 / 10,
           ((s : ℂ) + 2) - 7 / 10, ((s : ℂ) + 2) - 1 / 2, ((s : ℂ) + 2) - 3 / 10,
           ((s : ℂ) + 2) - 1 / 10]
          [6 / 5, 7 / 5, 8 / 5, 9 / 5, ((s : ℂ) + 2) / 2 - 1 / 20, ((s : ℂ) + 2) / 2 + 1 / 20,
           ((s : ℂ) + 2) / 2 + 3 / 20, ((s : ℂ) + 2) / 2 + 1 / 4, ((s : ℂ) + 2) / 2 + 7 / 20,
           ((s : ℂ) + 2) / 2 + 9 / 20, ((s : ℂ) + 2) / 2 + 11 / 20, ((s : ℂ) + 2) / 2 + 13 / 20,
           ((s : ℂ) + 2) / 2 + 3 / 4, ((s : ℂ) + 2) / 2 + 17 / 20]).subst
          (C (-(1 / 4096 : ℂ)) * X ^ 2)) := by
  conv_lhs => rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, sjLacunaryEGF_odd 2 x]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [sub_eq_add_neg]
  have harg : -(1 / (4 : ℂ) ^ (2 * 2 + 2)) = -(1 / 4096 : ℂ) := by norm_num
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_zero, harg]
    refine mul_subst_hypergeom_eq (by rw [show (2 * 2 + 1) * s = 5 * s by ring]) ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 5 s [0, 1, 2, 3, 5, 6, 7, 8] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 5 0 [0, 1, 2, 3] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (odd_term_zero_of_lt 2 x 1 fun s hs ↦ by omega)
        (odd_term_vanish 2 x 1), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 5) (β := 1) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 5 (s + 1) [0, 1, 2, 3, 5, 6, 7, 8] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 5 1 [0, 1, 2, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (odd_term_zero_of_lt 2 x 2 fun s hs ↦ by omega)
        (odd_term_vanish 2 x 2)]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 5) (β := 2) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 5 (s + 1) [0, 1, 2, 3, 5, 6, 7, 8] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 5 2 [0, 1, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 2 (odd_term_zero_of_lt 2 x 3 fun s hs ↦ by omega)
        (odd_term_vanish 2 x 3), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 5) (β := 3) (k := 2) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 5 (s + 2) [0, 1, 2, 3, 5, 6, 7, 8] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 5 3 [0, 2, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 2 (odd_term_zero_of_lt 2 x 4 fun s hs ↦ by omega)
        (odd_term_vanish 2 x 4)]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryOddTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 5) (β := 4) (k := 2) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryOddUpper_def,
        hermiteLacunaryOddUpper_filter_range 5 (s + 2) [0, 1, 2, 3, 5, 6, 7, 8] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring⟩
    · rw [sjLacunaryOddLower_def, hermiteLacunaryLower_filter_range 5 4 [1, 2, 3, 4] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring⟩

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{6,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_six_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 6 0 x =
      (∑' s : ℕ, C ((s.factorial : ℂ)⁻¹ * x ^ (6 * s)) * X ^ s *
        (hypergeomSeries
          [(s : ℂ) + 1 / 6, (s : ℂ) + 1 / 3, (s : ℂ) + 1 / 2, (s : ℂ) + 2 / 3,
           (s : ℂ) + 5 / 6, 2 * (s : ℂ) - 1 / 6, 2 * (s : ℂ) + 1 / 6, 2 * (s : ℂ) + 1 / 2]
          [1 / 3, 2 / 3, (s : ℂ) - 1 / 12, (s : ℂ) + 1 / 12, (s : ℂ) + 1 / 4,
           (s : ℂ) + 5 / 12, (s : ℂ) + 7 / 12, (s : ℂ) + 3 / 4]).subst
          (C (-(1 / 64 : ℂ)) * X)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (6 * (s + 1) - 2) *
          (Complex.Gamma (6 * ((s : ℂ) + 1) - 3 / 2) /
            (4 * Complex.Gamma (6 * ((s : ℂ) + 1) - 1 / 2))) *
          (((6 * (s + 1)).factorial : ℂ) / ((6 * (s + 1) - 2).factorial : ℂ))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 6, ((s : ℂ) + 1) + 1 / 3, ((s : ℂ) + 1) + 1 / 2,
           ((s : ℂ) + 1) + 2 / 3, ((s : ℂ) + 1) + 5 / 6, 2 * ((s : ℂ) + 1) - 1 / 2,
           2 * ((s : ℂ) + 1) - 1 / 6, 2 * ((s : ℂ) + 1) + 1 / 6]
          [2 / 3, 4 / 3, ((s : ℂ) + 1) - 1 / 12, ((s : ℂ) + 1) + 1 / 12,
           ((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 5 / 12, ((s : ℂ) + 1) + 7 / 12,
           ((s : ℂ) + 1) + 3 / 4]).subst (C (-(1 / 64 : ℂ)) * X)) +
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (6 * (s + 1) - 4) *
          (Complex.Gamma (6 * ((s : ℂ) + 1) - 5 / 2) /
            (16 * Complex.Gamma (6 * ((s : ℂ) + 1) - 1 / 2))) *
          (((6 * (s + 1)).factorial : ℂ) /
            ((2 : ℂ) * ((6 * (s + 1) - 4).factorial : ℂ)))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 6, ((s : ℂ) + 1) + 1 / 3, ((s : ℂ) + 1) + 1 / 2,
           ((s : ℂ) + 1) + 2 / 3, ((s : ℂ) + 1) + 5 / 6, 2 * ((s : ℂ) + 1) - 5 / 6,
           2 * ((s : ℂ) + 1) - 1 / 2, 2 * ((s : ℂ) + 1) - 1 / 6]
          [4 / 3, 5 / 3, ((s : ℂ) + 1) - 1 / 12, ((s : ℂ) + 1) + 1 / 12,
           ((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 5 / 12, ((s : ℂ) + 1) + 7 / 12,
           ((s : ℂ) + 1) + 3 / 4]).subst (C (-(1 / 64 : ℂ)) * X)) := by
  conv_lhs => rw [show (6 : ℕ) = 2 * 3 by norm_num, sjLacunaryEGF_even (T := 3) (by omega) x]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [sub_eq_add_neg]
  have harg : (-(1 / 4 : ℂ)) ^ 3 = -(1 / 64 : ℂ) := by norm_num
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_zero, harg]
    refine mul_subst_hypergeom_eq (by rw [show 2 * 3 * s = 6 * s by ring]) ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 3 0 [0, 1] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 3 x 1 fun s hs ↦ by omega)
        (even_term_vanish 3 x 1), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 6) (β := 1) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 3 1 [0, 2] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 3 x 2 fun s hs ↦ by omega)
        (even_term_vanish 3 x 2)]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 6) (β := 2) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 3 2 [1, 2] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

/-- Table A2: explicit hypergeometric series representation of
`\mathcal{G}_{8,0}(\lambda; x)`. -/
theorem sjLacunaryEGF_eight_zero_hypergeom (x : ℂ) :
    sjLacunaryEGF 8 0 x =
      (∑' s : ℕ, C ((s.factorial : ℂ)⁻¹ * x ^ (8 * s)) * X ^ s *
        (hypergeomSeries
          [(s : ℂ) + 1 / 8, (s : ℂ) + 1 / 4, (s : ℂ) + 3 / 8, (s : ℂ) + 1 / 2,
           (s : ℂ) + 5 / 8, (s : ℂ) + 3 / 4, (s : ℂ) + 7 / 8, 2 * (s : ℂ) - 1 / 8,
           2 * (s : ℂ) + 1 / 8, 2 * (s : ℂ) + 3 / 8, 2 * (s : ℂ) + 5 / 8]
          [1 / 4, 1 / 2, 3 / 4, (s : ℂ) - 1 / 16, (s : ℂ) + 1 / 16, (s : ℂ) + 3 / 16,
           (s : ℂ) + 5 / 16, (s : ℂ) + 7 / 16, (s : ℂ) + 9 / 16, (s : ℂ) + 11 / 16,
           (s : ℂ) + 13 / 16]).subst (C (1 / 256 : ℂ) * X)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (8 * (s + 1) - 2) *
          (Complex.Gamma (8 * ((s : ℂ) + 1) - 3 / 2) /
            (4 * Complex.Gamma (8 * ((s : ℂ) + 1) - 1 / 2))) *
          (((8 * (s + 1)).factorial : ℂ) / ((8 * (s + 1) - 2).factorial : ℂ))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 8, ((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 3 / 8,
           ((s : ℂ) + 1) + 1 / 2, ((s : ℂ) + 1) + 5 / 8, ((s : ℂ) + 1) + 3 / 4,
           ((s : ℂ) + 1) + 7 / 8, 2 * ((s : ℂ) + 1) - 3 / 8, 2 * ((s : ℂ) + 1) - 1 / 8,
           2 * ((s : ℂ) + 1) + 1 / 8, 2 * ((s : ℂ) + 1) + 3 / 8]
          [1 / 2, 3 / 4, 5 / 4, ((s : ℂ) + 1) - 1 / 16, ((s : ℂ) + 1) + 1 / 16,
           ((s : ℂ) + 1) + 3 / 16, ((s : ℂ) + 1) + 5 / 16, ((s : ℂ) + 1) + 7 / 16,
           ((s : ℂ) + 1) + 9 / 16, ((s : ℂ) + 1) + 11 / 16, ((s : ℂ) + 1) + 13 / 16]).subst
          (C (1 / 256 : ℂ) * X)) +
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (8 * (s + 1) - 4) *
          (Complex.Gamma (8 * ((s : ℂ) + 1) - 5 / 2) /
            (16 * Complex.Gamma (8 * ((s : ℂ) + 1) - 1 / 2))) *
          (((8 * (s + 1)).factorial : ℂ) /
            ((2 : ℂ) * ((8 * (s + 1) - 4).factorial : ℂ)))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 8, ((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 3 / 8,
           ((s : ℂ) + 1) + 1 / 2, ((s : ℂ) + 1) + 5 / 8, ((s : ℂ) + 1) + 3 / 4,
           ((s : ℂ) + 1) + 7 / 8, 2 * ((s : ℂ) + 1) - 5 / 8, 2 * ((s : ℂ) + 1) - 3 / 8,
           2 * ((s : ℂ) + 1) - 1 / 8, 2 * ((s : ℂ) + 1) + 1 / 8]
          [3 / 4, 5 / 4, 3 / 2, ((s : ℂ) + 1) - 1 / 16, ((s : ℂ) + 1) + 1 / 16,
           ((s : ℂ) + 1) + 3 / 16, ((s : ℂ) + 1) + 5 / 16, ((s : ℂ) + 1) + 7 / 16,
           ((s : ℂ) + 1) + 9 / 16, ((s : ℂ) + 1) + 11 / 16, ((s : ℂ) + 1) + 13 / 16]).subst
          (C (1 / 256 : ℂ) * X)) -
      (∑' s : ℕ, C (((s + 1).factorial : ℂ)⁻¹ * x ^ (8 * (s + 1) - 6) *
          (Complex.Gamma (8 * ((s : ℂ) + 1) - 7 / 2) /
            (64 * Complex.Gamma (8 * ((s : ℂ) + 1) - 1 / 2))) *
          (((8 * (s + 1)).factorial : ℂ) /
            ((6 : ℂ) * ((8 * (s + 1) - 6).factorial : ℂ)))) * X ^ (s + 1) *
        (hypergeomSeries
          [((s : ℂ) + 1) + 1 / 8, ((s : ℂ) + 1) + 1 / 4, ((s : ℂ) + 1) + 3 / 8,
           ((s : ℂ) + 1) + 1 / 2, ((s : ℂ) + 1) + 5 / 8, ((s : ℂ) + 1) + 3 / 4,
           ((s : ℂ) + 1) + 7 / 8, 2 * ((s : ℂ) + 1) - 7 / 8, 2 * ((s : ℂ) + 1) - 5 / 8,
           2 * ((s : ℂ) + 1) - 3 / 8, 2 * ((s : ℂ) + 1) - 1 / 8]
          [5 / 4, 3 / 2, 7 / 4, ((s : ℂ) + 1) - 1 / 16, ((s : ℂ) + 1) + 1 / 16,
           ((s : ℂ) + 1) + 3 / 16, ((s : ℂ) + 1) + 5 / 16, ((s : ℂ) + 1) + 7 / 16,
           ((s : ℂ) + 1) + 9 / 16, ((s : ℂ) + 1) + 11 / 16, ((s : ℂ) + 1) + 13 / 16]).subst
          (C (1 / 256 : ℂ) * X)) := by
  conv_lhs => rw [show (8 : ℕ) = 2 * 4 by norm_num, sjLacunaryEGF_even (T := 4) (by omega) x]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [sub_eq_add_neg]
  have harg : (-(1 / 4 : ℂ)) ^ 4 = (1 / 256 : ℂ) := by norm_num
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_zero, harg]
    refine mul_subst_hypergeom_eq (by rw [show 2 * 4 * s = 8 * s by ring]) ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 4 0 [0, 1, 2] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 4 x 1 fun s hs ↦ by omega)
        (even_term_vanish 4 x 1), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 8) (β := 1) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 4 1 [0, 1, 3] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 4 x 2 fun s hs ↦ by omega)
        (even_term_vanish 4 x 2)]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 8) (β := 2) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 4 2 [0, 2, 3] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · rw [tsum_shift_of_vanish 1 (even_term_zero_of_lt 4 x 3 fun s hs ↦ by omega)
        (even_term_vanish 4 x 3), ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    rw [sjLacunaryEvenTerm_def, ite_eq_left (by omega),
      prefactor_eq_table (K := 8) (β := 3) (k := 1) s (by omega) x, harg]
    refine mul_subst_hypergeom_eq_neg
      (by (conv_lhs => norm_num [Nat.factorial]); (conv_rhs => norm_num [Nat.factorial]); ring)
      ?_ ?_
    · rw [sjLacunaryEvenUpper_def, hermiteLacunaryEvenUpper_def]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
    · rw [sjLacunaryEvenLower_def, hermiteLacunaryLower_filter_range 4 3 [1, 2, 3] (by decide)]
      simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq, and_true]
      refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring,
        by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

end Papers.arxiv_1810_09793
