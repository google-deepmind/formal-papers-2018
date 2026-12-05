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

public import Papers.arxiv_1810_12791.LocalChang
public import Papers.arxiv_1810_12791.MeasureAP

import PaperLib.Analysis.Fourier.WienerNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L^p$-Almost-Periodicity for Bohr-Compatible Measures

Formalizes Section 6 (Part 2: Theorem 6.7 `\label{thm:Lp-ap_BohrMeasures}`) of Thomas F. Bloom and
Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"*
(`arXiv:1810.12791`, Discrete Analysis 2019:4):

- **Bohr-compatible measure almost-periodicity (`almostPeriodicity_bohrCompatible`)**: given subsets
  $A, L$ of a finite abelian group $G$ with $\eta = |A|/|L| \le 1$, a regular Bohr set $B$ of
  rank $d$ and radius $\rho > 0$, an $r B$-invariant pair of finite measures $(\nu, \mu)$ with
  $r \ge C_0 \log(2 / (\delta \eta))$, and $S \subseteq B$ with $|A + S| \le K |A|$, there is a
  regular sub-Bohr set $B' \le B$ of rank $\le d + d'$ and radius
  $\ge c_r \min(\rho, 2) \delta \eta^{1/2} / (\max(1, d)^2 d')$ such that every $t \in B'$ is an
  $L^{2m}(\nu)$-almost-period of $\mu_A * 1_L$.

## Main declarations

- `Papers.arxiv_1810_12791.almostPeriodicity_bohrCompatible`

## Source correspondence

Source: `bloomsisask2019.tex` (`arXiv:1810.12791`):
- Section 6, Theorem 6.7 (`\label{thm:Lp-ap_BohrMeasures}`, lines 602–645):
  `almostPeriodicity_bohrCompatible`.

## Formalization notes

- In Theorem 6.7 (`\label{thm:Lp-ap_BohrMeasures}`, line 603), the source inherits Lemma 6.6's
  radius bound without noting the standing chordal radius cap $\rho \le 2$ (from Lemma 4.2) or
  guarding $d = 0$. Here we state the radius lower bound with $\min(\rho, 2)$ and
  $\max(1, d)^2 d'$, which agrees with $\rho \delta \eta^{1/2} / (d^2 d')$ whenever $\rho \le 2$
  and $d \ge 1$.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Convolution Iteration and Fourier Smoothing -/

section FourierSmoothing

private noncomputable def iterAddConv {G : Type*} [AddCommGroup G] [Fintype G]
    (u : G → ℝ) : ℕ → (G → ℝ)
  | 0 => fun x ↦ by classical exact if x = 0 then 1 else 0
  | n + 1 => addConv (iterAddConv u n) u

private lemma iterAddConv_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    {u : G → ℝ} (hu : ∀ x, 0 ≤ u x) : ∀ n x, 0 ≤ iterAddConv u n x
  | 0, x => by classical dsimp [iterAddConv]; split_ifs <;> norm_num
  | n + 1, x => addConv_nonneg (iterAddConv_nonneg hu n) hu x

private lemma sum_iterAddConv {G : Type*} [AddCommGroup G] [Fintype G]
    {u : G → ℝ} (hu : ∑ x : G, u x = 1) : ∀ n, ∑ x : G, iterAddConv u n x = 1
  | 0 => by classical simp [iterAddConv]
  | n + 1 => by
      simp only [iterAddConv, addConv]
      rw [Finset.sum_comm]
      have hinner (y : G) : ∑ x : G, iterAddConv u n y * u (x - y) = iterAddConv u n y := by
        rw [← Finset.mul_sum]
        have hsh : ∑ x : G, u (x - y) = 1 :=
          (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl).trans hu
        rw [hsh, mul_one]
      simp_rw [hinner]
      exact sum_iterAddConv hu n

private lemma addConv_iterAddConv_right {G : Type*} [AddCommGroup G] [Fintype G]
    (g u : G → ℝ) : ∀ (n : ℕ) (x : G),
      addConv g (iterAddConv u n) x =
        ∑ f : Fin n → G, (∏ i : Fin n, u (f i)) * g (x - ∑ i : Fin n, f i)
  | 0, x => by
      classical
      simp only [iterAddConv, addConv_def, mul_ite, mul_one, mul_zero, Finset.univ_unique]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [sub_eq_zero, hy.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
  | n + 1, x => by
      have ih := addConv_iterAddConv_right g u n
      have hassoc : addConv g (iterAddConv u (n + 1)) x =
          addConv (addConv g (iterAddConv u n)) u x := by
        rw [iterAddConv, ← addConv_assoc]
      rw [hassoc, addConv_def]
      simp_rw [ih]
      conv_rhs =>
        rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (n + 1) ↦ G)
          (fun p : G × (Fin n → G) ↦
            ((∏ i : Fin n, u (p.2 i)) * g ((x - p.1) - ∑ i : Fin n, p.2 i)) * u p.1)
          (fun f : Fin (n + 1) → G ↦ (∏ i : Fin (n + 1), u (f i)) * g (x - ∑ i : Fin (n + 1), f i))
          (fun p ↦ by
            simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc,
              Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc]
            rw [show x - ((∑ i : Fin n, p.2 i) + p.1) = (x - p.1) - ∑ i : Fin n, p.2 i by abel]
            ring)]
        rw [← Finset.univ_product_univ, Finset.sum_product]
      refine (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_).symm
      simp only [Equiv.subLeft_apply, sub_sub_cancel, Finset.sum_mul]

private lemma normMeasLP_addConv_symm_sub_le {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] (g : G → ℝ) {T : Finset G} (hT : T.Nonempty)
    {ν : Measure G} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {B : ℝ}
    (hB : ∀ f : Fin n → G, (∀ i, f i ∈ T) → ∀ h : Fin n → G, (∀ i, h i ∈ T) →
      normMeasLP (fun x ↦ g (x + (∑ i, f i - ∑ i, h i)) - g x) ν (2 * m) ≤ B) :
    let σ := addConv (iterAddConv (normMeasFn T) n)
      (iterAddConv (normMeasFn (by classical exact -T)) n)
    normMeasLP (fun x ↦ addConv g σ x - g x) ν (2 * m) ≤ B := by
  classical
  intro σ
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
    linarith
  have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hnegT : (-T).Nonempty := hT.neg
  have hsum_u : ∑ x : G, normMeasFn T x = 1 := sum_normMeasFn hT
  have hsum_v : ∑ x : G, normMeasFn (-T) x = 1 := sum_normMeasFn hnegT
  have hdiff_eq : (fun x : G ↦ addConv g σ x - g x) =
      ∑ p : (Fin n → G) × (Fin n → G),
        (fun x : G ↦ ((∏ i, normMeasFn T (p.1 i)) * ∏ i, normMeasFn (-T) (p.2 i)) *
          (g (x - (∑ i, p.1 i + ∑ i, p.2 i)) - g x)) := by
    ext x
    simp only [Finset.sum_apply, σ, ← addConv_assoc,
      addConv_iterAddConv_right _ (normMeasFn (-T)) n x,
      addConv_iterAddConv_right g (normMeasFn T) n, ← Finset.univ_product_univ,
      Finset.sum_product]
    have hg_split : g x = ∑ h : Fin n → G, ∑ f : Fin n → G,
        ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) * g x := by
      have hp1 : ∑ h : Fin n → G, ∏ i, normMeasFn (-T) (h i) = 1 := by
        rw [← Fintype.prod_sum]; simp [hsum_v]
      have hp2 : ∑ f : Fin n → G, ∏ i, normMeasFn T (f i) = 1 := by
        rw [← Fintype.prod_sum]; simp [hsum_u]
      calc g x = (∑ h : Fin n → G, ∏ i, normMeasFn (-T) (h i)) *
              ((∑ f : Fin n → G, ∏ i, normMeasFn T (f i)) * g x) := by
            rw [hp1, hp2, one_mul, one_mul]
        _ = ∑ h : Fin n → G, ∑ f : Fin n → G,
              ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) * g x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ ↦ by ring
    have h_sum_rewrite : (∑ h : Fin n → G, (∏ i, normMeasFn (-T) (h i)) *
          ∑ f : Fin n → G, (∏ i, normMeasFn T (f i)) * g (x - ∑ i, h i - ∑ i, f i)) =
        ∑ h : Fin n → G, ∑ f : Fin n → G,
          ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) *
            g (x - ∑ i, h i - ∑ i, f i) := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    have h_lhs : (∑ h : Fin n → G, (∏ i, normMeasFn (-T) (h i)) *
          ∑ f : Fin n → G, (∏ i, normMeasFn T (f i)) * g (x - ∑ i, h i - ∑ i, f i)) - g x =
        ∑ h : Fin n → G, ∑ f : Fin n → G,
          ((∏ i, normMeasFn T (f i)) * ∏ i, normMeasFn (-T) (h i)) *
            (g (x - (∑ i, f i + ∑ i, h i)) - g x) := by
      calc (∑ h : Fin n → G, (∏ i, normMeasFn (-T) (h i)) *
              ∑ f : Fin n → G, (∏ i, normMeasFn T (f i)) * g (x - ∑ i, h i - ∑ i, f i)) - g x
          = (∑ h : Fin n → G, ∑ f : Fin n → G,
                ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) *
                  g (x - ∑ i, h i - ∑ i, f i)) - g x := by rw [h_sum_rewrite]
        _ = (∑ h : Fin n → G, ∑ f : Fin n → G,
                ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) *
                  g (x - ∑ i, h i - ∑ i, f i)) -
              ∑ h : Fin n → G, ∑ f : Fin n → G,
                ((∏ i, normMeasFn (-T) (h i)) * ∏ i, normMeasFn T (f i)) * g x :=
            congrArg₂ _ rfl hg_split
        _ = ∑ h : Fin n → G, ∑ f : Fin n → G,
              ((∏ i, normMeasFn T (f i)) * ∏ i, normMeasFn (-T) (h i)) *
                (g (x - (∑ i, f i + ∑ i, h i)) - g x) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [show x - ∑ i, h i - ∑ i, f i = x - (∑ i, f i + ∑ i, h i) by abel]
            ring
    exact h_lhs.trans Finset.sum_comm
  have htri : ∀ (s : Finset ((Fin n → G) × (Fin n → G)))
      (F : (Fin n → G) × (Fin n → G) → G → ℝ),
      normMeasLP (∑ p ∈ s, F p) ν (2 * m) ≤ ∑ p ∈ s, normMeasLP (F p) ν (2 * m) := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
      have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
      have hzero : (0 : ℝ) ^ (2 * (m : ℝ))⁻¹ = 0 := Real.zero_rpow (inv_ne_zero h2m0.ne')
      simp only [Finset.sum_empty, normMeasLP_def, Pi.zero_apply, norm_zero,
        Real.zero_rpow h2m0.ne', mul_zero, Finset.sum_const_zero, hzero, le_rfl]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (normMeasLP_add_le _ _ ν h2m1).trans (add_le_add_right ih _)
  have hscale : ∀ (c : ℝ) (hc : 0 ≤ c) (u : G → ℝ),
      normMeasLP (fun x ↦ c * u x) ν (2 * m) = c * normMeasLP u ν (2 * m) := by
    intro c hc u
    have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
    simp only [normMeasLP_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      Real.mul_rpow hc (abs_nonneg _)]
    have hterm : ∀ x : G,
        (ν {x}).toReal * (c ^ (2 * (m : ℝ)) * |u x| ^ (2 * (m : ℝ))) =
          c ^ (2 * (m : ℝ)) * ((ν {x}).toReal * |u x| ^ (2 * (m : ℝ))) := fun x ↦ by ring
    simp_rw [hterm]
    have hsum_nn : 0 ≤ ∑ x : G, (ν {x}).toReal * |u x| ^ (2 * (m : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hc _) hsum_nn,
      ← Real.rpow_mul hc, mul_inv_cancel₀ h2m0.ne', Real.rpow_one]
  rw [hdiff_eq]
  refine (htri Finset.univ _).trans ?_
  let piT : Finset (Fin n → G) := Fintype.piFinset fun _ ↦ T
  let piNegT : Finset (Fin n → G) := Fintype.piFinset fun _ ↦ -T
  have hsub_zero : ∀ p ∈ (Finset.univ : Finset ((Fin n → G) × (Fin n → G))) \ (piT ×ˢ piNegT),
      normMeasLP (fun x ↦ ((∏ i, normMeasFn T (p.1 i)) * ∏ i, normMeasFn (-T) (p.2 i)) *
        (g (x - (∑ i, p.1 i + ∑ i, p.2 i)) - g x)) ν (2 * m) = 0 := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    have hnot : ¬ (∀ i, p.1 i ∈ T) ∨ ¬ (∀ i, p.2 i ∈ -T) := by tauto
    have hcoeff0 : ((∏ i, normMeasFn T (p.1 i)) * ∏ i, normMeasFn (-T) (p.2 i)) = 0 := by
      rcases hnot with h1 | h2
      · push Not at h1; obtain ⟨i, hi⟩ := h1
        have hi0 : normMeasFn T (p.1 i) = 0 := by simp [normMeasFn_def, hi]
        rw [Finset.prod_eq_zero (f := fun i ↦ normMeasFn T (p.1 i)) (Finset.mem_univ i) hi0,
          zero_mul]
      · push Not at h2; obtain ⟨i, hi⟩ := h2
        have hi0 : normMeasFn (-T) (p.2 i) = 0 := by simp [normMeasFn_def, hi]
        rw [Finset.prod_eq_zero (f := fun i ↦ normMeasFn (-T) (p.2 i)) (Finset.mem_univ i) hi0,
          mul_zero]
    rw [hscale _ (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ normMeasFn_nonneg _ _)
      (Finset.prod_nonneg fun _ _ ↦ normMeasFn_nonneg _ _)), hcoeff0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (piT ×ˢ piNegT))
    (fun p _ hp ↦ hsub_zero p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩)), Finset.sum_product]
  calc ∑ f ∈ piT, ∑ h ∈ piNegT, normMeasLP (fun x ↦ ((∏ i, normMeasFn T (f i)) *
          ∏ i, normMeasFn (-T) (h i)) * (g (x - (∑ i, f i + ∑ i, h i)) - g x)) ν (2 * m)
      ≤ ∑ f ∈ piT, ∑ h ∈ piNegT,
          ((∏ i, normMeasFn T (f i)) * ∏ i, normMeasFn (-T) (h i)) * B := by
        refine Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun h hh ↦ ?_
        have hnn : 0 ≤ (∏ i, normMeasFn T (f i)) * ∏ i, normMeasFn (-T) (h i) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ normMeasFn_nonneg _ _)
            (Finset.prod_nonneg fun _ _ ↦ normMeasFn_nonneg _ _)
        rw [hscale _ hnn]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        have hfT : ∀ i, f i ∈ T := Fintype.mem_piFinset.mp hf
        have hhT : ∀ i, -h i ∈ T := fun i ↦ by
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_neg.mp (Fintype.mem_piFinset.mp hh i)
          rw [← hy_eq, neg_neg]
          exact hy
        have heq : -(∑ i, f i + ∑ i, h i) = ∑ i, (-h i) - ∑ i, f i := by
          simp only [Finset.sum_neg_distrib]; abel
        simpa only [sub_eq_add_neg, heq] using hB (fun i ↦ -h i) hhT f hfT
    _ = (∑ f ∈ piT, ∏ i, normMeasFn T (f i)) * (∑ h ∈ piNegT, ∏ i, normMeasFn (-T) (h i)) * B := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 1 * 1 * B := by
        have h1 : ∑ f ∈ piT, ∏ i, normMeasFn T (f i) = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ piT) fun f _ hf ↦ ?_]
          · rw [← Fintype.prod_sum]; simp [hsum_u]
          · rw [Fintype.mem_piFinset] at hf; push Not at hf; obtain ⟨i, hi⟩ := hf
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [normMeasFn_def, hi])
        have h2 : ∑ h ∈ piNegT, ∏ i, normMeasFn (-T) (h i) = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ piNegT) fun h _ hh ↦ ?_]
          · rw [← Fintype.prod_sum]; simp [hsum_v]
          · rw [Fintype.mem_piFinset] at hh; push Not at hh; obtain ⟨i, hi⟩ := hh
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [normMeasFn_def, hi])
        rw [h1, h2]
    _ = B := by ring

private lemma fourierTransform_addConv_ofReal {G : Type*} [AddCommGroup G] [Fintype G]
    (u v : G → ℝ) (ψ : AddChar G ℂ) :
    AddChar.fourierTransform (fun x : G ↦ ((addConv u v x : ℝ) : ℂ)) ψ =
      (∑ y : G, (u y : ℂ) * ψ (-y)) * AddChar.fourierTransform (fun x : G ↦ (v x : ℂ)) ψ := by
  simp only [AddChar.fourierTransform_apply, addConv_def, Complex.ofReal_sum, Complex.ofReal_mul,
    Fintype.expect_eq_sum_div_card]
  rw [← mul_div_assoc]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  have harg : -x = -y + -(x - y) := by abel
  rw [harg, ψ.map_add_eq_mul]
  ring

private lemma sum_normMeasFn_mul_char_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ∑ y : G, (normMeasFn A y : ℂ) * ψ (-y) = (#A : ℂ)⁻¹ * star (ψ.charSum A) := by
  classical
  simp only [normMeasFn_def, indFn_def, AddChar.charSum_def, star_sum, ← ψ.map_neg_eq_conj,
    RCLike.star_def]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [hy, div_eq_inv_mul]
  · intro y _ hy; simp [hy]

private lemma sum_iterAddConv_normMeasFn_char_neg {G : Type*} [AddCommGroup G] [Fintype G]
    (T : Finset G) (ψ : AddChar G ℂ) : ∀ n : ℕ,
      ∑ y : G, (iterAddConv (normMeasFn T) n y : ℂ) * ψ (-y) =
        ((#T : ℂ)⁻¹ * star (ψ.charSum T)) ^ n
  | 0 => by
      classical
      simp only [iterAddConv, pow_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  | n + 1 => by
      have ih := sum_iterAddConv_normMeasFn_char_neg T ψ n
      simp only [iterAddConv, addConv_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner (y : G) : ∑ x : G,
          (iterAddConv (normMeasFn T) n y : ℂ) * (normMeasFn T (x - y) : ℂ) * ψ (-x) =
          ((iterAddConv (normMeasFn T) n y : ℂ) * ψ (-y)) *
            ∑ z : G, (normMeasFn T z : ℂ) * ψ (-z) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
        simp only [Equiv.subRight_apply]
        have harg : -x = -y + -(x - y) := by abel
        rw [harg, ψ.map_add_eq_mul]; ring
      simp_rw [hinner, ← Finset.sum_mul, ih, sum_normMeasFn_mul_char_neg, pow_succ]

private lemma fourier_smoothed_translate_sup_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {A L T : Finset G} (hA : A.Nonempty) (hL : L.Nonempty) (hT : T.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 8 / (δ * Real.sqrt ((#A : ℝ) / (#L : ℝ))) ≤ (4 : ℝ) ^ n)
    {t : G} (ht : ∀ ψ ∈ AddChar.largeSpectrum T (1 / 2),
      ‖ψ t - 1‖ ≤ δ * Real.sqrt ((#A : ℝ) / (#L : ℝ)) / 4) :
    let g := addConv (normMeasFn A) (indFn L)
    let σ := addConv (iterAddConv (normMeasFn T) n)
      (iterAddConv (normMeasFn (by classical exact -T)) n)
    finSupNorm (fun x ↦ addTranslateFn t (addConv g σ) x - addConv g σ x) ≤ δ / 2 := by
  classical
  intro g σ
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hLpos : (0 : ℝ) < (#L : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  let η : ℝ := (#A : ℝ) / (#L : ℝ)
  have hηpos : 0 < η := div_pos hApos hLpos
  let h : G → ℂ := fun x ↦ ((addConv g σ x : ℝ) : ℂ)
  have hhat (ψ : AddChar G ℂ) :
      AddChar.fourierTransform h ψ =
        ((#A : ℂ)⁻¹ * star (ψ.charSum A)) *
          ((Fintype.card G : ℂ)⁻¹ * star (ψ.charSum L)) *
          (((‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) : ℝ) : ℂ) := by
    have h1 := fourierTransform_addConv_ofReal g σ ψ
    have h2 := fourierTransform_addConv_ofReal (normMeasFn A) (indFn L) ψ
    have h3 := fourierTransform_addConv_ofReal
      (iterAddConv (normMeasFn T) n) (iterAddConv (normMeasFn (-T)) n) ψ
    have hL_ind : (fun x : G ↦ (indFn L x : ℂ)) = Set.indicator (L : Set G) (1 : G → ℂ) := by
      ext x; by_cases hx : x ∈ L <;> simp [hx]
    have hL_ft := AddChar.fourierTransform_indicator_eq_inv_card_mul_star_charSum L ψ
    rw [← hL_ind] at hL_ft
    have hσ_hat : AddChar.fourierTransform (fun x : G ↦ (σ x : ℂ)) ψ =
        (Fintype.card G : ℂ)⁻¹ * (((‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) : ℝ) : ℂ) := by
      dsimp [σ]
      rw [h3]
      have hs1 : ∑ y : G, (iterAddConv (normMeasFn T) n y : ℂ) * ψ (-y) =
          ((#T : ℂ)⁻¹ * star (ψ.charSum T)) ^ n := sum_iterAddConv_normMeasFn_char_neg T ψ n
      have hs2 : AddChar.fourierTransform (fun x : G ↦ (iterAddConv (normMeasFn (-T)) n x : ℂ)) ψ =
          (Fintype.card G : ℂ)⁻¹ * (((#T : ℂ)⁻¹ * ψ.charSum T) ^ n) := by
        rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        congr 1
        rw [sum_iterAddConv_normMeasFn_char_neg (-T) ψ n, Finset.card_neg,
          AddChar.charSum_neg, star_star]
      rw [hs1, hs2]
      have hpair : ((#T : ℂ)⁻¹ * star (ψ.charSum T)) * ((#T : ℂ)⁻¹ * ψ.charSum T) =
          (((‖ψ.charSum T‖ / (#T : ℝ)) ^ 2 : ℝ) : ℂ) := by
        rw [show ((#T : ℂ)⁻¹ * star (ψ.charSum T)) * ((#T : ℂ)⁻¹ * ψ.charSum T) =
              (((#T : ℝ)⁻¹ : ℂ) ^ 2) * (star (ψ.charSum T) * ψ.charSum T) by push_cast; ring,
            RCLike.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        push_cast; ring
      calc (((#T : ℂ)⁻¹ * star (ψ.charSum T)) ^ n) *
              ((Fintype.card G : ℂ)⁻¹ * (((#T : ℂ)⁻¹ * ψ.charSum T) ^ n))
          = (Fintype.card G : ℂ)⁻¹ *
              ((((#T : ℂ)⁻¹ * star (ψ.charSum T)) ^ n) * (((#T : ℂ)⁻¹ * ψ.charSum T) ^ n)) := by
            ring
        _ = (Fintype.card G : ℂ)⁻¹ *
              ((((#T : ℂ)⁻¹ * star (ψ.charSum T)) * ((#T : ℂ)⁻¹ * ψ.charSum T)) ^ n) := by
            rw [← mul_pow]
        _ = (Fintype.card G : ℂ)⁻¹ * (((‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) : ℝ) : ℂ) := by
            rw [hpair, pow_mul]; norm_cast
    change AddChar.fourierTransform (fun x : G ↦ ((addConv g σ x : ℝ) : ℂ)) ψ = _
    have hGc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hg_sum : (∑ y : G, (g y : ℂ) * ψ (-y)) =
        (Fintype.card G : ℂ) * AddChar.fourierTransform (fun x : G ↦ (g x : ℂ)) ψ := by
      rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hGc]
    rw [h1, hg_sum]
    dsimp [g]
    rw [h2, sum_normMeasFn_mul_char_neg, hL_ft, hσ_hat]
    field_simp [hGc]
    simp only [RCLike.star_def]
    ring
  refine finSupNorm_le _ (by positivity) fun x ↦ ?_
  have hinv_diff : ((addTranslateFn t (addConv g σ) x - addConv g σ x : ℝ) : ℂ) =
      ∑ ψ : AddChar G ℂ, AddChar.fourierTransform h ψ * (ψ t - 1) * ψ x := by
    have h1 := congrFun (AddChar.invFourierTransform_fourierTransform (fun y ↦ h (y + t))) x
    have h2 := congrFun (AddChar.invFourierTransform_fourierTransform h) x
    simp only [AddChar.invFourierTransform_apply, AddChar.fourierTransform_translate_add] at h1 h2
    have hsub : h (x + t) - h x =
        ∑ ψ : AddChar G ℂ, AddChar.fourierTransform h ψ * (ψ t - 1) * ψ x := by
      rw [← h1, ← h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_; ring
    simpa only [h, addTranslateFn_apply, add_comm t x, Complex.ofReal_sub] using hsub
  have hnorm_eq : ‖addTranslateFn t (addConv g σ) x - addConv g σ x‖ =
      ‖((addTranslateFn t (addConv g σ) x - addConv g σ x : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hinv_diff]
  have hterm_le (ψ : AddChar G ℂ) :
      ‖AddChar.fourierTransform h ψ * (ψ t - 1) * ψ x‖ ≤
        (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
          (‖ψ.charSum A‖ * ‖ψ.charSum L‖) := by
    rw [norm_mul, norm_mul, hhat ψ, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      RCLike.star_def, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _),
      ψ.norm_apply x, mul_one]
    have hspec : (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) * ‖ψ t - 1‖ ≤ δ * Real.sqrt η / 4 := by
      by_cases hmem : ψ ∈ AddChar.largeSpectrum T (1 / 2)
      · have hr1 : ‖ψ.charSum T‖ / (#T : ℝ) ≤ 1 :=
          (div_le_one hTpos).mpr (AddChar.norm_charSum_le_card ψ T)
        calc (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) * ‖ψ t - 1‖
            ≤ 1 ^ (2 * n) * (δ * Real.sqrt η / 4) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hr1 _) (ht ψ hmem) (norm_nonneg _)
                (pow_nonneg zero_le_one _)
          _ = δ * Real.sqrt η / 4 := by ring
      · rw [AddChar.mem_largeSpectrum_iff, not_le] at hmem
        have hr_half : ‖ψ.charSum T‖ / (#T : ℝ) ≤ 1 / 2 :=
          (div_le_iff₀ hTpos).mpr (by linarith)
        have hch2 : ‖ψ t - 1‖ ≤ 2 := by
          calc ‖ψ t - 1‖ ≤ ‖ψ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
        have hpow_le : (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) ≤ ((4 : ℝ) ^ n)⁻¹ := by
          calc (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n)
              ≤ (1 / 2 : ℝ) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hr_half _
            _ = ((1 / 2 : ℝ) ^ 2) ^ n := pow_mul _ 2 n
            _ = ((4 : ℝ)⁻¹) ^ n := by norm_num
            _ = ((4 : ℝ) ^ n)⁻¹ := inv_pow _ n
        have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have hinv_le : ((4 : ℝ) ^ n)⁻¹ ≤ δ * Real.sqrt η / 8 := by
          rw [inv_le_comm₀ h4n_pos (by positivity)]
          calc (δ * Real.sqrt η / 8)⁻¹ = 8 / (δ * Real.sqrt η) := by field_simp
            _ ≤ (4 : ℝ) ^ n := hn
        calc (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) * ‖ψ t - 1‖
            ≤ ((4 : ℝ) ^ n)⁻¹ * 2 := mul_le_mul hpow_le hch2 (norm_nonneg _) (by positivity)
          _ ≤ (δ * Real.sqrt η / 8) * 2 := by gcongr
          _ = δ * Real.sqrt η / 4 := by ring
    calc (#A : ℝ)⁻¹ * ‖ψ.charSum A‖ * ((Fintype.card G : ℝ)⁻¹ * ‖ψ.charSum L‖) *
            (‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) * ‖ψ t - 1‖
        = (#A : ℝ)⁻¹ * ‖ψ.charSum A‖ * ((Fintype.card G : ℝ)⁻¹ * ‖ψ.charSum L‖) *
            ((‖ψ.charSum T‖ / (#T : ℝ)) ^ (2 * n) * ‖ψ t - 1‖) := by ring
      _ ≤ (#A : ℝ)⁻¹ * ‖ψ.charSum A‖ * ((Fintype.card G : ℝ)⁻¹ * ‖ψ.charSum L‖) *
            (δ * Real.sqrt η / 4) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
      _ = (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
            (‖ψ.charSum A‖ * ‖ψ.charSum L‖) := by ring
  have hcs : ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ * ‖ψ.charSum L‖ ≤
      (Fintype.card G : ℝ) * Real.sqrt ((#A : ℝ) * (#L : ℝ)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ψ : AddChar G ℂ ↦ ‖ψ.charSum A‖) (fun ψ : AddChar G ℂ ↦ ‖ψ.charSum L‖)
    rw [AddChar.sum_norm_charSum_sq A, AddChar.sum_norm_charSum_sq L] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      show ((Fintype.card G : ℝ) * (#A : ℝ)) * ((Fintype.card G : ℝ) * (#L : ℝ)) =
        (Fintype.card G : ℝ) ^ 2 * ((#A : ℝ) * (#L : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hGpos.le] at hsqrt
    exact hsqrt
  calc ‖∑ ψ : AddChar G ℂ, AddChar.fourierTransform h ψ * (ψ t - 1) * ψ x‖
      ≤ ∑ ψ : AddChar G ℂ, ‖AddChar.fourierTransform h ψ * (ψ t - 1) * ψ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
          (‖ψ.charSum A‖ * ‖ψ.charSum L‖) :=
        Finset.sum_le_sum fun ψ _ ↦ hterm_le ψ
    _ = (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
          ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ * ‖ψ.charSum L‖ := by
        rw [← Finset.mul_sum]
    _ ≤ (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
          ((Fintype.card G : ℝ) * Real.sqrt ((#A : ℝ) * (#L : ℝ))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = δ / 4 := by
        have hsqrt_id : Real.sqrt η * Real.sqrt ((#A : ℝ) * (#L : ℝ)) = (#A : ℝ) := by
          dsimp [η]
          rw [← Real.sqrt_mul hηpos.le,
            show (#A : ℝ) / (#L : ℝ) * ((#A : ℝ) * (#L : ℝ)) = (#A : ℝ) ^ 2 by field_simp,
            Real.sqrt_sq hApos.le]
        calc (δ * Real.sqrt η / 4) / ((#A : ℝ) * (Fintype.card G : ℝ)) *
                ((Fintype.card G : ℝ) * Real.sqrt ((#A : ℝ) * (#L : ℝ)))
            = (δ / 4) * ((Real.sqrt η * Real.sqrt ((#A : ℝ) * (#L : ℝ))) / (#A : ℝ)) *
                ((Fintype.card G : ℝ) / (Fintype.card G : ℝ)) := by ring
          _ = (δ / 4) * ((#A : ℝ) / (#A : ℝ)) * ((Fintype.card G : ℝ) / (Fintype.card G : ℝ)) := by
              rw [hsqrt_id]
          _ = δ / 4 := by rw [div_self hApos.ne', div_self hGpos.ne', mul_one, mul_one]
    _ ≤ δ / 2 := by linarith

end FourierSmoothing

/-! ### Section 2: $L^p$-Almost-Periodicity for Bohr-Compatible Measures (Theorem 6.7) -/

section BohrCompatibleMeasures

/-- Measurable space on `Multiplicative G` pulled back from `G`. -/
local instance instMeasurableSpaceMultiplicative {G : Type*} [MeasurableSpace G] :
    MeasurableSpace (Multiplicative G) := ‹MeasurableSpace G›

/-- Measurable singleton class on `Multiplicative G` pulled back from `G`. -/
local instance instMeasurableSingletonClassMultiplicative {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] : MeasurableSingletonClass (Multiplicative G) :=
  ‹MeasurableSingletonClass G›

private noncomputable def toMulMeasure {G : Type*} [MeasurableSpace G] (μ : Measure G) :
    Measure (Multiplicative G) := μ

private instance instIsFiniteMeasureToMulMeasure {G : Type*} [MeasurableSpace G] (μ : Measure G)
    [h : IsFiniteMeasure μ] : IsFiniteMeasure (toMulMeasure μ) := h

private lemma normMeasLP_toMulMeasure {G E : Type*} [MeasurableSpace G] [Fintype G]
    [NormedAddCommGroup E] (f : G → E) (μ : Measure G) (p : ℝ) :
    normMeasLP (fun x : Multiplicative G ↦ f (Multiplicative.toAdd x)) (toMulMeasure μ) p =
      normMeasLP f μ p := by
  simp only [normMeasLP_def]
  congr 1
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl

private noncomputable def ofMulMeasure {G : Type*} [MeasurableSpace G]
    (μ : Measure (Multiplicative G)) : Measure G := μ

private instance instIsFiniteMeasureOfMulMeasure {G : Type*} [MeasurableSpace G]
    (μ : Measure (Multiplicative G)) [h : IsFiniteMeasure μ] :
    IsFiniteMeasure (ofMulMeasure μ) := h

private instance instIsFiniteMeasureTranslateMeasure {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (t : G) (μ : Measure G)
    [IsFiniteMeasure μ] : IsFiniteMeasure (translateMeasure t μ) := by
  let _ : DiscreteMeasurableSpace G := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  refine ⟨?_⟩
  rw [translateMeasure_apply t μ MeasurableSet.univ]
  exact measure_lt_top μ _

private lemma normMeasLP_ofMulMeasure {G E : Type*} [MeasurableSpace G] [Fintype G]
    [NormedAddCommGroup E] (f : G → E)
    (μ : Measure (Multiplicative G)) (p : ℝ) :
    normMeasLP f (ofMulMeasure μ) p =
      normMeasLP (fun x : Multiplicative G ↦ f (Multiplicative.toAdd x)) μ p := by
  simp only [normMeasLP_def]
  congr 1
  exact (Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl).symm

private lemma measure_coe_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) (s : Finset α) :
    m (s : Set α) = ∑ x ∈ s, m {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      Finset.sum_insert ha, ih]

private lemma measure_set_eq_sum_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) (X : Set α) :
    m X = ∑ x ∈ by classical exact Finset.univ.filter (· ∈ X), m {x} := by
  classical
  have hX : X = ((Finset.univ.filter (· ∈ X) : Finset α) : Set α) := by
    ext x; simp
  conv_lhs => rw [hX]
  exact measure_coe_finset m _

private noncomputable def translateSupWeight {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] (B : BohrSet G) (ν : Measure G) (x : Multiplicative G) : ℝ≥0∞ :=
  ⨆ t : B.toFinset,
    translateMeasure (Multiplicative.ofAdd (-t.1)) (toMulMeasure ν) {x}

private noncomputable def translateSupMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] (B : BohrSet G) (ν : Measure G) :
    Measure (Multiplicative G) :=
  Measure.sum fun x : Multiplicative G ↦ translateSupWeight B ν x • Measure.dirac x

private lemma translateSupMeasure_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (B : BohrSet G) (ν : Measure G)
    (X : Set (Multiplicative G)) :
    translateSupMeasure B ν X =
      ∑ x ∈ by classical exact Finset.univ.filter (· ∈ X), translateSupWeight B ν x := by
  classical
  dsimp [translateSupMeasure]
  rw [Measure.sum_apply_of_countable, tsum_eq_sum (s := Finset.univ) fun b hb ↦
    False.elim (hb (Finset.mem_univ b))]
  have hterm : ∀ x : Multiplicative G,
      (translateSupWeight B ν x • Measure.dirac x) X =
        if x ∈ X then translateSupWeight B ν x else 0 := fun x ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x (MeasurableSet.of_discrete)]
    by_cases hx : x ∈ X <;> simp [hx]
  simp_rw [hterm]
  exact (Finset.sum_filter (· ∈ X) (translateSupWeight B ν)).symm

private instance instIsFiniteMeasureTranslateSupMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (B : BohrSet G) (ν : Measure G)
    [IsFiniteMeasure ν] : IsFiniteMeasure (translateSupMeasure B ν) := by
  let _ : DiscreteMeasurableSpace (Multiplicative G) :=
    ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  refine ⟨?_⟩
  rw [translateSupMeasure_apply]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
  have hle : translateSupWeight B ν x ≤ toMulMeasure ν Set.univ :=
    iSup_le fun t ↦ by
      rw [translateMeasure_apply _ _ (measurableSet_singleton x)]
      exact measure_mono (Set.subset_univ _)
  exact lt_of_le_of_lt hle (measure_lt_top (toMulMeasure ν) Set.univ)

private lemma translate_le_translateSupMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (B : BohrSet G) (ν : Measure G)
    {t : G} (ht : t ∈ B.toFinset) :
    IsMeasureLe (translateMeasure (Multiplicative.ofAdd (-t)) (toMulMeasure ν))
      (translateSupMeasure B ν) := by
  classical
  intro X _
  rw [measure_set_eq_sum_filter, translateSupMeasure_apply]
  refine Finset.sum_le_sum (f := fun x : Multiplicative G ↦
      translateMeasure (Multiplicative.ofAdd (-t)) (toMulMeasure ν) {x}) fun x _ ↦ ?_
  exact le_iSup
    (f := fun s : B.toFinset ↦
      translateMeasure (Multiplicative.ofAdd (-s.1)) (toMulMeasure ν) {x})
    ⟨t, ht⟩

private lemma isSetInvariantPair_translateSupMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {B : BohrSet G} {S : Finset G}
    (hSB : S ⊆ B.toFinset) {ν μ : Measure G} {r n : ℕ} (hrn : 2 * n + 1 ≤ r)
    (hinv : IsAddSetInvariantPair (addPowFinset B.toFinset r : Set G) ν μ) :
    IsSetInvariantPair
      (by classical exact (powFinset (invMulFinset (S.image Multiplicative.ofAdd)) n :
        Set (Multiplicative G)))
      (translateSupMeasure B ν) (toMulMeasure μ) := by
  classical
  let _ : DiscreteMeasurableSpace (Multiplicative G) :=
    ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  intro u hu
  rw [Finset.mem_coe] at hu
  have hmem_fn : ∀ (k : ℕ) (w : Multiplicative G),
      w ∈ powFinset (invMulFinset (S.image Multiplicative.ofAdd)) k →
      ∃ (f h : Fin k → G), (∀ i, f i ∈ S) ∧ (∀ i, h i ∈ S) ∧
        w = Multiplicative.ofAdd (∑ i : Fin k, f i - ∑ i : Fin k, h i) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [powFinset_zero, Finset.mem_singleton] at hw
      refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      simpa using hw
    | succ k ih =>
      intro w hw
      rw [powFinset_succ, Finset.mem_mul] at hw
      obtain ⟨w₁, hw₁, d, hd, rfl⟩ := hw
      obtain ⟨f₁, h₁, hf₁, hh₁, rfl⟩ := ih w₁ hw₁
      rw [mem_invMulFinset_iff] at hd
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hd
      rw [Finset.mem_image] at ha₁ ha₂
      obtain ⟨s₁, hs₁, rfl⟩ := ha₁
      obtain ⟨s₂, hs₂, rfl⟩ := ha₂
      refine ⟨Fin.snoc f₁ s₂, Fin.snoc h₁ s₁, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hs₂
        · intro j; simpa using hf₁ j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hs₁
        · intro j; simpa using hh₁ j
      · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          ← ofAdd_neg, ← ofAdd_add]
        congr 1; abel
  obtain ⟨f, h, hf, hh, rfl⟩ := hmem_fn n u hu
  intro X hX
  rw [translateMeasure_apply _ _ hX, translateSupMeasure_apply, measure_set_eq_sum_filter]
  have himg_fin : (Finset.univ.filter (· ∈ (fun x : Multiplicative G ↦
      Multiplicative.ofAdd (∑ i : Fin n, f i - ∑ i : Fin n, h i) * x) '' X)) =
      (Finset.univ.filter (· ∈ X)).image (fun x : Multiplicative G ↦
        Multiplicative.ofAdd (∑ i : Fin n, f i - ∑ i : Fin n, h i) * x) := by
    ext y; simp
  rw [himg_fin, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel hab)]
  refine Finset.sum_le_sum (f := fun x : Multiplicative G ↦
      translateSupWeight B ν
        (Multiplicative.ofAdd (∑ i : Fin n, f i - ∑ i : Fin n, h i) * x)) fun x _ ↦ ?_
  refine iSup_le fun t ↦ ?_
  have hsing : translateMeasure (Multiplicative.ofAdd (-t.1)) (toMulMeasure ν)
      {Multiplicative.ofAdd (∑ i : Fin n, f i - ∑ i : Fin n, h i) * x} =
      translateMeasure
        (Multiplicative.ofAdd ((∑ i : Fin n, f i - ∑ i : Fin n, h i) - t.1))
        (toMulMeasure ν) {x} := by
    have hmul_eq : Multiplicative.ofAdd ((∑ i : Fin n, f i - ∑ i : Fin n, h i) - t.1) =
        Multiplicative.ofAdd (-t.1) *
          Multiplicative.ofAdd (∑ i : Fin n, f i - ∑ i : Fin n, h i) := by
      rw [← ofAdd_add]; congr 1; abel
    rw [hmul_eq, translateMeasure_mul,
      translateMeasure_apply _ _ (measurableSet_singleton x), Set.image_singleton]
  rw [hsing]
  have hsum_mem : ∀ (k : ℕ) (u : Fin k → G), (∀ i, u i ∈ B.toFinset) →
      ∑ i : Fin k, u i ∈ addPowFinset B.toFinset k := by
    intro k
    induction k with
    | zero =>
      intro u _
      simp [addPowFinset_zero]
    | succ k ih =>
      intro u hu
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
      have h2 : u (Fin.last k) ∈ addPowFinset B.toFinset 1 := by
        rw [addPowFinset_one]
        exact hu (Fin.last k)
      exact add_mem_addPowFinset h1 h2
  have hneg_mem : ∀ y ∈ B.toFinset, -y ∈ B.toFinset := by
    intro y hy
    have h1 : -y ∈ -B.toFinset := Finset.mem_neg.mpr ⟨y, hy, rfl⟩
    rwa [B.neg_toFinset] at h1
  have hf_sum := hsum_mem n f fun i ↦ hSB (hf i)
  have hh_sum := hsum_mem n (fun i ↦ -h i) fun i ↦ hneg_mem _ (hSB (hh i))
  have ht_neg : -t.1 ∈ addPowFinset B.toFinset 1 := by
    rw [addPowFinset_one]
    exact hneg_mem t.1 t.2
  have hmem_2n1 : (∑ i : Fin n, f i - ∑ i : Fin n, h i) - t.1 ∈
      addPowFinset B.toFinset (2 * n + 1) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      show 2 * n + 1 = n + n + 1 by omega]
    exact add_mem_addPowFinset (add_mem_addPowFinset hf_sum hh_sum) ht_neg
  have hmem_r : (∑ i : Fin n, f i - ∑ i : Fin n, h i) - t.1 ∈ addPowFinset B.toFinset r :=
    addPowFinset_mono_right B.zero_mem_toFinset hrn hmem_2n1
  exact hinv _ (Finset.mem_coe.mpr hmem_r) {x} (measurableSet_singleton x)

private lemma bohrCompatible_lp_triangle {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {g σ f : G → ℝ} {ν μ : Measure G} [IsFiniteMeasure ν]
    {m : ℕ} (hm : 1 ≤ m) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) {t : G}
    (hσ_0 : normMeasLP (fun x ↦ addConv g σ x - g x) ν (2 * m) ≤
      (ε / 2) * normMeasLP f μ m ^ (1 / 2 : ℝ) +
        (ε / 2) ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))))
    (hσ_t : normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - addTranslateFn t g x) ν (2 * m) ≤
      (ε / 2) * normMeasLP f μ m ^ (1 / 2 : ℝ) +
        (ε / 2) ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))))
    (hmid_sup : finSupNorm (fun x ↦ addTranslateFn t (addConv g σ) x - addConv g σ x) ≤ δ / 2) :
    normMeasLP (fun x ↦ g (x + t) - g x) ν (2 * m) ≤
      ε * normMeasLP f μ m ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) +
        δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
  have h2m1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have htri1 := normMeasLP_sub_le (fun x ↦ g (x + t)) (addTranslateFn t (addConv g σ)) g ν h2m1
  have htri2 := normMeasLP_sub_le (addTranslateFn t (addConv g σ)) (addConv g σ) g ν h2m1
  have hmid_lp : normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - addConv g σ x) ν (2 * m) ≤
      δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) := by
    have hlp := normMeasLP_le_finSupNorm_mul_l1
      (fun x ↦ addTranslateFn t (addConv g σ) x - addConv g σ x) ν h2m0
    rw [one_div]
    refine hlp.trans (mul_le_mul_of_nonneg_right (hmid_sup.trans (by linarith))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  set ε' : ℝ := (ε / 2) * normMeasLP f μ m ^ (1 / 2 : ℝ) +
    (ε / 2) ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ)))
  have h2ε'_le : 2 * ε' ≤
      ε * normMeasLP f μ m ^ (1 / 2 : ℝ) +
        ε ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) := by
    dsimp [ε']
    have hhalf2 : 2 * (ε / 2) ^ (2 - 1 / (m : ℝ)) ≤ ε ^ (2 - 1 / (m : ℝ)) := by
      have hpow_le1 : (1 / 2 : ℝ) ^ (2 - 1 / (m : ℝ)) ≤ 1 / 2 := by
        have hexp1 : 1 ≤ 2 - 1 / (m : ℝ) := by
          have hdiv1 : 1 / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hm1
          linarith
        calc (1 / 2 : ℝ) ^ (2 - 1 / (m : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp1
          _ = 1 / 2 := Real.rpow_one _
      have hsplit : (ε / 2) ^ (2 - 1 / (m : ℝ)) =
          (1 / 2 : ℝ) ^ (2 - 1 / (m : ℝ)) * ε ^ (2 - 1 / (m : ℝ)) := by
        rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) hε0.le, ← one_div]
      rw [hsplit]
      have hrpow_nn : 0 ≤ ε ^ (2 - 1 / (m : ℝ)) := Real.rpow_nonneg hε0.le _
      calc 2 * ((1 / 2 : ℝ) ^ (2 - 1 / (m : ℝ)) * ε ^ (2 - 1 / (m : ℝ)))
          ≤ 2 * ((1 / 2 : ℝ) * ε ^ (2 - 1 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le1 hrpow_nn) zero_le_two
        _ = ε ^ (2 - 1 / (m : ℝ)) := by ring
    have hterm1 : 2 * ((ε / 2) * normMeasLP f μ m ^ (1 / 2 : ℝ)) =
        ε * normMeasLP f μ m ^ (1 / 2 : ℝ) := by ring
    have hl1_nn : 0 ≤ normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) :=
      Real.rpow_nonneg (normMeasLP_nonneg f μ 1) _
    calc 2 * ((ε / 2) * normMeasLP f μ m ^ (1 / 2 : ℝ) +
            (ε / 2) ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))))
        = ε * normMeasLP f μ m ^ (1 / 2 : ℝ) +
            (2 * (ε / 2) ^ (2 - 1 / (m : ℝ))) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) := by
          rw [← hterm1]; ring
      _ ≤ ε * normMeasLP f μ m ^ (1 / 2 : ℝ) +
            ε ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) := by
          gcongr
  have h1_symm : normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - addTranslateFn t g x)
      ν (2 * m) =
      normMeasLP (fun x ↦ g (x + t) - addTranslateFn t (addConv g σ) x) ν (2 * m) := by
    simp only [normMeasLP_def, addTranslateFn_apply, add_comm t, norm_sub_rev]
  have h1' : normMeasLP (fun x ↦ g (x + t) - addTranslateFn t (addConv g σ) x) ν (2 * m) ≤ ε' := by
    rw [← h1_symm]; exact hσ_t
  have hcomb : normMeasLP (fun x ↦ g (x + t) - g x) ν (2 * m) ≤ 2 * ε' +
      δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) := by
    calc normMeasLP (fun x ↦ g (x + t) - g x) ν (2 * m)
        ≤ normMeasLP (fun x ↦ g (x + t) - addTranslateFn t (addConv g σ) x) ν (2 * m) +
            normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - g x) ν (2 * m) := htri1
      _ ≤ ε' + (normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - addConv g σ x) ν (2 * m) +
            normMeasLP (fun x ↦ addConv g σ x - g x) ν (2 * m)) :=
          add_le_add h1' htri2
      _ ≤ ε' + (δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) + ε') :=
          add_le_add le_rfl (add_le_add hmid_lp hσ_0)
      _ = 2 * ε' + δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) := by ring
  exact hcomb.trans (add_le_add h2ε'_le le_rfl)

/-- **Theorem 6.7 (`\label{thm:Lp-ap_BohrMeasures}`)**: $L^{2m}$-almost-periodicity relative to
Bohr-compatible measures. Given $m \ge 1$, $\varepsilon, \delta \in (0, 1)$, nonempty subsets $A, L$
of a finite abelian group $G$ with $\eta = |A|/|L| \le 1$, a regular Bohr set $B$ of rank $d$ and
radius $\rho > 0$, a nonempty subset $S \subseteq B$ with $|A + S| \le K |A|$, and an
$r B$-invariant pair of finite measures $(\nu, \mu)$ on $G$ with
$r \ge C_0 \log(2 / (\delta \eta))$, there exists a regular sub-Bohr set $B' \le B$ of rank
$\le d + d'$ and radius $\ge c_r \min(\rho, 2) \delta \eta^{1/2} / (\max(1, d)^2 d')$, where
$d' \le C_d \bigl(m \varepsilon^{-2} \log^2(2 / (\delta \eta)) \log(2 K) +
\log(2 / \mu_B(S))\bigr)$, such that every $t \in B'$ satisfies
$\|\mu_A * 1_L(\cdot + t) - \mu_A * 1_L\|_{L^{2m}(\nu)} \le
\varepsilon \|f\|_{L^m(\mu)}^{1/2} + \varepsilon^{2 - 1/m} \|f\|_{L^1(\mu)}^{1/(2m)} +
\delta \nu(G)^{1/(2m)}$ with $f = (\mu_A * 1_L)(1 - \mu_A * 1_L)$. -/
theorem almostPeriodicity_bohrCompatible :
    ∃ C₀ > (0 : ℝ), ∃ C_d > (0 : ℝ), ∃ c_r > (0 : ℝ),
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
        {A L S : Finset G} (hA : A.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
        (hη1 : (#A : ℝ) / (#L : ℝ) ≤ 1)
        {B : BohrSet G}, B.IsRegular → 0 < B.radius → S ⊆ B.toFinset →
        {ν μ : Measure G} → [IsFiniteMeasure ν] → [IsFiniteMeasure μ] →
        {r m : ℕ} → 1 ≤ m →
        ∀ {ε δ : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
        C₀ * Real.log (2 / (δ * ((#A : ℝ) / (#L : ℝ)))) ≤ (r : ℝ) →
        IsAddSetInvariantPair (addPowFinset B.toFinset r : Set G) ν μ →
        ∀ {K : ℝ}, (by classical exact (#(A + S) : ℝ) ≤ K * (#A : ℝ)) →
        let η : ℝ := (#A : ℝ) / (#L : ℝ)
        let d' : ℝ := C_d * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
          Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)))
        let g : G → ℝ := addConv (normMeasFn A) (indFn L)
        let f : G → ℝ := fun x ↦ g x * (1 - g x)
        ∃ B' : BohrSet G,
          B' ≤ B ∧ B'.IsRegular ∧ 0 < B'.radius ∧
          (B'.rk : ℝ) ≤ (B.rk : ℝ) + d' ∧
          c_r * min B.radius 2 * δ * Real.sqrt η / ((max 1 (B.rk : ℝ)) ^ 2 * d') ≤ B'.radius ∧
          ∀ t ∈ B'.toFinset,
            normMeasLP (fun x ↦ g (x + t) - g x) ν (2 * m) ≤
              ε * normMeasLP f μ m ^ (1 / 2 : ℝ) +
                ε ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) +
                δ * (ν Set.univ).toReal ^ (1 / (2 * (m : ℝ))) := by
  obtain ⟨C_ap, hC_ap, hap⟩ := almostPeriodicity_invariantMeasure_finite
  obtain ⟨C_ch, hC_ch, c_ch, hc_ch, hch⟩ := localChang_sanders
  refine ⟨16, by norm_num, (64 * C_ch + 1) * (2 + 256 * C_ap) + 8, by positivity,
    c_ch / 16, by positivity, ?_⟩
  intro G _ _ _ _ A L S hA hL hS hη1 B hB hρ hSB ν μ _ _ r m hm ε δ hε hδ hr hinv K hK
  classical
  intro η d' g f
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hLpos : (0 : ℝ) < (#L : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hηpos : 0 < η := div_pos hApos hLpos
  have hδη_le1 : δ * η ≤ 1 := by
    calc δ * η ≤ 1 * 1 := mul_le_mul hδ1.le hη1 hηpos.le zero_le_one
      _ = 1 := mul_one 1
  have h2_div_δη : 2 ≤ 2 / (δ * η) := (le_div_iff₀ (by positivity)).mpr (by linarith [hδη_le1])
  have hlog_δη : 1 / 2 ≤ Real.log (2 / (δ * η)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two h2_div_δη)
  let n : ℕ := Nat.ceil (4 * Real.log (2 / (δ * η)))
  have hn_ge : 4 * Real.log (2 / (δ * η)) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < 4 * Real.log (2 / (δ * η)) + 1 :=
    Nat.ceil_lt_add_one (by linarith [hlog_δη])
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn_ge
    linarith [hlog_δη, hn_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_le : (n : ℝ) ≤ 8 * Real.log (2 / (δ * η)) := by linarith [hn_lt, hlog_δη]
  have hrn : 2 * n + 1 ≤ r := by
    have hr' : 16 * Real.log (2 / (δ * η)) ≤ (r : ℝ) := hr
    have hrn_real : ((2 * n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      linarith [hn_lt, hlog_δη, hr']
    exact Nat.cast_le.mp hrn_real
  have h4n : 8 / (δ * Real.sqrt η) ≤ (4 : ℝ) ^ n := by
    have h4n_exp : Real.exp ((n : ℝ) * Real.log 4) = (4 : ℝ) ^ n := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
    rw [← h4n_exp]
    have hη_le1 : η ≤ 1 := hη1
    have harg1 : Real.log (8 / (δ * Real.sqrt η)) ≤ 4 * Real.log (2 / (δ * η)) := by
      have hsqrt_ge : η ≤ Real.sqrt η := by
        conv_lhs => rw [← Real.sqrt_sq hηpos.le]
        exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_left hηpos.le hη_le1)
      have hle : 8 / (δ * Real.sqrt η) ≤ (2 / (δ * η)) ^ (4 : ℕ) := by
        rw [div_pow]
        have hδ4 : δ ^ (4 : ℕ) ≤ δ := by
          calc δ ^ (4 : ℕ) = δ * δ ^ (3 : ℕ) := by ring
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0.le hδ1.le) hδ0.le
            _ = δ := mul_one δ
        have hη4 : η ^ (4 : ℕ) ≤ Real.sqrt η := by
          have hη4_le : η ^ (4 : ℕ) ≤ η := by
            calc η ^ (4 : ℕ) = η * η ^ (3 : ℕ) := by ring
              _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hηpos.le hη_le1) hηpos.le
              _ = η := mul_one η
          exact hη4_le.trans hsqrt_ge
        have hprod4 : (δ * η) ^ (4 : ℕ) ≤ δ * Real.sqrt η := by
          rw [mul_pow]
          exact mul_le_mul hδ4 hη4 (pow_nonneg hηpos.le _) hδ0.le
        have h1 : 8 * (δ * η) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) * (δ * Real.sqrt η) := by
          calc 8 * (δ * η) ^ (4 : ℕ)
              ≤ 16 * (δ * Real.sqrt η) :=
                mul_le_mul (by norm_num) hprod4 (pow_nonneg (mul_nonneg hδ0.le hηpos.le) _)
                  (by norm_num)
            _ = (2 : ℝ) ^ (4 : ℕ) * (δ * Real.sqrt η) := by norm_num
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr h1
      exact (Real.log_le_log (by positivity) hle).trans (by rw [Real.log_pow]; norm_num)
    have harg2 : 4 * Real.log (2 / (δ * η)) ≤ (n : ℝ) * Real.log 4 := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h42 : Real.log 2 + Real.log 2 = Real.log 4 := by
          rw [← Real.log_mul two_ne_zero two_ne_zero]; norm_num
        linarith [Real.log_two_gt_d9]
      exact hn_ge.trans (le_mul_of_one_le_right hn_pos.le hlog4)
    exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (harg1.trans harg2))
  let νSup : Measure (Multiplicative G) := translateSupMeasure B ν
  have hinv_sup : IsSetInvariantPair
      (powFinset (invMulFinset (S.image Multiplicative.ofAdd)) n : Set (Multiplicative G))
      νSup (toMulMeasure μ) :=
    isSetInvariantPair_translateSupMeasure hSB hrn hinv
  have hK_mul : (#(S.image Multiplicative.ofAdd * A.image Multiplicative.ofAdd) : ℝ) ≤
      K * (#(A.image Multiplicative.ofAdd) : ℝ) := by
    have hcardA : #(A.image Multiplicative.ofAdd) = #A :=
      Finset.card_image_of_injective A Multiplicative.ofAdd.injective
    have hcardSA : #(S.image Multiplicative.ofAdd * A.image Multiplicative.ofAdd) = #(A + S) := by
      have himg : S.image Multiplicative.ofAdd * A.image Multiplicative.ofAdd =
          (A + S).image Multiplicative.ofAdd := by
        ext x; simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_add]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a + s, ⟨a, ha, s, hs, rfl⟩, by rw [← ofAdd_add, add_comm]⟩
        · rintro ⟨_, ⟨a, ha, s, hs, rfl⟩, rfl⟩
          exact ⟨Multiplicative.ofAdd s, ⟨s, hs, rfl⟩, Multiplicative.ofAdd a, ⟨a, ha, rfl⟩,
            by rw [← ofAdd_add, add_comm]⟩
      rw [himg, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
    rw [hcardA, hcardSA]; exact hK
  let ε₁ : ℝ := ε / 2
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith [hε0]
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₁_pos, by dsimp [ε₁]; linarith [hε0, hε1]⟩
  obtain ⟨T_mul, hT_sub_mul, hT_card_mul, hT_ap⟩ := hap
    (A := A.image Multiplicative.ofAdd) (L := L.image Multiplicative.ofAdd)
    (S := S.image Multiplicative.ofAdd) (hA.image _) (hS.image _) hm hn1 hinv_sup hε₁_mem hK_mul
  let T : Finset G := T_mul.image Multiplicative.toAdd
  have hTS : T ⊆ S := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hT_sub_mul hy)
    exact hs
  have hT_ne : T.Nonempty := by
    have hT_pos : 0 < #T_mul := by
      have hK1 : 1 ≤ K := by
        obtain ⟨s, hs⟩ := hS
        have hsub : A.image (· + s) ⊆ A + S := fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact Finset.add_mem_add ha hs
        have hle : 1 * (#A : ℝ) ≤ K * (#A : ℝ) := by
          rw [one_mul]
          exact (Nat.cast_le.mpr ((Finset.card_image_of_injective A (add_left_injective s)) ▸
            Finset.card_le_card hsub)).trans hK
        exact le_of_mul_le_mul_right hle hApos
      have hpos : (0 : ℝ) < (#T_mul : ℝ) := lt_of_lt_of_le (by positivity) hT_card_mul
      exact Nat.cast_pos.mp hpos
    exact (Finset.card_pos.mp hT_pos).image _
  have hT_card : 0.99 * K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2)) * (#S : ℝ) ≤ (#T : ℝ) := by
    have hcT : #T = #T_mul := Finset.card_image_of_injective T_mul Multiplicative.toAdd.injective
    have hcS : #(S.image Multiplicative.ofAdd) = #S :=
      Finset.card_image_of_injective S Multiplicative.ofAdd.injective
    rw [hcT]; rwa [hcS] at hT_card_mul
  have hmulConv_eq (x : G) :
      mulConv (normMeasFn (A.image Multiplicative.ofAdd))
        (indFn (L.image Multiplicative.ofAdd)) (Multiplicative.ofAdd x) = g x := by
    simp only [mulConv_def, g, addConv_def, normMeasFn_def, indFn_def]
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun y ↦ ?_
    have hy : y ∈ A.image Multiplicative.ofAdd ↔ Multiplicative.toAdd y ∈ A := by
      constructor
      · intro h; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h; simpa using ha
      · intro h; exact Finset.mem_image.mpr ⟨Multiplicative.toAdd y, h, ofAdd_toAdd y⟩
    have hxy : y⁻¹ * Multiplicative.ofAdd x ∈ L.image Multiplicative.ofAdd ↔
        x - Multiplicative.toAdd y ∈ L := by
      have heq : y⁻¹ * Multiplicative.ofAdd x =
          Multiplicative.ofAdd (x - Multiplicative.toAdd y) := by
        rw [← ofAdd_toAdd y, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, toAdd_ofAdd]
      rw [heq]
      constructor
      · intro h
        obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp h
        have ha' : a = x - Multiplicative.toAdd y := Multiplicative.ofAdd.injective ha_eq
        rwa [ha'] at ha
      · intro h; exact Finset.mem_image.mpr ⟨x - Multiplicative.toAdd y, h, rfl⟩
    have hcA : #(A.image Multiplicative.ofAdd) = #A :=
      Finset.card_image_of_injective A Multiplicative.ofAdd.injective
    simp only [hy, hxy, hcA]
  let ε' : ℝ := ε₁ * normMeasLP f μ m ^ (1 / 2 : ℝ) +
    ε₁ ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ)))
  have hstep_good : ∀ (t : G), t ∈ B.toFinset →
      ∀ (f₁ h₁ : Fin n → G), (∀ i, f₁ i ∈ T) → (∀ i, h₁ i ∈ T) →
      normMeasLP (fun x : Multiplicative G ↦
          g (Multiplicative.toAdd x + (∑ i, f₁ i - ∑ i, h₁ i)) - g (Multiplicative.toAdd x))
        (translateMeasure (Multiplicative.ofAdd (-t)) (toMulMeasure ν)) (2 * m) ≤ ε' := by
    intro t ht f₁ h₁ hf₁ hh₁
    have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hmono := normMeasLP_mono_measure (translate_le_translateSupMeasure B ν ht)
      (fun x : Multiplicative G ↦
        translateFn (Multiplicative.ofAdd (∑ i, f₁ i - ∑ i, h₁ i))
          (mulConv (normMeasFn (A.image Multiplicative.ofAdd))
            (indFn (L.image Multiplicative.ofAdd))) x -
        mulConv (normMeasFn (A.image Multiplicative.ofAdd))
          (indFn (L.image Multiplicative.ofAdd)) x) h2m0
    have hmem_pow : Multiplicative.ofAdd (∑ i, f₁ i - ∑ i, h₁ i) ∈
        powFinset (invMulFinset T_mul) n := by
      have hrec : ∀ (k : ℕ) (u v : Fin k → G), (∀ i, u i ∈ T) → (∀ i, v i ∈ T) →
          Multiplicative.ofAdd (∑ i : Fin k, u i - ∑ i : Fin k, v i) ∈
            powFinset (invMulFinset T_mul) k := by
        intro k
        induction k with
        | zero => intro u v _ _; simp [powFinset_zero]
        | succ k ih =>
          intro u v hu hv
          rw [powFinset_succ, Finset.mem_mul]
          refine ⟨Multiplicative.ofAdd (∑ i : Fin k, u i.castSucc - ∑ i : Fin k, v i.castSucc),
            ih _ _ (fun i ↦ hu i.castSucc) (fun i ↦ hv i.castSucc),
            Multiplicative.ofAdd (u (Fin.last k) - v (Fin.last k)), ?_, ?_⟩
          · rw [mem_invMulFinset_iff]
            have hu_mem : Multiplicative.ofAdd (u (Fin.last k)) ∈ T_mul := by
              obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hu (Fin.last k))
              simpa [← hy_eq] using hy
            have hv_mem : Multiplicative.ofAdd (v (Fin.last k)) ∈ T_mul := by
              obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hv (Fin.last k))
              simpa [← hy_eq] using hy
            refine ⟨Multiplicative.ofAdd (v (Fin.last k)), hv_mem,
              Multiplicative.ofAdd (u (Fin.last k)), hu_mem, ?_⟩
            rw [← ofAdd_neg, ← ofAdd_add]; congr 1; abel
          · rw [← ofAdd_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; congr 1; abel
      exact hrec n f₁ h₁ hf₁ hh₁
    have hap_bound := hT_ap (Multiplicative.ofAdd (∑ i, f₁ i - ∑ i, h₁ i)) hmem_pow
    have hfn_eq : (fun x : Multiplicative G ↦
          translateFn (Multiplicative.ofAdd (∑ i, f₁ i - ∑ i, h₁ i))
            (mulConv (normMeasFn (A.image Multiplicative.ofAdd))
              (indFn (L.image Multiplicative.ofAdd))) x -
          mulConv (normMeasFn (A.image Multiplicative.ofAdd))
            (indFn (L.image Multiplicative.ofAdd)) x) =
        fun x : Multiplicative G ↦
          g (Multiplicative.toAdd x + (∑ i, f₁ i - ∑ i, h₁ i)) - g (Multiplicative.toAdd x) := by
      ext x
      have hx : Multiplicative.ofAdd (∑ i, f₁ i - ∑ i, h₁ i) * x =
          Multiplicative.ofAdd (Multiplicative.toAdd x + (∑ i, f₁ i - ∑ i, h₁ i)) := by
        rw [← ofAdd_toAdd x, ← ofAdd_add, ofAdd_toAdd]
        congr 1; abel
      have hx0 : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
      rw [translateFn_apply, hx, hmulConv_eq]
      conv_lhs => rw [hx0]
      rw [hmulConv_eq, toAdd_ofAdd]
    have hfg_eq : (fun x : Multiplicative G ↦
          mulConv (normMeasFn (A.image Multiplicative.ofAdd))
            (indFn (L.image Multiplicative.ofAdd)) x *
          (1 - mulConv (normMeasFn (A.image Multiplicative.ofAdd))
            (indFn (L.image Multiplicative.ofAdd)) x)) =
        fun x : Multiplicative G ↦ f (Multiplicative.toAdd x) := by
      ext x
      have hx0 : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
      conv_lhs => rw [hx0]
      simp only [f, hmulConv_eq]
    rw [hfn_eq] at hmono hap_bound
    rw [hfg_eq, normMeasLP_toMulMeasure, normMeasLP_toMulMeasure] at hap_bound
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hn1
    have hexp_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
      rw [sub_nonneg, div_le_one (by positivity)]; exact hm1
    have hdiv_le : ε₁ ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) /
        (n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤
        ε₁ ^ (2 - 1 / (m : ℝ)) * normMeasLP f μ 1 ^ (1 / (2 * (m : ℝ))) :=
      div_le_self (mul_nonneg (Real.rpow_nonneg hε₁_pos.le _)
        (Real.rpow_nonneg (normMeasLP_nonneg f μ 1) _)) (Real.one_le_rpow hn_ge1 hexp_nn)
    exact hmono.trans (hap_bound.trans (by dsimp [ε']; linarith [hdiv_le]))
  let σ := addConv (iterAddConv (normMeasFn T) n)
    (iterAddConv (normMeasFn (-T)) n)
  have hσ_0 : normMeasLP (fun x ↦ addConv g σ x - g x) ν (2 * m) ≤ ε' := by
    refine normMeasLP_addConv_symm_sub_le g hT_ne (ν := ν) hm n (fun f₁ hf₁ h₁ hh₁ ↦ ?_)
    have hstep0 := hstep_good 0 B.zero_mem_toFinset f₁ h₁ hf₁ hh₁
    rw [neg_zero, ofAdd_zero, translateMeasure_one,
      ← normMeasLP_ofMulMeasure (fun y : G ↦ g (y + (∑ i, f₁ i - ∑ i, h₁ i)) - g y)
        (toMulMeasure ν) (2 * m)] at hstep0
    exact hstep0
  have hσ_t : ∀ t ∈ B.toFinset,
      normMeasLP (fun x ↦ addTranslateFn t (addConv g σ) x - addTranslateFn t g x) ν (2 * m) ≤
        ε' := by
    intro t ht
    have hfn_tr : (fun x : G ↦ addTranslateFn t (addConv g σ) x - addTranslateFn t g x) =
        addTranslateFn t (fun y ↦ addConv g σ y - g y) := by ext x; simp
    rw [hfn_tr]
    have hcov : normMeasLP (addTranslateFn t (fun y ↦ addConv g σ y - g y)) ν (2 * m) =
        normMeasLP (fun y ↦ addConv g σ y - g y)
          (ofMulMeasure (translateMeasure (Multiplicative.ofAdd (-t)) (toMulMeasure ν)))
          (2 * m) := by
      rw [normMeasLP_ofMulMeasure]
      simp only [normMeasLP_def, addTranslateFn_apply]
      congr 1
      refine Fintype.sum_equiv ((Equiv.addLeft t).trans Multiplicative.ofAdd) _ _ fun x ↦ ?_
      have hmeas : (ν {x}).toReal =
          ((translateMeasure (Multiplicative.ofAdd (-t)) (toMulMeasure ν))
            {Multiplicative.ofAdd (t + x)}).toReal := by
        let _ : DiscreteMeasurableSpace (Multiplicative G) :=
          ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
        rw [translateMeasure_singleton, ← ofAdd_add, neg_add_cancel_left]
        rfl
      simp only [Equiv.trans_apply, Equiv.coe_addLeft, hmeas, toAdd_ofAdd]
    rw [hcov]
    refine normMeasLP_addConv_symm_sub_le g hT_ne hm n (fun f₁ hf₁ h₁ hh₁ ↦ ?_)
    rw [normMeasLP_ofMulMeasure]
    exact hstep_good t ht f₁ h₁ hf₁ hh₁
  let ν_ch : ℝ := δ * Real.sqrt η / 4
  have hν_ch_mem : ν_ch ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hsqrt_le : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη1
    have hsqrt_nn : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have hprod_le : δ * Real.sqrt η ≤ 1 * 1 := mul_le_mul hδ1.le hsqrt_le hsqrt_nn zero_le_one
    dsimp [ν_ch]
    linarith [hprod_le]
  obtain ⟨Λ, B', hB'_freq, hB'_le, hB'_reg, hΛ_card, hB'_rad, hB'_spec⟩ :=
    hch hB hρ hT_ne (hTS.trans hSB)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) hν_ch_mem
  clear hap hch hstep_good hinv_sup hT_ap
  have hK1 : 1 ≤ K := by
    obtain ⟨s, hs⟩ := hS
    have hsub : A.image (· + s) ⊆ A + S := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact Finset.add_mem_add ha hs
    have hle : 1 * (#A : ℝ) ≤ K * (#A : ℝ) := by
      rw [one_mul]
      exact (Nat.cast_le.mpr ((Finset.card_image_of_injective A (add_left_injective s)) ▸
        Finset.card_le_card hsub)).trans hK
    exact le_of_mul_le_mul_right hle hApos
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hSB_card : (#S : ℝ) ≤ (#B.toFinset : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSB)
  have h2_le_BS : 2 ≤ 2 * (#B.toFinset : ℝ) / (#S : ℝ) :=
    (le_div_iff₀ hSpos).mpr (mul_le_mul_of_nonneg_left hSB_card zero_le_two)
  have hlogBS : 1 / 2 ≤ Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two h2_le_BS)
  have h2_le_2K : 2 ≤ 2 * K := by linarith [hK1]
  have hlog2K : 1 / 2 ≤ Real.log (2 * K) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two h2_le_2K)
  have hlogT_bound : Real.log (2 * (#B.toFinset : ℝ) / (#T : ℝ)) ≤
      (2 + 256 * C_ap) * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
        Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ))) := by
    have hT_pos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
    have hratio_le : 2 * (#B.toFinset : ℝ) / (#T : ℝ) ≤
        2 * K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) * (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by
      have h099 : (1 / 2 : ℝ) ≤ 0.99 := by norm_num
      have hT_low : (1 / 2) * K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2)) * (#S : ℝ) ≤
          (#T : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h099 (by positivity))
          hSpos.le).trans hT_card
      rw [div_le_iff₀ hT_pos]
      have hpow_cancel : K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) *
          K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2)) = 1 := by
        rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero]
      calc 2 * (#B.toFinset : ℝ)
          = (2 * K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) * (2 * (#B.toFinset : ℝ) / (#S : ℝ))) *
              ((1 / 2) * K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2)) * (#S : ℝ)) := by
            calc 2 * (#B.toFinset : ℝ)
                = 2 * (#B.toFinset : ℝ) * 1 * ((#S : ℝ) / (#S : ℝ)) := by
                  rw [div_self hSpos.ne', mul_one, mul_one]
              _ = 2 * (#B.toFinset : ℝ) *
                    (K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) *
                      K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2))) *
                    ((#S : ℝ) / (#S : ℝ)) := by rw [hpow_cancel]
              _ = (2 * K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) *
                    (2 * (#B.toFinset : ℝ) / (#S : ℝ))) *
                    ((1 / 2) * K ^ (-(C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2)) * (#S : ℝ)) := by ring
        _ ≤ (2 * K ^ (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) * (2 * (#B.toFinset : ℝ) / (#S : ℝ))) *
              (#T : ℝ) :=
            mul_le_mul_of_nonneg_left hT_low (by positivity)
    have hlog_step : Real.log (2 * (#B.toFinset : ℝ) / (#T : ℝ)) ≤
        Real.log 2 + (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) * Real.log K +
          Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by
      have h1 := Real.log_le_log (div_pos (mul_pos zero_lt_two hBpos) hT_pos) hratio_le
      rw [Real.log_mul (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hK_pos _).ne')
          (div_pos (mul_pos zero_lt_two hBpos) hSpos).ne',
        Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hK_pos _).ne',
        Real.log_rpow hK_pos] at h1
      linarith [h1]
    have hlogK_le : Real.log K ≤ Real.log (2 * K) :=
      Real.log_le_log hK_pos (le_mul_of_one_le_left hK_pos.le one_le_two)
    have hlog2_le : Real.log 2 ≤ Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) :=
      Real.log_le_log zero_lt_two h2_le_BS
    have hn_sq : (n : ℝ) ^ 2 ≤ 64 * Real.log (2 / (δ * η)) ^ 2 := by
      have h2 : (n : ℝ) ^ 2 ≤ (8 * Real.log (2 / (δ * η))) ^ 2 :=
        pow_le_pow_left₀ hn_pos.le hn_le 2
      linarith [h2, show (8 * Real.log (2 / (δ * η))) ^ 2 = 64 * Real.log (2 / (δ * η)) ^ 2 by ring]
    have hε₁_sq : (ε₁ ^ 2)⁻¹ = 4 * ε⁻¹ ^ 2 := by dsimp [ε₁]; field_simp; ring
    have hexp_bound : (C_ap * (m : ℝ) * (n : ℝ) ^ 2 / ε₁ ^ 2) * Real.log K ≤
        256 * C_ap * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K)) := by
      rw [div_eq_mul_inv, hε₁_sq]
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
      calc C_ap * (m : ℝ) * (n : ℝ) ^ 2 * (4 * ε⁻¹ ^ 2) * Real.log K
          ≤ C_ap * (m : ℝ) * (64 * Real.log (2 / (δ * η)) ^ 2) * (4 * ε⁻¹ ^ 2) *
              Real.log (2 * K) := by gcongr
        _ = 256 * C_ap * ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K)) := by
            ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
    have hε_inv1 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε0).mpr hε1.le)
    have hterm_nn : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) := by
      positivity
    have hcap_bs : 0 ≤ 256 * C_ap * Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by positivity
    rw [add_mul, mul_add, mul_add]
    linarith [hlog_step, hlog2_le, hexp_bound, hterm_nn, hcap_bs]
  have hd'_ge1 : 1 ≤ d' := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.mpr hm
    have hε_inv1 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε0).mpr hε1.le)
    have hterm_nn : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) := by
      positivity
    have hcd_nn : 0 ≤ ((64 * C_ch + 1) * (2 + 256 * C_ap) + 8) *
        ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K)) := by positivity
    have hcd_bs : 4 ≤ ((64 * C_ch + 1) * (2 + 256 * C_ap) + 8) *
        Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by
      have hc8 : (8 : ℝ) ≤ (64 * C_ch + 1) * (2 + 256 * C_ap) + 8 := by
        have hpos : 0 ≤ (64 * C_ch + 1) * (2 + 256 * C_ap) := by positivity
        linarith [hpos]
      calc (4 : ℝ) = 8 * (1 / 2 : ℝ) := by norm_num
        _ ≤ ((64 * C_ch + 1) * (2 + 256 * C_ap) + 8) *
              Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) :=
            mul_le_mul hc8 hlogBS (by norm_num) (by positivity)
    dsimp [d']
    rw [mul_add]
    linarith [hcd_nn, hcd_bs]
  have hlogT_le_d' : Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ))) ≤ d' := by
    have hdiv_eq : 2 / ((#T : ℝ) / (#B.toFinset : ℝ)) = 2 * (#B.toFinset : ℝ) / (#T : ℝ) := by
      field_simp
    rw [hdiv_eq]
    refine hlogT_bound.trans ?_
    have hC_ge : 2 + 256 * C_ap ≤ (64 * C_ch + 1) * (2 + 256 * C_ap) + 8 := by
      have hpos : 0 ≤ C_ch * (2 + 256 * C_ap) := by positivity
      linarith [hpos]
    have hsum_nn : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
        Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by positivity
    dsimp [d']
    exact mul_le_mul_of_nonneg_right hC_ge hsum_nn
  have hlog_pos : 0 < Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ))) := by
    have hdiv_eq : 2 / ((#T : ℝ) / (#B.toFinset : ℝ)) = 2 * (#B.toFinset : ℝ) / (#T : ℝ) := by
      field_simp
    rw [hdiv_eq]
    have hTB : (#T : ℝ) ≤ (#B.toFinset : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hTS.trans hSB))
    have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
    exact Real.log_pos ((one_lt_div hTpos).mpr (by linarith [hTB, hTpos]))
  have hB'_rad_pos : 0 < B'.radius := by
    have hnum : 0 < c_ch * min B.radius 2 * ν_ch * (1 / 2 : ℝ) ^ 2 := by
      have hmin : 0 < min B.radius 2 := lt_min hρ zero_lt_two
      positivity
    have hden :
        0 < (max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ))) := by
      positivity
    exact lt_of_lt_of_le (div_pos hnum hden) hB'_rad
  refine ⟨B', hB'_le, hB'_reg, hB'_rad_pos, ?_, ?_, ?_⟩
  · have hrk_le : (B'.rk : ℝ) ≤ (B.rk : ℝ) + (#Λ : ℝ) := by
      rw [BohrSet.rk_def, hB'_freq]
      exact_mod_cast Finset.card_union_le B.freq Λ
    have hΛ_le_d' : (#Λ : ℝ) ≤ d' := by
      have hdiv_eq : 2 / ((#T : ℝ) / (#B.toFinset : ℝ)) = 2 * (#B.toFinset : ℝ) / (#T : ℝ) := by
        field_simp
      have h1 : C_ch * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ))) ≤
          (4 * C_ch * (2 + 256 * C_ap)) *
            ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
              Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ))) := by
        have hnorm : (1 / 2 : ℝ)⁻¹ ^ 2 = 4 := by norm_num
        rw [hnorm, hdiv_eq]
        calc C_ch * 4 * Real.log (2 * (#B.toFinset : ℝ) / (#T : ℝ))
            = (4 * C_ch) * Real.log (2 * (#B.toFinset : ℝ) / (#T : ℝ)) := by ring
          _ ≤ (4 * C_ch) * ((2 + 256 * C_ap) *
                ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
                  Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)))) :=
              mul_le_mul_of_nonneg_left hlogT_bound (by positivity)
          _ = (4 * C_ch * (2 + 256 * C_ap)) *
                ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
                  Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ))) := by ring
      have h4C : (4 * C_ch * (2 + 256 * C_ap)) *
            ((m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
              Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ))) ≤ d' := by
        have hCd_ge :
            4 * C_ch * (2 + 256 * C_ap) ≤ (64 * C_ch + 1) * (2 + 256 * C_ap) + 8 := by
          have hpos_prod : 0 ≤ C_ch * (2 + 256 * C_ap) := by positivity
          have hpos_ap : 0 ≤ 2 + 256 * C_ap := by positivity
          linarith [hpos_prod, hpos_ap]
        have hsum_nn : 0 ≤ (m : ℝ) * ε⁻¹ ^ 2 * Real.log (2 / (δ * η)) ^ 2 * Real.log (2 * K) +
            Real.log (2 * (#B.toFinset : ℝ) / (#S : ℝ)) := by positivity
        dsimp [d']
        exact mul_le_mul_of_nonneg_right hCd_ge hsum_nn
      exact hΛ_card.trans (h1.trans h4C)
    linarith [hrk_le, hΛ_le_d']
  · have hden_le : (max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ))) ≤
        (max 1 (B.rk : ℝ)) ^ 2 * d' := by
      gcongr
    have hnum_eq : c_ch * min B.radius 2 * ν_ch * (1 / 2 : ℝ) ^ 2 =
        c_ch / 16 * min B.radius 2 * δ * Real.sqrt η := by
      dsimp [ν_ch]; ring
    calc c_ch / 16 * min B.radius 2 * δ * Real.sqrt η / ((max 1 (B.rk : ℝ)) ^ 2 * d')
        ≤ c_ch / 16 * min B.radius 2 * δ * Real.sqrt η /
            ((max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ)))) := by
          have hnum_nn : 0 ≤ c_ch / 16 * min B.radius 2 * δ * Real.sqrt η := by
            have hmin : 0 ≤ min B.radius 2 := le_min hρ.le zero_le_two
            positivity
          exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
      _ = c_ch * min B.radius 2 * ν_ch * (1 / 2 : ℝ) ^ 2 /
            ((max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / ((#T : ℝ) / (#B.toFinset : ℝ)))) := by
          rw [hnum_eq]
      _ ≤ B'.radius := hB'_rad
  · intro t ht
    have htB : t ∈ B.toFinset := BohrSet.toFinset_mono hB'_le ht
    exact bohrCompatible_lp_triangle hm hε0 hδ0 hσ_0 (hσ_t t htB)
      (fourier_smoothed_translate_sup_bound hA hL hT_ne hδ0 h4n (hB'_spec · · t ht))

end BohrCompatibleMeasures

end Papers.arxiv_1810_12791
