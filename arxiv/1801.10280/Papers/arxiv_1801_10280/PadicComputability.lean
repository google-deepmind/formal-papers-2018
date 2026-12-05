module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kenny, "Dugundji systems and a
   retract characterization of effective zero-dimensionality", arXiv:1801.10280 (v5),
   https://arxiv.org/abs/1801.10280. Original paper copyright (c) 2018-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_1801_10280.Defs

import PaperLib.Computability.Primrec.Arithmetic
import Papers.arxiv_1801_10280.CompTools

/-!
# p-Adic Computability and Ultrametric Convexity

This module formalizes Section 5 (Part 1) of Robert Kenny, *"Dugundji systems and a retract
characterization of effective zero-dimensionality"* (`arXiv:1801.10280v5`):

- Computability of `padicNorm p : ℚ → ℚ` and the computable metric space
  `padicComputableMetricSpace p` on `ℚ_[p]` with Cauchy representation `padicRep p`.
- Lemma 10 (`isComputableMap_of_approx_two_pow`) for rapid $2^{-i}$-approximations
  into a computable metric space.
- Computability of negation, addition, subtraction, multiplication, natural-domain inversion,
  natural-number inclusion, and `‖·‖` on `ℚ_[p]`.
- Ultrametric segments `ultraSegment`, smallest-radius closed ball uniqueness, Schikhof
  Proposition 24.2(i) (`mem_ultraSegment_iff_exists_norm_le_one`), `IsUltrametricallyConvex`,
  `CvxN`, and Schikhof Proposition 24.2(iv) (`cvxN_iff_exists_edist_ball` and corollaries).

## Source correspondence

- `short5crev2.tex`, Section 5:
  - L2476–2500: `computable_padicNorm`, `padicComputableMetricSpace`, `padicRep`.
  - Lemma 10 (L2520–2527): `isComputableMap_of_approx_two_pow`.
  - Proposition 6 (L2501–2574): `isComputableMap_padic_neg`, `isComputableMap_padic_add`,
    `isComputableMap_padic_sub`, `isComputableMap_padic_norm`, `isComputableMap_padic_mul`,
    `isComputableMap_padic_inv`, `isComputableMap_padic_natCast`.
  - L2576–2588: `ultraSegment`, `ultraSegment_eq_closedBall_right`,
    `radius_ge_dist_of_subset_closedBall`, `ultraSegment_eq_closedBall_of_mem_subset`.
  - Lemma 11 (L2589–2610, Schikhof Prop. 24.2(i)):
    `mem_ultraSegment_iff_exists_norm_le_one`.
  - Lemma 12 (L2611–2647, Schikhof Prop. 24.2(iv)): `IsUltrametricallyConvex`, `CvxN`,
    `cvxN_iff_exists_edist_ball`, `cvxN_iff_exists_eball`,
    `cvxN_iff_exists_metric_ball_or_univ`.
-/

public section

open scoped Topology NNReal ENNReal
open Weihrauch Computability

namespace Papers.arxiv_1801_10280

/-! ### Computable metric space structure on `ℚ_[p]` -/

section PadicComputableMetric

private def multComp (p n : ℕ) : ℕ :=
  if n = 0 then 0
  else Nat.boundedMin (fun m ↦ m + 1) (fun m k ↦ ¬ p ^ (k + 1) ∣ m) n

private lemma primrec_multComp (p : ℕ) : Primrec (multComp p) := by
  have hrel : PrimrecRel fun m k : ℕ ↦ ¬ p ^ (k + 1) ∣ m :=
    (Primrec.nat_dvd.comp (Primrec.nat_pow.comp (Primrec.const p)
      (Primrec.succ.comp Primrec.snd)) Primrec.fst).not.primrecRel
  have hbmin : Primrec fun n ↦
      Nat.boundedMin (fun m ↦ m + 1) (fun m k ↦ ¬ p ^ (k + 1) ∣ m) n :=
    Primrec.nat_boundedMin Primrec.succ hrel
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 0) hbmin).of_eq fun _ ↦ rfl

private lemma multComp_eq_multiplicity (p n : ℕ) [hp : Fact p.Prime] :
    multComp p n = multiplicity p n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [multComp]
  · rw [multComp, ite_eq_right hn]
    have hnot_n : ¬ p ^ n ∣ n := fun hd ↦
      not_le_of_gt (Nat.lt_pow_self hp.out.one_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    have hm_lt : multiplicity p n < n := by
      by_contra! hle; exact hnot_n ((multiplicity_dvd_iff_le hn).mpr hle)
    have hnot_succ : ¬ p ^ (multiplicity p n + 1) ∣ n := pow_succ_multiplicity_not_dvd hn
    have hex : ∃ k < n + 1, ¬ p ^ (k + 1) ∣ n :=
      ⟨multiplicity p n, hm_lt.trans (Nat.lt_succ_self n), hnot_succ⟩
    refine le_antisymm (Nat.boundedMin_le_of_lt (hm_lt.trans (Nat.lt_succ_self n)) hnot_succ) ?_
    have hspec := Nat.boundedMin_spec (b := fun m ↦ m + 1)
      (R := fun m k ↦ ¬ p ^ (k + 1) ∣ m) (a := n) hex
    by_contra! hlt
    exact hspec ((multiplicity_dvd_iff_le hn).mpr hlt)

private lemma primrec_multiplicity (p : ℕ) [Fact p.Prime] :
    Primrec (multiplicity p : ℕ → ℕ) :=
  (primrec_multComp p).of_eq fun n ↦ multComp_eq_multiplicity p n

/-- The `p`-adic norm `padicNorm p : ℚ → ℚ` is computable. -/
theorem computable_padicNorm (p : ℕ) [Fact p.Prime] : Computable (padicNorm p) := by
  have hmult : Computable (multiplicity p : ℕ → ℕ) := (primrec_multiplicity p).to_comp
  have hval : Computable (padicValRat p) :=
    (primrec_int_sub.to_comp.comp
      (primrec_int_ofNat.to_comp.comp
        (hmult.comp (primrec_int_natAbs.to_comp.comp computable_rat_num)))
      (primrec_int_ofNat.to_comp.comp (hmult.comp computable_rat_den))).of_eq fun q ↦ by
        simp [padicValRat_def, padicValInt]
  have hz : Computable fun q : ℚ ↦ decide (q = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.id (Computable.const (0 : ℚ))
  have hpow : Computable fun q : ℚ ↦ (p : ℚ) ^ (-padicValRat p q) :=
    computable_rat_zpow.comp (Computable.const (p : ℚ)) (primrec_int_neg.to_comp.comp hval)
  exact (Computable.cond hz (Computable.const (0 : ℚ)) hpow).of_eq fun q ↦ by
    by_cases hq : q = 0 <;> simp [padicNorm, hq]

private lemma padic_dist_ratCast (p : ℕ) [Fact p.Prime] (q r : ℚ) :
    dist (q : ℚ_[p]) (r : ℚ_[p]) = (padicNorm p (q - r) : ℝ) := by
  rw [dist_eq_norm, ← Rat.cast_sub, Padic.eq_padicNorm]

/-- Computable metric space structure on `ℚ_[p]` using the standard rational numbering
`i ↦ (Denumerable.ofNat ℚ i : ℚ_[p])` (Section 5, L2493–2497). -/
noncomputable def padicComputableMetricSpace (p : ℕ) [Fact p.Prime] :
    ComputableMetricSpace ℚ_[p] where
  denseSeq i := ((Denumerable.ofNat ℚ i : ℚ) : ℚ_[p])
  denseRange_denseSeq := fun x ↦ Metric.mem_closure_range_iff.mpr fun ε hε ↦ by
    obtain ⟨q, hq⟩ := Padic.rat_dense p x hε
    exact ⟨encodeRat q, by rw [ofNat_encodeRat, dist_eq_norm]; exact hq⟩
  computable_dist := by
    let dRat : ℕ → ℚ := fun n ↦
      padicNorm p (Denumerable.ofNat ℚ n.unpair.1 - Denumerable.ofNat ℚ n.unpair.2)
    have hdRat_comp : Computable dRat :=
      (computable_padicNorm p).comp (computable_rat_sub.comp
        ((Computable.ofNat ℚ).comp computable_unpair1)
        ((Computable.ofNat ℚ).comp computable_unpair2))
    have hseq : IsComputableMap Representation.natRep cauchyRepReal
        ((fun n : ℕ ↦ (dRat n : ℝ) : ℕ → ℝ) : ℕ →. ℝ) :=
      isComputableMap_nat_cauchyRepReal_iff.mpr
        ⟨fun n _ ↦ dRat n, (hdRat_comp.comp Computable.fst).to₂, fun _ _ ↦ by
          simp only [sub_self, abs_zero]; exact zpow_nonneg (by norm_num) _⟩
    have hcomp := hseq.comp_total (isComputableMap_natPair_to_nat computable_natPair)
    have heq : (((fun n : ℕ ↦ (dRat n : ℝ)) ∘
          fun ij : ℕ × ℕ ↦ Nat.pair ij.1 ij.2 : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ) =
        ((fun ij : ℕ × ℕ ↦ dist ((Denumerable.ofNat ℚ ij.1 : ℚ) : ℚ_[p])
          ((Denumerable.ofNat ℚ ij.2 : ℚ) : ℚ_[p]) : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ) := by
      congr 1; ext ij; simp [dRat, Nat.unpair_pair, padic_dist_ratCast]
    rwa [heq] at hcomp

/-- Evaluation of `(padicComputableMetricSpace p).denseSeq`. -/
@[simp] theorem padicComputableMetricSpace_denseSeq (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (padicComputableMetricSpace p).denseSeq i = ((Denumerable.ofNat ℚ i : ℚ) : ℚ_[p]) := by rfl

/-- Canonical Cauchy representation `δ_K` on `ℚ_[p]` (Section 5, L2497). -/
noncomputable abbrev padicRep (p : ℕ) [Fact p.Prime] : Representation ℚ_[p] :=
  (padicComputableMetricSpace p).cauchyRep

/-- Definitional equality for `padicRep`. -/
theorem padicRep_def (p : ℕ) [Fact p.Prime] :
    padicRep p = (padicComputableMetricSpace p).cauchyRep := by rfl

end PadicComputableMetric

/-! ### Rapid approximation Lemma 10 (L2520–2527) -/

section RapidApproxLemma

private lemma mem_cauchyRep_of_approx_two_pow_succ {Y : Type*} [MetricSpace Y]
    {MY : ComputableMetricSpace Y} {q : ℕ → ℕ} {y : Y}
    (hbound : ∀ i : ℕ, dist y (MY.denseSeq (q i)) < (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))) :
    y ∈ MY.cauchyRep q := by
  rw [MY.mem_cauchyRep_iff]
  refine ⟨?_, ?_⟩
  · rw [MY.isRapidCauchy_def]
    intro i j
    have hi : -((min i j + 1 : ℕ) : ℤ) ≥ -((i + 1 : ℕ) : ℤ) := by have := min_le_left i j; omega
    have hj : -((min i j + 1 : ℕ) : ℤ) ≥ -((j + 1 : ℕ) : ℤ) := by have := min_le_right i j; omega
    have h1 : dist (MY.denseSeq (q i)) y < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) := by
      rw [dist_comm]; exact (hbound i).trans_le (zpow_le_zpow_right₀ (by norm_num) hi)
    have h2 : dist y (MY.denseSeq (q j)) < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) :=
      (hbound j).trans_le (zpow_le_zpow_right₀ (by norm_num) hj)
    calc dist (MY.denseSeq (q i)) (MY.denseSeq (q j))
        ≤ dist (MY.denseSeq (q i)) y + dist y (MY.denseSeq (q j)) := dist_triangle _ _ _
      _ < (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((min i j + 1 : ℕ) : ℤ)) :=
          add_lt_add h1 h2
      _ = (2 : ℝ) ^ (-(min i j : ℤ)) := by
          rw [show -((min i j + 1 : ℕ) : ℤ) = -(min i j : ℤ) - 1 by omega,
            zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    refine (hbound n).trans (lt_of_le_of_lt ?_ hN)
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn 1)

private def pairWordConst : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: u, c => a :: c :: pairWordConst u c

private lemma pairWordConst_append (u v : List ℕ) (c : ℕ) :
    pairWordConst (u ++ v) c = pairWordConst u c ++ pairWordConst v c := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [pairWordConst, ih]

private lemma pairWordConst_isPrefix {u v : List ℕ} (huv : u <+: v) (c : ℕ) :
    pairWordConst u c <+: pairWordConst v c := by
  rcases huv with ⟨t, rfl⟩
  exact ⟨pairWordConst t c, (pairWordConst_append u t c).symm⟩

private lemma pairWordConst_prefixWord (p : ℕ → ℕ) (n c : ℕ) :
    pairWordConst (prefixWord p n) c = prefixWord (pairStream p fun _ ↦ c) (2 * n) := by
  induction n with
  | zero => simp [pairWordConst, prefixWord_zero]
  | succ n ih =>
    rw [prefixWord_succ, pairWordConst_append, ih, pairWordConst, pairWordConst,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, prefixWord_succ, prefixWord_succ,
      pairStream_two_mul, pairStream_two_mul_add_one, List.append_assoc]
    rfl

private lemma primrec₂_pairWordConst : Primrec₂ pairWordConst := by
  have h : Primrec fun p : List ℕ × ℕ ↦
      List.rec (motive := fun _ ↦ List ℕ) [] (fun a _ acc ↦ a :: p.2 :: acc) p.1 :=
    Primrec.list_rec Primrec.fst (Primrec.const [])
      ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
  refine h.of_eq fun ⟨u, c⟩ ↦ ?_
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (fun l ↦ a :: c :: l) ih

/-- Lemma 10 (L2520–2527): if `(X, δX)` is a represented space, `(Y, d, λ)` is a
computable metric space, and `f : ⊆ X → Y` has a partial computable approximator
`F : ⊆ (ℕ → ℕ) × ℕ → ℕ` such that for every `p ∈ δX⁻¹(dom f)` and `i : ℕ`, `F (p, i)` is defined
and `dist (f (δX p)) (MY.denseSeq (F (p, i))) < 2 ^ (-i)`, then `f` is `(δX, MY.cauchyRep)`-
computable. -/
theorem isComputableMap_of_approx_two_pow {X Y : Type*} [MetricSpace Y]
    (δX : Representation X) (MY : ComputableMetricSpace Y) {f : X →. Y}
    (F : (ℕ → ℕ) × ℕ →. ℕ)
    (hF : IsComputableMap (Representation.idBaire.prod Representation.natRep)
      Representation.natRep F)
    (hbound : ∀ p x, x ∈ δX p → ∀ y ∈ f x, ∀ i : ℕ,
      ∃ a ∈ F (p, i), dist y (MY.denseSeq a) < (2 : ℝ) ^ (-(i : ℤ))) :
    IsComputableMap δX MY.cauchyRep f := by
  obtain ⟨H, hH_comp, hH_real⟩ := isComputableMap_iff.mp hF
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hH_comp
  let step : List ℕ → ℕ → Option ℕ := fun w i ↦ (φ (pairWordConst w (i + 1))).head?
  have hstep_comp : Computable₂ step :=
    (Primrec.list_head?.to_comp.comp
      (hφ_comp.comp (primrec₂_pairWordConst.to_comp.comp
        Computable.fst (Computable.succ.comp Computable.snd)))).to₂
  have hstep_cons : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv k b hb
    simp only [step, List.head?_eq_getElem?] at hb ⊢
    exact hφ_mono.getElem?_eq_some (pairWordConst_isPrefix huv (k + 1)) hb
  let G : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep step)
  have hG_comp : IsType2Computable G :=
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hstep_comp,
      hstep_cons.isPrefixMonotone_wordMachineOfStep, rfl⟩
  refine isComputableMap_iff.mpr ⟨G, hG_comp, isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
  classical
  let q : ℕ → ℕ := fun k ↦ Classical.choose (hbound p x hxp y hy (k + 1))
  have hq_spec : ∀ k : ℕ, q k ∈ F (p, k + 1) ∧
      dist y (MY.denseSeq (q k)) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
    fun k ↦ Classical.choose_spec (hbound p x hxp y hy (k + 1))
  refine ⟨q, (hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff).mpr fun k ↦ ?_,
    mem_cauchyRep_of_approx_two_pow_succ fun k ↦ (hq_spec k).2⟩
  have hpi : (p, k + 1) ∈ (Representation.idBaire.prod Representation.natRep)
      (pairStream p fun _ ↦ k + 1) := by
    rw [Representation.mem_prod_iff, ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
      fstStream_pairStream, sndStream_pairStream,
      Representation.idBaire_apply, Representation.natRep_apply]
    exact ⟨Part.mem_some _, Part.mem_some _⟩
  obtain ⟨r, hr_mem, hr_nat⟩ := isRealizer_iff.mp hH_real hpi (hq_spec k).1
  rw [Representation.mem_natRep_iff] at hr_nat
  obtain ⟨m, hm⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hr_mem) 0
  rw [← hr_nat] at hm
  refine ⟨m, ?_⟩
  simp only [step, List.head?_eq_getElem?, pairWordConst_prefixWord]
  exact hφ_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (by omega)) hm

private lemma isComputableMap_of_approx_two_pow_total {X Y : Type*} [MetricSpace Y]
    (δX : Representation X) (MY : ComputableMetricSpace Y) {f : X →. Y}
    (F : (ℕ → ℕ) → ℕ → ℕ)
    (hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)))
    (hbound : ∀ p x, x ∈ δX p → ∀ y ∈ f x, ∀ i : ℕ,
      dist y (MY.denseSeq (F p i)) < (2 : ℝ) ^ (-(i : ℤ))) :
    IsComputableMap δX MY.cauchyRep f := by
  let G : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ (Part.some (F p)).bind fun q ↦ Part.some (tailStream q)
  refine isComputableMap_iff.mpr ⟨G, isType2Computable_tailStream.comp hF,
    isRealizer_iff.mpr fun p x y hxp hy ↦
      ⟨fun i ↦ F p (i + 1), by simp [G, tailStream_def],
        mem_cauchyRep_of_approx_two_pow_succ fun i ↦ hbound p x hxp y hy (i + 1)⟩⟩

end RapidApproxLemma

/-! ### Computability of `ℚ_[p]` field ops, `‖·‖`, and `ℕ → ℚ_[p]` (Proposition 6, L2501–2574) -/

section PadicOperations

private lemma isType2Computable_tailCoord {g : ℕ → ℕ} (hg : Computable g) :
    IsType2Computable (fun q : ℕ → ℕ ↦ Part.some fun i ↦ g (q (i + 1))) := by
  have hc := (isType2Computable_coordMap (hg.comp Computable.snd).to₂).comp
    isType2Computable_tailStream
  have heq : (fun q : ℕ → ℕ ↦
      (Part.some (tailStream q)).bind fun w ↦ Part.some fun i ↦ g (w i)) =
      (fun q : ℕ → ℕ ↦ Part.some fun i ↦ g (q (i + 1))) := by
    funext q; simp [tailStream_apply]
  rwa [heq] at hc

/-- Negation `x ↦ -x` on `ℚ_[p]` is `(padicRep p, padicRep p)`-computable. -/
theorem isComputableMap_padic_neg (p : ℕ) [Fact p.Prime] :
    IsComputableMap (padicRep p) (padicRep p)
      ((fun x : ℚ_[p] ↦ -x : ℚ_[p] → ℚ_[p]) : ℚ_[p] →. ℚ_[p]) := by
  let g : ℕ → ℕ := fun a ↦ encodeRat (-Denumerable.ofNat ℚ a)
  have hg : Computable g := Computable.encode.comp (computable_rat_neg.comp (Computable.ofNat ℚ))
  refine isComputableMap_of_approx_two_pow_total (padicRep p) (padicComputableMetricSpace p)
    (fun q i ↦ g (q (i + 1))) (isType2Computable_tailCoord hg) ?_
  intro q x hqx y hy i
  rw [PFun.coe_val, Part.mem_some_iff] at hy; subst hy; dsimp only [g]
  rw [padicComputableMetricSpace_denseSeq, ofNat_encodeRat, Rat.cast_neg]
  have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hqx (i + 1)
  rw [padicComputableMetricSpace_denseSeq] at hd
  rw [dist_neg_neg, dist_comm]
  exact hd.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- Addition `(x, y) ↦ x + y` on `ℚ_[p]` is
`((padicRep p).prod (padicRep p), padicRep p)`-computable. -/
theorem isComputableMap_padic_add (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((padicRep p).prod (padicRep p)) (padicRep p)
      ((fun xy : ℚ_[p] × ℚ_[p] ↦ xy.1 + xy.2 : ℚ_[p] × ℚ_[p] → ℚ_[p]) :
        ℚ_[p] × ℚ_[p] →. ℚ_[p]) := by
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w i ↦
    encodeRat (Denumerable.ofNat ℚ (w (2 * (i + 1))) + Denumerable.ofNat ℚ (w (2 * (i + 1) + 1)))
  let req₀ : ℕ → ℕ := fun i ↦ 2 * (i + 1) + 2
  let step : List ℕ → ℕ → ℕ := fun l i ↦
    encodeRat (Denumerable.ofNat ℚ (l.getD (2 * (i + 1)) 0) +
      Denumerable.ofNat ℚ (l.getD (2 * (i + 1) + 1) 0))
  have hreq : Computable req₀ :=
    comp_add (comp_mul (Computable.const 2) (Computable.succ.comp Computable.id))
      (Computable.const 2)
  have hidx1 : Computable fun li : List ℕ × ℕ ↦ 2 * (li.2 + 1) :=
    comp_mul (Computable.const 2) (Computable.succ.comp Computable.snd)
  have hstep : Computable₂ step :=
    (Computable.encode.comp (computable_rat_add.comp
      ((Computable.ofNat ℚ).comp (comp_getD (0 : ℕ) Computable.fst hidx1))
      ((Computable.ofNat ℚ).comp
        (comp_getD (0 : ℕ) Computable.fst (Computable.succ.comp hidx1))))).to₂
  have hF : IsType2Computable (fun w : ℕ → ℕ ↦ Part.some (F w)) :=
    isType2Computable_of_prefixRead hreq hstep fun w i ↦ by
      dsimp only [F, step, req₀]
      rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0]
  refine isComputableMap_of_approx_two_pow_total ((padicRep p).prod (padicRep p))
    (padicComputableMetricSpace p) F hF ?_
  intro w xy hxy z hz i
  rw [PFun.coe_val, Part.mem_some_iff] at hz; subst hz
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  have hdx := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hx (i + 1)
  have hdy := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hy (i + 1)
  simp only [padicComputableMetricSpace_denseSeq, fstStream_apply, sndStream_apply] at hdx hdy
  dsimp only [F]
  rw [padicComputableMetricSpace_denseSeq, ofNat_encodeRat, Rat.cast_add, dist_eq_norm,
    show xy.1 + xy.2 - ((Denumerable.ofNat ℚ (w (2 * (i + 1))) : ℚ_[p]) +
      (Denumerable.ofNat ℚ (w (2 * (i + 1) + 1)) : ℚ_[p])) =
      (xy.1 - (Denumerable.ofNat ℚ (w (2 * (i + 1))) : ℚ_[p])) +
      (xy.2 - (Denumerable.ofNat ℚ (w (2 * (i + 1) + 1)) : ℚ_[p])) by ring]
  have hmax := IsUltrametricDist.norm_add_le_max
    (xy.1 - (Denumerable.ofNat ℚ (w (2 * (i + 1))) : ℚ_[p]))
    (xy.2 - (Denumerable.ofNat ℚ (w (2 * (i + 1) + 1)) : ℚ_[p]))
  simp only [← dist_eq_norm] at hmax
  rw [dist_comm xy.1, dist_comm xy.2] at hmax
  exact (hmax.trans (max_le hdx hdy)).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- Subtraction `(x, y) ↦ x - y` on `ℚ_[p]` is
`((padicRep p).prod (padicRep p), padicRep p)`-computable. -/
theorem isComputableMap_padic_sub (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((padicRep p).prod (padicRep p)) (padicRep p)
      ((fun xy : ℚ_[p] × ℚ_[p] ↦ xy.1 - xy.2 : ℚ_[p] × ℚ_[p] → ℚ_[p]) :
        ℚ_[p] × ℚ_[p] →. ℚ_[p]) := by
  have hcomp := (isComputableMap_padic_add p).comp_total
    ((isComputableMap_fst (padicRep p) (padicRep p)).prodMk_total
      ((isComputableMap_padic_neg p).comp_total (isComputableMap_snd (padicRep p) (padicRep p))))
  rwa [show (((fun xy : ℚ_[p] × ℚ_[p] ↦ xy.1 + xy.2) ∘ fun z : ℚ_[p] × ℚ_[p] ↦
      (z.1, ((- ·) ∘ Prod.snd) z) : ℚ_[p] × ℚ_[p] → ℚ_[p]) : ℚ_[p] × ℚ_[p] →. ℚ_[p]) =
      ((fun xy : ℚ_[p] × ℚ_[p] ↦ xy.1 - xy.2 : ℚ_[p] × ℚ_[p] → ℚ_[p]) :
        ℚ_[p] × ℚ_[p] →. ℚ_[p]) by
    congr 1; funext xy; exact (sub_eq_add_neg xy.1 xy.2).symm] at hcomp

/-- The `p`-adic norm `‖·‖ : ℚ_[p] → ℝ` is `(padicRep p, cauchyRepReal)`-computable. -/
theorem isComputableMap_padic_norm (p : ℕ) [Fact p.Prime] :
    IsComputableMap (padicRep p) cauchyRepReal
      ((fun x : ℚ_[p] ↦ ‖x‖ : ℚ_[p] → ℝ) : ℚ_[p] →. ℝ) := by
  let g : ℕ → ℕ := fun a ↦ encodeRat (padicNorm p (Denumerable.ofNat ℚ a))
  have hg : Computable g :=
    Computable.encode.comp ((computable_padicNorm p).comp (Computable.ofNat ℚ))
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_tailCoord hg,
    isRealizer_lift_iff.mpr fun q x hqx ↦
      ⟨fun m ↦ g (q (m + 1)), Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩⟩
  dsimp only [g]; rw [ofNat_encodeRat, ← Padic.eq_padicNorm]
  have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hqx (m + 1)
  rw [padicComputableMetricSpace_denseSeq, dist_comm, dist_eq_norm] at hd
  exact (abs_norm_sub_norm_le x _).trans (by simpa [Nat.cast_add, Nat.cast_one] using hd)

private noncomputable def padicMulBound (p : ℕ) (a b : ℕ) : ℕ :=
  (padicNorm p (Denumerable.ofNat ℚ a)).num.natAbs +
    (padicNorm p (Denumerable.ofNat ℚ b)).num.natAbs + 1

private lemma computable_padicMulBound (p : ℕ) [Fact p.Prime] : Computable₂ (padicMulBound p) := by
  have hn : Computable fun a : ℕ ↦ (padicNorm p (Denumerable.ofNat ℚ a)).num.natAbs :=
    primrec_int_natAbs.to_comp.comp
      (computable_rat_num.comp ((computable_padicNorm p).comp (Computable.ofNat ℚ)))
  exact (comp_add (comp_add (hn.comp Computable.fst) (hn.comp Computable.snd))
    (Computable.const 1)).to₂

private lemma padicNorm_le_two_pow_mulBound (p a b : ℕ) :
    (padicNorm p (Denumerable.ofNat ℚ a) : ℝ) ≤ (2 : ℝ) ^ padicMulBound p a b ∧
    (padicNorm p (Denumerable.ofNat ℚ b) : ℝ) ≤ (2 : ℝ) ^ padicMulBound p a b ∧
    (1 : ℝ) ≤ (2 : ℝ) ^ padicMulBound p a b := by
  have hle : ∀ u : ℕ, (padicNorm p (Denumerable.ofNat ℚ u)).num.natAbs ≤ padicMulBound p a b →
      (padicNorm p (Denumerable.ofNat ℚ u) : ℝ) ≤ (2 : ℝ) ^ padicMulBound p a b := fun u hu ↦ by
    let t := padicNorm p (Denumerable.ofNat ℚ u)
    have h1 : (t : ℝ) ≤ (t.num.natAbs : ℝ) := by
      rw [Rat.cast_def, show (t.num : ℝ) = (t.num.natAbs : ℝ) by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (padicNorm.nonneg _))]]
      exact div_le_self (by positivity) (by exact_mod_cast t.den_pos)
    exact h1.trans (by exact_mod_cast hu.trans Nat.lt_two_pow_self.le)
  exact ⟨hle a (by dsimp only [padicMulBound]; omega),
    hle b (by dsimp only [padicMulBound]; omega), one_le_pow₀ (by norm_num)⟩

private lemma padic_norm_le_of_dist_le_one {p : ℕ} [Fact p.Prime] {u v : ℚ_[p]} {M : ℝ}
    (h1 : dist v u ≤ 1) (hM : 1 ≤ M) (hv : ‖v‖ ≤ M) : ‖u‖ ≤ M := by
  have h := IsUltrametricDist.norm_add_le_max (u - v) v
  rw [sub_add_cancel, ← dist_eq_norm, dist_comm] at h
  exact h.trans (max_le (h1.trans hM) hv)

/-- Multiplication `(x, y) ↦ x * y` on `ℚ_[p]` is
`((padicRep p).prod (padicRep p), padicRep p)`-computable. -/
theorem isComputableMap_padic_mul (p : ℕ) [Fact p.Prime] :
    IsComputableMap ((padicRep p).prod (padicRep p)) (padicRep p)
      ((fun xy : ℚ_[p] × ℚ_[p] ↦ xy.1 * xy.2 : ℚ_[p] × ℚ_[p] → ℚ_[p]) :
        ℚ_[p] × ℚ_[p] →. ℚ_[p]) := by
  let km : List ℕ → ℕ → ℕ := fun l i ↦ i + 1 + padicMulBound p (l.getD 0 0) (l.getD 1 0)
  let req : List ℕ → ℕ → ℕ := fun l i ↦ 2 * km l i + 2
  let out : List ℕ → ℕ → ℕ := fun l i ↦
    encodeRat (Denumerable.ofNat ℚ (l.getD (2 * km l i) 0) *
      Denumerable.ofNat ℚ (l.getD (2 * km l i + 1) 0))
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w i ↦
    let k := i + 1 + padicMulBound p (w 0) (w 1)
    encodeRat (Denumerable.ofNat ℚ (w (2 * k)) * Denumerable.ofNat ℚ (w (2 * k + 1)))
  have hkm : Computable₂ km := (comp_add (Computable.succ.comp Computable.snd)
    ((computable_padicMulBound p).comp (comp_getD (0 : ℕ) Computable.fst (Computable.const 0))
      (comp_getD (0 : ℕ) Computable.fst (Computable.const 1)))).to₂
  have hreq : Computable₂ req :=
    (comp_add (comp_mul (Computable.const 2) hkm) (Computable.const 2)).to₂
  have h2km : Computable fun li : List ℕ × ℕ ↦ 2 * km li.1 li.2 :=
    comp_mul (Computable.const 2) hkm
  have hout : Computable₂ out :=
    (Computable.encode.comp (computable_rat_mul.comp
      ((Computable.ofNat ℚ).comp (comp_getD (0 : ℕ) Computable.fst h2km))
      ((Computable.ofNat ℚ).comp
        (comp_getD (0 : ℕ) Computable.fst (Computable.succ.comp h2km))))).to₂
  have hkm_pref : ∀ ⦃u v : List ℕ⦄ ⦃i : ℕ⦄, u <+: v → req u i ≤ u.length → km v i = km u i := by
    intro u v i huv hle; dsimp only [km, req] at hle ⊢
    rw [getD_prefixWord_of_lt_le huv (by omega), getD_prefixWord_of_lt_le huv (by omega)]
  have hF : IsType2Computable (fun w : ℕ → ℕ ↦ Part.some (F w)) :=
    IsType2Computable.of_req_out hreq hout
      (fun u v i huv hle ↦ by dsimp only [req]; rw [hkm_pref huv hle])
      (fun u v i huv hle ↦ by
        dsimp only [out]
        have hlen : 2 * km u i + 1 < u.length := by dsimp only [req] at hle; omega
        rw [hkm_pref huv hle, getD_prefixWord_of_lt_le huv (by omega),
          getD_prefixWord_of_lt_le huv hlen])
      fun w i ↦ by
        let k := i + 1 + padicMulBound p (w 0) (w 1)
        have hkm_eq : km (prefixWord w (2 * k + 2)) i = k := by
          dsimp only [km]; rw [getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0]
        refine ⟨2 * k + 2, by dsimp only [req]; rw [hkm_eq], ?_⟩
        dsimp only [out, F]
        rw [hkm_eq, getD_prefixWord w (by omega) 0, getD_prefixWord w (by omega) 0]
  refine isComputableMap_of_approx_two_pow_total ((padicRep p).prod (padicRep p))
    (padicComputableMetricSpace p) F hF ?_
  intro w xy hxy z hz i
  rw [PFun.coe_val, Part.mem_some_iff] at hz; subst hz
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  set B := padicMulBound p (w 0) (w 1); set k := i + 1 + B
  let rk : ℚ := Denumerable.ofNat ℚ (w (2 * k)); let sk : ℚ := Denumerable.ofNat ℚ (w (2 * k + 1))
  have hx0 := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hx 0
  have hxk := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hx k
  have hyk := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hy k
  have hrcy := ((padicComputableMetricSpace p).mem_cauchyRep_iff.mp hy).1
  rw [(padicComputableMetricSpace p).isRapidCauchy_def] at hrcy
  have hsk0 := hrcy 0 k
  simp only [padicComputableMetricSpace_denseSeq, fstStream_apply, sndStream_apply,
    Nat.mul_zero, Nat.zero_add, Nat.cast_zero, neg_zero, zpow_zero] at hx0 hxk hyk hsk0
  obtain ⟨hB1, hB2, hB0⟩ := padicNorm_le_two_pow_mulBound p (w 0) (w 1)
  have hnx := padic_norm_le_of_dist_le_one hx0 hB0 (by rw [Padic.eq_padicNorm]; exact hB1)
  have hnsk := padic_norm_le_of_dist_le_one hsk0.le hB0 (by rw [Padic.eq_padicNorm]; exact hB2)
  dsimp only [F]
  rw [padicComputableMetricSpace_denseSeq, ofNat_encodeRat, Rat.cast_mul, dist_eq_norm,
    show xy.1 * xy.2 - (rk : ℚ_[p]) * (sk : ℚ_[p]) =
      xy.1 * (xy.2 - (sk : ℚ_[p])) + (xy.1 - (rk : ℚ_[p])) * (sk : ℚ_[p]) by ring]
  have hmax := IsUltrametricDist.norm_add_le_max
    (xy.1 * (xy.2 - (sk : ℚ_[p]))) ((xy.1 - (rk : ℚ_[p])) * (sk : ℚ_[p]))
  rw [norm_mul, norm_mul] at hmax; rw [dist_comm, dist_eq_norm] at hxk hyk
  have hpow : (2 : ℝ) ^ B * (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) B, ← zpow_add₀ (by norm_num)]
    congr 1; have hk_eq : (k : ℤ) = (i : ℤ) + 1 + (B : ℤ) := by exact_mod_cast rfl
    omega
  have ht1 : ‖xy.1‖ * ‖xy.2 - (sk : ℚ_[p])‖ ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
    (mul_le_mul hnx hyk (norm_nonneg _) (by positivity)).trans hpow.le
  have ht2 : ‖xy.1 - (rk : ℚ_[p])‖ * ‖(sk : ℚ_[p])‖ ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
    (mul_le_mul hxk hnsk (norm_nonneg _) (zpow_nonneg (by norm_num) _)).trans
      (by rw [mul_comm, hpow])
  exact (hmax.trans (max_le ht1 ht2)).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- Natural-domain inversion `x ↦ x⁻¹` (`x ≠ 0`) on `ℚ_[p]` is
`(padicRep p, padicRep p)`-computable (L2551–2567). -/
theorem isComputableMap_padic_inv (p : ℕ) [Fact p.Prime] :
    IsComputableMap (padicRep p) (padicRep p)
      (fun x : ℚ_[p] ↦ ⟨x ≠ 0, fun _ ↦ x⁻¹⟩) := by
  let pred : List ℕ × ℕ → ℕ → Bool := fun wk m ↦
    let nm := padicNorm p (Denumerable.ofNat ℚ (wk.1.getD m 0))
    decide ((1 : ℚ) / 2 ^ m < nm) && decide ((1 : ℚ) / 2 ^ m < nm ^ 2 / 2 ^ (wk.2 + 1))
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    (firstHit pred (w, k) w.length).map fun m ↦ encodeRat (Denumerable.ofNat ℚ (w.getD m 0))⁻¹
  have hnm : Computable fun wkm : (List ℕ × ℕ) × ℕ ↦
      padicNorm p (Denumerable.ofNat ℚ (wkm.1.1.getD wkm.2 0)) :=
    (computable_padicNorm p).comp ((Computable.ofNat ℚ).comp
      (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst) Computable.snd))
  have hlhs : Computable fun wkm : (List ℕ × ℕ) × ℕ ↦ (1 : ℚ) / 2 ^ wkm.2 :=
    computable_rat_div.comp (Computable.const 1)
      (computable_rat_pow.comp (Computable.const 2) Computable.snd)
  have hrhs2 : Computable fun wkm : (List ℕ × ℕ) × ℕ ↦
      (padicNorm p (Denumerable.ofNat ℚ (wkm.1.1.getD wkm.2 0))) ^ 2 / 2 ^ (wkm.1.2 + 1) :=
    computable_rat_div.comp (computable_rat_pow.comp hnm (Computable.const 2))
      (computable_rat_pow.comp (Computable.const 2)
        (Computable.succ.comp (Computable.snd.comp Computable.fst)))
  have hcomp : Computable₂ step :=
    (Computable.option_map (computable_firstHit
      (comp_and (computable_rat_lt_decide.comp (hlhs.pair hnm))
        (computable_rat_lt_decide.comp (hlhs.pair hrhs2))).to₂
      (Computable.list_length.comp Computable.fst))
      (Computable.encode.comp (computable_rat_inv.comp ((Computable.ofNat ℚ).comp
        (comp_getD (0 : ℕ) (Computable.fst.comp Computable.fst) Computable.snd)))).to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hmlt, hm_true, hm_min⟩ := (firstHit_spec pred (u, k) u.length).2 m |>.mp hm
    have hget : ∀ j ≤ m, v.getD j 0 = u.getD j 0 := fun j hj ↦
      getD_prefixWord_of_lt_le huv (lt_of_le_of_lt hj hmlt)
    have hpred : ∀ j ≤ m, pred (v, k) j = pred (u, k) j := fun j hj ↦ by
      dsimp only [pred]; rw [hget j hj]
    rw [((firstHit_spec pred (v, k) v.length).2 m).mpr ⟨lt_of_lt_of_le hmlt huv.length_le,
      (hpred m le_rfl).symm ▸ hm_true, fun j hj ↦ (hpred j hj.le).symm ▸ hm_min j hj⟩,
      Option.map_some, hget m le_rfl]
  have hF : IsType2Computable (evalWordMachine (wordMachineOfStep step)) :=
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩
  refine isComputableMap_iff.mpr ⟨_, hF, isRealizer_iff.mpr fun q_in x y hxq hy ↦ ?_⟩
  obtain ⟨hx0, rfl⟩ := hy
  let r : ℕ → ℚ := fun m ↦ Denumerable.ofNat ℚ (q_in m)
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hex : ∀ k : ℕ, ∃ m : ℕ, (1 : ℚ) / 2 ^ m < padicNorm p (r m) ∧
      (1 : ℚ) / 2 ^ m < (padicNorm p (r m)) ^ 2 / 2 ^ (k + 1) := fun k ↦ by
    let ε := min ‖x‖ (‖x‖ ^ 2 / (2 : ℝ) ^ (k + 1))
    have hε : 0 < ε := lt_min hx_norm_pos (div_pos (sq_pos_of_pos hx_norm_pos) (by positivity))
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
      (by norm_num)).eventually (gt_mem_nhds hε)).exists
    have hpow_m : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ)⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hxq m
    rw [padicComputableMetricSpace_denseSeq, dist_comm, dist_eq_norm] at hd
    have hnorm_eq : ‖(r m : ℚ_[p])‖ = ‖x‖ := (Padic.norm_eq_of_norm_sub_lt_left
      (hd.trans_lt ((hpow_m ▸ hm).trans_le (min_le_left _ _)))).symm
    rw [Padic.eq_padicNorm] at hnorm_eq
    have h1 : (((1 : ℚ) / 2 ^ m : ℚ) : ℝ) < (padicNorm p (r m) : ℝ) := by
      rw [hnorm_eq]; push_cast; rw [one_div, ← inv_pow]; exact hm.trans_le (min_le_left _ _)
    have h2 : (((1 : ℚ) / 2 ^ m : ℚ) : ℝ) < (((padicNorm p (r m)) ^ 2 / 2 ^ (k + 1) : ℚ) : ℝ) := by
      push_cast; rw [hnorm_eq, one_div, ← inv_pow]; exact hm.trans_le (min_le_right _ _)
    exact ⟨m, by exact_mod_cast h1, by exact_mod_cast h2⟩
  classical
  refine ⟨fun k ↦ encodeRat (r (Nat.find (hex k)))⁻¹, ?_,
    mem_cauchyRep_of_approx_two_pow_succ fun k ↦ ?_⟩
  · rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]
    intro k; let m₀ := Nat.find (hex k); refine ⟨m₀ + 1, ?_⟩; dsimp only [step]
    have hhit : firstHit pred (prefixWord q_in (m₀ + 1), k) (prefixWord q_in (m₀ + 1)).length =
        some m₀ := by
      rw [length_prefixWord]
      refine ((firstHit_spec pred (prefixWord q_in (m₀ + 1), k) (m₀ + 1)).2 m₀).mpr
        ⟨Nat.lt_succ_self m₀, ?_, fun j hj ↦ ?_⟩
      · dsimp only [pred]; rw [getD_prefixWord q_in (Nat.lt_succ_self m₀) 0]
        exact Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Nat.find_spec (hex k)).1, decide_eq_true (Nat.find_spec (hex k)).2⟩
      · dsimp only [pred]; rw [getD_prefixWord q_in (hj.trans (Nat.lt_succ_self m₀)) 0]
        by_contra htrue
        rw [Bool.not_eq_false, Bool.and_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq] at htrue
        exact Nat.find_min (hex k) hj htrue
    rw [hhit, Option.map_some, getD_prefixWord q_in (Nat.lt_succ_self m₀) 0]
  · let m₀ := Nat.find (hex k); obtain ⟨hm1, hm2⟩ := Nat.find_spec (hex k)
    change (1 : ℚ) / 2 ^ m₀ < padicNorm p (r m₀) at hm1
    change (1 : ℚ) / 2 ^ m₀ < (padicNorm p (r m₀)) ^ 2 / 2 ^ (k + 1) at hm2
    have hd := (padicComputableMetricSpace p).dist_denseSeq_le_of_mem_cauchyRep hxq m₀
    rw [padicComputableMetricSpace_denseSeq, dist_comm, dist_eq_norm] at hd
    have hpow_m₀ : (2 : ℝ) ^ (-(m₀ : ℤ)) = (((1 : ℚ) / 2 ^ m₀ : ℚ) : ℝ) := by
      push_cast; rw [one_div, zpow_neg, zpow_natCast]
    have hnorm_eq : ‖x‖ = ‖(r m₀ : ℚ_[p])‖ := Padic.norm_eq_of_norm_sub_lt_right
      (by rw [Padic.eq_padicNorm]; exact hd.trans_lt (hpow_m₀ ▸ (by exact_mod_cast hm1)))
    have hr0 : (r m₀ : ℚ_[p]) ≠ 0 := norm_pos_iff.mp (hnorm_eq ▸ hx_norm_pos)
    rw [padicComputableMetricSpace_denseSeq, ofNat_encodeRat, Rat.cast_inv, dist_eq_norm,
      show x⁻¹ - (r m₀ : ℚ_[p])⁻¹ = ((r m₀ : ℚ_[p]) - x) / (x * (r m₀ : ℚ_[p])) by
        field_simp [hx0, hr0],
      norm_div, norm_mul, norm_sub_rev, ← hnorm_eq, ← sq]
    have hdiv : (2 : ℝ) ^ (-(m₀ : ℤ)) / ‖x‖ ^ 2 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hx_norm_pos)]
      conv_rhs => rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
      rw [hpow_m₀, hnorm_eq, Padic.eq_padicNorm]; exact_mod_cast hm2
    exact (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans_lt hdiv

/-- The natural-number embedding `Nat.cast : ℕ → ℚ_[p]` is
`(Representation.natRep, padicRep p)`-computable (L2503, L2569–2573). -/
theorem isComputableMap_padic_natCast (p : ℕ) [Fact p.Prime] :
    IsComputableMap Representation.natRep (padicRep p)
      ((Nat.cast : ℕ → ℚ_[p]) : ℕ →. ℚ_[p]) := by
  let ψ : ℕ → ℕ → ℕ := fun n _ ↦ encodeRat (n : ℚ)
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_apply_zero
    (Computable.encode.comp (computable_rat_ofNat.comp Computable.fst)).to₂,
    isRealizer_lift_iff.mpr fun q n hn ↦ ⟨ψ (q 0), Part.mem_some _, ?_⟩⟩
  rw [Representation.mem_natRep_iff] at hn
  have heq : (padicComputableMetricSpace p).denseSeq (encodeRat (q 0 : ℚ)) = (n : ℚ_[p]) := by
    rw [padicComputableMetricSpace_denseSeq, ofNat_encodeRat, hn, Rat.cast_natCast]
  simpa [ψ, ← heq] using (padicComputableMetricSpace p).mem_cauchyRep_const (encodeRat (q 0 : ℚ))

end PadicOperations

/-! ### Ultrametric segments and convexity (Lemmas 11–12, L2576–2647, Schikhof Prop. 24.2) -/

section UltrametricConvexity

/-- The ultrametric segment `[x, y] := Metric.closedBall x (dist x y)` (L2577). -/
def ultraSegment {X : Type*} [MetricSpace X] (x y : X) : Set X :=
  Metric.closedBall x (dist x y)

/-- Definitional equality for `ultraSegment`. -/
theorem ultraSegment_def {X : Type*} [MetricSpace X] (x y : X) :
    ultraSegment x y = Metric.closedBall x (dist x y) := by rfl

/-- Membership characterization for `ultraSegment`. -/
@[simp] theorem mem_ultraSegment_iff {X : Type*} [MetricSpace X] {x y z : X} :
    z ∈ ultraSegment x y ↔ dist z x ≤ dist x y := Iff.rfl

/-- `x` lies in `ultraSegment x y`. -/
theorem left_mem_ultraSegment {X : Type*} [MetricSpace X] (x y : X) : x ∈ ultraSegment x y := by
  simp [dist_nonneg]

/-- `y` lies in `ultraSegment x y`. -/
theorem right_mem_ultraSegment {X : Type*} [MetricSpace X] (x y : X) : y ∈ ultraSegment x y := by
  simp [dist_comm]

/-- In an ultrametric space, `[x, y] = Metric.closedBall y (dist x y)` (L2577). -/
theorem ultraSegment_eq_closedBall_right {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (x y : X) : ultraSegment x y = Metric.closedBall y (dist x y) :=
  IsUltrametricDist.closedBall_eq_of_mem (right_mem_ultraSegment x y)

/-- Symmetry of ultrametric segments: `[x, y] = [y, x]`. -/
theorem ultraSegment_comm {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    (x y : X) : ultraSegment x y = ultraSegment y x := by
  rw [ultraSegment_eq_closedBall_right, ultraSegment_def, dist_comm]

/-- Any closed ball containing `{x, y}` in an ultrametric space has radius `≥ dist x y` (L2587). -/
theorem radius_ge_dist_of_subset_closedBall {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {x y z : X} {r : ℝ} (hsub : ({x, y} : Set X) ⊆ Metric.closedBall z r) :
    dist x y ≤ r :=
  (dist_triangle_max x z y).trans (max_le (hsub (by simp))
    (by rw [dist_comm]; exact hsub (by simp)))

/-- Any closed ball containing `{x, y}` in an ultrametric space contains `[x, y]`. -/
theorem ultraSegment_subset_closedBall_of_subset {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {x y z : X} {r : ℝ} (hsub : ({x, y} : Set X) ⊆ Metric.closedBall z r) :
    ultraSegment x y ⊆ Metric.closedBall z r := by
  rw [ultraSegment_def, IsUltrametricDist.closedBall_eq_of_mem (hsub (Set.mem_insert x {y}))]
  exact Metric.closedBall_subset_closedBall (radius_ge_dist_of_subset_closedBall hsub)

/-- Uniqueness of the smallest-radius closed ball containing `{x, y}` (L2577–2588). -/
theorem ultraSegment_eq_closedBall_of_mem_subset {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {x y z : X} {r : ℝ} (hx : x ∈ Metric.closedBall z r) (hy : y ∈ Metric.closedBall z r)
    (hsub : Metric.closedBall z r ⊆ ultraSegment x y) :
    ultraSegment x y = Metric.closedBall z r :=
  Set.Subset.antisymm (ultraSegment_subset_closedBall_of_subset fun _ hw ↦ by
    rcases hw with rfl | rfl <;> assumption) hsub

/-- Schikhof Proposition 24.2(i) (Lemma 11, L2589–2610): in a non-archimedean valued field,
`z ∈ [x, y] ↔ ∃ lam, ‖lam‖ ≤ 1 ∧ z = lam * x + (1 - lam) * y`. -/
theorem mem_ultraSegment_iff_exists_norm_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y z : K} :
    z ∈ ultraSegment x y ↔ ∃ lam : K, ‖lam‖ ≤ 1 ∧ z = lam * x + (1 - lam) * y := by
  constructor
  · intro hz
    by_cases hxy : x = y
    · subst hxy
      rw [mem_ultraSegment_iff, dist_self] at hz
      exact ⟨1, by simp, by simp [dist_le_zero.mp hz]⟩
    · rw [ultraSegment_eq_closedBall_right, Metric.mem_closedBall, dist_eq_norm,
        dist_eq_norm] at hz
      refine ⟨(z - y) / (x - y), by rw [norm_div]; exact div_le_one_of_le₀ hz (norm_nonneg _), ?_⟩
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      field_simp [hne]; ring
  · rintro ⟨lam, hlam, rfl⟩
    rw [ultraSegment_eq_closedBall_right, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
      show lam * x + (1 - lam) * y - y = lam * (x - y) by ring, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hlam

/-- A subset `C` of a metric space is ultrametrically convex if `[x, y] ⊆ C` for all `x, y ∈ C`
(L2611–2612). -/
def IsUltrametricallyConvex {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ultraSegment x y ⊆ C

/-- Definitional equality for `IsUltrametricallyConvex`. -/
theorem isUltrametricallyConvex_def {X : Type*} [MetricSpace X] (C : Set X) :
    IsUltrametricallyConvex C = ∀ x ∈ C, ∀ y ∈ C, ultraSegment x y ⊆ C := by rfl

/-- Unfolding equivalence for `IsUltrametricallyConvex`. -/
@[simp] theorem isUltrametricallyConvex_iff {X : Type*} [MetricSpace X] {C : Set X} :
    IsUltrametricallyConvex C ↔ ∀ x ∈ C, ∀ y ∈ C, ultraSegment x y ⊆ C := Iff.rfl

/-- `n`-ary ultrametric convexity predicate `Cvx_n(C)` (Lemma 12, L2616–2618). -/
def CvxN {K : Type*} [NormedField K] (n : ℕ) (C : Set K) : Prop :=
  ∀ (w : Fin n → K) (α : Fin n → K),
    (∀ i, w i ∈ C) → (∀ i, ‖α i‖ ≤ 1) → (∑ i, α i = 1) → (∑ i, α i * w i) ∈ C

/-- Definitional equality for `CvxN`. -/
theorem cvxN_def {K : Type*} [NormedField K] (n : ℕ) (C : Set K) :
    CvxN n C = ∀ (w : Fin n → K) (α : Fin n → K),
      (∀ i, w i ∈ C) → (∀ i, ‖α i‖ ≤ 1) → (∑ i, α i = 1) → (∑ i, α i * w i) ∈ C := by rfl

/-- Unfolding equivalence for `CvxN`. -/
@[simp] theorem cvxN_iff {K : Type*} [NormedField K] {n : ℕ} {C : Set K} :
    CvxN n C ↔ ∀ (w : Fin n → K) (α : Fin n → K),
      (∀ i, w i ∈ C) → (∀ i, ‖α i‖ ≤ 1) → (∑ i, α i = 1) → (∑ i, α i * w i) ∈ C := Iff.rfl

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- `CvxN n C` implies `CvxN 2 C` whenever `2 ≤ n` (L2624–2625). -/
theorem cvxN_two_of_le {K : Type*} [NormedField K] {n : ℕ} {C : Set K}
    (hn : 2 ≤ n) (hC : CvxN n C) : CvxN 2 C := by
  intro w α hw hα hsum
  let w' : Fin n → K := fun i ↦ if i.1 = 0 then w 0 else w 1
  let α' : Fin n → K := fun i ↦ if i.1 = 0 then α 0 else if i.1 = 1 then α 1 else 0
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hzero : ∀ i ∉ ({i0, i1} : Finset (Fin n)), α' i = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, not_or] at hi
    simp [α', hi.1, hi.2]
  have hsum' : ∑ i : Fin n, α' i = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) (fun i _ hi ↦ hzero i hi),
      Finset.sum_pair hne]; rw [sum_fin_two] at hsum; simpa [α', i0, i1] using hsum
  have hcomb : ∑ i : Fin n, α' i * w' i = ∑ i : Fin 2, α i * w i := by
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) (fun i _ hi ↦ by simp [hzero i hi]),
      Finset.sum_pair hne, sum_fin_two]; simp [α', w', i0, i1]
  rw [← hcomb]
  exact hC w' α' (fun i ↦ by dsimp only [w']; split_ifs <;> exact hw _)
    (fun i ↦ by dsimp only [α']; split_ifs <;> [exact hα 0; exact hα 1; simp]) hsum'

/-- Equivalence between `CvxN 2 C` and `IsUltrametricallyConvex C`. -/
theorem cvxN_two_iff_isUltrametricallyConvex {K : Type*} [NormedField K] [IsUltrametricDist K]
    {C : Set K} : CvxN 2 C ↔ IsUltrametricallyConvex C := by
  constructor
  · intro hC x hx y hy z hz
    obtain ⟨lam, hlam, rfl⟩ := mem_ultraSegment_iff_exists_norm_le_one.mp hz
    have h1lam : ‖1 - lam‖ ≤ 1 := by
      have hmax := IsUltrametricDist.norm_add_le_max (1 : K) (-lam)
      rw [← sub_eq_add_neg, norm_one, norm_neg] at hmax
      exact hmax.trans (max_le le_rfl hlam)
    rw [show lam * x + (1 - lam) * y = ∑ i : Fin 2, ![lam, 1 - lam] i * ![x, y] i by
      rw [sum_fin_two]; simp]
    exact hC ![x, y] ![lam, 1 - lam] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
      (Fin.forall_fin_two.mpr ⟨hlam, h1lam⟩) (by rw [sum_fin_two]; simp)
  · intro hC w α hw hα hsum
    rw [sum_fin_two] at hsum ⊢; rw [eq_sub_of_add_eq' hsum]
    exact hC (w 0) (hw 0) (w 1) (hw 1)
      (mem_ultraSegment_iff_exists_norm_le_one.mpr ⟨α 0, hα 0, rfl⟩)

private lemma exists_edist_sum_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 2 ≤ n) (a : K) {w α : Fin n → K} (hα : ∀ i, ‖α i‖ ≤ 1) (hsum : ∑ i, α i = 1) :
    ∃ i₀ : Fin n, edist (∑ i : Fin n, α i * w i) a ≤ edist (w i₀) a := by
  have heq : (∑ i : Fin n, α i * w i) - a = ∑ i : Fin n, α i * (w i - a) := by
    rw [show (∑ i : Fin n, α i * w i) - a = (∑ i : Fin n, α i * w i) - (∑ i : Fin n, α i) * a by
      rw [hsum, one_mul], Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i₀, -, hi₀⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ α i * (w i - a)
  refine ⟨i₀, ?_⟩
  rw [edist_dist, dist_eq_norm, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal (heq ▸ hi₀.trans ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hα i₀)

/-- Schikhof Proposition 24.2(iv) (Lemma 12, L2613–2647) via `edist`: for `2 ≤ n`, `CvxN n C` holds
iff `C` is a closed or open extended-metric ball `{x | edist x a ≤ r}` or `{x | edist x a < r}`
for some `a : K` and `r : ℝ≥0∞` (covering `∅`, singletons, finite balls, and `Set.univ`). -/
theorem cvxN_iff_exists_edist_ball {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 2 ≤ n) {C : Set K} :
    CvxN n C ↔
      ∃ (a : K) (r : ℝ≥0∞), C = {x : K | edist x a ≤ r} ∨ C = {x : K | edist x a < r} := by
  constructor
  · intro hC
    have hconv := cvxN_two_iff_isUltrametricallyConvex.mp (cvxN_two_of_le hn hC)
    rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, 0, Or.inr (by ext x; simp)⟩
    · let r : ℝ≥0∞ := ⨆ y : C, edist y.1 a
      have hC_sub : C ⊆ {x : K | edist x a ≤ r} := fun y hy ↦
        le_iSup (fun z : C ↦ edist z.1 a) ⟨y, hy⟩
      have hstep : ∀ ⦃x y : K⦄, y ∈ C → edist x a ≤ edist y a → x ∈ C := fun x y hy hle ↦ by
        have hd : dist x a ≤ dist a y := by
          rwa [dist_comm a y, ← ENNReal.ofReal_le_ofReal_iff dist_nonneg,
            ← edist_dist, ← edist_dist]
        exact hconv a ha y hy (by simpa [ultraSegment_comm] using hd)
      have hball_sub : {x : K | edist x a < r} ⊆ C := fun x hx ↦ by
        obtain ⟨⟨y, hy⟩, hxy⟩ := lt_iSup_iff.mp (show edist x a < ⨆ y : C, edist y.1 a from hx)
        exact hstep hy hxy.le
      by_cases heq : C = {x : K | edist x a < r}
      · exact ⟨a, r, Or.inr heq⟩
      · refine ⟨a, r, Or.inl (Set.Subset.antisymm hC_sub fun x hx ↦ ?_)⟩
        have hnot : ¬ C ⊆ {x : K | edist x a < r} :=
          fun hs ↦ heq (Set.Subset.antisymm hs hball_sub)
        obtain ⟨y, hy, hynot⟩ := Set.not_subset.mp hnot
        exact hstep hy (hx.trans (not_lt.mp hynot))
  · rintro ⟨a, r, rfl | rfl⟩ w α hw hα hsum
    · obtain ⟨i₀, hi₀⟩ := exists_edist_sum_le hn a hα hsum; exact hi₀.trans (hw i₀)
    · obtain ⟨i₀, hi₀⟩ := exists_edist_sum_le hn a hα hsum; exact hi₀.trans_lt (hw i₀)

/-- Extended-metric ball (`Metric.closedEBall` / `Metric.eball`) characterization of `CvxN n C`
for `2 ≤ n`. -/
theorem cvxN_iff_exists_eball {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 2 ≤ n) {C : Set K} :
    CvxN n C ↔ ∃ (a : K) (r : ℝ≥0∞), C = Metric.closedEBall a r ∨ C = Metric.eball a r := by
  simpa [Metric.closedEBall, Metric.eball] using cvxN_iff_exists_edist_ball hn (C := C)

/-- Real-radius-or-`Set.univ` characterization of `CvxN n C` for `2 ≤ n`. -/
theorem cvxN_iff_exists_metric_ball_or_univ {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : 2 ≤ n) {C : Set K} :
    CvxN n C ↔
      (∃ (a : K) (r : ℝ), 0 ≤ r ∧ (C = Metric.closedBall a r ∨ C = Metric.ball a r)) ∨
        C = Set.univ := by
  rw [cvxN_iff_exists_edist_ball hn]
  constructor
  · rintro ⟨a, r, rfl | rfl⟩
    · by_cases htop : r = ⊤
      · subst htop; right; ext x; simp
      · exact Or.inl ⟨a, r.toReal, ENNReal.toReal_nonneg, Or.inl (by
          ext x; simp [Metric.mem_closedBall, edist_dist, ENNReal.ofReal_le_iff_le_toReal htop])⟩
    · by_cases htop : r = ⊤
      · subst htop; right; ext x; simp [edist_lt_top]
      · refine Or.inl ⟨a, r.toReal, ENNReal.toReal_nonneg, Or.inr ?_⟩
        ext x; simp only [Set.mem_ofPred_eq, Metric.mem_ball, edist_dist]
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        by_cases hpos : 0 < r.toReal
        · exact ENNReal.ofReal_lt_ofReal_iff hpos
        · simp [le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg, dist_nonneg]
  · rintro (⟨a, r, hr, rfl | rfl⟩ | rfl)
    · exact ⟨a, ENNReal.ofReal r, Or.inl (by
        ext x; simp [Metric.mem_closedBall, edist_dist, ENNReal.ofReal_le_ofReal_iff hr])⟩
    · refine ⟨a, ENNReal.ofReal r, Or.inr ?_⟩
      ext x; simp only [Metric.mem_ball, Set.mem_ofPred_eq, edist_dist]
      by_cases hpos : 0 < r
      · exact (ENNReal.ofReal_lt_ofReal_iff hpos).symm
      · simp [le_antisymm (not_lt.mp hpos) hr, dist_nonneg]
    · exact ⟨0, ⊤, Or.inl (by ext x; simp)⟩

/-- Characterization of ultrametrically convex subsets of a non-archimedean valued field. -/
theorem isUltrametricallyConvex_iff_exists_edist_ball {K : Type*} [NormedField K]
    [IsUltrametricDist K] {C : Set K} :
    IsUltrametricallyConvex C ↔
      ∃ (a : K) (r : ℝ≥0∞), C = {x : K | edist x a ≤ r} ∨ C = {x : K | edist x a < r} := by
  rw [← cvxN_two_iff_isUltrametricallyConvex]; exact cvxN_iff_exists_edist_ball le_rfl

end UltrametricConvexity

end Papers.arxiv_1801_10280
