module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. J. K. Kleijn, J. van Waaij, "Asymptotic uncertainty quantification for communities in sparse
planted bi-section models", arXiv:1810.09533 (v3), https://arxiv.org/abs/1810.09533. Original paper
copyright (c) 2018 B. J. K. Kleijn, J. van Waaij, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Planted Bisection Model: Parameter Space, Pair-Exchange Metric, and Posterior Law

Foundational objects for the planted bi-section model on `2 * n` vertices (Kleijn–van Waaij,
`arXiv:1810.09533v3`, Sections 2 and 4 and Appendix A):
1. **Parameter space**: balanced vectors `BalancedBisectionVec n` ($\Theta'_n$), negation `neg`,
   quotient `BisectionClass n` ($\Theta_n$) with discrete measurable structure and cardinality
   `(2 * n).choose n / 2`, partitions `BisectionClass.parts`, and `BisectionClass.SameClass`.
2. **Pair-exchange geometry**: `pairExchangeVecDist` ($k'$), `bisectionDist` ($k$),
   shell cardinalities for `bisectionShell` ($V_{n,k}$), `bisectionTail` ($V_n$/$W_n$),
   `bisectionBall` ($B_n$), and `bisectionDiam` ($\mathrm{diam}_n$).
3. **Model, consistency & posterior**: `pbmEdgeProb` ($Q_n$), `pbmMeasure` ($P_{\theta,n}$),
   `pbmLikelihood` ($p_{\theta,n}$), `pbmKernel`, Erdős–Rényi reduction, `RecoversExactly`,
   `RecoversAlmostExactly`, `RecoversWithRate`, `pbmUniformPrior` ($\Pi_n$), `pbmPriorPredictive`
   ($P_n^{\Pi}$), `pbmLocalPriorPredictive` ($P_n^{\Pi|B}$), `pbmPosteriorKernel`, `pbmPosterior`
   ($\Pi(\cdot \mid X^n)$), Bayes disintegration, and fraction-of-sums evaluation.

## Main declarations
- Parameter space: `Papers.arxiv_1810_09533.BalancedBisectionVec`,
  `Papers.arxiv_1810_09533.BalancedBisectionVec.classZeroFinset`,
  `Papers.arxiv_1810_09533.BalancedBisectionVec.classOneFinset`,
  `Papers.arxiv_1810_09533.BalancedBisectionVec.neg`,
  `Papers.arxiv_1810_09533.card_balancedBisectionVec`,
  `Papers.arxiv_1810_09533.bisectionSetoid`, `Papers.arxiv_1810_09533.BisectionClass`,
  `Papers.arxiv_1810_09533.two_mul_card_bisectionClass`,
  `Papers.arxiv_1810_09533.card_bisectionClass`,
  `Papers.arxiv_1810_09533.card_bisectionClass_pos`,
  `Papers.arxiv_1810_09533.BisectionClass.parts`,
  `Papers.arxiv_1810_09533.BisectionClass.parts_injective`,
  `Papers.arxiv_1810_09533.BisectionClass.SameClass`.
- Metric, shells & diameter: `Papers.arxiv_1810_09533.pairExchangeVecDist`,
  `Papers.arxiv_1810_09533.bisectionDist`,
  `Papers.arxiv_1810_09533.exists_rep_pairExchangeVecDist_eq`,
  `Papers.arxiv_1810_09533.bisectionShell`,
  `Papers.arxiv_1810_09533.card_bisectionShell_of_two_mul_lt`,
  `Papers.arxiv_1810_09533.two_mul_card_bisectionShell_of_two_mul_eq`,
  `Papers.arxiv_1810_09533.card_bisectionShell_le`, `Papers.arxiv_1810_09533.bisectionTail`,
  `Papers.arxiv_1810_09533.coe_bisectionTail_one`, `Papers.arxiv_1810_09533.bisectionBall`,
  `Papers.arxiv_1810_09533.bisectionDiam`, `Papers.arxiv_1810_09533.bisectionDiam_eq_zero_iff`,
  `Papers.arxiv_1810_09533.bisectionDiam_bisectionBall_le`,
  `Papers.arxiv_1810_09533.bisectionDiam_univ`.
- Model, consistency & posterior: `Papers.arxiv_1810_09533.pbmEdgeProb`,
  `Papers.arxiv_1810_09533.pbmMeasure`, `Papers.arxiv_1810_09533.pbmLikelihood`,
  `Papers.arxiv_1810_09533.pbmKernel`, `Papers.arxiv_1810_09533.pbmLikelihood_pos`,
  `Papers.arxiv_1810_09533.pbmMeasure_same_eq_binomialRandom`,
  `Papers.arxiv_1810_09533.RecoversExactly`, `Papers.arxiv_1810_09533.RecoversAlmostExactly`,
  `Papers.arxiv_1810_09533.RecoversWithRate`,
  `Papers.arxiv_1810_09533.RecoversExactly.recoversAlmostExactly`,
  `Papers.arxiv_1810_09533.RecoversWithRate.recoversAlmostExactly`,
  `Papers.arxiv_1810_09533.pbmUniformPrior`,
  `Papers.arxiv_1810_09533.pbmPriorPredictive`,
  `Papers.arxiv_1810_09533.pbmLocalPriorPredictive`,
  `Papers.arxiv_1810_09533.pbmPosteriorKernel`, `Papers.arxiv_1810_09533.pbmPosterior`,
  `Papers.arxiv_1810_09533.pbmMeasure_ac_pbmPriorPredictive`,
  `Papers.arxiv_1810_09533.lintegral_pbmPosterior_eq_setLIntegral_pbmMeasure`,
  `Papers.arxiv_1810_09533.pbmPosterior_real_apply`.

## Source correspondence
`pbm-jspi2.tex` (`arXiv:1810.09533v3`):
- Section 2.1 (Eqs. (3)–(7), Definitions 2.1–2.2): `BalancedBisectionVec`, `bisectionSetoid`,
  `BisectionClass`, `BisectionClass.parts`, `BisectionClass.SameClass`, `pairExchangeVecDist`,
  `bisectionDist`, `bisectionShell`, shell cardinalities, `bisectionTail`, `pbmEdgeProb`,
  `pbmMeasure`, `pbmLikelihood`, `pbmMeasure_same_eq_binomialRandom`, `RecoversExactly`,
  `RecoversAlmostExactly`, `RecoversWithRate`.
- Section 2.2 & Appendix A (Definitions A.1–A.2, Eqs. (31)–(33)): `pbmUniformPrior`, `pbmKernel`,
  `pbmPriorPredictive`, `pbmLocalPriorPredictive`, `pbmPosteriorKernel`, `pbmPosterior`,
  `pbmMeasure_ac_pbmPriorPredictive`, disintegration and fraction-of-sums formulas.
- Section 4 (Eq. (26) and diameter definition): `bisectionBall`, `bisectionDiam`,
  `bisectionDiam_bisectionBall_le`, `bisectionDiam_univ`.
-/

@[expose] public section
namespace Papers.arxiv_1810_09533
open Asymptotics MeasureTheory Measure Filter ProbabilityTheory
open scoped ENNReal Finset NNReal SimpleGraph

/-! ### 1. Balanced bisection vectors and quotient classes -/
section ParameterSpace

/-- Binary class-assignment vector on `Fin (2 * n)` with `n` zeros (`false`) and `n` ones. -/
structure BalancedBisectionVec (n : ℕ) : Type where
  /-- Underlying binary assignment on `2 * n` vertices. -/
  toFun : Fin (2 * n) → Bool
  /-- Balance condition: exactly `n` vertices take value `false`. -/
  card_false_eq : #(Finset.univ.filter (fun i ↦ toFun i = false)) = n
  deriving DecidableEq

namespace BalancedBisectionVec
variable {n : ℕ}
instance (n : ℕ) : FunLike (BalancedBisectionVec n) (Fin (2 * n)) Bool where
  coe := BalancedBisectionVec.toFun
  coe_injective θ₁ θ₂ h := by cases θ₁; cases θ₂; simp_all
@[ext] theorem ext {θ₁ θ₂ : BalancedBisectionVec n} (h : ∀ i, θ₁ i = θ₂ i) : θ₁ = θ₂ :=
  DFunLike.ext θ₁ θ₂ h
@[simp] theorem coe_mk (f : Fin (2 * n) → Bool)
    (hf : #(Finset.univ.filter (fun i ↦ f i = false)) = n) :
    ((⟨f, hf⟩ : BalancedBisectionVec n) : Fin (2 * n) → Bool) = f := rfl
/-- Class-zero vertex finset $Z_n(\theta') = \{i : \theta'_i = \mathrm{false}\}$. -/
def classZeroFinset (θ' : BalancedBisectionVec n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i ↦ θ' i = false)
/-- Class-one vertex finset $Z_n^c(\theta') = \{i : \theta'_i = \mathrm{true}\}$. -/
def classOneFinset (θ' : BalancedBisectionVec n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i ↦ θ' i = true)
@[simp, grind =] theorem mem_classZeroFinset_iff {θ' : BalancedBisectionVec n} {i : Fin (2 * n)} :
    i ∈ θ'.classZeroFinset ↔ θ' i = false := by simp [classZeroFinset]
@[simp, grind =] theorem mem_classOneFinset_iff {θ' : BalancedBisectionVec n} {i : Fin (2 * n)} :
    i ∈ θ'.classOneFinset ↔ θ' i = true := by simp [classOneFinset]
@[simp] theorem card_classZeroFinset (θ' : BalancedBisectionVec n) :
    θ'.classZeroFinset.card = n := θ'.card_false_eq
@[simp] theorem compl_classZeroFinset (θ' : BalancedBisectionVec n) :
    θ'.classZeroFinsetᶜ = θ'.classOneFinset := by ext i; cases h : θ' i <;> simp [h]
@[simp] theorem card_classOneFinset (θ' : BalancedBisectionVec n) :
    θ'.classOneFinset.card = n := by
  rw [← compl_classZeroFinset, Finset.card_compl, Fintype.card_fin, card_classZeroFinset]; omega
theorem disjoint_classZeroFinset_classOneFinset (θ' : BalancedBisectionVec n) :
    Disjoint θ'.classZeroFinset θ'.classOneFinset :=
  (compl_classZeroFinset θ') ▸ disjoint_compl_right
theorem classZeroFinset_union_classOneFinset (θ' : BalancedBisectionVec n) :
    θ'.classZeroFinset ∪ θ'.classOneFinset = Finset.univ :=
  (compl_classZeroFinset θ') ▸ Finset.union_compl θ'.classZeroFinset
theorem classZeroFinset_injective : Function.Injective (classZeroFinset (n := n)) := by
  intro θ₁' θ₂' h; ext i
  have hi : θ₁' i = false ↔ θ₂' i = false := by
    simpa only [mem_classZeroFinset_iff] using Finset.ext_iff.mp h i
  cases h1 : θ₁' i <;> cases h2 : θ₂' i <;> simp_all
/-- Equivalence between `BalancedBisectionVec n` and `n`-element subsets of `Fin (2 * n)`. -/
def equivPowersetCard (n : ℕ) :
    BalancedBisectionVec n ≃ (Finset.univ : Finset (Fin (2 * n))).powersetCard n where
  toFun θ' := ⟨θ'.classZeroFinset,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, θ'.card_classZeroFinset⟩⟩
  invFun S := ⟨fun i ↦ decide (i ∉ S.1), by
    have h : Finset.univ.filter (fun i : Fin (2 * n) ↦ decide (i ∉ S.1) = false) = S.1 := by
      ext i; simp
    rw [h, (Finset.mem_powersetCard.mp S.2).2]⟩
  left_inv _ := classZeroFinset_injective <| by ext i; simp
  right_inv _ := Subtype.ext <| by ext i; simp
instance (n : ℕ) : Fintype (BalancedBisectionVec n) := Fintype.ofEquiv _ (equivPowersetCard n).symm
/-- Construct a `BalancedBisectionVec n` from an `n`-element zero-class finset `S`. -/
def ofClassZeroFinset (S : Finset (Fin (2 * n))) (hS : S.card = n) : BalancedBisectionVec n :=
  (equivPowersetCard n).symm ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
@[simp] theorem classZeroFinset_ofClassZeroFinset (S : Finset (Fin (2 * n))) (hS : S.card = n) :
    (ofClassZeroFinset S hS).classZeroFinset = S := by
  ext i; simp [ofClassZeroFinset, equivPowersetCard]
/-- Canonical balanced bisection vector placing `0, ..., n - 1` in class zero. -/
def canonical (n : ℕ) : BalancedBisectionVec n :=
  ofClassZeroFinset (Finset.univ.image fun j : Fin n ↦ ⟨j.1, by omega⟩) <| by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext <| by
      simpa using Fin.ext_iff.mp h), Finset.card_fin]
instance (n : ℕ) : Nonempty (BalancedBisectionVec n) := ⟨canonical n⟩
/-- Componentwise negation involution `θ' ↦ ¬θ'` swapping class zero and class one. -/
def neg (θ' : BalancedBisectionVec n) : BalancedBisectionVec n where
  toFun i := !(θ' i)
  card_false_eq := by
    have h : Finset.univ.filter (fun i ↦ (!θ' i) = false) = θ'.classOneFinset := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classOneFinset_iff,
        Bool.not_eq_false']
    rw [h, card_classOneFinset]
@[simp] theorem neg_apply (θ' : BalancedBisectionVec n) (i : Fin (2 * n)) :
    θ'.neg i = !(θ' i) := rfl
@[simp] theorem neg_neg (θ' : BalancedBisectionVec n) : θ'.neg.neg = θ' := by ext i; simp
@[simp] theorem classZeroFinset_neg (θ' : BalancedBisectionVec n) :
    θ'.neg.classZeroFinset = θ'.classOneFinset := by
  ext i; simp only [mem_classZeroFinset_iff, neg_apply, mem_classOneFinset_iff, Bool.not_eq_false']
@[simp] theorem classOneFinset_neg (θ' : BalancedBisectionVec n) :
    θ'.neg.classOneFinset = θ'.classZeroFinset := by
  ext i; simp only [mem_classOneFinset_iff, neg_apply, mem_classZeroFinset_iff, Bool.not_eq_true']
/-- When `1 ≤ n`, componentwise negation has no fixed points. -/
theorem neg_ne_self (hn : 1 ≤ n) (θ' : BalancedBisectionVec n) : θ'.neg ≠ θ' := fun h ↦ by
  have hi := congrArg (fun x : BalancedBisectionVec n ↦ x ⟨0, by omega⟩) h
  rw [neg_apply] at hi; cases h0 : θ' ⟨0, by omega⟩ <;> simp_all
end BalancedBisectionVec
/-- Exact cardinality of `BalancedBisectionVec n`: `(2 * n).choose n`. -/
@[simp] theorem card_balancedBisectionVec (n : ℕ) :
    Fintype.card (BalancedBisectionVec n) = (2 * n).choose n := by
  rw [Fintype.card_congr (BalancedBisectionVec.equivPowersetCard n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- Equivalence relation on `BalancedBisectionVec n` identifying `θ'` with `θ'.neg`. -/
instance bisectionSetoid (n : ℕ) : Setoid (BalancedBisectionVec n) where
  r θ₁' θ₂' := θ₁' = θ₂' ∨ θ₂' = θ₁'.neg
  iseqv := { refl := fun _ ↦ Or.inl rfl
             symm := by rintro θ₁' θ₂' (rfl | rfl) <;> simp
             trans := by rintro θ₁' θ₂' θ₃' (rfl | rfl) (rfl | rfl) <;> simp }
instance instDecidableRelBisectionSetoid (n : ℕ) : DecidableRel (bisectionSetoid n).r :=
  fun θ₁' θ₂' ↦ inferInstanceAs (Decidable (θ₁' = θ₂' ∨ θ₂' = θ₁'.neg))
/-- Quotient parameter space $\Theta_n = \Theta'_n / \sim_n$ modulo label interchange. -/
abbrev BisectionClass (n : ℕ) : Type := Quotient (bisectionSetoid n)

namespace BisectionClass
variable {n : ℕ}
instance (n : ℕ) : Nonempty (BisectionClass n) := ⟨⟦BalancedBisectionVec.canonical n⟧⟩
instance (n : ℕ) : MeasurableSpace (BisectionClass n) := ⊤
instance (n : ℕ) : DiscreteMeasurableSpace (BisectionClass n) :=
  @DiscreteMeasurableSpace.mk _ (_) fun _ ↦ MeasurableSpace.measurableSet_top
theorem mk_eq_mk_iff {θ₁' θ₂' : BalancedBisectionVec n} :
    (⟦θ₁'⟧ : BisectionClass n) = ⟦θ₂'⟧ ↔ θ₁' = θ₂' ∨ θ₂' = θ₁'.neg :=
  Quotient.eq (r := bisectionSetoid n)
@[simp] theorem mk_neg (θ' : BalancedBisectionVec n) : (⟦θ'.neg⟧ : BisectionClass n) = ⟦θ'⟧ :=
  Quotient.sound (Or.inr (BalancedBisectionVec.neg_neg θ').symm)
protected theorem ind {motive : BisectionClass n → Prop}
    (h : ∀ θ' : BalancedBisectionVec n, motive ⟦θ'⟧) (θ : BisectionClass n) : motive θ :=
  Quotient.ind h θ
/-- Unordered two-set partition of `Fin (2 * n)` associated to a `BisectionClass`. -/
def parts (θ : BisectionClass n) : Sym2 (Finset (Fin (2 * n))) :=
  Quotient.liftOn θ (fun θ' ↦ s(θ'.classZeroFinset, θ'.classOneFinset)) fun _ _ h ↦ by
    rcases h with rfl | rfl; exacts [rfl, by simp [Sym2.eq_swap]]
@[simp] theorem parts_mk (θ' : BalancedBisectionVec n) :
    parts (⟦θ'⟧ : BisectionClass n) = s(θ'.classZeroFinset, θ'.classOneFinset) := rfl
/-- `BisectionClass.parts` embeds `BisectionClass n` injectively into two-set partitions. -/
theorem parts_injective : Function.Injective (parts (n := n)) := fun θ₁ θ₂ h ↦ by
  induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  induction θ₂ using BisectionClass.ind with | _ θ₂' =>
  simp only [parts_mk, Sym2.eq_iff] at h
  rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact congrArg (Quotient.mk (bisectionSetoid n))
      (BalancedBisectionVec.classZeroFinset_injective h0)
  · rw [← BalancedBisectionVec.classZeroFinset_neg] at h0
    exact (mk_eq_mk_iff (θ₁' := θ₂') (θ₂' := θ₁')).mpr
      (Or.inr (BalancedBisectionVec.classZeroFinset_injective h0)) |>.symm
/-- Same-class indicator relation on vertices `Fin (2 * n)` induced by a `BisectionClass`. -/
def SameClass (θ : BisectionClass n) (i j : Fin (2 * n)) : Prop :=
  Quotient.liftOn θ (fun θ' ↦ θ' i = θ' j) fun _ _ h ↦ by
    rcases h with rfl | rfl; exacts [rfl, by simp only [BalancedBisectionVec.neg_apply,
      Bool.not_inj_iff]]
instance (θ : BisectionClass n) : DecidableRel θ.SameClass := fun i j ↦
  decidable_of_iff (Quotient.liftOn θ (fun θ' ↦ decide (θ' i = θ' j)) (fun _ _ h ↦ by
      rcases h with rfl | rfl; exacts [rfl, by simp only [BalancedBisectionVec.neg_apply,
        Bool.not_inj_iff]]) = true)
    (by induction θ using BisectionClass.ind with | _ θ' => simp [SameClass])
@[simp, grind =] theorem sameClass_mk (θ' : BalancedBisectionVec n) (i j : Fin (2 * n)) :
    SameClass (⟦θ'⟧ : BisectionClass n) i j ↔ θ' i = θ' j := Iff.rfl
@[simp] theorem sameClass_refl (θ : BisectionClass n) (i : Fin (2 * n)) : θ.SameClass i i := by
  induction θ using BisectionClass.ind with | _ θ' => simp
theorem sameClass_symm {θ : BisectionClass n} {i j : Fin (2 * n)}
    (h : θ.SameClass i j) : θ.SameClass j i := by
  induction θ using BisectionClass.ind with | _ θ' =>
  exact (sameClass_mk θ' j i).mpr ((sameClass_mk θ' i j).mp h).symm
theorem sameClass_comm {θ : BisectionClass n} {i j : Fin (2 * n)} :
    θ.SameClass i j ↔ θ.SameClass j i := ⟨sameClass_symm, sameClass_symm⟩
theorem sameClass_trans {θ : BisectionClass n} {i j k : Fin (2 * n)}
    (hij : θ.SameClass i j) (hjk : θ.SameClass j k) : θ.SameClass i k := by
  induction θ using BisectionClass.ind with | _ θ' =>
  exact (sameClass_mk θ' i k).mpr
    (((sameClass_mk θ' i j).mp hij).trans ((sameClass_mk θ' j k).mp hjk))
end BisectionClass

private lemma card_pair_rep {n : ℕ} (hn : 1 ≤ n) (s : Finset (BalancedBisectionVec n))
    (θ₀' : BalancedBisectionVec n) (h0 : θ₀' ∈ s) (hneg : θ₀'.neg ∈ s) :
    #(s.filter (fun θ' ↦ (⟦θ'⟧ : BisectionClass n) = ⟦θ₀'⟧)) = 2 := by
  have hset : s.filter (fun θ' ↦ (⟦θ'⟧ : BisectionClass n) = ⟦θ₀'⟧) = {θ₀', θ₀'.neg} := by
    ext θ'; simp only [Finset.mem_filter, BisectionClass.mk_eq_mk_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim Or.inl (fun h2 ↦ Or.inr (by rw [h2,
        BalancedBisectionVec.neg_neg])), fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨h0, Or.inl rfl⟩
    · exact ⟨hneg, Or.inr (BalancedBisectionVec.neg_neg θ₀').symm⟩
  rw [hset, Finset.card_pair (BalancedBisectionVec.neg_ne_self hn θ₀').symm]

/-- When `1 ≤ n`, `2 * Fintype.card (BisectionClass n) = (2 * n).choose n`. -/
theorem two_mul_card_bisectionClass {n : ℕ} (hn : 1 ≤ n) :
    2 * Fintype.card (BisectionClass n) = (2 * n).choose n := by
  rw [← card_balancedBisectionVec n]
  conv_rhs => rw [Fintype.card, Finset.card_eq_sum_card_fiberwise
    (f := fun θ' : BalancedBisectionVec n ↦ (⟦θ'⟧ : BisectionClass n)) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  have htwo : ∀ θ ∈ (Finset.univ : Finset (BisectionClass n)),
      #((Finset.univ : Finset (BalancedBisectionVec n)).filter
        (fun θ' ↦ (⟦θ'⟧ : BisectionClass n) = θ)) = 2 := fun θ _ ↦ by
    induction θ using BisectionClass.ind with | _ θ₀' =>
    exact card_pair_rep hn Finset.univ θ₀' (Finset.mem_univ _) (Finset.mem_univ _)
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Fintype.card]
/-- Exact cardinality of `BisectionClass n` for `1 ≤ n`. -/
theorem card_bisectionClass {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (BisectionClass n) = (2 * n).choose n / 2 := by
  have h := two_mul_card_bisectionClass hn; omega
theorem card_bisectionClass_pos (n : ℕ) : 0 < Fintype.card (BisectionClass n) := Fintype.card_pos
end ParameterSpace

/-! ### 2. Pair-exchange metric, shells, balls, and diameter -/
section MetricShellsAndDiameter
variable {n : ℕ}

/-- Pair-exchange count $k'(\theta'_1, \theta'_2) = |Z_n(\theta'_1) \setminus Z_n(\theta'_2)|$. -/
def pairExchangeVecDist (θ₁' θ₂' : BalancedBisectionVec n) : ℕ :=
  (θ₁'.classZeroFinset \ θ₂'.classZeroFinset).card
theorem pairExchangeVecDist_def (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁' θ₂' = (θ₁'.classZeroFinset \ θ₂'.classZeroFinset).card := rfl
theorem card_inter_classZeroFinset (θ₁' θ₂' : BalancedBisectionVec n) :
    (θ₁'.classZeroFinset ∩ θ₂'.classZeroFinset).card = n - pairExchangeVecDist θ₁' θ₂' := by
  have h := Finset.card_sdiff_add_card_inter θ₁'.classZeroFinset θ₂'.classZeroFinset
  rw [BalancedBisectionVec.card_classZeroFinset, ← pairExchangeVecDist_def] at h; omega
theorem pairExchangeVecDist_comm (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁' θ₂' = pairExchangeVecDist θ₂' θ₁' := by
  have h1 := Finset.card_sdiff_add_card_inter θ₁'.classZeroFinset θ₂'.classZeroFinset
  have h2 := Finset.card_sdiff_add_card_inter θ₂'.classZeroFinset θ₁'.classZeroFinset
  rw [BalancedBisectionVec.card_classZeroFinset] at h1 h2; rw [Finset.inter_comm] at h2
  rw [pairExchangeVecDist_def, pairExchangeVecDist_def]; omega
theorem card_sdiff_classOneFinset (θ₁' θ₂' : BalancedBisectionVec n) :
    (θ₁'.classOneFinset \ θ₂'.classOneFinset).card = pairExchangeVecDist θ₁' θ₂' := by
  have h : θ₁'.classOneFinset \ θ₂'.classOneFinset = θ₂'.classZeroFinset \ θ₁'.classZeroFinset :=
    by ext i; simp [← BalancedBisectionVec.compl_classZeroFinset, and_comm]
  rw [h, ← pairExchangeVecDist_def, pairExchangeVecDist_comm]
theorem card_inter_classOneFinset (θ₁' θ₂' : BalancedBisectionVec n) :
    (θ₁'.classOneFinset ∩ θ₂'.classOneFinset).card = n - pairExchangeVecDist θ₁' θ₂' := by
  have h := Finset.card_sdiff_add_card_inter θ₁'.classOneFinset θ₂'.classOneFinset
  rw [BalancedBisectionVec.card_classOneFinset, card_sdiff_classOneFinset] at h; omega
/-- Hamming distance identity: disagreeing indices have cardinality `2 * k'(θ₁', θ₂')`. -/
theorem card_filter_ne_eq_two_mul_pairExchangeVecDist (θ₁' θ₂' : BalancedBisectionVec n) :
    #(Finset.univ.filter (fun i ↦ θ₁' i ≠ θ₂' i)) = 2 * pairExchangeVecDist θ₁' θ₂' := by
  have hp : Finset.univ.filter (fun i ↦ θ₁' i ≠ θ₂' i) =
      (θ₁'.classZeroFinset \ θ₂'.classZeroFinset) ∪ (θ₂'.classZeroFinset \ θ₁'.classZeroFinset) :=
    by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, BalancedBisectionVec.mem_classZeroFinset_iff]; cases θ₁' i <;>
        cases θ₂' i <;> simp
  have hd : Disjoint (θ₁'.classZeroFinset \ θ₂'.classZeroFinset)
      (θ₂'.classZeroFinset \ θ₁'.classZeroFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hp, Finset.card_union_of_disjoint hd, ← pairExchangeVecDist_def,
    ← pairExchangeVecDist_def, pairExchangeVecDist_comm θ₂' θ₁', two_mul]
@[simp] theorem pairExchangeVecDist_self (θ' : BalancedBisectionVec n) :
    pairExchangeVecDist θ' θ' = 0 := by simp [pairExchangeVecDist_def]
@[simp] theorem pairExchangeVecDist_eq_zero_iff {θ₁' θ₂' : BalancedBisectionVec n} :
    pairExchangeVecDist θ₁' θ₂' = 0 ↔ θ₁' = θ₂' := by
  rw [pairExchangeVecDist_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ BalancedBisectionVec.classZeroFinset_injective
      (Finset.eq_of_subset_of_card_le h (by simp)), by rintro rfl; exact fun _ h ↦ h⟩
theorem pairExchangeVecDist_le (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁' θ₂' ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
@[simp] theorem pairExchangeVecDist_neg_right (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁' θ₂'.neg = n - pairExchangeVecDist θ₁' θ₂' := by
  have hs : θ₁'.classZeroFinset \ θ₂'.neg.classZeroFinset =
      θ₁'.classZeroFinset ∩ θ₂'.classZeroFinset := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_inter,
      BalancedBisectionVec.mem_classZeroFinset_iff, BalancedBisectionVec.classZeroFinset_neg,
      BalancedBisectionVec.mem_classOneFinset_iff]; cases θ₂' i <;> simp
  rw [pairExchangeVecDist_def, hs, card_inter_classZeroFinset]
@[simp] theorem pairExchangeVecDist_neg_left (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁'.neg θ₂' = n - pairExchangeVecDist θ₁' θ₂' := by
  rw [pairExchangeVecDist_comm, pairExchangeVecDist_neg_right, pairExchangeVecDist_comm]
theorem pairExchangeVecDist_triangle (θ₁' θ₂' θ₃' : BalancedBisectionVec n) :
    pairExchangeVecDist θ₁' θ₃' ≤ pairExchangeVecDist θ₁' θ₂' + pairExchangeVecDist θ₂' θ₃' :=
  ((Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
    by_cases h2 : i ∈ θ₂'.classZeroFinset; exacts [Or.inr ⟨h2, hi.2⟩, Or.inl ⟨hi.1, h2⟩]).trans
    (Finset.card_union_le _ _))

/-- Pair-exchange metric $k(\theta_1, \theta_2)$ on `BisectionClass n`. -/
def bisectionDist (θ₁ θ₂ : BisectionClass n) : ℕ := Quotient.liftOn₂ θ₁ θ₂
  (fun θ₁' θ₂' ↦ min (pairExchangeVecDist θ₁' θ₂') (pairExchangeVecDist θ₁' θ₂'.neg))
  (fun θ₁' θ₂' η₁' η₂' h1 h2 ↦ by
    have hf : ∀ a b : BalancedBisectionVec n, min (pairExchangeVecDist a.neg b)
        (pairExchangeVecDist a.neg b.neg) = min (pairExchangeVecDist a b)
        (pairExchangeVecDist a b.neg) := fun a b ↦ by
      simp only [pairExchangeVecDist_neg_left, pairExchangeVecDist_neg_right]
      have := pairExchangeVecDist_le a b; rw [show n - (n - pairExchangeVecDist a b) =
        pairExchangeVecDist a b by omega, min_comm]
    have hs : ∀ a b : BalancedBisectionVec n, min (pairExchangeVecDist a b.neg)
        (pairExchangeVecDist a b.neg.neg) = min (pairExchangeVecDist a b)
        (pairExchangeVecDist a b.neg) := fun a b ↦ by rw [BalancedBisectionVec.neg_neg, min_comm]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [rfl, (hs _ _).symm, (hf _ _).symm, by rw [hf, hs]])
theorem bisectionDist_mk (θ₁' θ₂' : BalancedBisectionVec n) :
    bisectionDist (⟦θ₁'⟧ : BisectionClass n) ⟦θ₂'⟧ =
      min (pairExchangeVecDist θ₁' θ₂') (pairExchangeVecDist θ₁' θ₂'.neg) := rfl
@[simp] theorem bisectionDist_self (θ : BisectionClass n) : bisectionDist θ θ = 0 := by
  induction θ using BisectionClass.ind with | _ θ' => simp [bisectionDist_mk]
@[simp] theorem bisectionDist_eq_zero_iff {θ₁ θ₂ : BisectionClass n} :
    bisectionDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  induction θ₂ using BisectionClass.ind with | _ θ₂' =>
  rw [bisectionDist_mk, Nat.min_eq_zero_iff, pairExchangeVecDist_eq_zero_iff,
    pairExchangeVecDist_eq_zero_iff, BisectionClass.mk_eq_mk_iff]
  exact ⟨by rintro (rfl | h); exacts [Or.inl rfl, Or.inr (by rw [h, BalancedBisectionVec.neg_neg])],
    by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (BalancedBisectionVec.neg_neg θ₁').symm]⟩
theorem bisectionDist_comm (θ₁ θ₂ : BisectionClass n) :
    bisectionDist θ₁ θ₂ = bisectionDist θ₂ θ₁ := by
  induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  induction θ₂ using BisectionClass.ind with | _ θ₂' =>
  simp only [bisectionDist_mk, pairExchangeVecDist_neg_right, pairExchangeVecDist_comm θ₁' θ₂']
theorem bisectionDist_le_div_two (θ₁ θ₂ : BisectionClass n) : bisectionDist θ₁ θ₂ ≤ n / 2 := by
  induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  induction θ₂ using BisectionClass.ind with | _ θ₂' =>
  rw [bisectionDist_mk, pairExchangeVecDist_neg_right]
  have := pairExchangeVecDist_le θ₁' θ₂'; omega
/-- Aligned representative attaining `pairExchangeVecDist θ₀' θ' = bisectionDist ⟦θ₀'⟧ θ`. -/
theorem exists_rep_pairExchangeVecDist_eq (θ₀' : BalancedBisectionVec n) (θ : BisectionClass n) :
    ∃ θ' : BalancedBisectionVec n, ⟦θ'⟧ = θ ∧
      pairExchangeVecDist θ₀' θ' = bisectionDist (⟦θ₀'⟧ : BisectionClass n) θ := by
  induction θ using BisectionClass.ind with | _ θ₁' =>
  rw [bisectionDist_mk]
  by_cases h : pairExchangeVecDist θ₀' θ₁' ≤ pairExchangeVecDist θ₀' θ₁'.neg
  · exact ⟨θ₁', rfl, (min_eq_left h).symm⟩
  · exact ⟨θ₁'.neg, BisectionClass.mk_neg θ₁', (min_eq_right (le_of_not_ge h)).symm⟩
theorem bisectionDist_triangle (θ₁ θ₂ θ₃ : BisectionClass n) :
    bisectionDist θ₁ θ₃ ≤ bisectionDist θ₁ θ₂ + bisectionDist θ₂ θ₃ := by
  induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  obtain ⟨θ₂', rfl, h12⟩ := exists_rep_pairExchangeVecDist_eq θ₁' θ₂
  obtain ⟨θ₃', rfl, h23⟩ := exists_rep_pairExchangeVecDist_eq θ₂' θ₃
  have hm : bisectionDist (⟦θ₁'⟧ : BisectionClass n) ⟦θ₃'⟧ ≤ pairExchangeVecDist θ₁' θ₃' := by
    rw [bisectionDist_mk]; exact min_le_left _ _
  exact hm.trans <| (pairExchangeVecDist_triangle θ₁' θ₂' θ₃').trans_eq (by rw [h12, h23])

/-- Pair-exchange shell $V_{n,k}(\theta_0) = \{\theta \in \Theta_n : k(\theta, \theta_0) = k\}$. -/
def bisectionShell (θ₀ : BisectionClass n) (k : ℕ) : Finset (BisectionClass n) :=
  Finset.univ.filter (fun θ ↦ bisectionDist θ θ₀ = k)
@[simp, grind =] theorem mem_bisectionShell_iff {θ₀ θ : BisectionClass n} {k : ℕ} :
    θ ∈ bisectionShell θ₀ k ↔ bisectionDist θ θ₀ = k := by simp [bisectionShell]
theorem pairwiseDisjoint_bisectionShell (θ₀ : BisectionClass n) (s : Set ℕ) :
    s.PairwiseDisjoint (bisectionShell θ₀) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((mem_bisectionShell_iff.mp h1).symm.trans (mem_bisectionShell_iff.mp h2))

private def vecShell (θ₀' : BalancedBisectionVec n) (k : ℕ) : Finset (BalancedBisectionVec n) :=
  Finset.univ.filter (fun θ' ↦ pairExchangeVecDist θ₀' θ' = k)
private lemma sdiff_sdiff_union_eq {θ₀' : BalancedBisectionVec n}
    {A B : Finset (Fin (2 * n))} (hA : A ⊆ θ₀'.classZeroFinset) (hB : B ⊆ θ₀'.classOneFinset) :
    θ₀'.classZeroFinset \ ((θ₀'.classZeroFinset \ A) ∪ B) = A := by
  ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨h0, hn⟩ ↦ by_contra fun ha ↦ hn (Or.inl ⟨h0, ha⟩), fun hiA ↦ ⟨hA hiA, ?_⟩⟩
  rintro (⟨_, hna⟩ | hiB); exacts [hna hiA,
    Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset (hA hiA) (hB hiB)]
private def vecShellEquivProdPowersetCard (θ₀' : BalancedBisectionVec n) (k : ℕ) :
    vecShell θ₀' k ≃ (θ₀'.classZeroFinset.powersetCard k) × (θ₀'.classOneFinset.powersetCard k)
    where
  toFun x := ⟨⟨θ₀'.classZeroFinset \ x.1.classZeroFinset,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, (Finset.mem_filter.mp x.2).2⟩⟩,
    ⟨x.1.classZeroFinset \ θ₀'.classZeroFinset, Finset.mem_powersetCard.mpr ⟨fun i hi ↦ by
      simp only [Finset.mem_sdiff, BalancedBisectionVec.mem_classZeroFinset_iff] at hi
      simp only [BalancedBisectionVec.mem_classOneFinset_iff]; cases h : θ₀' i <;> simp_all,
      by rw [← pairExchangeVecDist_def, pairExchangeVecDist_comm, (Finset.mem_filter.mp x.2).2]⟩⟩⟩
  invFun p :=
    have hA := Finset.mem_powersetCard.mp p.1.2; have hB := Finset.mem_powersetCard.mp p.2.2
    have hd : Disjoint (θ₀'.classZeroFinset \ p.1.1) p.2.1 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset
        (Finset.mem_sdiff.mp h1).1 (hB.1 h2)
    have hc : ((θ₀'.classZeroFinset \ p.1.1) ∪ p.2.1).card = n := by
      have := (Finset.card_le_card hA.1).trans θ₀'.card_classZeroFinset.le
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hA.1,
        θ₀'.card_classZeroFinset, hA.2, hB.2]; omega
    ⟨BalancedBisectionVec.ofClassZeroFinset _ hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [pairExchangeVecDist_def, BalancedBisectionVec.classZeroFinset_ofClassZeroFinset,
        sdiff_sdiff_union_eq hA.1 hB.1, hA.2]⟩⟩
  left_inv x := Subtype.ext <| BalancedBisectionVec.classZeroFinset_injective <| by
    rw [BalancedBisectionVec.classZeroFinset_ofClassZeroFinset]; ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, BalancedBisectionVec.mem_classZeroFinset_iff]
    by_cases h0 : θ₀' i = false <;> by_cases hx : x.1 i = false <;> simp [h0, hx]
  right_inv p := by
    have hA := Finset.mem_powersetCard.mp p.1.2; have hB := Finset.mem_powersetCard.mp p.2.2; ext i
    · simp only; rw [BalancedBisectionVec.classZeroFinset_ofClassZeroFinset,
        sdiff_sdiff_union_eq hA.1 hB.1]
    · simp only; rw [BalancedBisectionVec.classZeroFinset_ofClassZeroFinset]
      simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨h0, h1⟩ ↦ h0.elim (fun h ↦ absurd h.1 h1) id, fun hiB ↦ ⟨Or.inr hiB, fun h0 ↦
        Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset h0 (hB.1 hiB)⟩⟩
private lemma card_vecShell (θ₀' : BalancedBisectionVec n) (k : ℕ) :
    (vecShell θ₀' k).card = (n.choose k) ^ 2 := by
  rw [← Fintype.card_coe (vecShell θ₀' k), Fintype.card_congr (vecShellEquivProdPowersetCard θ₀' k),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_powersetCard, θ₀'.card_classZeroFinset, θ₀'.card_classOneFinset, sq]
/-- Exact shell cardinality when `2 * k < n`: `(bisectionShell θ₀ k).card = (n.choose k) ^ 2`. -/
theorem card_bisectionShell_of_two_mul_lt {θ₀ : BisectionClass n} {k : ℕ} (hk : 2 * k < n) :
    (bisectionShell θ₀ k).card = (n.choose k) ^ 2 := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  have himg : (vecShell θ₀' k).image (Quotient.mk (bisectionSetoid n)) = bisectionShell ⟦θ₀'⟧ k :=
    by ext θ; simp only [Finset.mem_image, vecShell, Finset.mem_filter, Finset.mem_univ, true_and]
       refine ⟨by rintro ⟨θ', hd, rfl⟩; rw [mem_bisectionShell_iff, bisectionDist_comm,
           bisectionDist_mk, pairExchangeVecDist_neg_right, hd]; exact min_eq_left (by omega),
         fun hθ ↦ ?_⟩
       obtain ⟨θ', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ
       exact ⟨θ', by rw [hr, bisectionDist_comm, mem_bisectionShell_iff.mp hθ], rfl⟩
  have hinj : Set.InjOn (Quotient.mk (bisectionSetoid n)) (vecShell θ₀' k) := fun θ₁' h1 θ₂' h2 h ↦
    by rcases BisectionClass.mk_eq_mk_iff.mp h with rfl | rfl; · rfl
       · have hd1 := (Finset.mem_filter.mp h1).2; have hd2 := (Finset.mem_filter.mp h2).2
         rw [pairExchangeVecDist_neg_right, hd1] at hd2; omega
  rw [← himg, Finset.card_image_of_injOn hinj, card_vecShell]
/-- Exact half-binomial shell cardinality at `2 * k = n` (`1 ≤ n`). -/
theorem two_mul_card_bisectionShell_of_two_mul_eq (hn : 1 ≤ n)
    {θ₀ : BisectionClass n} {k : ℕ} (hk : 2 * k = n) :
    2 * (bisectionShell θ₀ k).card = (n.choose k) ^ 2 := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  have hmaps : ∀ θ' ∈ vecShell θ₀' k, (⟦θ'⟧ : BisectionClass n) ∈ bisectionShell ⟦θ₀'⟧ k :=
    fun θ' hθ' ↦ by have hd := (Finset.mem_filter.mp hθ').2; rw [mem_bisectionShell_iff,
      bisectionDist_comm, bisectionDist_mk, pairExchangeVecDist_neg_right, hd]; omega
  have htwo : ∀ θ ∈ bisectionShell (⟦θ₀'⟧ : BisectionClass n) k,
      #((vecShell θ₀' k).filter (fun θ' ↦ (⟦θ'⟧ : BisectionClass n) = θ)) = 2 := by
    intro θ hθ; obtain ⟨θ₁', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ
    have hd1 : pairExchangeVecDist θ₀' θ₁' = k := by
      rw [hr, bisectionDist_comm, mem_bisectionShell_iff.mp hθ]
    refine card_pair_rep hn (vecShell θ₀' k) θ₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [pairExchangeVecDist_neg_right, hd1]; omega⟩)
  rw [← card_vecShell θ₀' k, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
/-- Universal upper bound `(bisectionShell θ₀ k).card ≤ (n.choose k) ^ 2`. -/
theorem card_bisectionShell_le (θ₀ : BisectionClass n) (k : ℕ) :
    (bisectionShell θ₀ k).card ≤ (n.choose k) ^ 2 := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  have hsub : bisectionShell ⟦θ₀'⟧ k ⊆ (vecShell θ₀' k).image (Quotient.mk (bisectionSetoid n)) :=
    fun θ hθ ↦ by obtain ⟨θ', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ; exact
      Finset.mem_image.mpr ⟨θ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr,
        bisectionDist_comm, mem_bisectionShell_iff.mp hθ]⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (card_vecShell θ₀' k)
/-- Tail union of shells $V_n(\theta_0, k_0) = \bigcup_{k=k_0}^{\lfloor n/2 \rfloor}
V_{n,k}(\theta_0)$. -/
def bisectionTail (θ₀ : BisectionClass n) (k₀ : ℕ) : Finset (BisectionClass n) :=
  (Finset.Icc k₀ (n / 2)).biUnion (bisectionShell θ₀)
@[simp, grind =] theorem mem_bisectionTail_iff {θ₀ θ : BisectionClass n} {k₀ : ℕ} :
    θ ∈ bisectionTail θ₀ k₀ ↔ k₀ ≤ bisectionDist θ θ₀ := by
  simp only [bisectionTail, Finset.mem_biUnion, Finset.mem_Icc, mem_bisectionShell_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ hk.1,
    fun hk ↦ ⟨bisectionDist θ θ₀, ⟨hk, bisectionDist_le_div_two θ θ₀⟩, rfl⟩⟩
theorem coe_bisectionTail_one (θ₀ : BisectionClass n) :
    (bisectionTail θ₀ 1 : Set (BisectionClass n)) = {θ₀}ᶜ := by
  ext θ; simp only [Finset.mem_coe, mem_bisectionTail_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]; rw [← bisectionDist_eq_zero_iff (θ₁ := θ) (θ₂ := θ₀)]; omega
theorem card_bisectionTail (θ₀ : BisectionClass n) (k₀ : ℕ) :
    (bisectionTail θ₀ k₀).card = ∑ k ∈ Finset.Icc k₀ (n / 2), (bisectionShell θ₀ k).card :=
  Finset.card_biUnion fun _ _ _ _ h ↦ pairwiseDisjoint_bisectionShell θ₀ Set.univ trivial trivial h
/-- Pair-exchange ball $B_n(\theta_0, k_0) = \bigcup_{k = 0}^{k_0} V_{n,k}(\theta_0)$. -/
def bisectionBall (θ₀ : BisectionClass n) (k₀ : ℕ) : Finset (BisectionClass n) :=
  (Finset.Icc 0 k₀).biUnion (bisectionShell θ₀)
@[simp, grind =] theorem mem_bisectionBall_iff {θ₀ θ : BisectionClass n} {k₀ : ℕ} :
    θ ∈ bisectionBall θ₀ k₀ ↔ bisectionDist θ θ₀ ≤ k₀ := by
  simp only [bisectionBall, Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and,
    mem_bisectionShell_iff]
  exact ⟨fun ⟨_, hk, h⟩ ↦ h ▸ hk, fun hk ↦ ⟨bisectionDist θ θ₀, hk, rfl⟩⟩
theorem card_bisectionBall (θ₀ : BisectionClass n) (k₀ : ℕ) :
    (bisectionBall θ₀ k₀).card = ∑ k ∈ Finset.Icc 0 k₀, (bisectionShell θ₀ k).card :=
  Finset.card_biUnion fun _ _ _ _ h ↦ pairwiseDisjoint_bisectionShell θ₀ Set.univ trivial trivial h
/-- Integer diameter
$\mathrm{diam}_n(C) = \sup \{k(\theta_1, \theta_2) : \theta_1, \theta_2 \in C\}$. -/
noncomputable def bisectionDiam (C : Set (BisectionClass n)) : ℕ :=
  sSup ((fun p : BisectionClass n × BisectionClass n ↦ bisectionDist p.1 p.2) '' (C ×ˢ C))
private lemma bddAbove_image_bisectionDist (C : Set (BisectionClass n)) : BddAbove
    ((fun p : BisectionClass n × BisectionClass n ↦ bisectionDist p.1 p.2) '' (C ×ˢ C)) :=
  ⟨n / 2, by rintro _ ⟨p, _, rfl⟩; exact bisectionDist_le_div_two p.1 p.2⟩
@[simp] theorem bisectionDiam_empty (n : ℕ) :
    bisectionDiam (∅ : Set (BisectionClass n)) = 0 := by simp [bisectionDiam]
@[simp] theorem bisectionDiam_singleton (θ : BisectionClass n) :
    bisectionDiam ({θ} : Set (BisectionClass n)) = 0 := by simp [bisectionDiam, Set.singleton_prod]
theorem bisectionDist_le_bisectionDiam {C : Set (BisectionClass n)} {θ η : BisectionClass n}
    (hθ : θ ∈ C) (hη : η ∈ C) : bisectionDist θ η ≤ bisectionDiam C :=
  le_csSup (bddAbove_image_bisectionDist C) ⟨(θ, η), Set.mk_mem_prod hθ hη, rfl⟩
theorem bisectionDiam_le_iff {C : Set (BisectionClass n)} {d : ℕ} :
    bisectionDiam C ≤ d ↔ ∀ θ ∈ C, ∀ η ∈ C, bisectionDist θ η ≤ d := by
  refine ⟨fun h θ hθ η hη ↦ (bisectionDist_le_bisectionDiam hθ hη).trans h, fun h ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩; · simp
  refine csSup_le ⟨bisectionDist θ₀ θ₀, ⟨(θ₀, θ₀), Set.mk_mem_prod hθ₀ hθ₀, rfl⟩⟩ ?_
  rintro _ ⟨⟨θ, η⟩, ⟨hθ, hη⟩, rfl⟩; exact h θ hθ η hη
/-- A nonempty subset of `BisectionClass n` has diameter `0` iff it is a singleton. -/
theorem bisectionDiam_eq_zero_iff {C : Set (BisectionClass n)} (hC : C.Nonempty) :
    bisectionDiam C = 0 ↔ ∃ θ, C = {θ} := by
  refine ⟨fun h0 ↦ ?_, by rintro ⟨θ, rfl⟩; exact bisectionDiam_singleton θ⟩
  obtain ⟨θ₀, hθ₀⟩ := hC
  refine ⟨θ₀, Set.ext fun θ ↦ ⟨fun hθ ↦ ?_, fun h ↦ h ▸ hθ₀⟩⟩
  have hle := bisectionDist_le_bisectionDiam hθ hθ₀
  rwa [h0, Nat.le_zero, bisectionDist_eq_zero_iff] at hle
/-- Diameter of a `bisectionBall` of radius `r` is at most `2 * r`. -/
theorem bisectionDiam_bisectionBall_le (θ₀ : BisectionClass n) (r : ℕ) :
    bisectionDiam (bisectionBall θ₀ r : Set (BisectionClass n)) ≤ 2 * r := by
  rw [bisectionDiam_le_iff]; intro θ hθ η hη
  simp only [Finset.mem_coe, mem_bisectionBall_iff] at hθ hη
  calc bisectionDist θ η ≤ bisectionDist θ θ₀ + bisectionDist θ₀ η := bisectionDist_triangle _ _ _
    _ = bisectionDist θ θ₀ + bisectionDist η θ₀ := by rw [bisectionDist_comm θ₀ η]
    _ ≤ r + r := add_le_add hθ hη
    _ = 2 * r := (two_mul r).symm
/-- Diameter of `Set.univ : Set (BisectionClass n)` is `n / 2`. -/
@[simp] theorem bisectionDiam_univ (n : ℕ) :
    bisectionDiam (Set.univ : Set (BisectionClass n)) = n / 2 := by
  refine le_antisymm (bisectionDiam_le_iff.mpr fun θ _ η _ ↦ bisectionDist_le_div_two θ η) ?_
  let f2 : Fin n → Fin (2 * n) := fun j ↦ ⟨n / 2 + j.1, by omega⟩
  let fh : Fin (n / 2) → Fin (2 * n) := fun j ↦ ⟨j.1, by omega⟩
  let θ₁' := BalancedBisectionVec.canonical n
  let θ₂' := BalancedBisectionVec.ofClassZeroFinset (Finset.univ.image f2)
    (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext <| by
      have := Fin.ext_iff.mp h; dsimp [f2] at this; omega), Finset.card_fin])
  have hsdiff : θ₁'.classZeroFinset \ θ₂'.classZeroFinset = Finset.univ.image fh := by
    simp only [θ₁', θ₂', BalancedBisectionVec.canonical,
      BalancedBisectionVec.classZeroFinset_ofClassZeroFinset]
    ext i; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, f2, fh]
    constructor
    · rintro ⟨⟨⟨j, hj⟩, heq⟩, hn⟩
      refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
      by_contra hge
      exact hn ⟨⟨i.1 - n / 2, by have := Fin.ext_iff.mp heq; dsimp at this; omega⟩,
        Fin.ext (by have := Fin.ext_iff.mp heq; dsimp at this ⊢; omega)⟩
    · rintro ⟨⟨j, hj⟩, heq⟩
      refine ⟨⟨⟨j, by omega⟩, heq⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      have h1 := Fin.ext_iff.mp hk; have h2 := Fin.ext_iff.mp heq; dsimp at h1 h2; omega
  have hdist : pairExchangeVecDist θ₁' θ₂' = n / 2 := by
    rw [pairExchangeVecDist_def, hsdiff, Finset.card_image_of_injective _
      (fun _ _ h ↦ Fin.ext <| by simpa [fh] using Fin.ext_iff.mp h), Finset.card_fin]
  have hq : bisectionDist (⟦θ₁'⟧ : BisectionClass n) ⟦θ₂'⟧ = n / 2 := by
    rw [bisectionDist_mk, pairExchangeVecDist_neg_right, hdist]; exact min_eq_left (by omega)
  rw [← hq]; exact bisectionDist_le_bisectionDiam (Set.mem_univ _) (Set.mem_univ _)
end MetricShellsAndDiameter

/-! ### 3. Planted bisection law, recovery, detection, and Bayesian posterior -/
section ModelAndPosterior

/-- Edge probability $Q_{ij}(\theta)$: `p` within communities, `q` between communities. -/
def pbmEdgeProb {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (e : Sym2 (Fin (2 * n))) : unitInterval :=
  Sym2.lift ⟨fun i j ↦ if θ.SameClass i j then p else q, fun _ _ ↦ by
    simp only [BisectionClass.sameClass_comm]⟩ e
theorem pbmEdgeProb_def {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (e : Sym2 (Fin (2 * n))) : pbmEdgeProb p q θ e = Sym2.lift
      ⟨fun i j ↦ if θ.SameClass i j then p else q, fun _ _ ↦ by
        simp only [BisectionClass.sameClass_comm]⟩ e := rfl
@[simp, grind =] theorem pbmEdgeProb_mk {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (i j : Fin (2 * n)) : pbmEdgeProb p q θ s(i, j) = if θ.SameClass i j then p else q := rfl
@[simp] theorem pbmEdgeProb_same {n : ℕ} (p : unitInterval) (θ : BisectionClass n) :
    pbmEdgeProb p p θ = fun _ ↦ p := by ext e; induction e using Sym2.ind with | _ i j => simp
theorem pbmEdgeProb_mem_range {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (e : Sym2 (Fin (2 * n))) : pbmEdgeProb p q θ e = p ∨ pbmEdgeProb p q θ e = q := by
  induction e using Sym2.ind with | _ i j => by_cases h : θ.SameClass i j <;> simp [h]

/-- Planted bisection random graph law $P_{\theta, n}$ on `SimpleGraph (Fin (2 * n))`. -/
noncomputable def pbmMeasure {n : ℕ} (p q : unitInterval) (θ : BisectionClass n) :
    Measure (SimpleGraph (Fin (2 * n))) :=
  SimpleGraph.inhomogeneousRandomMeasure (Fin (2 * n)) (pbmEdgeProb p q θ)
theorem pbmMeasure_def {n : ℕ} (p q : unitInterval) (θ : BisectionClass n) : pbmMeasure p q θ =
    SimpleGraph.inhomogeneousRandomMeasure (Fin (2 * n)) (pbmEdgeProb p q θ) := rfl
/-- Likelihood $p_{\theta, n}(G)$ of a graph `G` under the planted bisection model. -/
noncomputable def pbmLikelihood {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : ℝ := SimpleGraph.inhomogeneousWeight (pbmEdgeProb p q θ) G
theorem pbmLikelihood_def {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) :
    pbmLikelihood p q θ G = SimpleGraph.inhomogeneousWeight (pbmEdgeProb p q θ) G := rfl
/-- Planted bisection sampling Markov kernel `BisectionClass n ↝ SimpleGraph (Fin (2 * n))`. -/
noncomputable def pbmKernel {n : ℕ} (p q : unitInterval) :
    Kernel (BisectionClass n) (SimpleGraph (Fin (2 * n))) where
  toFun := pbmMeasure p q; measurable' := Measurable.of_discrete
@[simp, grind =] theorem pbmKernel_apply {n : ℕ} (p q : unitInterval) (θ : BisectionClass n) :
    pbmKernel p q θ = pbmMeasure p q θ := rfl
instance instIsProbabilityMeasurePbmMeasure {n : ℕ} (p q : unitInterval)
    (θ : BisectionClass n) : IsProbabilityMeasure (pbmMeasure p q θ) := by
  rw [pbmMeasure_def]; infer_instance
instance instIsMarkovKernelPbmKernel (n : ℕ) (p q : unitInterval) :
    IsMarkovKernel (pbmKernel (n := n) p q) where
  isProbabilityMeasure θ := by rw [pbmKernel_apply]; infer_instance
@[simp] theorem pbmMeasure_singleton {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : pbmMeasure p q θ {G} = ENNReal.ofReal (pbmLikelihood p q θ G)
    := by rw [pbmMeasure_def, pbmLikelihood_def, SimpleGraph.inhomogeneousRandomMeasure_singleton]
@[simp] theorem pbmMeasure_real_singleton {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : (pbmMeasure p q θ).real {G} = pbmLikelihood p q θ G := by
  rw [pbmMeasure_def, pbmLikelihood_def, SimpleGraph.inhomogeneousRandomMeasure_real_singleton]
theorem pbmLikelihood_nonneg {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : 0 ≤ pbmLikelihood p q θ G := by
  rw [pbmLikelihood_def]; exact SimpleGraph.inhomogeneousWeight_nonneg _ _
@[simp] theorem sum_pbmLikelihood_eq_one {n : ℕ} (p q : unitInterval) (θ : BisectionClass n) :
    ∑ G : SimpleGraph (Fin (2 * n)), pbmLikelihood p q θ G = 1 := by
  simp_rw [pbmLikelihood_def]; exact SimpleGraph.sum_inhomogeneousWeight_eq_one _
/-- Discrete expectation formula under `pbmMeasure p q θ`. -/
theorem integral_pbmMeasure {n : ℕ} (p q : unitInterval) (θ : BisectionClass n)
    (f : SimpleGraph (Fin (2 * n)) → ℝ) : ∫ G, f G ∂(pbmMeasure p q θ) =
      ∑ G : SimpleGraph (Fin (2 * n)), pbmLikelihood p q θ G * f G := by
  rw [pbmMeasure_def, SimpleGraph.integral_inhomogeneousRandomMeasure]; rfl
/-- Positivity of `pbmLikelihood p q θ G` whenever `p, q ∈ (0, 1)`. -/
theorem pbmLikelihood_pos {n : ℕ} {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : 0 < pbmLikelihood p q θ G := by
  rw [pbmLikelihood_def, SimpleGraph.inhomogeneousWeight_pos_iff]
  refine ⟨fun e _ ↦ ?_, fun e _ _ ↦ ?_⟩ <;>
    rcases pbmEdgeProb_mem_range p q θ e with h | h <;> rw [h] <;> assumption
/-- At `p = q`, `pbmMeasure p p θ` reduces to the Erdős–Rényi law `G(Fin (2 * n), p)`. -/
theorem pbmMeasure_same_eq_binomialRandom {n : ℕ} (p : unitInterval) (θ : BisectionClass n) :
    pbmMeasure p p θ = G(Fin (2 * n), p) := by rw [pbmMeasure_def, pbmEdgeProb_same,
  SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]
/-- Exact recovery predicate (Definition 2.1):
$P_{\theta_{0,n}}(\hat{\theta}_n(X^n) = \theta_{0,n}) \to 1$. -/
def RecoversExactly (p q : ℕ → unitInterval) (θ₀ : ∀ n, BisectionClass n)
    (θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n) : Prop :=
  Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θHat n G = θ₀ n}) atTop (nhds 1)
/-- Almost-exact recovery predicate (Definition 2.2):
$k(\hat{\theta}_n(X^n), \theta_{0,n}) = o_P(n)$ under $P_{\theta_{0,n}}$. -/
def RecoversAlmostExactly (p q : ℕ → unitInterval) (θ₀ : ∀ n, BisectionClass n)
    (θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
    {G | ε ≤ (bisectionDist (θHat n G) (θ₀ n) : ℝ) / (n : ℝ)}) atTop (nhds 0)
/-- Recovery with error rate `l` (Definition 2.2): `l n = o(n)` and
$P_{\theta_{0,n}}(k(\hat{\theta}_n(X^n), \theta_{0,n}) \le l_n) \to 1$. -/
def RecoversWithRate (p q : ℕ → unitInterval) (θ₀ : ∀ n, BisectionClass n)
    (l : ℕ → ℕ) (θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n) : Prop :=
  (fun n ↦ (l n : ℝ) / (n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
    Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | bisectionDist (θHat n G) (θ₀ n) ≤ l n}) atTop (nhds 1)
/-- Exact recovery implies almost-exact recovery. -/
theorem RecoversExactly.recoversAlmostExactly {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n}
    (h : RecoversExactly p q θ₀ θHat) : RecoversAlmostExactly p q θ₀ θHat := fun ε hε ↦ by
  have hc : Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θHat n G ≠ θ₀ n})
      atTop (nhds 0) := by
    have h1 : (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θHat n G ≠ θ₀ n}) = fun n ↦
        1 - (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θHat n G = θ₀ n} := funext fun n ↦ by
      rw [show {G | θHat n G ≠ θ₀ n} = ({G | θHat n G = θ₀ n} : Set _)ᶜ from rfl,
        measureReal_compl (Set.toFinite _).measurableSet, Measure.real, measure_univ,
        ENNReal.toReal_one]
    rw [h1]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  refine measureReal_mono (fun G hG hEq ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq, hEq, bisectionDist_self, Nat.cast_zero, zero_div] at hG
  linarith
/-- Recovery with any error rate `l n = o(n)` implies almost-exact recovery. -/
theorem RecoversWithRate.recoversAlmostExactly {p q : ℕ → unitInterval}
    {θ₀ : ∀ n, BisectionClass n} {l : ℕ → ℕ}
    {θHat : ∀ n, SimpleGraph (Fin (2 * n)) → BisectionClass n}
    (h : RecoversWithRate p q θ₀ l θHat) : RecoversAlmostExactly p q θ₀ θHat := fun ε hε ↦ by
  have hc : Tendsto (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
      {G | ¬ bisectionDist (θHat n G) (θ₀ n) ≤ l n}) atTop (nhds 0) := by
    have h1 : (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ¬ bisectionDist (θHat n G) (θ₀ n) ≤ l n}) = fun n ↦
        1 - (pbmMeasure (p n) (q n) (θ₀ n)).real
          {G | bisectionDist (θHat n G) (θ₀ n) ≤ l n} := funext fun n ↦ by
      rw [show {G | ¬ bisectionDist (θHat n G) (θ₀ n) ≤ l n} =
          ({G | bisectionDist (θHat n G) (θ₀ n) ≤ l n} : Set _)ᶜ from rfl,
        measureReal_compl (Set.toFinite _).measurableSet, Measure.real, measure_univ,
        ENNReal.toReal_one]
    rw [h1]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h.2
  have hl : ∀ᶠ n in atTop, (l n : ℝ) / (n : ℝ) < ε := by
    filter_upwards [h.1.def (half_pos hε)] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      norm_one, mul_one] at hn
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hl] with n hln
  refine measureReal_mono (fun G hG hle ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG
  have hdiv : (bisectionDist (θHat n G) (θ₀ n) : ℝ) / (n : ℝ) ≤ (l n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)
  linarith
/-- Uniform prior $\Pi_n$ on `BisectionClass n`. -/
noncomputable def pbmUniformPrior (n : ℕ) : Measure (BisectionClass n) := uniformOn Set.univ
theorem pbmUniformPrior_def (n : ℕ) : pbmUniformPrior n = uniformOn Set.univ := rfl
instance instIsProbabilityMeasurePbmUniformPrior (n : ℕ) :
    IsProbabilityMeasure (pbmUniformPrior n) := by rw [pbmUniformPrior_def]; infer_instance
@[simp] theorem pbmUniformPrior_singleton (n : ℕ) (θ : BisectionClass n) :
    pbmUniformPrior n {θ} = (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ := by
  rw [pbmUniformPrior_def, uniformOn_univ, Measure.count_singleton, one_div]
@[simp] theorem pbmUniformPrior_real_singleton (n : ℕ) (θ : BisectionClass n) :
    (pbmUniformPrior n).real {θ} = (Fintype.card (BisectionClass n) : ℝ)⁻¹ := by
  rw [measureReal_def, pbmUniformPrior_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
theorem pbmUniformPrior_apply_finset (n : ℕ) (s : Finset (BisectionClass n)) :
    pbmUniformPrior n (s : Set (BisectionClass n)) =
      (s.card : ℝ≥0∞) / (Fintype.card (BisectionClass n) : ℝ≥0∞) := by
  rw [pbmUniformPrior_def, uniformOn_univ, Measure.count_apply_finset]
private lemma setLIntegral_pbmUniformPrior (n : ℕ) (s : Finset (BisectionClass n))
    (f : BisectionClass n → ℝ≥0∞) : (∫⁻ θ in (s : Set (BisectionClass n)), f θ
      ∂pbmUniformPrior n) = (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ * ∑ θ ∈ s, f θ := by
  rw [← lintegral_indicator s.measurableSet, lintegral_fintype]
  have ht : ∀ θ : BisectionClass n, (s : Set _).indicator f θ * pbmUniformPrior n {θ} =
      if θ ∈ s then (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ * f θ else 0 := fun θ ↦ by
    rw [pbmUniformPrior_singleton]; by_cases hθ : θ ∈ s <;> simp [hθ, mul_comm]
  simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
private lemma lintegral_pbmUniformPrior_ofReal (n : ℕ) (s : Finset (BisectionClass n))
    {f : BisectionClass n → ℝ} (hf : ∀ θ, 0 ≤ f θ) :
    (∫⁻ θ in (s : Set (BisectionClass n)), ENNReal.ofReal (f θ) ∂pbmUniformPrior n) =
      (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ θ ∈ s, f θ) := by
  rw [setLIntegral_pbmUniformPrior, ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ hf θ]
/-- Prior predictive distribution $P_n^\Pi = \int P_{\theta, n}\, d\Pi_n(\theta)$. -/
noncomputable def pbmPriorPredictive {n : ℕ} (p q : unitInterval) :
    Measure (SimpleGraph (Fin (2 * n))) := (pbmUniformPrior n).bind (pbmKernel p q)
theorem pbmPriorPredictive_def {n : ℕ} (p q : unitInterval) :
    pbmPriorPredictive (n := n) p q = (pbmUniformPrior n).bind (pbmKernel p q) := rfl
instance instIsProbabilityMeasurePbmPriorPredictive (n : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (pbmPriorPredictive (n := n) p q) := by
  rw [pbmPriorPredictive_def]; infer_instance
theorem pbmPriorPredictive_apply {n : ℕ} (p q : unitInterval)
    (A : Set (SimpleGraph (Fin (2 * n)))) : pbmPriorPredictive p q A =
      (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ * ∑ θ : BisectionClass n, pbmMeasure p q θ A := by
  rw [pbmPriorPredictive_def, Measure.bind_apply (Set.toFinite A).measurableSet
    (pbmKernel p q).aemeasurable, lintegral_fintype]
  simp_rw [pbmKernel_apply, pbmUniformPrior_singleton, mul_comm _ (_⁻¹ : ℝ≥0∞), ← Finset.mul_sum]
theorem pbmPriorPredictive_singleton {n : ℕ} (p q : unitInterval) (G : SimpleGraph (Fin (2 * n))) :
    pbmPriorPredictive p q {G} = (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ *
      ∑ θ : BisectionClass n, ENNReal.ofReal (pbmLikelihood p q θ G) := by
  rw [pbmPriorPredictive_apply]; exact congrArg _ (Finset.sum_congr rfl fun θ _ ↦
    pbmMeasure_singleton p q θ G)
theorem pbmPriorPredictive_singleton_ne_zero_iff {n : ℕ} (p q : unitInterval)
    (G : SimpleGraph (Fin (2 * n))) :
    pbmPriorPredictive p q {G} ≠ 0 ↔ ∑ θ : BisectionClass n, pbmLikelihood p q θ G ≠ 0 := by
  rw [pbmPriorPredictive_singleton, ← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦
    pbmLikelihood_nonneg p q θ G), mul_ne_zero_iff, and_iff_right (ENNReal.inv_ne_zero.mpr
    (ENNReal.natCast_ne_top _)), ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have hnn : 0 ≤ ∑ θ : BisectionClass n, pbmLikelihood p q θ G :=
    Finset.sum_nonneg fun θ _ ↦ pbmLikelihood_nonneg p q θ G
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hnn h.symm⟩
theorem sum_pbmLikelihood_pos {n : ℕ} {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (G : SimpleGraph (Fin (2 * n))) :
    0 < ∑ θ : BisectionClass n, pbmLikelihood p q θ G :=
  Finset.sum_pos (fun θ _ ↦ pbmLikelihood_pos hp0 hp1 hq0 hq1 θ G) Finset.univ_nonempty
/-- Every planted bisection law `pbmMeasure p q θ` is dominated by `pbmPriorPredictive p q`. -/
theorem pbmMeasure_ac_pbmPriorPredictive {n : ℕ} (p q : unitInterval) (θ : BisectionClass n) :
    pbmMeasure p q θ ≪ pbmPriorPredictive p q := fun A hA ↦ by
  rw [pbmPriorPredictive_apply, mul_eq_zero] at hA
  exact hA.elim (fun h ↦ absurd h (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    (fun h ↦ (Finset.sum_eq_zero_iff.mp h) θ (Finset.mem_univ θ))
/-- Local prior predictive $P_n^{\Pi|B}$ conditioned on `B : Set (BisectionClass n)`. -/
noncomputable def pbmLocalPriorPredictive {n : ℕ} (p q : unitInterval)
    (B : Set (BisectionClass n)) : Measure (SimpleGraph (Fin (2 * n))) :=
  (uniformOn B).bind (pbmKernel p q)
theorem pbmLocalPriorPredictive_def {n : ℕ} (p q : unitInterval) (B : Set (BisectionClass n)) :
    pbmLocalPriorPredictive p q B = (uniformOn B).bind (pbmKernel p q) := rfl
@[simp] theorem pbmLocalPriorPredictive_univ {n : ℕ} (p q : unitInterval) :
    pbmLocalPriorPredictive p q (Set.univ : Set (BisectionClass n)) = pbmPriorPredictive p q := rfl
@[simp] theorem pbmLocalPriorPredictive_empty {n : ℕ} (p q : unitInterval) :
    pbmLocalPriorPredictive p q (∅ : Set (BisectionClass n)) = 0 := by
  simp [pbmLocalPriorPredictive_def]
@[simp] theorem pbmLocalPriorPredictive_singleton {n : ℕ} (p q : unitInterval)
    (θ : BisectionClass n) : pbmLocalPriorPredictive p q {θ} = pbmMeasure p q θ := by
  have hunif : uniformOn ({θ} : Set (BisectionClass n)) = Measure.dirac θ := by
    classical
    ext s _; rw [uniformOn_singleton, Measure.dirac_apply' _ (Set.toFinite s).measurableSet,
      Set.indicator_apply]; simp
  rw [pbmLocalPriorPredictive_def, hunif, Measure.dirac_bind (pbmKernel p q).measurable,
    pbmKernel_apply]
theorem isProbabilityMeasure_pbmLocalPriorPredictive {n : ℕ} (p q : unitInterval)
    {B : Set (BisectionClass n)} (hB : B.Nonempty) :
    IsProbabilityMeasure (pbmLocalPriorPredictive p q B) := by
  have _ : IsProbabilityMeasure (uniformOn B) := isProbabilityMeasure_uniformOn (Set.toFinite B) hB
  rw [pbmLocalPriorPredictive_def]; infer_instance
/-- Evaluation of `pbmLocalPriorPredictive p q B` as the normalized integral over `B`. -/
theorem pbmLocalPriorPredictive_apply {n : ℕ} (p q : unitInterval)
    (B : Set (BisectionClass n)) (A : Set (SimpleGraph (Fin (2 * n)))) :
    pbmLocalPriorPredictive p q B A =
      (pbmUniformPrior n B)⁻¹ * ∫⁻ θ in B, pbmMeasure p q θ A ∂pbmUniformPrior n := by
  classical
  set s := (Set.toFinite B).toFinset
  have hs : (s : Set (BisectionClass n)) = B := Set.Finite.coe_toFinset _
  rw [pbmLocalPriorPredictive_def, Measure.bind_apply (Set.toFinite A).measurableSet
    (pbmKernel p q).aemeasurable, lintegral_fintype, ← hs, setLIntegral_pbmUniformPrior]
  have hsumL : (∑ θ : BisectionClass n, pbmKernel p q θ A * uniformOn (s : Set _) {θ}) =
      (s.card : ℝ≥0∞)⁻¹ * ∑ θ ∈ s, pbmMeasure p q θ A := by
    have ht : ∀ θ : BisectionClass n, pbmKernel p q θ A * uniformOn (s : Set _) {θ} =
        if θ ∈ s then (s.card : ℝ≥0∞)⁻¹ * pbmMeasure p q θ A else 0 := fun θ ↦ by
      rw [pbmKernel_apply, ← Finset.coe_singleton, uniformOn_apply_finset]
      by_cases hθ : θ ∈ s <;> simp [hθ, Finset.inter_singleton_of_notMem, one_div, mul_comm]
    simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  rw [hsumL, pbmUniformPrior_apply_finset, ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (Nat.cast_ne_zero.mpr (card_bisectionClass_pos n).ne'))]
  by_cases hs0 : s.card = 0; · simp [Finset.card_eq_zero.mp hs0]
  rw [← mul_assoc]; congr 1; rw [div_eq_mul_inv, mul_assoc, mul_comm (s.card : ℝ≥0∞)⁻¹ _,
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_bisectionClass_pos n).ne')
      (ENNReal.natCast_ne_top _), one_mul]
/-- If `θ ∈ B`, then `pbmMeasure p q θ` is dominated by `pbmLocalPriorPredictive p q B`. -/
theorem pbmMeasure_ac_pbmLocalPriorPredictive {n : ℕ} (p q : unitInterval)
    {B : Set (BisectionClass n)} {θ : BisectionClass n} (hθ : θ ∈ B) :
    pbmMeasure p q θ ≪ pbmLocalPriorPredictive p q B := by
  classical
  intro A hA; rw [pbmLocalPriorPredictive_apply, mul_eq_zero] at hA
  refine hA.elim (fun h ↦ absurd h (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))) fun hint ↦ ?_
  rw [← lintegral_indicator (Set.toFinite B).measurableSet, lintegral_fintype,
    Finset.sum_eq_zero_iff] at hint
  have h0 := hint θ (Finset.mem_univ θ)
  rw [Set.indicator_of_mem hθ, pbmUniformPrior_singleton, mul_eq_zero] at h0
  exact h0.elim id fun h ↦ absurd h (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
/-- Regular Bayesian posterior kernel $\Pi(\cdot \mid X^n = G)$ under `pbmUniformPrior n`. -/
noncomputable def pbmPosteriorKernel {n : ℕ} (p q : unitInterval) :
    Kernel (SimpleGraph (Fin (2 * n))) (BisectionClass n) :=
  countableBayesPosteriorKernel (pbmUniformPrior n) (pbmKernel p q) (pbmUniformPrior n)
theorem pbmPosteriorKernel_def {n : ℕ} (p q : unitInterval) : pbmPosteriorKernel (n := n) p q =
    countableBayesPosteriorKernel (pbmUniformPrior n) (pbmKernel p q) (pbmUniformPrior n) := rfl
/-- Posterior distribution $\Pi(\cdot \mid X^n = G)$ evaluated at graph `G`. -/
noncomputable def pbmPosterior {n : ℕ} (p q : unitInterval) (G : SimpleGraph (Fin (2 * n))) :
    Measure (BisectionClass n) := pbmPosteriorKernel p q G
theorem pbmPosterior_def {n : ℕ} (p q : unitInterval) (G : SimpleGraph (Fin (2 * n))) :
    pbmPosterior p q G = pbmPosteriorKernel p q G := rfl
instance instIsMarkovKernelPbmPosteriorKernel (n : ℕ) (p q : unitInterval) :
    IsMarkovKernel (pbmPosteriorKernel (n := n) p q) := by
  rw [pbmPosteriorKernel_def]; infer_instance
instance instIsProbabilityMeasurePbmPosterior {n : ℕ} (p q : unitInterval)
    (G : SimpleGraph (Fin (2 * n))) : IsProbabilityMeasure (pbmPosterior p q G) := by
  rw [pbmPosterior_def]; exact IsMarkovKernel.isProbabilityMeasure G
/-- Joint Bayes reversal between prior × likelihood and prior predictive × posterior. -/
theorem map_swap_compProd_pbmKernel {n : ℕ} (p q : unitInterval) :
    ((pbmUniformPrior n) ⊗ₘ (pbmKernel p q)).map Prod.swap =
      (pbmPriorPredictive p q) ⊗ₘ (pbmPosteriorKernel p q) :=
  map_swap_compProd_countableBayesPosteriorKernel (pbmUniformPrior n)
/-- Bayes' disintegration identity (Appendix A, Definition A.2, Eq. (33)):
$\int_A \Pi(V \mid X^n)\, dP_n^{\Pi} = \int_V P_{\theta, n}(A)\, d\Pi_n(\theta)$. -/
theorem lintegral_pbmPosterior_eq_setLIntegral_pbmMeasure {n : ℕ} (p q : unitInterval)
    (A : Set (SimpleGraph (Fin (2 * n)))) (V : Set (BisectionClass n)) :
    (∫⁻ G in A, pbmPosterior p q G V ∂pbmPriorPredictive p q) =
      ∫⁻ θ in V, pbmMeasure p q θ A ∂pbmUniformPrior n := by
  have hA := (Set.toFinite A).measurableSet; have hV := (Set.toFinite V).measurableSet
  have hrev := congrArg (fun μ ↦ μ (A ×ˢ V)) (map_swap_compProd_pbmKernel (n := n) p q)
  rw [Measure.map_apply measurable_swap (hA.prod hV), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hV hA, Measure.compProd_apply_prod hA hV] at hrev
  simpa only [pbmPosterior_def, pbmKernel_apply] using hrev.symm
/-- Real-valued Bayes disintegration identity. -/
theorem integral_pbmPosterior_eq_setIntegral_pbmMeasure {n : ℕ} (p q : unitInterval)
    (A : Set (SimpleGraph (Fin (2 * n)))) (V : Set (BisectionClass n)) :
    (∫ G in A, (pbmPosterior p q G).real V ∂pbmPriorPredictive p q) =
      ∫ θ in V, (pbmMeasure p q θ).real A ∂pbmUniformPrior n := by
  simp_rw [measureReal_def]; rw [integral_toReal (Measurable.aemeasurable .of_discrete)
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _), integral_toReal
    (Measurable.aemeasurable .of_discrete) (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    lintegral_pbmPosterior_eq_setLIntegral_pbmMeasure]
/-- Fraction-of-sums posterior formula (Section 2.2) for a finset `s`. -/
theorem pbmPosterior_real_apply_finset {n : ℕ} (p q : unitInterval) {G : SimpleGraph (Fin (2 * n))}
    (hsum : ∑ θ : BisectionClass n, pbmLikelihood p q θ G ≠ 0) (s : Finset (BisectionClass n)) :
    (pbmPosterior p q G).real (s : Set (BisectionClass n)) =
      (∑ θ ∈ s, pbmLikelihood p q θ G) / (∑ θ : BisectionClass n, pbmLikelihood p q θ G) := by
  have hpost : pbmPosterior p q G = (pbmUniformPrior n).weighted
      (fun θ ↦ ((pbmKernel p q θ).real {G}).toNNReal) := by
    rw [pbmPosterior_def, pbmPosteriorKernel_def]
    exact countableBayesPosteriorKernel_apply_of_ne_zero (pbmUniformPrior n)
      ((pbmPriorPredictive_singleton_ne_zero_iff p q G).mpr hsum)
  have hw : ∀ θ : BisectionClass n, (((pbmKernel p q θ).real {G}).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (pbmLikelihood p q θ G) := fun θ ↦
    (ofReal_measureReal (μ := pbmKernel p q θ) (s := {G})).trans (by rw [pbmKernel_apply,
      pbmMeasure_singleton])
  rw [measureReal_def, hpost, Measure.weighted_apply _ _ s.measurableSet]; simp_rw [hw]
  rw [← setLIntegral_univ, show (Set.univ : Set (BisectionClass n)) =
      (Finset.univ : Finset (BisectionClass n)) from Finset.coe_univ.symm,
    lintegral_pbmUniformPrior_ofReal n Finset.univ (pbmLikelihood_nonneg p q · G),
    lintegral_pbmUniformPrior_ofReal n s (pbmLikelihood_nonneg p q · G), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun θ _ ↦ pbmLikelihood_nonneg p q θ G),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun θ _ ↦ pbmLikelihood_nonneg p q θ G)]
  have hc : (Fintype.card (BisectionClass n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_bisectionClass_pos n).ne'
  field_simp [hc, hsum]
/-- Fraction-of-sums posterior formula (Section 2.2) for any set `A`. -/
theorem pbmPosterior_real_apply {n : ℕ} (p q : unitInterval) {G : SimpleGraph (Fin (2 * n))}
    (hsum : ∑ θ : BisectionClass n, pbmLikelihood p q θ G ≠ 0) (A : Set (BisectionClass n))
    [Fintype A] : (pbmPosterior p q G).real A =
      (∑ θ ∈ A.toFinset, pbmLikelihood p q θ G) / (∑ θ : BisectionClass n, pbmLikelihood p q θ G)
    := by have h := pbmPosterior_real_apply_finset p q hsum A.toFinset; rwa [Set.coe_toFinset] at h
/-- Fraction-of-sums posterior mass on a singleton `{θ}`. -/
theorem pbmPosterior_real_singleton {n : ℕ} (p q : unitInterval) {G : SimpleGraph (Fin (2 * n))}
    (hsum : ∑ η : BisectionClass n, pbmLikelihood p q η G ≠ 0) (θ : BisectionClass n) :
    (pbmPosterior p q G).real {θ} =
      pbmLikelihood p q θ G / (∑ η : BisectionClass n, pbmLikelihood p q η G) := by
  simpa using pbmPosterior_real_apply_finset p q hsum {θ}
end ModelAndPosterior
end Papers.arxiv_1810_09533
