module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v3 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import Papers.arxiv_1808_03157.Defs

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1808_03157.ColoredErdosStone
import Papers.arxiv_1808_03157.CountingLemmas
import Papers.arxiv_1808_03157.Regularity
import Papers.arxiv_1808_03157.TechnicalLemmas

/-!
# Regularity Proof of the Asymptotic Upper Bound for Book Ramsey Numbers

This module formalizes Section 3 ("Proof of Theorem 1") of David Conlon's paper *"The Ramsey number
of books"* (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3), establishing the local Ramsey
multiplicity lower bound for monochromatic $K_{k+1}$ extensions of a monochromatic $K_k$ and the
resulting asymptotic upper bound $r(B_n^{(k)}) \le (2^k + \varepsilon) n$ for $k \ge 2$ and
sufficiently large $n$, proved unconditionally under standard Lean axioms.

Given a red/blue edge-coloring of $K_N$ (modeled via a graph $G$ and its complement $G^c$ on a
finite vertex set $V$), one applies the refined regularity partition lemma to extract an equitable
partition $V = \bigcup_{i=1}^m P_i$ together with $\eta$-regular subsets $W_i \subseteq P_i$,
passes to the reduced graph on well-behaved clusters $I'$, restricts to the majority self-density
color class (handled uniformly between $G$ and $G^c$ by complement symmetry), and analyzes five
exhaustive structural configurations via the partite $K_{k+1}$ extension counting lemma, the
almost-complete colored Erdős–Stone theorem, Lovász's convex real binomial inequality, and the
red-blow-up dichotomy inequality.

## Main declarations

- `Papers.arxiv_1808_03157.exists_card_mono_cliqueExtFinset_ge_of_two_le`: for every $k \ge 2$ and
  $0 < \gamma < 1$, there exists $N_0 \in \mathbb{N}$ such that every graph $G$ on $N \ge N_0$
  vertices contains a $k$-clique in $G$ or in $G^c$ with at least $(1 - \gamma) 2^{-k} N$ common
  neighbors in the same color.
- `Papers.arxiv_1808_03157.exists_card_labelGraph_cliqueExtFinset_ge_of_two_le`: two-coloring
  (`TopEdgeLabeling V (Fin 2)`) formulation of the monochromatic $K_k$-extension theorem for
  $k \ge 2$.
- `Papers.arxiv_1808_03157.exists_nat_bookRamsey_le_two_pow_add_mul_of_two_le`: for every $k \ge 2$
  and
  $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$ such that
  $r(B_n^{(k)}) \le (2^k + \varepsilon) n$ for all $n \ge n_0$.

## Source correspondence

Source file: `Books.tex`:
- Abstract (line 102), Introduction (lines 120–123, 130–132), and Section 3 ("Proof of
  Theorem 1", lines 251–295):
  `Papers.arxiv_1808_03157.exists_card_mono_cliqueExtFinset_ge_of_two_le`,
  `Papers.arxiv_1808_03157.exists_card_labelGraph_cliqueExtFinset_ge_of_two_le`, and
  `Papers.arxiv_1808_03157.exists_nat_bookRamsey_le_two_pow_add_mul_of_two_le`.

## Formalization notes

None in Section 3; all five invocations of the $K_{k+1}$ extension counting lemma in lines 257–294
use distinct parts of an equitable vertex partition as the extension sets, which are pairwise
disjoint.
-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

universe u

/-! ### 1. Averaging, Power-Mean, and Elementary Symmetric Helpers -/

section ArithmeticAndFinsetHelpers

private lemma turan_gap_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    0 < (1 / ((k : ℝ) - 1) - (2 : ℝ)⁻¹ ^ (k - 1)) / 2 := by
  let r : ℕ := k - 1
  have hr_pos : 1 ≤ r := by omega
  have hr_cast : ((r : ℕ) : ℝ) = (k : ℝ) - 1 := by
    dsimp [r]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr_lt : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self (n := r)
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hinv_lt : (2 : ℝ)⁻¹ ^ (k - 1) < 1 / ((k : ℝ) - 1) := by
    change (2 : ℝ)⁻¹ ^ r < 1 / ((k : ℝ) - 1)
    rw [← hr_cast, inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt hr_real_pos hr_lt
  linarith

private lemma delta_le_quarter_gamma {k : ℕ} (hk : 2 ≤ k) {γ δ : ℝ} (hγ0 : 0 < γ)
    (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ))) :
    δ ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc δ ≤ γ * (2 : ℝ)⁻¹ ^ k / 16 :=
        hδ_le_γ.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    _ ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
        linarith [show (0 : ℝ) ≤ γ * (2 : ℝ)⁻¹ ^ k by positivity]

private lemma sum_pow_ge_of_sum_ge {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {B : Finset (Fin m)}
    {f : Fin m → ℝ} (hf : ∀ j ∈ B, 0 ≤ f j) (hsum : (m : ℝ) / 2 ≤ ∑ j ∈ B, f j) :
    (2 : ℝ)⁻¹ ^ k * (m : ℝ) ≤ ∑ j ∈ B, f j ^ k := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let g : Fin m → ℝ := fun j ↦ if j ∈ B then f j else 0
  have hg_mem : ∀ j ∈ (Finset.univ : Finset (Fin m)), g j ∈ Set.Ici (0 : ℝ) := fun j _ ↦ by
    dsimp [g]; split_ifs with hj <;> [exact hf j hj; exact le_rfl]
  have hw0 : ∀ _j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hw1 : ∑ _j : Fin m, (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hjensen := (convexOn_pow k).map_sum_le hw0 hw1 hg_mem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hg_sum : ∑ j : Fin m, g j = ∑ j ∈ B, f j := by
    simp only [g, ← Finset.sum_filter, Finset.filter_univ_mem]
  have hg_pow_sum : ∑ j : Fin m, g j ^ k = ∑ j ∈ B, f j ^ k := by
    have h0 : (0 : ℝ) ^ k = 0 := zero_pow (Nat.ne_of_gt hk)
    have hite : ∀ j : Fin m, g j ^ k = if j ∈ B then f j ^ k else 0 := fun j ↦ by
      dsimp [g]; split_ifs <;> simp [h0]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hg_sum, hg_pow_sum] at hjensen
  have hmean_ge : (2 : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ * ∑ j ∈ B, f j := by
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    have hhalf : (m : ℝ)⁻¹ * ((m : ℝ) / 2) = (2 : ℝ)⁻¹ := by field_simp
    linarith
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (m : ℝ)⁻¹ * ∑ j ∈ B, f j ^ k :=
    (pow_le_pow_left₀ (by positivity) hmean_ge k).trans hjensen
  have hmul := mul_le_mul_of_nonneg_left hpow_le hm_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_comm (m : ℝ)] at hmul

private lemma exists_mem_of_card_mul_le_sum {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {c : ℝ} {f : α → ℝ} (hle : (#S : ℝ) * c ≤ ∑ x ∈ S, f x) :
    ∃ x ∈ S, c ≤ f x := by
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [Finset.sum_const, nsmul_eq_mul] at hstrict
  linarith

private lemma sum_filter_ge_sub_card_not {α : Type*} (S : Finset α) (p : α → Prop)
    [DecidablePred p] {f : α → ℝ} (hf1 : ∀ x ∈ S, f x ≤ 1) :
    (∑ x ∈ S, f x) - (#(S.filter fun x ↦ ¬ p x) : ℝ) ≤ ∑ x ∈ S.filter p, f x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S p f
  have hbad : ∑ x ∈ S.filter (fun x ↦ ¬ p x), f x ≤ (#(S.filter fun x ↦ ¬ p x) : ℝ) := by
    calc ∑ x ∈ S.filter (fun x ↦ ¬ p x), f x
        ≤ ∑ _x ∈ S.filter (fun x ↦ ¬ p x), (1 : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ hf1 x (Finset.mem_of_mem_filter x hx)
      _ = (#(S.filter fun x ↦ ¬ p x) : ℝ) := by simp
  linarith

private lemma lovaszChoose_sum_finset_le_sum_powersetCard_prod {α : Type*}
    {S : Finset α} {k : ℕ} (hk : k ≤ #S) {g : α → ℝ}
    (hg0 : ∀ a ∈ S, 0 ≤ g a) (hg1 : ∀ a ∈ S, g a ≤ 1) :
    lovaszChoose (∑ a ∈ S, g a) k ≤
      ∑ A ∈ S.powersetCard k, ∏ a ∈ A, g a := by
  classical
  let e : Fin #S ≃ S := S.equivFin.symm
  let emb : Fin #S ↪ α := ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩
  have hS_eq : S = (Finset.univ : Finset (Fin #S)).map emb := by
    ext a
    simp only [mem_map, mem_univ, true_and]
    refine ⟨fun ha ↦ ⟨e.symm ⟨a, ha⟩, ?_⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
    change (e (e.symm ⟨a, ha⟩)).1 = a
    rw [Equiv.apply_symm_apply]
  have hmain := lovaszChoose_sum_le_sum_powersetCard_prod hk
    (x := fun i : Fin #S ↦ g (emb i))
    (fun i ↦ hg0 (emb i) (e i).2) (fun i ↦ hg1 (emb i) (e i).2)
  have hlhs : ∑ a ∈ S, g a = ∑ i : Fin #S, g (emb i) := by
    conv_lhs => rw [hS_eq]
    rw [Finset.sum_map]
  have hrhs : (∑ A ∈ S.powersetCard k, ∏ a ∈ A, g a) =
      ∑ U ∈ (Finset.univ : Finset (Fin #S)).powersetCard k, ∏ i ∈ U, g (emb i) := by
    conv_lhs => rw [hS_eq]
    simp only [Finset.powersetCard_map, Finset.sum_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.prod_map]
  rw [hlhs, hrhs]
  exact hmain

private lemma card_compl_sup_edgeFinset_le {S : Type*} [Fintype S] [DecidableEq S]
    (G_red G_blue : SimpleGraph S) [DecidableRel G_red.Adj] [DecidableRel G_blue.Adj]
    {B : ℝ} (hdeg : ∀ u : S, (((G_red ⊔ G_blue)ᶜ).degree u : ℝ) ≤ B) :
    2 * (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) ≤ (Fintype.card S : ℝ) * B := by
  have hhand : 2 * (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) =
      ∑ u : S, (((G_red ⊔ G_blue)ᶜ).degree u : ℝ) := by
    exact_mod_cast ((G_red ⊔ G_blue)ᶜ).sum_degrees_eq_twice_card_edges.symm
  have hsum : ∑ u : S, (((G_red ⊔ G_blue)ᶜ).degree u : ℝ) ≤ (Fintype.card S : ℝ) * B := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hdeg u
  linarith

end ArithmeticAndFinsetHelpers

/-! ### 2. Unified Partite Spine-Extension Helper -/

section PartiteSpineHelper

private noncomputable def countingEta (δ_c : ℝ) (hδ_c : 0 < δ_c) (k : ℕ) (hk : 2 ≤ k) : ℝ :=
  (exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le.{u} hδ_c hk).choose

private lemma countingEta_pos {δ_c : ℝ} (hδ_c : 0 < δ_c) {k : ℕ} (hk : 2 ≤ k) :
    0 < countingEta.{u} δ_c hδ_c k hk :=
  (exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le.{u} hδ_c hk).choose_spec.1

private lemma exists_spine_of_partite_sum {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {γ δ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    {P : Fin m → Finset V} (hP : IsIndexedEquipartition P)
    (hη_le : η ≤ countingEta.{u} (δ / 2) (half_pos hδ) k hk)
    (U : Fin k → Finset V)
    (hU_reg : ∀ i i' : Fin k, i < i' → IsEpsRegular H η (U i) (U i'))
    (hU_dens : ∀ i i' : Fin k, i < i' → δ / 2 ≤ (H.edgeDensity (U i) (U i') : ℝ))
    (B : Finset (Fin m))
    (hB_reg : ∀ i : Fin k, ∀ b ∈ B, IsEpsRegular H η (U i) (P b))
    (hB_sum : (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ) ≤
      (∑ b ∈ B, ∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - (#B : ℝ) * δ) :
    ∃ S : Finset V, H.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset H S) : ℝ) := by
  let eB : Fin #B ≃ B := B.equivFin.symm
  let W' : Fin #B → Finset V := fun j ↦ P (eB j).1
  have hDisj : Pairwise fun j₁ j₂ : Fin #B ↦ Disjoint (W' j₁) (W' j₂) :=
    fun j₁ j₂ hj ↦ hP.disjoint (Subtype.coe_injective.ne (eB.injective.ne hj))
  obtain ⟨x, hx, hext⟩ :=
    (exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le.{u} (half_pos hδ)
      hk).choose_spec.2 H U W' hDisj
      (fun i i' hii' ↦ (hU_reg i i' hii').mono hη_le)
      (fun i j ↦ (hB_reg i (eB j).1 (eB j).2).mono hη_le)
      hU_dens
  refine ⟨Finset.univ.image x, isNClique_image_of_mem_partiteCliques hx, ?_⟩
  have hext_le : (#(cliqueExtensionsIn H x (Finset.univ.biUnion W')) : ℝ) ≤
      (#(cliqueExtFinset H (Finset.univ.image x)) : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (cliqueExtensionsIn_subset_cliqueExtFinset H x (Finset.univ.biUnion W'))
  have hsum_reindex :
      (∑ j : Fin #B,
        ((∏ i : Fin k, (H.edgeDensity (U i) (W' j) : ℝ)) - δ / 2) * (#(W' j) : ℝ)) =
      ∑ b ∈ B,
        ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ / 2) * (#(P b) : ℝ) := by
    dsimp only [W']
    rw [eB.sum_comp (fun b : B ↦
        ((∏ i : Fin k, (H.edgeDensity (U i) (P b.1) : ℝ)) - δ / 2) * (#(P b.1) : ℝ)),
      ← Finset.sum_coe_sort B]
  let q : ℕ := Fintype.card V / m
  have hm_le_N : m ≤ Fintype.card V := by
    have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (by nlinarith : (m : ℝ) ≤ (Fintype.card V : ℝ))
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_pos hm_le_N hm
  have hterm_ge : ∀ b ∈ B,
      ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ) * (q : ℝ) ≤
        ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ / 2) * (#(P b) : ℝ) := by
    intro b _
    have hAb0 : 0 ≤ ∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ by exact_mod_cast H.edgeDensity_nonneg (U i) (P b)
    have hPb_ge : (q : ℝ) ≤ (#(P b) : ℝ) := by exact_mod_cast hP.div_le_card b
    have hPb_le : (#(P b) : ℝ) ≤ 2 * (q : ℝ) := by
      have h1 : (#(P b) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hP.card_le_div_add_one b
      linarith
    have h1 := mul_le_mul_of_nonneg_left hPb_ge hAb0
    linarith [show (δ / 2) * (#(P b) : ℝ) ≤ δ * (q : ℝ) by nlinarith]
  have hsum_q :
      (((∑ b ∈ B, ∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - (#B : ℝ) * δ) * (q : ℝ)) ≤
      ∑ b ∈ B, ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ / 2) * (#(P b) : ℝ) := by
    calc (((∑ b ∈ B, ∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - (#B : ℝ) * δ) * (q : ℝ))
        = ∑ b ∈ B, ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ) * (q : ℝ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ b ∈ B, ((∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ)) - δ / 2) * (#(P b) : ℝ) :=
          Finset.sum_le_sum hterm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_div_ge : (1 - γ / 4) * ((Fintype.card V : ℝ) / (m : ℝ)) ≤ (q : ℝ) := by
    have hdiv_real : (Fintype.card V : ℝ) ≤ (m : ℝ) * ((q : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ (Fintype.card V) hm).le
    rw [← mul_div_assoc, div_le_iff₀ hm_pos]
    linarith
  have hL_nonneg : 0 ≤ (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hm_pos.le
  have hq_lb_nonneg : 0 ≤ (1 - γ / 4) * ((Fintype.card V : ℝ) / (m : ℝ)) :=
    mul_nonneg (by linarith) (by positivity)
  have hprod_ge :
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤
        ((1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ)) *
          ((1 - γ / 4) * ((Fintype.card V : ℝ) / (m : ℝ))) := by
    have hcancel :
        ((1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ)) *
            ((1 - γ / 4) * ((Fintype.card V : ℝ) / (m : ℝ))) =
          ((1 - 3 * γ / 4) * (1 - γ / 4)) * ((2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ)) := by
      field_simp [hm_pos.ne']
    rw [hcancel, mul_assoc (1 - γ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg γ]) (by positivity)
  have hmul_step := mul_le_mul hB_sum hq_div_ge hq_lb_nonneg (hL_nonneg.trans hB_sum)
  linarith

end PartiteSpineHelper

/-! ### 3. Reduced Graph and Five-Case Partition Analysis -/

section ReducedGraphDefs

private def IsSymGoodPair {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) (i j : Fin m) : Prop :=
  IsGoodRegSubpair G η P W i j ∧ IsGoodRegSubpair G η P W j i

private noncomputable instance instDecidableIsSymGoodPair {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (η : ℝ) {m : ℕ} (P W : Fin m → Finset V) (i j : Fin m) :
    Decidable (IsSymGoodPair G η P W i j) :=
  Classical.dec _

private lemma IsSymGoodPair.symm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {η : ℝ}
    {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m}
    (h : IsSymGoodPair G η P W i j) : IsSymGoodPair G η P W j i :=
  ⟨h.2, h.1⟩

private noncomputable def badNbrs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ ¬ IsSymGoodPair G η P W i j

private noncomputable def goodVertices {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℝ) {m : ℕ} (P W : Fin m → Finset V) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (#(badNbrs G (s ^ 2) P W i) : ℝ) ≤ s * (m : ℝ)

private def reducedRed {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η δ : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ IsSymGoodPair G η P W i j ∧ 1 - δ ≤ (G.edgeDensity (P i) (P j) : ℝ)
  symm := ⟨fun _ _ ⟨hne, hsym, hd⟩ ↦ ⟨hne.symm, hsym.symm, by rwa [G.edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

private def reducedBlue {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η δ : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ IsSymGoodPair G η P W i j ∧ (G.edgeDensity (P i) (P j) : ℝ) < 1 - δ
  symm := ⟨fun _ _ ⟨hne, hsym, hd⟩ ↦ ⟨hne.symm, hsym.symm, by rwa [G.edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

private noncomputable instance instDecidableRelReducedRed {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (η δ : ℝ) {m : ℕ} (P W : Fin m → Finset V) :
    DecidableRel (reducedRed G η δ P W).Adj :=
  Classical.decRel _

private noncomputable instance instDecidableRelReducedBlue {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (η δ : ℝ) {m : ℕ} (P W : Fin m → Finset V) :
    DecidableRel (reducedBlue G η δ P W).Adj :=
  Classical.decRel _

private lemma card_goodVertices_ge {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 1 ≤ m) {P W : Fin m → Finset V}
    (hbad_off : ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
      ¬ IsSymGoodPair G (s ^ 2) P W ij.1 ij.2).card : ℝ) ≤ (s ^ 2 / 2) * (m : ℝ) ^ 2) :
    (1 - s / 2) * (m : ℝ) ≤ (#(goodVertices G s P W) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_bad : ∑ i : Fin m, #(badNbrs G (s ^ 2) P W i) =
      #(Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
        ¬ IsSymGoodPair G (s ^ 2) P W ij.1 ij.2) := by
    have hbij : (Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
        ¬ IsSymGoodPair G (s ^ 2) P W ij.1 ij.2) =
        Finset.univ.biUnion (fun i : Fin m ↦
          (badNbrs G (s ^ 2) P W i).map ⟨(i, ·), Prod.mk_right_injective i⟩) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_biUnion, mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, badNbrs]
      exact ⟨fun ⟨hne, hng⟩ ↦ ⟨i, j, ⟨hne.symm, hng⟩, rfl, rfl⟩,
        fun ⟨_, _, ⟨hne, hng⟩, rfl, rfl⟩ ↦ ⟨hne.symm, hng⟩⟩
    have hpw : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i ↦ (badNbrs G (s ^ 2) P W i).map ⟨(i, ·), Prod.mk_right_injective i⟩) := by
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨_, -, rfl⟩ := mem_map.mp hx₁
      obtain ⟨_, -, heq⟩ := mem_map.mp hx₂
      exact (Prod.mk.inj heq).1.symm
    rw [hbij, Finset.card_biUnion hpw]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_map _).symm
  let BadV := (Finset.univ : Finset (Fin m)).filter fun i ↦
    ¬ (#(badNbrs G (s ^ 2) P W i) : ℝ) ≤ s * (m : ℝ)
  have hpart : #(goodVertices G s P W) + #BadV = m := by
    simpa [goodVertices, BadV] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m)))
      (fun i : Fin m ↦ (#(badNbrs G (s ^ 2) P W i) : ℝ) ≤ s * (m : ℝ))
  have hBadV_mul : (#BadV : ℝ) * (s * (m : ℝ)) ≤ (s ^ 2 / 2) * (m : ℝ) ^ 2 := by
    calc (#BadV : ℝ) * (s * (m : ℝ))
        = ∑ _i ∈ BadV, (s * (m : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ BadV, (#(badNbrs G (s ^ 2) P W i) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ le_of_not_ge (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, (#(badNbrs G (s ^ 2) P W i) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
      _ = ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
            ¬ IsSymGoodPair G (s ^ 2) P W ij.1 ij.2).card : ℝ) := by
          exact_mod_cast hsum_bad
      _ ≤ (s ^ 2 / 2) * (m : ℝ) ^ 2 := hbad_off
  have hBadV_le : (#BadV : ℝ) ≤ (s / 2) * (m : ℝ) :=
    le_of_mul_le_mul_right (hBadV_mul.trans_eq (by ring)) (mul_pos hs hm_pos)
  have hpart_real : (#(goodVertices G s P W) : ℝ) + (#BadV : ℝ) = (m : ℝ) := by
    exact_mod_cast hpart
  linarith

private lemma good_red_edge_transfer {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {η δ : ℝ} {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m}
    (hadj : (reducedRed G η δ P W).Adj i j) :
    IsEpsRegular G η (W i) (P j) ∧ IsEpsRegular G η (W i) (W j) ∧
      1 - δ - η ≤ (G.edgeDensity (W i) (P j) : ℝ) ∧
      1 - δ - η ≤ (G.edgeDensity (W i) (W j) : ℝ) := by
  obtain ⟨_, ⟨hgood, _⟩, hd⟩ := hadj
  obtain ⟨_, hWP, hWW, hdWP, hdWW⟩ := isGoodRegSubpair_iff.mp hgood
  exact ⟨hWP, hWW, by linarith [(abs_sub_le_iff.mp hdWP).2],
    by linarith [(abs_sub_le_iff.mp hdWW).2]⟩

private lemma good_blue_edge_transfer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η δ : ℝ} (hη : 0 < η)
    {m : ℕ} {P W : Fin m → Finset V}
    (hP : IsIndexedEquipartition P) (hWP : ∀ r, W r ⊆ P r)
    (hWne : ∀ r, (W r).Nonempty) {i j : Fin m}
    (hadj : (reducedBlue G η δ P W).Adj i j) :
    IsEpsRegular Gᶜ η (W i) (W j) ∧ δ - η ≤ (Gᶜ.edgeDensity (W i) (W j) : ℝ) := by
  obtain ⟨hne, ⟨hgood, _⟩, hd_lt⟩ := hadj
  have hgood_c := hgood.compl hη (hWP i) (hWP j) (hWne i) (hWne j) (hP.disjoint hne)
  obtain ⟨_, _, hWW_c, _, hdWW_c⟩ := isGoodRegSubpair_iff.mp hgood_c
  have hd_compl : δ < (Gᶜ.edgeDensity (P i) (P j) : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G (hP.nonempty i) (hP.nonempty j) (hP.disjoint hne)]
  exact ⟨hWW_c, by linarith [(abs_sub_le_iff.mp hdWW_c).2]⟩

private noncomputable def esThreshold (k : ℕ) (hk : 2 ≤ k) (t : ℕ) : ℕ :=
  (colored_erdos_stone_of_blue_degree_and_missing.{0} hk t (turan_gap_pos_of_two_le hk)).choose

private noncomputable def esEps (k : ℕ) (hk : 2 ≤ k) (t : ℕ) : ℝ :=
  (colored_erdos_stone_of_blue_degree_and_missing.{0} hk t
    (turan_gap_pos_of_two_le hk)).choose_spec.choose

private lemma esEps_pos {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : 0 < esEps k hk t :=
  (colored_erdos_stone_of_blue_degree_and_missing.{0} hk t
    (turan_gap_pos_of_two_le hk)).choose_spec.choose_spec.1

end ReducedGraphDefs

section FiveCases

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k t m : ℕ} {γ δ s : ℝ} {P W : Fin m → Finset V}

private lemma case1_high_red_degree (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ_le8 : δ ≤ 1 / 8)
    (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hs_le_δ : s ^ 2 ≤ δ / 2)
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWregG : ∀ i, IsEpsRegularSet G (s ^ 2) (W i))
    {a : Fin m} (ha_dense : (3 / 8 : ℝ) ≤ (G.edgeDensity (W a) (W a) : ℝ))
    (hdeg : ⌈(2 : ℝ)⁻¹ ^ k * (m : ℝ)⌉₊ ≤
      #((reducedRed G (s ^ 2) δ P W).neighborFinset a ∩ goodVertices G s P W)) :
    ∃ S : Finset V, G.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ) := by
  let B : Finset (Fin m) := (reducedRed G (s ^ 2) δ P W).neighborFinset a ∩ goodVertices G s P W
  have hB_card : (2 : ℝ)⁻¹ ^ k * (m : ℝ) ≤ (#B : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hdeg)
  refine exists_spine_of_partite_sum G hk hm hγ0 hγ1 hδ0 hmN hP hη_count
    (fun _ ↦ W a) (fun _ _ _ ↦ isEpsRegularSet_iff.mp (hWregG a))
    (fun _ _ _ ↦ by linarith) B (fun _ b hb ↦
      (good_red_edge_transfer ((mem_neighborFinset _ _ _).mp (mem_of_mem_inter_left hb))).1) ?_
  have hbern : 1 - (k : ℝ) * (δ + s ^ 2) ≤ (1 - δ - s ^ 2) ^ k := by
    have hb := one_add_mul_le_pow (a := -(δ + s ^ 2)) (by linarith) k
    ring_nf at hb ⊢
    exact hb
  have h1_nonneg : 0 ≤ 1 - δ - s ^ 2 := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2pow_le1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hδ_small : δ ≤ γ / (8 * (k : ℝ)) :=
    hδ_le_γ.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hγ0.le h2pow_le1) (by positivity))
  have hcoef_ge : 1 - 3 * γ / 4 ≤ (1 - δ - s ^ 2) ^ k - δ := by
    have hmul := mul_le_mul_of_nonneg_left hδ_small (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
    have hcancel : (3 * (k : ℝ)) * (γ / (8 * (k : ℝ))) = 3 * γ / 8 := by field_simp [hk_pos.ne']
    have hlin : (k : ℝ) * (δ + s ^ 2) + δ ≤ 3 * (k : ℝ) * δ := by nlinarith
    linarith
  have hterm_ge : ∀ b ∈ B,
      (1 - δ - s ^ 2) ^ k - δ ≤ (∏ _i : Fin k, (G.edgeDensity (W a) (P b) : ℝ)) - δ := by
    intro b hb
    have hadj := (mem_neighborFinset _ _ _).mp (mem_of_mem_inter_left hb)
    have hd_ge := (good_red_edge_transfer hadj).2.2.1
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
    linarith [pow_le_pow_left₀ h1_nonneg hd_ge k]
  calc (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ)
      ≤ ((1 - δ - s ^ 2) ^ k - δ) * ((2 : ℝ)⁻¹ ^ k * (m : ℝ)) :=
        (by ring : (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k * (m : ℝ) =
          (1 - 3 * γ / 4) * ((2 : ℝ)⁻¹ ^ k * (m : ℝ))).le.trans
          (mul_le_mul_of_nonneg_right hcoef_ge (by positivity))
    _ ≤ ((1 - δ - s ^ 2) ^ k - δ) * (#B : ℝ) :=
        mul_le_mul_of_nonneg_left hB_card (by linarith)
    _ = ∑ _b ∈ B, ((1 - δ - s ^ 2) ^ k - δ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ B, ((∏ _i : Fin k, (G.edgeDensity (W a) (P b) : ℝ)) - δ) :=
        Finset.sum_le_sum hterm_ge
    _ = (∑ b ∈ B, ∏ _i : Fin k, (G.edgeDensity (W a) (P b) : ℝ)) - (#B : ℝ) * δ := by
        simp [Finset.sum_sub_distrib, nsmul_eq_mul]

end FiveCases

section BlowUpStep

variable {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
  {k t m : ℕ} {δ s : ℝ} {P W : Fin m → Finset V}

private lemma exists_blowup_of_low_red_degree (hk : 2 ≤ k)
    (hs16 : s ≤ 1 / 16)
    (hs_ES : s ≤ (3 / 16) * esEps k hk t)
    (hs_β : s ≤ ((1 / ((k : ℝ) - 1) - (2 : ℝ)⁻¹ ^ (k - 1)) / 2) / 10)
    (hm16 : 16 ≤ m) (hm_ES : 3 * esThreshold k hk t + 10 ≤ m) (hm_s : 2 ≤ s * (m : ℝ))
    {S_red : Finset (Fin m)} (hS_sub : S_red ⊆ goodVertices G s P W)
    (hS_card : (1 / 2 - s) * (m : ℝ) ≤ (#S_red : ℝ))
    (hlow_red : ∀ a ∈ S_red,
      #((reducedRed G (s ^ 2) δ P W).neighborFinset a ∩ goodVertices G s P W) <
        ⌈(2 : ℝ)⁻¹ ^ k * (m : ℝ)⌉₊) :
    ∃ C : Fin k → Finset (Fin m),
      IsBlueBlowUpMonoParts (reducedRed G (s ^ 2) δ P W) (reducedBlue G (s ^ 2) δ P W) k t C ∧
      ∀ r : Fin k, C r ⊆ S_red := by
  let R_r := reducedRed G (s ^ 2) δ P W
  let R_b := reducedBlue G (s ^ 2) δ P W
  let G_r := R_r.induce (S_red : Set (Fin m))
  let G_b := R_b.induce (S_red : Set (Fin m))
  have hdisj : Disjoint G_r G_b :=
    SimpleGraph.disjoint_left.mpr fun _ _ hr hb ↦ hb.2.2.not_ge hr.2.2
  have hm_real16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hs_card_ge : (7 / 16) * (m : ℝ) ≤ (#S_red : ℝ) := by nlinarith
  have hcard_coe : Fintype.card (S_red : Set (Fin m)) = #S_red := Fintype.card_coe S_red
  have hn_ES_le : esThreshold k hk t ≤ Fintype.card (S_red : Set (Fin m)) := by
    rw [hcard_coe]
    have hm_ES_real : 3 * (esThreshold k hk t : ℝ) + 10 ≤ (m : ℝ) := by exact_mod_cast hm_ES
    exact_mod_cast (by linarith : (esThreshold k hk t : ℝ) ≤ (#S_red : ℝ))
  have hs_ge7 : 7 ≤ #S_red := by exact_mod_cast (by linarith : (7 : ℝ) ≤ (#S_red : ℝ))
  have h2choose : 2 * ((#S_red).choose 2 : ℝ) = (#S_red : ℝ) * ((#S_red : ℝ) - 1) := by
    have hnat : 2 * (#S_red).choose 2 = #S_red * (#S_red - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #S_red).two_dvd
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hc
    exact hc
  have hM_deg : ∀ u : (S_red : Set (Fin m)), (((G_r ⊔ G_b)ᶜ).degree u : ℝ) ≤ s * (m : ℝ) := by
    intro u
    have hu_good : (#(badNbrs G (s ^ 2) P W u.1) : ℝ) ≤ s * (m : ℝ) :=
      (Finset.mem_filter.mp (hS_sub u.2)).2
    have hinj : #(((G_r ⊔ G_b)ᶜ).neighborFinset u) ≤ #(badNbrs G (s ^ 2) P W u.1) := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      obtain ⟨huv_ne, hnot_rb⟩ :=
        (compl_adj (G_r ⊔ G_b) u v).mp ((((G_r ⊔ G_b)ᶜ).mem_neighborFinset u v).mp hv)
      have huv_val : v.1 ≠ u.1 := Subtype.coe_injective.ne huv_ne.symm
      refine Finset.mem_filter.mpr ⟨mem_univ _, huv_val, fun hsym ↦ hnot_rb ?_⟩
      rcases le_or_gt (1 - δ) (G.edgeDensity (P u.1) (P v.1) : ℝ) with hge | hlt
      · exact Or.inl ⟨huv_val.symm, hsym, hge⟩
      · exact Or.inr ⟨huv_val.symm, hsym, hlt⟩
    rw [← card_neighborFinset_eq_degree]
    exact (Nat.cast_le.mpr hinj).trans hu_good
  have hmiss : (#(G_r ⊔ G_b)ᶜ.edgeFinset : ℝ) ≤
      esEps k hk t * ((Fintype.card (S_red : Set (Fin m))).choose 2 : ℝ) := by
    have h2edge := card_compl_sup_edgeFinset_le G_r G_b hM_deg
    rw [hcard_coe] at h2edge ⊢
    have hs1_ge : (3 / 16) * (m : ℝ) ≤ (#S_red : ℝ) - 1 := by
      have : (7 : ℝ) ≤ (#S_red : ℝ) := by exact_mod_cast hs_ge7
      linarith
    have hε0 : 0 ≤ esEps k hk t := (esEps_pos hk t).le
    have hsm_le : s * (m : ℝ) ≤ esEps k hk t * ((#S_red : ℝ) - 1) := by nlinarith
    have hmul : (#S_red : ℝ) * (s * (m : ℝ)) ≤ 2 * (esEps k hk t * ((#S_red).choose 2 : ℝ)) := by
      calc (#S_red : ℝ) * (s * (m : ℝ))
          ≤ (#S_red : ℝ) * (esEps k hk t * ((#S_red : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsm_le (Nat.cast_nonneg _)
        _ = esEps k hk t * ((#S_red : ℝ) * ((#S_red : ℝ) - 1)) := by ring
        _ = 2 * (esEps k hk t * ((#S_red).choose 2 : ℝ)) := by rw [← h2choose]; ring
    linarith
  let β : ℝ := (1 / ((k : ℝ) - 1) - (2 : ℝ)⁻¹ ^ (k - 1)) / 2
  have hblue_deg : ∀ u : (S_red : Set (Fin m)),
      (1 - 1 / ((k : ℝ) - 1) + β) * ((Fintype.card (S_red : Set (Fin m)) : ℝ) - 1) ≤
        (G_b.degree u : ℝ) := by
    intro u
    rw [hcard_coe]
    let emb : (S_red : Set (Fin m)) ↪ Fin m := Function.Embedding.subtype _
    have hpart_u : (Finset.univ.erase u).map emb ⊆
        (G_b.neighborFinset u).map emb ∪
          ((R_r.neighborFinset u.1 ∩ goodVertices G s P W) ∪ badNbrs G (s ^ 2) P W u.1) := by
      intro x hx
      obtain ⟨v, hv_er, rfl⟩ := Finset.mem_map.mp hx
      have hvu_val : u.1 ≠ v.1 := Subtype.coe_injective.ne (Finset.mem_erase.mp hv_er).1.symm
      by_cases hsym : IsSymGoodPair G (s ^ 2) P W u.1 v.1
      · rcases le_or_gt (1 - δ) (G.edgeDensity (P u.1) (P v.1) : ℝ) with hge | hlt
        · exact mem_union.mpr <| Or.inr <| mem_union.mpr <| Or.inl <|
            mem_inter.mpr ⟨(R_r.mem_neighborFinset u.1 v.1).mpr ⟨hvu_val, hsym, hge⟩, hS_sub v.2⟩
        · exact mem_union.mpr <| Or.inl <| mem_map_of_mem emb <|
            (G_b.mem_neighborFinset u v).mpr ⟨hvu_val, hsym, hlt⟩
      · exact mem_union.mpr <| Or.inr <| mem_union.mpr <| Or.inr <|
          mem_filter.mpr ⟨mem_univ _, hvu_val.symm, hsym⟩
    have hcard_u : #S_red - 1 ≤
        G_b.degree u + #(R_r.neighborFinset u.1 ∩ goodVertices G s P W) +
          #(badNbrs G (s ^ 2) P W u.1) := by
      have hle := (Finset.card_le_card hpart_u).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      rw [card_map, card_erase_of_mem (mem_univ u), card_univ, hcard_coe, card_map,
        card_neighborFinset_eq_degree] at hle
      omega
    have hred_lt : (#(R_r.neighborFinset u.1 ∩ goodVertices G s P W) : ℝ) <
        (2 : ℝ)⁻¹ ^ k * (m : ℝ) := Nat.lt_ceil.mp (hlow_red u.1 u.2)
    have hbad_le : (#(badNbrs G (s ^ 2) P W u.1) : ℝ) ≤ s * (m : ℝ) :=
      (Finset.mem_filter.mp (hS_sub u.2)).2
    have hdeg_ge : ((#S_red : ℝ) - 1) - ((2 : ℝ)⁻¹ ^ k + s) * (m : ℝ) ≤ (G_b.degree u : ℝ) := by
      have hcast : ((#S_red - 1 : ℕ) : ℝ) ≤
          (G_b.degree u : ℝ) + (#(R_r.neighborFinset u.1 ∩ goodVertices G s P W) : ℝ) +
            (#(badNbrs G (s ^ 2) P W u.1) : ℝ) := by exact_mod_cast hcard_u
      rw [Nat.cast_sub (by omega : 1 ≤ #S_red), Nat.cast_one] at hcast
      linarith
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv_le1 : 1 / ((k : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have h2k1_le1 : (2 : ℝ)⁻¹ ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2k_eq : (2 : ℝ)⁻¹ ^ (k - 1) * (1 / 2) = (2 : ℝ)⁻¹ ^ k := by
      have hk_eq : (k - 1) + 1 = k := by omega
      conv_rhs => rw [← hk_eq, pow_succ]
      ring
    have hs_m1 : (1 / 2 - 2 * s) * (m : ℝ) ≤ (#S_red : ℝ) - 1 := by linarith
    have hcoef_eq : 1 / ((k : ℝ) - 1) - β = (2 : ℝ)⁻¹ ^ (k - 1) + β := by dsimp [β]; ring
    have hβ_pos : 0 < β := turan_gap_pos_of_two_le hk
    have hcoef_pos : 0 ≤ (2 : ℝ)⁻¹ ^ (k - 1) + β := by
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) (k - 1)]
    have hcoef_le2 : (2 : ℝ)⁻¹ ^ (k - 1) + β ≤ 2 := by dsimp [β] at *; linarith
    have hgap_ge : ((2 : ℝ)⁻¹ ^ k + s) * (m : ℝ) ≤
        (1 / ((k : ℝ) - 1) - β) * ((#S_red : ℝ) - 1) := by
      rw [hcoef_eq]
      calc ((2 : ℝ)⁻¹ ^ k + s) * (m : ℝ)
          ≤ ((2 : ℝ)⁻¹ ^ k + β / 2 - 4 * s) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by dsimp [β] at *; linarith) (by positivity)
        _ ≤ ((2 : ℝ)⁻¹ ^ k + β / 2 - 2 * s * ((2 : ℝ)⁻¹ ^ (k - 1) + β)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = ((2 : ℝ)⁻¹ ^ (k - 1) + β) * ((1 / 2 - 2 * s) * (m : ℝ)) := by rw [← h2k_eq]; ring
        _ ≤ ((2 : ℝ)⁻¹ ^ (k - 1) + β) * ((#S_red : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hs_m1 hcoef_pos
    linarith
  obtain ⟨Q, hQ⟩ :=
    (colored_erdos_stone_of_blue_degree_and_missing.{0} hk t
      (turan_gap_pos_of_two_le hk)).choose_spec.choose_spec.2 G_r G_b hdisj hn_ES_le hmiss hblue_deg
  obtain ⟨hC, hC_sub⟩ := IsBlueBlowUpMonoParts.of_induce hQ
  exact ⟨_, hC, hC_sub⟩

end BlowUpStep

section FiveCasesCont

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k t m : ℕ} {γ δ s : ℝ} {P W : Fin m → Finset V}

private lemma case2a_blue_clique_high_red_sum (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ_le8 : δ ≤ 1 / 8)
    (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWregG : ∀ i, IsEpsRegularSet G (s ^ 2) (W i))
    {a : Fin m} (ha_dense : (3 / 8 : ℝ) ≤ (G.edgeDensity (W a) (W a) : ℝ))
    (hsum_ge : (m : ℝ) / 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)),
        (G.edgeDensity (W a) (P j) : ℝ)) :
    ∃ S : Finset V, G.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ) := by
  let RegG : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)
  have hpow_sum : (2 : ℝ)⁻¹ ^ k * (m : ℝ) ≤ ∑ j ∈ RegG, (G.edgeDensity (W a) (P j) : ℝ) ^ k :=
    sum_pow_ge_of_sum_ge (by omega) hm
      (fun j _ ↦ by exact_mod_cast G.edgeDensity_nonneg (W a) (P j)) hsum_ge
  refine exists_spine_of_partite_sum G hk hm hγ0 hγ1 hδ0 hmN hP hη_count
    (fun _ ↦ W a) (fun _ _ _ ↦ isEpsRegularSet_iff.mp (hWregG a))
    (fun _ _ _ ↦ by linarith) RegG (fun _ b hb ↦ (Finset.mem_filter.mp hb).2) ?_
  have hReg_le : (#RegG : ℝ) ≤ (m : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ RegG)
  have hδ_le_γ4 := delta_le_quarter_gamma hk hγ0 hδ_le_γ
  have hprod_eq : (∑ b ∈ RegG, ∏ _i : Fin k, (G.edgeDensity (W a) (P b) : ℝ)) =
      ∑ b ∈ RegG, (G.edgeDensity (W a) (P b) : ℝ) ^ k :=
    Finset.sum_congr rfl fun b _ ↦ by rw [Finset.prod_const, card_univ, Fintype.card_fin]
  rw [hprod_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  nlinarith

private lemma exists_powersetCard_compl_prod_ge (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ξ : ℝ} (hξ_def : ξ = γ / (4 * (k : ℝ)))
    (hs0 : 0 < s) (hs_ξ : s ≤ ξ / 8)
    (ht_ge : ⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ + k + 1 ≤ t)
    (hm_s : 2 ≤ s * (m : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWP : ∀ i, W i ⊆ P i) (hWne : ∀ i, (W i).Nonempty)
    (hI'_card : (1 - s / 2) * (m : ℝ) ≤ (#(goodVertices G s P W) : ℝ))
    {Cr : Finset (Fin m)} (hCr_card : #Cr = t) (hCr_sub : Cr ⊆ goodVertices G s P W)
    (hlow_sum : ∀ a ∈ Cr,
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)),
        (G.edgeDensity (W a) (P j) : ℝ)) < (m : ℝ) / 2) :
    ∃ A ∈ Cr.powersetCard k,
      (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (m : ℝ) ≤
        ∑ j ∈ goodVertices G s P W, ∏ a ∈ A, (Gᶜ.edgeDensity (W a) (P j) : ℝ) := by
  let I' := goodVertices G s P W
  have ha_compl_sum : ∀ a ∈ Cr,
      (1 / 2) * (1 - 4 * s) * (m : ℝ) ≤ ∑ j ∈ I', (Gᶜ.edgeDensity (W a) (P j) : ℝ) := by
    intro a ha
    let I'_good := (I'.erase a) \ badNbrs G (s ^ 2) P W a
    have hsub_I' : I'_good ⊆ I' := sdiff_subset.trans (erase_subset a I')
    have hcard_good : (1 - 2 * s) * (m : ℝ) ≤ (#I'_good : ℝ) := by
      have h1 : #I' ≤ #(I'.erase a) + 1 := by
        rcases em (a ∈ I') with haI | haI
        · rw [card_erase_add_one haI]
        · rw [erase_eq_of_notMem haI]; omega
      have h2 : #(I'.erase a) ≤ #I'_good + #(badNbrs G (s ^ 2) P W a) := by
        simpa [I'_good] using le_card_sdiff (badNbrs G (s ^ 2) P W a) (I'.erase a)
      have hreal : (#I' : ℝ) ≤ (#I'_good : ℝ) + (#(badNbrs G (s ^ 2) P W a) : ℝ) + 1 := by
        exact_mod_cast (show #I' ≤ #I'_good + #(badNbrs G (s ^ 2) P W a) + 1 by omega)
      have hbad_a : (#(badNbrs G (s ^ 2) P W a) : ℝ) ≤ s * (m : ℝ) :=
        (Finset.mem_filter.mp (hCr_sub ha)).2
      linarith
    let RegG_a := Finset.univ.filter fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)
    have hsub_RegG : I'_good ⊆ RegG_a := fun j hj ↦ by
      obtain ⟨hj_er, hj_nb⟩ := mem_sdiff.mp hj
      have hja : j ≠ a := (mem_erase.mp hj_er).1
      have hsym : IsSymGoodPair G (s ^ 2) P W a j := by
        by_contra hns
        exact hj_nb (mem_filter.mpr ⟨mem_univ _, hja, hns⟩)
      exact mem_filter.mpr ⟨mem_univ _, (isGoodRegSubpair_iff.mp hsym.1).2.1⟩
    have hd_compl_eq : ∀ j ∈ I'_good,
        (Gᶜ.edgeDensity (W a) (P j) : ℝ) = 1 - (G.edgeDensity (W a) (P j) : ℝ) := fun j hj ↦ by
      have hja : a ≠ j := (mem_erase.mp (mem_sdiff.mp hj).1).1.symm
      linarith [edgeDensity_add_compl_of_disjoint G (hWne a) (hP.nonempty j)
        ((hP.disjoint hja).mono_left (hWP a))]
    have hsum_G_le : ∑ j ∈ I'_good, (G.edgeDensity (W a) (P j) : ℝ) ≤ (m : ℝ) / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_RegG
        fun j _ _ ↦ by exact_mod_cast G.edgeDensity_nonneg (W a) (P j)).trans
        (hlow_sum a ha).le
    calc (1 / 2) * (1 - 4 * s) * (m : ℝ)
        ≤ (#I'_good : ℝ) - (m : ℝ) / 2 := by linarith
      _ ≤ (#I'_good : ℝ) - ∑ j ∈ I'_good, (G.edgeDensity (W a) (P j) : ℝ) := by linarith
      _ = ∑ j ∈ I'_good, (Gᶜ.edgeDensity (W a) (P j) : ℝ) := by
          rw [Finset.sum_congr rfl hd_compl_eq, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ I', (Gᶜ.edgeDensity (W a) (P j) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_I'
            fun j _ _ ↦ by exact_mod_cast Gᶜ.edgeDensity_nonneg (W a) (P j)
  let F : Fin m → ℝ := fun j ↦
    if j ∈ I' then ∑ a ∈ Cr, (Gᶜ.edgeDensity (W a) (P j) : ℝ) else 0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hF_mean : (1 / 2) * (1 - 4 * s) * (t : ℝ) ≤ (∑ j : Fin m, F j) / (m : ℝ) := by
    have hF_sum : ∑ j : Fin m, F j = ∑ a ∈ Cr, ∑ j ∈ I', (Gᶜ.edgeDensity (W a) (P j) : ℝ) := by
      simp only [F, ← Finset.sum_filter, Finset.filter_univ_mem]
      exact Finset.sum_comm
    have hsum_ge : (t : ℝ) * ((1 / 2) * (1 - 4 * s) * (m : ℝ)) ≤ ∑ j : Fin m, F j := by
      rw [hF_sum]
      calc (t : ℝ) * ((1 / 2) * (1 - 4 * s) * (m : ℝ))
          = ∑ _a ∈ Cr, ((1 / 2) * (1 - 4 * s) * (m : ℝ)) := by simp [hCr_card, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Cr, ∑ j ∈ I', (Gᶜ.edgeDensity (W a) (P j) : ℝ) := Finset.sum_le_sum ha_compl_sum
    rw [le_div_iff₀ hm_pos]
    linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hξ0 : 0 < ξ := by rw [hξ_def]; positivity
  have hξ1 : ξ < 1 := by rw [hξ_def]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have ht_cond : ((1 + ξ) * (k : ℝ)) / (ξ - 4 * s) ≤ (t : ℝ) := by
    calc ((1 + ξ) * (k : ℝ)) / (ξ - 4 * s)
        ≤ ((1 + ξ) * (k : ℝ)) / (ξ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ ≤ (⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (t : ℝ) := by exact_mod_cast (show ⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ ≤ t by omega)
  have hlovasz_lb := two_inv_pow_mul_one_sub_mul_choose_le_lovaszChoose
    (by omega : 1 ≤ k) hξ0 hξ1 hs0.le (by linarith) ht_cond
  have hjensen := lovaszChoose_mean_le_mean
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) F k
  rw [card_univ, Fintype.card_fin] at hjensen
  have hF_lovasz_sum : ∑ j : Fin m, lovaszChoose (F j) k =
      ∑ j ∈ I', lovaszChoose (∑ a ∈ Cr, (Gᶜ.edgeDensity (W a) (P j) : ℝ)) k := by
    have h0 : lovaszChoose 0 k = 0 :=
      lovaszChoose_eq_zero_of_lt (by omega)
        (by exact_mod_cast (show 0 < k - 1 by omega))
    have hite : ∀ j : Fin m, lovaszChoose (F j) k =
        if j ∈ I' then lovaszChoose (∑ a ∈ Cr, (Gᶜ.edgeDensity (W a) (P j) : ℝ)) k else 0 :=
      fun j ↦ by dsimp [F]; split_ifs <;> simp [h0]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem]
  have hkt : k ≤ #Cr := by omega
  have hdegprod_sum :
      (t.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (m : ℝ)) ≤
        ∑ A ∈ Cr.powersetCard k, ∑ j ∈ I', ∏ a ∈ A, (Gᶜ.edgeDensity (W a) (P j) : ℝ) := by
    calc (t.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (m : ℝ))
        = (m : ℝ) * ((2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (t.choose k : ℝ)) := by ring
      _ ≤ (m : ℝ) * lovaszChoose ((∑ j : Fin m, F j) / (m : ℝ)) k :=
          mul_le_mul_of_nonneg_left
            (hlovasz_lb.trans (monotone_lovaszChoose k hF_mean)) hm_pos.le
      _ ≤ ∑ j ∈ I', lovaszChoose (∑ a ∈ Cr, (Gᶜ.edgeDensity (W a) (P j) : ℝ)) k :=
          hjensen.trans_eq hF_lovasz_sum
      _ ≤ ∑ j ∈ I', ∑ A ∈ Cr.powersetCard k, ∏ a ∈ A, (Gᶜ.edgeDensity (W a) (P j) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ lovaszChoose_sum_finset_le_sum_powersetCard_prod hkt
            (fun a _ ↦ by exact_mod_cast Gᶜ.edgeDensity_nonneg (W a) (P j))
            (fun a _ ↦ by exact_mod_cast Gᶜ.edgeDensity_le_one (W a) (P j))
      _ = ∑ A ∈ Cr.powersetCard k, ∑ j ∈ I', ∏ a ∈ A, (Gᶜ.edgeDensity (W a) (P j) : ℝ) :=
          Finset.sum_comm
  have hpow_card : #(Cr.powersetCard k) = t.choose k := by
    rw [Finset.card_powersetCard, hCr_card]
  have hpow_ne : (Cr.powersetCard k).Nonempty :=
    Finset.card_pos.mp (by rw [hpow_card]; exact Nat.choose_pos (by omega))
  exact exists_mem_of_card_mul_le_sum hpow_ne (by rwa [hpow_card])

private lemma case2b_blue_clique_low_red_sum (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ξ : ℝ} (hξ_def : ξ = γ / (4 * (k : ℝ)))
    (hδ0 : 0 < δ) (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hs0 : 0 < s) (hs_ξ : s ≤ ξ / 8) (hs_δ : s ≤ δ / 2) (hη_le_δ : s ^ 2 ≤ δ / 2)
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (ht_ge : ⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ + k + 1 ≤ t)
    (hm_s : 2 ≤ s * (m : ℝ))
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWP : ∀ i, W i ⊆ P i) (hWne : ∀ i, (W i).Nonempty)
    (hI'_card : (1 - s / 2) * (m : ℝ) ≤ (#(goodVertices G s P W) : ℝ))
    {Cr : Finset (Fin m)} (hCr_card : #Cr = t) (hCr_sub : Cr ⊆ goodVertices G s P W)
    (hCr_blue : (reducedBlue G (s ^ 2) δ P W).IsClique (Cr : Set (Fin m)))
    (hlow_sum : ∀ a ∈ Cr,
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)),
        (G.edgeDensity (W a) (P j) : ℝ)) < (m : ℝ) / 2) :
    ∃ S : Finset V, Gᶜ.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset Gᶜ S) : ℝ) := by
  let I' := goodVertices G s P W
  have hη0 : 0 < s ^ 2 := sq_pos_of_pos hs0
  obtain ⟨A, hA_mem, hA_sum⟩ := exists_powersetCard_compl_prod_ge G hk hm hγ0 hγ1 hξ_def hs0 hs_ξ
    ht_ge hm_s hP hWP hWne hI'_card hCr_card hCr_sub hlow_sum
  obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA_mem
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
  let U : Fin k → Finset V := fun i ↦ W (eA i).1
  have hU_pair : ∀ i i' : Fin k, i < i' →
      IsEpsRegular Gᶜ (s ^ 2) (U i) (U i') ∧ δ / 2 ≤ (Gᶜ.edgeDensity (U i) (U i') : ℝ) := by
    intro i i' hii'
    have hne : (eA i).1 ≠ (eA i').1 := Subtype.coe_injective.ne (eA.injective.ne hii'.ne)
    obtain ⟨hreg, hd⟩ := good_blue_edge_transfer hη0 hP hWP hWne
      (hCr_blue (hA_sub (eA i).2) (hA_sub (eA i').2) hne)
    exact ⟨hreg, by linarith⟩
  let B : Finset (Fin m) := I'.filter fun j ↦ ∀ i : Fin k, IsEpsRegular Gᶜ (s ^ 2) (U i) (P j)
  refine exists_spine_of_partite_sum Gᶜ hk hm hγ0 hγ1 hδ0 hmN hP hη_count U
    (fun i i' hii' ↦ (hU_pair i i' hii').1) (fun i i' hii' ↦ (hU_pair i i' hii').2) B
    (fun i b hb ↦ (Finset.mem_filter.mp hb).2 i) ?_
  have hprod_A_eq : ∀ j : Fin m,
      ∏ a ∈ A, (Gᶜ.edgeDensity (W a) (P j) : ℝ) =
        ∏ i : Fin k, (Gᶜ.edgeDensity (U i) (P j) : ℝ) := fun j ↦ by
    dsimp only [U]
    rw [← Finset.prod_coe_sort A, ← eA.prod_comp]
  let BadJ := I'.filter fun j ↦ ¬ ∀ i : Fin k, IsEpsRegular Gᶜ (s ^ 2) (U i) (P j)
  have hBadJ_sub : BadJ ⊆ Finset.univ.biUnion fun i : Fin k ↦
      insert (eA i).1 (badNbrs G (s ^ 2) P W (eA i).1) := by
    intro j hj
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hj
    push Not at hnot
    obtain ⟨i, hnot_reg⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    by_cases hjeq : j = (eA i).1
    · exact mem_insert.mpr (Or.inl hjeq)
    · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hjeq, fun hsym ↦ hnot_reg ?_⟩))
      exact ((isGoodRegSubpair_iff.mp hsym.1).2.1).compl hη0
        ((hP.disjoint (Ne.symm hjeq)).mono_left (hWP (eA i).1))
  have hBadJ_card : (#BadJ : ℝ) ≤ 2 * (k : ℝ) * s * (m : ℝ) := by
    have hnat : #BadJ ≤ ∑ i : Fin k, (#(badNbrs G (s ^ 2) P W (eA i).1) + 1) :=
      (Finset.card_le_card hBadJ_sub).trans <| Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun i _ ↦ card_insert_le _ _
    have hreal : (#BadJ : ℝ) ≤ ∑ i : Fin k, ((#(badNbrs G (s ^ 2) P W (eA i).1) : ℝ) + 1) := by
      exact_mod_cast hnat
    have hi_le : ∀ i : Fin k,
        ((#(badNbrs G (s ^ 2) P W (eA i).1) : ℝ) + 1) ≤ 2 * s * (m : ℝ) := fun i ↦ by
      linarith [(Finset.mem_filter.mp (hCr_sub (hA_sub (eA i).2))).2]
    calc (#BadJ : ℝ)
        ≤ ∑ _i : Fin k, (2 * s * (m : ℝ)) := hreal.trans (Finset.sum_le_sum fun i _ ↦ hi_le i)
      _ = 2 * (k : ℝ) * s * (m : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hB_sum_ge :
      (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) * (m : ℝ) - 2 * (k : ℝ) * s * (m : ℝ) ≤
        ∑ b ∈ B, ∏ i : Fin k, (Gᶜ.edgeDensity (U i) (P b) : ℝ) := by
    have hfilt := sum_filter_ge_sub_card_not I'
      (fun j ↦ ∀ i : Fin k, IsEpsRegular Gᶜ (s ^ 2) (U i) (P j))
      (f := fun j ↦ ∏ i : Fin k, (Gᶜ.edgeDensity (U i) (P j) : ℝ))
      (fun j _ ↦ Finset.prod_le_one₀
        (fun i _ ↦ by exact_mod_cast Gᶜ.edgeDensity_nonneg (U i) (P j))
        (fun i _ ↦ by exact_mod_cast Gᶜ.edgeDensity_le_one (U i) (P j)))
    simp_rw [hprod_A_eq] at hA_sum
    dsimp only [B, BadJ] at hfilt ⊢
    linarith
  have hB_le_m : (#B : ℝ) ≤ (m : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ B)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkξ : (k : ℝ) * ξ = γ / 4 := by rw [hξ_def]; field_simp [hk_pos.ne']
  have h2ks_le : 2 * (k : ℝ) * s ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
    calc 2 * (k : ℝ) * s ≤ (k : ℝ) * δ := by nlinarith
      _ ≤ (k : ℝ) * (γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ_le_γ hk_pos.le
      _ = (γ / 8) * (2 : ℝ)⁻¹ ^ k := by field_simp [hk_pos.ne']
      _ ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
          linarith [show (0 : ℝ) ≤ γ * (2 : ℝ)⁻¹ ^ k by positivity]
  have hδ_le_γ4 := delta_le_quarter_gamma hk hγ0 hδ_le_γ
  have hcoef : (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k ≤
      (2 : ℝ)⁻¹ ^ k * (1 - (k : ℝ) * ξ) - 2 * (k : ℝ) * s - δ := by
    rw [hkξ]; linarith
  nlinarith

private lemma exists_spine_of_multilinear_sum (H : SimpleGraph V) [DecidableRel H.Adj]
    (hk : 2 ≤ k) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hs0 : 0 < s) (hs_δ : s ≤ δ / 2)
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    {J : Finset (Fin m)} (hJ_card : (1 - s) * (m : ℝ) ≤ (#J : ℝ))
    (D : Fin k → Finset (Fin m))
    (hD_card : ∀ i : Fin k, #(D i) = t)
    (hD_good : ∀ i : Fin k, D i ⊆ goodVertices G s P W)
    (hD_pair : ∀ i i' : Fin k, i < i' → ∀ u ∈ D i, ∀ v ∈ D i',
      IsEpsRegular H (s ^ 2) (W u) (W v) ∧ δ / 2 ≤ (H.edgeDensity (W u) (W v) : ℝ))
    (hD_reg_J : ∀ i : Fin k, ∀ u ∈ D i, ∀ j ∈ J,
      j ∉ badNbrs G (s ^ 2) P W u → IsEpsRegular H (s ^ 2) (W u) (P j))
    (hsum : ((t : ℝ) / 2) ^ k * (#J : ℝ) ≤
      ∑ j ∈ J, ∏ i : Fin k, ∑ w ∈ D i, (H.edgeDensity (W w) (P j) : ℝ)) :
    ∃ S : Finset V, H.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset H S) : ℝ) := by
  have hpi_card : #(Fintype.piFinset D) = t ^ k := by
    rw [Fintype.card_piFinset]; simp only [prod_const, card_univ, Fintype.card_fin, hD_card]
  have hpi_ne : (Fintype.piFinset D).Nonempty :=
    Finset.card_pos.mp (by rw [hpi_card]; exact pow_pos ht k)
  have hmult :
      (#(Fintype.piFinset D) : ℝ) * ((2 : ℝ)⁻¹ ^ k * (#J : ℝ)) ≤
        ∑ d ∈ Fintype.piFinset D, ∑ j ∈ J, ∏ i : Fin k, (H.edgeDensity (W (d i)) (P j) : ℝ) := by
    have hlhs : (#(Fintype.piFinset D) : ℝ) * ((2 : ℝ)⁻¹ ^ k * (#J : ℝ)) =
        ((t : ℝ) / 2) ^ k * (#J : ℝ) := by
      rw [hpi_card, Nat.cast_pow, div_eq_mul_inv, mul_pow]; ring
    rw [hlhs]
    refine hsum.trans (le_of_eq ?_)
    calc (∑ j ∈ J, ∏ i : Fin k, ∑ w ∈ D i, (H.edgeDensity (W w) (P j) : ℝ))
        = ∑ j ∈ J, ∑ d ∈ Fintype.piFinset D, ∏ i : Fin k, (H.edgeDensity (W (d i)) (P j) : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.prod_univ_sum D
            (fun _ w ↦ (H.edgeDensity (W w) (P j) : ℝ))
      _ = ∑ d ∈ Fintype.piFinset D, ∑ j ∈ J, ∏ i : Fin k, (H.edgeDensity (W (d i)) (P j) : ℝ) :=
          Finset.sum_comm
  obtain ⟨d, hd_mem, hd_sum⟩ := exists_mem_of_card_mul_le_sum hpi_ne hmult
  have hd_in : ∀ i : Fin k, d i ∈ D i := Fintype.mem_piFinset.mp hd_mem
  let U : Fin k → Finset V := fun i ↦ W (d i)
  let B : Finset (Fin m) := J.filter fun j ↦ ∀ i : Fin k, IsEpsRegular H (s ^ 2) (U i) (P j)
  refine exists_spine_of_partite_sum H hk hm hγ0 hγ1 hδ0 hmN hP hη_count U
    (fun i i' hii' ↦ (hD_pair i i' hii' (d i) (hd_in i) (d i') (hd_in i')).1)
    (fun i i' hii' ↦ (hD_pair i i' hii' (d i) (hd_in i) (d i') (hd_in i')).2)
    B (fun i b hb ↦ (Finset.mem_filter.mp hb).2 i) ?_
  let BadJ := J.filter fun j ↦ ¬ ∀ i : Fin k, IsEpsRegular H (s ^ 2) (U i) (P j)
  have hBadJ_sub : BadJ ⊆ Finset.univ.biUnion fun i : Fin k ↦ badNbrs G (s ^ 2) P W (d i) := by
    intro j hj
    obtain ⟨hjJ, hnot⟩ := Finset.mem_filter.mp hj
    push Not at hnot
    obtain ⟨i, hnot_reg⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    by_contra hnb
    exact hnot_reg (hD_reg_J i (d i) (hd_in i) j hjJ hnb)
  have hBadJ_card : (#BadJ : ℝ) ≤ (k : ℝ) * s * (m : ℝ) := by
    have hnat : #BadJ ≤ ∑ i : Fin k, #(badNbrs G (s ^ 2) P W (d i)) :=
      (Finset.card_le_card hBadJ_sub).trans Finset.card_biUnion_le
    have hreal : (#BadJ : ℝ) ≤ ∑ i : Fin k, (#(badNbrs G (s ^ 2) P W (d i)) : ℝ) := by
      exact_mod_cast hnat
    calc (#BadJ : ℝ)
        ≤ ∑ _i : Fin k, (s * (m : ℝ)) := hreal.trans <| Finset.sum_le_sum fun i _ ↦
            (Finset.mem_filter.mp (hD_good i (hd_in i))).2
      _ = (k : ℝ) * s * (m : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hB_sum_ge :
      (2 : ℝ)⁻¹ ^ k * (1 - s) * (m : ℝ) - (k : ℝ) * s * (m : ℝ) ≤
        ∑ b ∈ B, ∏ i : Fin k, (H.edgeDensity (U i) (P b) : ℝ) := by
    have hfilt := sum_filter_ge_sub_card_not J
      (fun j ↦ ∀ i : Fin k, IsEpsRegular H (s ^ 2) (U i) (P j))
      (f := fun j ↦ ∏ i : Fin k, (H.edgeDensity (U i) (P j) : ℝ))
      (fun j _ ↦ Finset.prod_le_one₀
        (fun i _ ↦ by exact_mod_cast H.edgeDensity_nonneg (U i) (P j))
        (fun i _ ↦ by exact_mod_cast H.edgeDensity_le_one (U i) (P j)))
    have hJ_mul : (2 : ℝ)⁻¹ ^ k * (1 - s) * (m : ℝ) ≤ (2 : ℝ)⁻¹ ^ k * (#J : ℝ) :=
      (by ring : (2 : ℝ)⁻¹ ^ k * (1 - s) * (m : ℝ) =
        (2 : ℝ)⁻¹ ^ k * ((1 - s) * (m : ℝ))).le.trans
        (mul_le_mul_of_nonneg_left hJ_card (by positivity))
    dsimp only [B, BadJ] at hfilt ⊢
    linarith
  have hB_le_m : (#B : ℝ) ≤ (m : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ B)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2pow_le1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hs_loss : (2 : ℝ)⁻¹ ^ k * s + (k : ℝ) * s ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
    calc (2 : ℝ)⁻¹ ^ k * s + (k : ℝ) * s
        ≤ 2 * (k : ℝ) * s := by nlinarith
      _ ≤ (k : ℝ) * δ := by nlinarith
      _ ≤ (k : ℝ) * (γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ_le_γ hk_pos.le
      _ = (γ / 8) * (2 : ℝ)⁻¹ ^ k := by field_simp [hk_pos.ne']
      _ ≤ (γ / 4) * (2 : ℝ)⁻¹ ^ k := by
          linarith [show (0 : ℝ) ≤ γ * (2 : ℝ)⁻¹ ^ k by positivity]
  have hδ_le_γ4 := delta_le_quarter_gamma hk hγ0 hδ_le_γ
  have hcoef : (1 - 3 * γ / 4) * (2 : ℝ)⁻¹ ^ k ≤
      (2 : ℝ)⁻¹ ^ k * (1 - s) - (k : ℝ) * s - δ := by linarith
  nlinarith

private lemma case3_all_red_cliques (hk : 2 ≤ k) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hs0 : 0 < s) (hs_δ : s ≤ δ / 2) (hη_le_δ : s ^ 2 ≤ δ / 2)
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (hm_kt : ((k * t : ℕ) : ℝ) ≤ (s / 2) * (m : ℝ))
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWP : ∀ i, W i ⊆ P i) (hWne : ∀ i, (W i).Nonempty)
    (hWregG : ∀ i, IsEpsRegularSet G (s ^ 2) (W i))
    (hI'_card : (1 - s / 2) * (m : ℝ) ≤ (#(goodVertices G s P W) : ℝ))
    {S_red : Finset (Fin m)} (hS_sub : S_red ⊆ goodVertices G s P W)
    (hS_dense : ∀ a ∈ S_red, (3 / 8 : ℝ) ≤ (G.edgeDensity (W a) (W a) : ℝ))
    {C : Fin k → Finset (Fin m)}
    (hC : IsBlueBlowUpMonoParts (reducedRed G (s ^ 2) δ P W) (reducedBlue G (s ^ 2) δ P W) k t C)
    (hC_sub : ∀ r : Fin k, C r ⊆ S_red)
    (hC_red : ∀ r : Fin k, (reducedRed G (s ^ 2) δ P W).IsClique (C r : Set (Fin m))) :
    (∃ S : Finset V, G.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ)) ∨
    (∃ S : Finset V, Gᶜ.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset Gᶜ S) : ℝ)) := by
  have hη0 : 0 < s ^ 2 := sq_pos_of_pos hs0
  obtain ⟨hC_card, _, hC_cross, _⟩ := isBlueBlowUpMonoParts_iff.mp hC
  let I' := goodVertices G s P W
  let U_C := Finset.univ.biUnion C
  let J := I' \ U_C
  have hJ_card : (1 - s) * (m : ℝ) ≤ (#J : ℝ) := by
    have hnat : #I' ≤ #J + #U_C := by simpa [J] using le_card_sdiff U_C I'
    have hreal : (#I' : ℝ) ≤ (#J : ℝ) + ((k * t : ℕ) : ℝ) := by
      rw [← hC.card_biUnion]; exact_mod_cast hnat
    linarith
  let e : Fin m → Fin k → ℝ := fun j r ↦ ∑ w ∈ C r, (Gᶜ.edgeDensity (W w) (P j) : ℝ)
  have he_bounds : ∀ j ∈ J, ∀ r : Fin k, 0 ≤ e j r ∧ e j r ≤ (t : ℝ) := fun j _ r ↦
    ⟨Finset.sum_nonneg fun w _ ↦ by exact_mod_cast Gᶜ.edgeDensity_nonneg (W w) (P j),
      (Finset.sum_le_sum fun w _ ↦
        (by exact_mod_cast Gᶜ.edgeDensity_le_one (W w) (P j) : _ ≤ (1 : ℝ))).trans_eq
        (by simp [hC_card r])⟩
  have he_sub : ∀ j ∈ J, ∀ r : Fin k,
      (t : ℝ) - e j r = ∑ w ∈ C r, (G.edgeDensity (W w) (P j) : ℝ) := by
    intro j hj r
    have hj_not : j ∉ U_C := (mem_sdiff.mp hj).2
    have hcompl_w : ∀ w ∈ C r,
        1 - (Gᶜ.edgeDensity (W w) (P j) : ℝ) = (G.edgeDensity (W w) (P j) : ℝ) := fun w hw ↦ by
      have hwj : w ≠ j := fun heq ↦ hj_not (heq ▸ mem_biUnion.mpr ⟨r, mem_univ r, hw⟩)
      linarith [edgeDensity_add_compl_of_disjoint G (hWne w) (hP.nonempty j)
        ((hP.disjoint hwj).mono_left (hWP w))]
    have ht_sum : (t : ℝ) = ∑ _w ∈ C r, (1 : ℝ) := by simp [hC_card r]
    dsimp only [e]
    rw [ht_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hcompl_w
  rcases sum_pow_sub_ge_or_sum_prod_ge (by omega : 1 ≤ k) he_bounds with hbranch1 | hbranch2
  · left
    have hswap : (k : ℝ) * (((t : ℝ) / 2) ^ k * (#J : ℝ)) ≤
        ∑ r : Fin k, ∑ j ∈ J, ((t : ℝ) - e j r) ^ k := by rw [← Finset.sum_comm]; linarith
    have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨r, _, hr_sum⟩ := exists_mem_of_card_mul_le_sum hfin_ne
      (by simpa [card_univ, Fintype.card_fin] using hswap)
    have hr_mult : ((t : ℝ) / 2) ^ k * (#J : ℝ) ≤
        ∑ j ∈ J, ∏ _i : Fin k, ∑ w ∈ C r, (G.edgeDensity (W w) (P j) : ℝ) :=
      hr_sum.trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ by
        rw [he_sub j hj r, Finset.prod_const, card_univ, Fintype.card_fin]))
    exact exists_spine_of_multilinear_sum G G hk ht hm hγ0 hγ1 hδ0 hδ_le_γ hs0 hs_δ
      hη_count hmN hP hJ_card (fun _ ↦ C r) (fun _ ↦ hC_card r)
      (fun _ ↦ (hC_sub r).trans hS_sub)
      (fun _ _ _ u hu v hv ↦ by
        by_cases huv : u = v
        · subst huv
          exact ⟨isEpsRegularSet_iff.mp (hWregG u), by linarith [hS_dense u (hC_sub r hu)]⟩
        · obtain ⟨_, hWW, _, hdWW⟩ := good_red_edge_transfer (hC_red r hu hv huv)
          exact ⟨hWW, by linarith⟩)
      (fun _ u hu j hj hnb ↦ by
        have huj : j ≠ u := fun heq ↦ (mem_sdiff.mp hj).2
          (heq ▸ mem_biUnion.mpr ⟨r, mem_univ r, hu⟩)
        have hsym : IsSymGoodPair G (s ^ 2) P W u j := by
          by_contra hns; exact hnb (mem_filter.mpr ⟨mem_univ _, huj, hns⟩)
        exact (isGoodRegSubpair_iff.mp hsym.1).2.1)
      hr_mult
  · right
    exact exists_spine_of_multilinear_sum G Gᶜ hk ht hm hγ0 hγ1 hδ0 hδ_le_γ hs0 hs_δ
      hη_count hmN hP hJ_card C hC_card (fun i ↦ (hC_sub i).trans hS_sub)
      (fun i i' hii' u hu v hv ↦ by
        obtain ⟨hreg, hd⟩ := good_blue_edge_transfer hη0 hP hWP hWne
          (hC_cross i i' hii'.ne u hu v hv)
        exact ⟨hreg, by linarith⟩)
      (fun i u hu j hj hnb ↦ by
        have huj : j ≠ u := fun heq ↦ (mem_sdiff.mp hj).2
          (heq ▸ mem_biUnion.mpr ⟨i, mem_univ i, hu⟩)
        have hsym : IsSymGoodPair G (s ^ 2) P W u j := by
          by_contra hns; exact hnb (mem_filter.mpr ⟨mem_univ _, huj, hns⟩)
        exact ((isGoodRegSubpair_iff.mp hsym.1).2.1).compl hη0
          ((hP.disjoint (Ne.symm huj)).mono_left (hWP u)))
      hbranch2

private lemma exists_cliqueExt_of_half_dense_parts (hk : 2 ≤ k)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ξ : ℝ} (hξ_def : ξ = γ / (4 * (k : ℝ)))
    (hδ0 : 0 < δ) (hδ_le8 : δ ≤ 1 / 8) (hδ_le_γ : δ ≤ γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
    (hs0 : 0 < s) (hs16 : s ≤ 1 / 16) (hs_ξ : s ≤ ξ / 8) (hs_δ : s ≤ δ / 2)
    (hs_ES : s ≤ (3 / 16) * esEps k hk t)
    (hs_β : s ≤ ((1 / ((k : ℝ) - 1) - (2 : ℝ)⁻¹ ^ (k - 1)) / 2) / 10)
    (hη_le_δ : s ^ 2 ≤ δ / 2)
    (hη_count : s ^ 2 ≤ countingEta.{u} (δ / 2) (half_pos hδ0) k hk)
    (ht_ge : ⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ + k + 1 ≤ t)
    (hm16 : 16 ≤ m) (hm_ES : 3 * esThreshold k hk t + 10 ≤ m) (hm_s : 2 ≤ s * (m : ℝ))
    (hm_kt : ((k * t : ℕ) : ℝ) ≤ (s / 2) * (m : ℝ))
    (hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ))
    (hP : IsIndexedEquipartition P)
    (hWP : ∀ i, W i ⊆ P i) (hWne : ∀ i, (W i).Nonempty)
    (hWregG : ∀ i, IsEpsRegularSet G (s ^ 2) (W i))
    (hbad_sym : ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
      ¬ IsSymGoodPair G (s ^ 2) P W ij.1 ij.2).card : ℝ) ≤ (s ^ 2 / 2) * (m : ℝ) ^ 2)
    (hmaj : (m : ℝ) / 2 ≤
      (#(Finset.univ.filter fun i : Fin m ↦ (3 / 8 : ℝ) ≤ (G.edgeDensity (W i) (W i) : ℝ)) : ℝ)) :
    (∃ S : Finset V, G.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ)) ∨
    (∃ S : Finset V, Gᶜ.IsNClique k S ∧
      (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset Gᶜ S) : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have ht1 : 1 ≤ t := by omega
  let I' := goodVertices G s P W
  have hI'_card : (1 - s / 2) * (m : ℝ) ≤ (#I' : ℝ) := card_goodVertices_ge G hs0 hm1 hbad_sym
  let RedAll := Finset.univ.filter fun i : Fin m ↦ (3 / 8 : ℝ) ≤ (G.edgeDensity (W i) (W i) : ℝ)
  let S_red := I'.filter fun i : Fin m ↦ (3 / 8 : ℝ) ≤ (G.edgeDensity (W i) (W i) : ℝ)
  have hS_sub : S_red ⊆ I' := filter_subset _ I'
  have hS_dense : ∀ a ∈ S_red, (3 / 8 : ℝ) ≤ (G.edgeDensity (W a) (W a) : ℝ) :=
    fun _ ha ↦ (mem_filter.mp ha).2
  have hS_card : (1 / 2 - s) * (m : ℝ) ≤ (#S_red : ℝ) := by
    have hsub : RedAll ⊆ S_red ∪ (Finset.univ \ I') := fun i hi ↦ by
      by_cases hiI : i ∈ I'
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hiI, (mem_filter.mp hi).2⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ i, hiI⟩))
    have hnat : #RedAll ≤ #S_red + (m - #I') := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [card_sdiff_of_subset (subset_univ I'), card_univ, Fintype.card_fin] at h1
      exact h1
    have hI'_le_m : #I' ≤ m := by simpa using Finset.card_le_univ I'
    have hreal : (#RedAll : ℝ) ≤ (#S_red : ℝ) + ((m : ℝ) - (#I' : ℝ)) := by
      have hc : (#RedAll : ℝ) ≤ (#S_red : ℝ) + ((m - #I' : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hI'_le_m] at hc
    linarith
  by_cases hcase1 : ∃ a ∈ S_red,
      ⌈(2 : ℝ)⁻¹ ^ k * (m : ℝ)⌉₊ ≤ #((reducedRed G (s ^ 2) δ P W).neighborFinset a ∩ I')
  · obtain ⟨a, haS, hdeg⟩ := hcase1
    exact Or.inl (case1_high_red_degree G hk hm1 hγ0 hγ1 hδ0 hδ_le8 hδ_le_γ hη_le_δ
      hη_count hmN hP hWregG (hS_dense a haS) hdeg)
  · push Not at hcase1
    obtain ⟨C, hC, hC_sub⟩ := exists_blowup_of_low_red_degree G hk hs16 hs_ES hs_β
      hm16 hm_ES hm_s hS_sub hS_card hcase1
    by_cases hcase2 : ∃ r : Fin k, (reducedBlue G (s ^ 2) δ P W).IsClique (C r : Set (Fin m))
    · obtain ⟨r, hr_blue⟩ := hcase2
      by_cases hcase2a : ∃ a ∈ C r, (m : ℝ) / 2 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ IsEpsRegular G (s ^ 2) (W a) (P j)),
            (G.edgeDensity (W a) (P j) : ℝ)
      · obtain ⟨a, haCr, hsum_ge⟩ := hcase2a
        exact Or.inl (case2a_blue_clique_high_red_sum G hk hm1 hγ0 hγ1 hδ0 hδ_le8 hδ_le_γ
          hη_count hmN hP hWregG (hS_dense a (hC_sub r haCr)) hsum_ge)
      · push Not at hcase2a
        obtain ⟨hC_card, _, _, _⟩ := isBlueBlowUpMonoParts_iff.mp hC
        exact Or.inr (case2b_blue_clique_low_red_sum G hk hm1 hγ0 hγ1 hξ_def hδ0 hδ_le_γ
          hs0 hs_ξ hs_δ hη_le_δ hη_count ht_ge hm_s hmN hP hWP hWne hI'_card
          (hC_card r) ((hC_sub r).trans hS_sub) hr_blue hcase2a)
    · push Not at hcase2
      have hC_red : ∀ r : Fin k, (reducedRed G (s ^ 2) δ P W).IsClique (C r : Set (Fin m)) :=
        fun r ↦ ((isBlueBlowUpMonoParts_iff.mp hC).2.2.2 r).resolve_right (hcase2 r)
      exact case3_all_red_cliques G hk ht1 hm1 hγ0 hγ1 hδ0 hδ_le8 hδ_le_γ hs0 hs_δ hη_le_δ
        hη_count hm_kt hmN hP hWP hWne hWregG hI'_card hS_sub hS_dense hC hC_sub hC_red

end FiveCasesCont

/-! ### 4. Main Section 3 Theorems -/

section MainTheorems

private lemma card_offDiag_not_symGood_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {η : ℝ} (hη0 : 0 < η) {m : ℕ} {P W : Fin m → Finset V}
    (hbad4 : ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
      ¬ IsGoodRegSubpair G (η / 4) P W ij.1 ij.2).card : ℝ) ≤ (η / 4) * (m : ℝ) ^ 2) :
    ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
      ¬ IsSymGoodPair G η P W ij.1 ij.2).card : ℝ) ≤ (η / 2) * (m : ℝ) ^ 2 := by
  let BadDir := Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
    ¬ IsGoodRegSubpair G η P W ij.1 ij.2
  have hBadDir_le : (#BadDir : ℝ) ≤ (η / 4) * (m : ℝ) ^ 2 := by
    have hsub : BadDir ⊆ Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
        ¬ IsGoodRegSubpair G (η / 4) P W ij.1 ij.2 := fun ij hij ↦ by
      obtain ⟨hoff, hng⟩ := mem_filter.mp hij
      exact mem_filter.mpr ⟨hoff, fun hg4 ↦ hng (hg4.mono (by linarith))⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hbad4
  let BadSym := Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
    ¬ IsSymGoodPair G η P W ij.1 ij.2
  let swapEmb : (Fin m × Fin m) ↪ (Fin m × Fin m) := (Equiv.prodComm (Fin m) (Fin m)).toEmbedding
  have hsub : BadSym ⊆ BadDir ∪ BadDir.map swapEmb := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hoff, hns⟩ := mem_filter.mp hij
    have hne : i ≠ j := (mem_offDiag.mp hoff).2.2
    rw [IsSymGoodPair, not_and_or] at hns
    rcases hns with h1 | h2
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hoff, h1⟩))
    · refine mem_union.mpr (Or.inr (mem_map.mpr ⟨(j, i), ?_, rfl⟩))
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ j, mem_univ i, hne.symm⟩, h2⟩
  have hnat : #BadSym ≤ 2 * #BadDir := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_map] at h1
    omega
  have hreal : (#BadSym : ℝ) ≤ 2 * (#BadDir : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Monochromatic $K_k$-extension theorem (local Ramsey multiplicity bound) for $k \ge 2$.**
For every natural number $k \ge 2$ and every $0 < \gamma < 1$, there exists $N_0 \in \mathbb{N}$
such that for every finite graph $G$ on $N \ge N_0$ vertices, either $G$ or its complement $G^c$
contains a $k$-clique with at least $(1 - \gamma) 2^{-k} N$ common neighbors in the same graph. -/
theorem exists_card_mono_cliqueExtFinset_ge_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (∃ S : Finset V, G.IsNClique k S ∧
        (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset G S) : ℝ)) ∨
      (∃ S : Finset V, Gᶜ.IsNClique k S ∧
        (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤ (#(cliqueExtFinset Gᶜ S) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let ξ : ℝ := γ / (4 * (k : ℝ))
  have hξ0 : 0 < ξ := by positivity
  let t : ℕ := ⌈((1 + ξ) * (k : ℝ)) / (ξ / 2)⌉₊ + k + 1
  let β : ℝ := (1 / ((k : ℝ) - 1) - (2 : ℝ)⁻¹ ^ (k - 1)) / 2
  have hβ0 : 0 < β := turan_gap_pos_of_two_le hk
  have hε_ES0 : 0 < esEps k hk t := esEps_pos hk t
  let δ : ℝ := min (1 / 8) (γ * (2 : ℝ)⁻¹ ^ k / (8 * (k : ℝ)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  let η_count : ℝ := countingEta.{u} (δ / 2) (half_pos hδ0) k hk
  have hη_count0 : 0 < η_count := countingEta_pos (half_pos hδ0) hk
  let s : ℝ := min (min (1 / 16) (ξ / 8))
    (min (min (δ / 2) η_count) (min ((3 / 16) * esEps k hk t) (β / 10)))
  have hs0 : 0 < s :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) hη_count0) (lt_min (by positivity) (by positivity)))
  have hs16 : s ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hs_ξ : s ≤ ξ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hs_δ : s ≤ δ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs_count : s ≤ η_count :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs_ES : s ≤ (3 / 16) * esEps k hk t :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_β : s ≤ β / 10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let η : ℝ := s ^ 2
  have hη0 : 0 < η := sq_pos_of_pos hs0
  have hη_le_s : η ≤ s := by dsimp [η]; nlinarith
  let m₀ : ℕ := max (max 16 (3 * esThreshold k hk t + 10))
    (max (⌈2 / s⌉₊ + 1) (⌈2 * ((k * t : ℕ) : ℝ) / s⌉₊ + 1))
  obtain ⟨M, δ_W, hδ_W0, hRegLem⟩ := exists_equipartition_regular_subsets_card_ge.{u}
    (show 0 < η / 4 by positivity) (show η / 4 < 1 by linarith) m₀
  let M' : ℕ := max M 1
  have hM'_pos : 0 < M' := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let K_W : ℕ := ⌈max 4 (2 / η ^ 2) / δ_W⌉₊
  let N₀ : ℕ := max m₀ (max ⌈(4 * (M' : ℝ)) / γ⌉₊ (K_W * M'))
  refine ⟨N₀, fun {V} _ _ G _ hN₀ ↦ ?_⟩
  obtain ⟨m, P, W, hm₀m, hmM, hP, hWP, hWcard, hWreg4, hbad4⟩ :=
    hRegLem G ((le_max_left _ _).trans hN₀)
  have hm16 : 16 ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm₀m
  have hm_ES : 3 * esThreshold k hk t + 10 ≤ m :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hm₀m
  have hm_s : 2 ≤ s * (m : ℝ) := by
    have h1 : 2 / s ≤ (⌈2 / s⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / s⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hm₀m)
    exact ((div_le_iff₀ hs0).mp (h1.trans h2)).trans_eq (mul_comm _ _)
  have hm_kt : ((k * t : ℕ) : ℝ) ≤ (s / 2) * (m : ℝ) := by
    have h1 : 2 * ((k * t : ℕ) : ℝ) / s ≤ (⌈2 * ((k * t : ℕ) : ℝ) / s⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * ((k * t : ℕ) : ℝ) / s⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hm₀m)
    linarith [(div_le_iff₀ hs0).mp (h1.trans h2)]
  have hmM' : m ≤ M' := hmM.trans (le_max_left _ _)
  have hmN : (m : ℝ) ≤ (γ / 4) * (Fintype.card V : ℝ) := by
    have hreal : (4 * (M' : ℝ)) / γ ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN₀))
    have hm_le : (m : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hmM'
    linarith [(div_le_iff₀ hγ0).mp hreal]
  have hW_big : ∀ i : Fin m, max 4 (2 / η ^ 2) ≤ (#(W i) : ℝ) := fun i ↦ by
    have hKW_le : K_W ≤ Fintype.card V / M' :=
      (Nat.le_div_iff_mul_le hM'_pos).mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hN₀))
    have hPi_ge : (K_W : ℝ) ≤ (#(P i) : ℝ) := by
      exact_mod_cast (hKW_le.trans (Nat.div_le_div_left hmM' (by omega))).trans (hP.div_le_card i)
    exact ((div_le_iff₀ hδ_W0).mp ((Nat.le_ceil _).trans hPi_ge)).trans
      ((mul_comm _ _).trans_le (hWcard i))
  have hW4 : ∀ i : Fin m, (4 : ℝ) ≤ (#(W i) : ℝ) := fun i ↦ (le_max_left _ _).trans (hW_big i)
  have hWne : ∀ i : Fin m, (W i).Nonempty := fun i ↦
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) (hW4 i)))
  have hWregG : ∀ i : Fin m, IsEpsRegularSet G η (W i) := fun i ↦ (hWreg4 i).mono (by linarith)
  have hWregGc : ∀ i : Fin m, IsEpsRegularSet Gᶜ η (W i) := fun i ↦
    ((hWreg4 i).mono (by linarith : η / 4 ≤ η / 2)).compl_of_card_ge hη0
      ((le_max_right _ _).trans (hW_big i))
  have hBadSym_le := card_offDiag_not_symGood_le G hη0 hbad4
  let RedAll := Finset.univ.filter fun i : Fin m ↦ (3 / 8 : ℝ) ≤ (G.edgeDensity (W i) (W i) : ℝ)
  let BlueAll := Finset.univ.filter fun i : Fin m ↦ (3 / 8 : ℝ) ≤ (Gᶜ.edgeDensity (W i) (W i) : ℝ)
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ RedAll ∪ BlueAll := fun i _ ↦ by
    have hsum_dens := edgeDensity_add_compl_self G (hWne i)
    have hinv_le : 1 / (#(W i) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (hW4 i)
    rcases le_or_gt (3 / 8 : ℝ) (G.edgeDensity (W i) (W i) : ℝ) with hG | hG_lt
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ i, hG⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ i, by linarith⟩))
  have hm_le_sum : (m : ℝ) ≤ (#RedAll : ℝ) + (#BlueAll : ℝ) := by
    exact_mod_cast (show m ≤ #RedAll + #BlueAll by
      simpa using (Finset.card_le_card hcover).trans (Finset.card_union_le RedAll BlueAll))
  rcases le_or_gt ((m : ℝ) / 2) (#RedAll : ℝ) with hmaj_red | hlt_red
  · exact exists_cliqueExt_of_half_dense_parts G hk hγ0 hγ1 rfl hδ0 (min_le_left _ _)
      (min_le_right _ _) hs0 hs16 hs_ξ hs_δ hs_ES hs_β (hη_le_s.trans hs_δ)
      (hη_le_s.trans hs_count) le_rfl hm16 hm_ES hm_s hm_kt hmN hP hWP hWne hWregG
      hBadSym_le hmaj_red
  · have hmaj_blue : (m : ℝ) / 2 ≤ (#BlueAll : ℝ) := by linarith
    have hBadSym_compl :
        ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
          ¬ IsSymGoodPair Gᶜ η P W ij.1 ij.2).card : ℝ) ≤ (η / 2) * (m : ℝ) ^ 2 := by
      have heq : (Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
          ¬ IsSymGoodPair Gᶜ η P W ij.1 ij.2) =
          (Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
            ¬ IsSymGoodPair G η P W ij.1 ij.2) := by
        refine Finset.filter_congr fun ⟨i, j⟩ hij ↦ ?_
        have hne : i ≠ j := (mem_offDiag.mp hij).2.2
        have h1 := isGoodRegSubpair_compl_iff (G := G) hη0 (hWP i) (hWP j) (hWne i) (hWne j)
          (hP.disjoint hne)
        have h2 := isGoodRegSubpair_compl_iff (G := G) hη0 (hWP j) (hWP i) (hWne j) (hWne i)
          (hP.disjoint hne.symm)
        simp only [IsSymGoodPair, h1, h2]
      rwa [heq]
    rcases exists_cliqueExt_of_half_dense_parts Gᶜ hk hγ0 hγ1 rfl hδ0 (min_le_left _ _)
        (min_le_right _ _) hs0 hs16 hs_ξ hs_δ hs_ES hs_β (hη_le_s.trans hs_δ)
        (hη_le_s.trans hs_count) le_rfl hm16 hm_ES hm_s hm_kt hmN hP hWP hWne hWregGc
        hBadSym_compl hmaj_blue with ⟨S, hScl, hSext⟩ | ⟨S, hScl, hSext⟩
    · exact Or.inr ⟨S, hScl, hSext⟩
    · rw [compl_compl] at hScl
      rw [cliqueExtFinset_congr (compl_compl G) S] at hSext
      exact Or.inl ⟨S, hScl, hSext⟩

/-- **Monochromatic $K_k$-extension theorem (`TopEdgeLabeling` form) for $k \ge 2$.**
For every $k \ge 2$ and $0 < \gamma < 1$, there exists $N_0 \in \mathbb{N}$ such that in every
two-coloring `C : TopEdgeLabeling V (Fin 2)` of the edges of a complete graph on $N \ge N_0$
vertices, some color $c \in \{0, 1\}$ admits a $k$-clique $S$ in `C.labelGraph c` with at least
$(1 - \gamma) 2^{-k} N$ common neighbors in `C.labelGraph c`. -/
theorem exists_card_labelGraph_cliqueExtFinset_ge_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V →
      ∀ (C : TopEdgeLabeling V (Fin 2)),
        ∃ (c : Fin 2) (S : Finset V), (C.labelGraph c).IsNClique k S ∧
          (1 - γ) * (2 : ℝ)⁻¹ ^ k * (Fintype.card V : ℝ) ≤
            (#(cliqueExtFinset (C.labelGraph c) S) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_card_mono_cliqueExtFinset_ge_of_two_le.{u} hk hγ0 hγ1
  refine ⟨N₀, fun {V} _ _ hN C ↦ ?_⟩
  rcases hN₀ (C.labelGraph 0) hN with ⟨S, hScl, hSext⟩ | ⟨S, hScl, hSext⟩
  · exact ⟨0, S, hScl, hSext⟩
  · rw [← TopEdgeLabeling.labelGraph_one_eq_compl] at hScl
    rw [cliqueExtFinset_congr (TopEdgeLabeling.labelGraph_one_eq_compl (C := C)).symm S] at hSext
    exact ⟨1, S, hScl, hSext⟩

/-- **Asymptotic upper bound on the book Ramsey number $r(B_n^{(k)})$ for $k \ge 2$.**
For every natural number $k \ge 2$ and every $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$
such that $r(B_n^{(k)}) \le (2^k + \varepsilon) n$ for all $n \ge n_0$. -/
theorem exists_nat_bookRamsey_le_two_pow_add_mul_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (bookRamsey k n : ℝ) ≤ ((2 : ℝ) ^ k + ε) * (n : ℝ) := by
  let ε' : ℝ := min (ε / 2) 1
  have hε'0 : 0 < ε' := lt_min (half_pos hε) zero_lt_one
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let D : ℝ := (2 : ℝ) ^ k + ε'
  have hD_pos : 0 < D := by positivity
  let γ : ℝ := ε' / D
  have hγ0 : 0 < γ := div_pos hε'0 hD_pos
  have hγ1 : γ < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
  obtain ⟨N₀, hN₀⟩ := exists_card_mono_cliqueExtFinset_ge_of_two_le.{0} hk hγ0 hγ1
  let n₀ : ℕ := max N₀ (⌈1 / (ε - ε')⌉₊ + 1)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  let N : ℕ := ⌊((2 : ℝ) ^ k + ε) * (n : ℝ)⌋₊
  have hN_le : (N : ℝ) ≤ ((2 : ℝ) ^ k + ε) * (n : ℝ) := Nat.floor_le (by positivity)
  have hgap_pos : 0 < ε - ε' := sub_pos.mpr hε'_lt
  have hn_gap : 1 ≤ (ε - ε') * (n : ℝ) := by
    have h1 : 1 / (ε - ε') ≤ (⌈1 / (ε - ε')⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (ε - ε')⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)
    exact ((div_le_iff₀ hgap_pos).mp (h1.trans h2)).trans_eq (mul_comm _ _)
  have hDn_le_N : D * (n : ℝ) ≤ (N : ℝ) := by
    have hlt : ((2 : ℝ) ^ k + ε) * (n : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hident : ((2 : ℝ) ^ k + ε) * (n : ℝ) = D * (n : ℝ) + (ε - ε') * (n : ℝ) := by
      dsimp [D]; ring
    linarith
  have hN₀_le_N : N₀ ≤ N := by
    have hN₀_n : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    have h1_le_D : 1 ≤ D := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      dsimp [D]; linarith
    have hn_le_Dn : (n : ℝ) ≤ D * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) h1_le_D
    exact_mod_cast (hN₀_n.trans hn_le_Dn).trans hDn_le_N
  have hexact : (1 - γ) * (2 : ℝ)⁻¹ ^ k * (D * (n : ℝ)) = (n : ℝ) := by
    have h1γ : 1 - γ = (2 : ℝ) ^ k / D := by dsimp [γ, D]; field_simp [hD_pos.ne']; ring
    have h2inv : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (1 - γ) * (2 : ℝ)⁻¹ ^ k * (D * (n : ℝ))
        = (((2 : ℝ) ^ k / D) * D) * ((2 : ℝ)⁻¹ ^ k) * (n : ℝ) := by rw [h1γ]; ring
      _ = ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) * (n : ℝ) := by
          rw [div_mul_cancel₀ _ hD_pos.ne']
      _ = (n : ℝ) := by rw [h2inv, one_mul]
  have hn_le_bound : (n : ℝ) ≤ (1 - γ) * (2 : ℝ)⁻¹ ^ k * (N : ℝ) := by
    rw [← hexact]
    exact mul_le_mul_of_nonneg_left hDn_le_N
      (mul_nonneg (sub_nonneg.mpr hγ1.le) (by positivity))
  have hramsey_le_N : bookRamsey k n ≤ N := by
    rw [bookRamsey_le_iff_forall_compl]
    intro G _
    have hcard_fin : Fintype.card (Fin N) = N := Fintype.card_fin N
    rcases hN₀ G (hcard_fin.symm ▸ hN₀_le_N) with ⟨S, hScl, hSext⟩ | ⟨S, hScl, hSext⟩
    · rw [hcard_fin] at hSext
      have hn_ext : n ≤ #(cliqueExtFinset G S) := by exact_mod_cast hn_le_bound.trans hSext
      exact Or.inl (genBookGraph_isContained_iff_exists_isNClique.mpr ⟨S, hScl, hn_ext⟩)
    · rw [hcard_fin] at hSext
      have hn_ext : n ≤ #(cliqueExtFinset Gᶜ S) := by exact_mod_cast hn_le_bound.trans hSext
      exact Or.inr (genBookGraph_isContained_iff_exists_isNClique.mpr ⟨S, hScl, hn_ext⟩)
  exact (show (bookRamsey k n : ℝ) ≤ (N : ℝ) by exact_mod_cast hramsey_le_N).trans hN_le

end MainTheorems

end Papers.arxiv_1808_03157

end
