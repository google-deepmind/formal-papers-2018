module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobing Sheng, "Quasi-isometric embeddings
   from the generalised Thompson's group $T_n$ to $T$", arXiv:1803.00866v1,
   https://arxiv.org/abs/1803.00866, DOI: https://doi.org/10.3836/tjm/1502179371. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_00866.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quasi-Isometric Embeddings of $F_n$ and $T_n$ -/
public section
namespace Papers.arxiv_1803_00866
open MulOpposite (op unop)
open PaperLib (ArityTree)
open ThompsonGroupVn
open PaperLib.ArityTree
open Group (WithWordDist wordLength)
open PiNat (prependWord prependWord_append prependWord_apply_of_lt prependWord_apply_of_le
  prependWord_apply_length prependWord_apply_length_add prependWord_eq_self)
open List (replicate replicate_add replicate_succ length_replicate getElem_replicate)

/-! ### 1. Finite generation and quasi-isometric embeddings -/
private lemma closure_preimage_unop_eq_top {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) : Subgroup.closure (unop ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
  refine Subgroup.closure_induction (p := fun z _ ↦ op z ∈ Subgroup.closure (unop ⁻¹' S))
    (fun _ hz ↦ Subgroup.subset_closure hz) (Subgroup.closure _).one_mem
    (fun _ _ _ _ ha hb ↦ by rw [MulOpposite.op_mul]; exact (Subgroup.closure _).mul_mem hb ha)
    (fun _ _ ha ↦ by rw [MulOpposite.op_inv]; exact (Subgroup.closure _).inv_mem ha)
    (hS ▸ Subgroup.mem_top y)

/-- The finite set `sigmaFn n` generates `FnGroup n` for `2 ≤ n`. -/
theorem closure_sigmaFn_eq_top (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaFn n) = ⊤ := by
  let _ := nontrivial_fin_of_two_le hn; rw [sigmaFn_eq_preimage]
  exact closure_preimage_unop_eq_top (closure_finiteGenSetFn_eq_top (Fin n))

/-- The finite set `sigmaTn n` generates `TnGroup n` for `2 ≤ n`. -/
theorem closure_sigmaTn_eq_top (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    Subgroup.closure (sigmaTn n) = ⊤ := by
  let _ := nontrivial_fin_of_two_le hn; rw [sigmaTn_eq_preimage]
  exact closure_preimage_unop_eq_top (closure_finiteGenSetTn_eq_top (Fin n))

private lemma qi_of_wordLen_bounds {G₁ G₂ : Type*} [Group G₁] [Group G₂] {A₁ : Set G₁}
    {A₂ : Set G₂} [Fact (Subgroup.closure A₁ = ⊤)] [Fact (Subgroup.closure A₂ = ⊤)]
    (φ : G₁ →* G₂) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ g : G₁, (1 / L) * (wordLength A₁ g : ℝ) - C ≤ (wordLength A₂ (φ g) : ℝ) ∧
      (wordLength A₂ (φ g) : ℝ) ≤ L * (wordLength A₁ g : ℝ) + C) :
    Metric.IsQuasiIsometricEmbedding L C (fun g : WithWordDist A₁ ↦
      WithWordDist.ofGroup (A := A₂) (φ g.toGroup)) := by
  refine ⟨hL, hC, fun x y ↦ ?_⟩; rw [Group.dist_withWordDist, Group.dist_withWordDist,
    Group.wordDist_def, Group.wordDist_def, ← map_inv, ← map_mul]
  obtain ⟨h1, h2⟩ := hb (x.toGroup⁻¹ * y.toGroup); rw [one_div] at h1; exact ⟨h1, h2⟩

/-- **Theorem 3.7** (`paper00.tex:1014-1016`): Word-length equivalence for
`fnInclTn n : FnGroup n →* TnGroup n` (`2 ≤ n`). -/
theorem theorem_3_7_wordLen_equiv (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : FnGroup n) :
    (1 / 18 : ℝ) * (wordLenFn n ω : ℝ) ≤ (wordLenTn n (fnInclTn n ω) : ℝ) ∧
      (wordLenTn n (fnInclTn n ω) : ℝ) ≤ (wordLenFn n ω : ℝ) := by
  let _ := nontrivial_fin_of_two_le hn; obtain ⟨g, rfl⟩ := MulOpposite.op_surjective ω
  rw [fnInclTn_op, wordLenFn_op, wordLenTn_op]
  have hle : (wordLength (finiteGenSetTn (Fin n)) (Subgroup.inclusion
      (thompsonFn_le_thompsonTn (Fin n)) g) : ℝ) ≤ (wordLength (finiteGenSetFn (Fin n)) g : ℝ) :=
    Nat.cast_le.mpr (wordLength_finiteGenSetTn_le_finiteGenSetFn (Fin n) g)
  have hge : (wordLength (finiteGenSetFn (Fin n)) g : ℝ) ≤ 18 * (wordLength (finiteGenSetTn
      (Fin n)) (Subgroup.inclusion (thompsonFn_le_thompsonTn (Fin n)) g) : ℝ) := by
    exact_mod_cast wordLength_finiteGenSetFn_le_eighteen_mul_finiteGenSetTn (Fin n) g
  exact ⟨by linarith, hle⟩

/-- **Theorem 3.7** (`paper00.tex:1014-1016`): For `2 ≤ n`, `fnInclTn n : FnGroup n →* TnGroup n`
is an `(18, 0)`-QI embedding. -/
theorem theorem_3_7_fn_undistorted_in_tn (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩; let _ : Fact (Subgroup.closure (sigmaFn n) = ⊤) :=
      ⟨closure_sigmaFn_eq_top n hn⟩; let _ : Fact (Subgroup.closure (sigmaTn n) = ⊤) :=
      ⟨closure_sigmaTn_eq_top n hn⟩
    Metric.IsQuasiIsometricEmbedding (18 : ℝ) 0 (fun g : WithWordDist (sigmaFn n) ↦
      WithWordDist.ofGroup (A := sigmaTn n) (fnInclTn n g.toGroup)) := by
  intro _ _ _; refine qi_of_wordLen_bounds (fnInclTn n) 18 0 (by norm_num) le_rfl fun g ↦ ?_
  rw [← wordLenFn_def, ← wordLenTn_def, sub_zero]; obtain ⟨h1, h2⟩ := theorem_3_7_wordLen_equiv
    n hn g; exact ⟨h1, h2.trans (by linarith [Nat.cast_nonneg (α := ℝ) (wordLenFn n g)])⟩

private lemma caretEmbed_wordLength_bounds {ι₁ ι₂ : Type*} [LinearOrder ι₁] [Fintype ι₁]
    [Nonempty ι₁] [TopologicalSpace ι₁] [DiscreteTopology ι₁] [Nontrivial ι₁] [LinearOrder ι₂]
    [Fintype ι₂] [Nonempty ι₂] [TopologicalSpace ι₂] [DiscreteTopology ι₂] [Nontrivial ι₂]
    (β : ArityTree ι₂) (hβ : β.numLeaves = Fintype.card ι₁) (hl : 1 ≤ β.numInternal)
    (hlow : ∀ x : ThompsonGroupVn ι₁, numCarets x ≤ numCarets (caretEmbed β hβ x))
    (g : thompsonTn ι₁) : let φ := caretEmbed_thompsonTn β hβ
    let L : ℝ := 45 * (β.numInternal : ℝ) * ((Fintype.card ι₂ - 1 : ℕ) : ℝ)
    (1 / L) * (wordLength (finiteGenSetTn ι₁) g : ℝ) - (3 * (Fintype.card ι₁ : ℝ)) / L ≤
        (wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) ∧ (wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) ≤
        L * (wordLength (finiteGenSetTn ι₁) g : ℝ) + 3 * (Fintype.card ι₂ : ℝ) := by
  intro φ L; have hcard₁ : Fintype.card ι₁ - 1 = β.numInternal * (Fintype.card ι₂ - 1) := by
    have h := β.numLeaves_add_numInternal; rw [hβ] at h
    zify [Fintype.card_pos (α := ι₂), Fintype.card_pos (α := ι₁)] at h ⊢; linarith
  have h2a := coe_caretEmbed_thompsonTn β hβ g ▸ numCarets_caretEmbed_le β hβ g.1
  have h2b := coe_caretEmbed_thompsonTn β hβ g ▸ hlow g.1
  have h1₂ := wordLength_finiteGenSetTn_le_paper ι₂ (φ g)
  have h3₁ := numCarets_le_three_mul_wordLength_finiteGenSetTn ι₁ g
  have h1₁ := wordLength_finiteGenSetTn_le_paper ι₁ g; rw [hcard₁] at h1₁
  have h3₂ := numCarets_le_three_mul_wordLength_finiteGenSetTn ι₂ (φ g)
  have hubR : (wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) ≤ L *
      (wordLength (finiteGenSetTn ι₁) g : ℝ) + 3 * (Fintype.card ι₂ : ℝ) := by
    dsimp [L]; exact_mod_cast (by nlinarith [Nat.zero_le (Fintype.card ι₂ - 1)] :
      wordLength (finiteGenSetTn ι₂) (φ g) ≤ 45 * β.numInternal * (Fintype.card ι₂ - 1) *
        wordLength (finiteGenSetTn ι₁) g + 3 * Fintype.card ι₂)
  have hlbR : (wordLength (finiteGenSetTn ι₁) g : ℝ) ≤ L *
      (wordLength (finiteGenSetTn ι₂) (φ g) : ℝ) + 3 * (Fintype.card ι₁ : ℝ) := by
    dsimp [L]; exact_mod_cast (by nlinarith [Nat.zero_le (β.numInternal * (Fintype.card ι₂ - 1))] :
      wordLength (finiteGenSetTn ι₁) g ≤ 45 * β.numInternal * (Fintype.card ι₂ - 1) *
        wordLength (finiteGenSetTn ι₂) (φ g) + 3 * Fintype.card ι₁)
  have hLpos : 0 < L := by
    have h2 : (1 : ℝ) ≤ (Fintype.card ι₂ - 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ Fintype.card ι₂ - 1 by have := Fintype.one_lt_card (α := ι₂); omega)
    have : (1 : ℝ) ≤ β.numInternal := by exact_mod_cast hl
    dsimp [L]; positivity
  refine ⟨?_, hubR⟩; rw [one_div, inv_mul_eq_div, div_sub_div_same, div_le_iff₀ hLpos]; linarith

/-- **Theorem 3.8** (`paper00.tex:1022-1024`): Explicit two-sided linear word-length bounds for
`phiStar n hn : TnGroup n →* TnGroup 2`. -/
theorem theorem_3_8_wordLen_bounds (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : TnGroup n) :
    (1 / (45 * ((n : ℝ) - 1))) * (wordLenTn n ω : ℝ) - (3 * (n : ℝ)) / (45 * ((n : ℝ) - 1)) ≤
        (wordLenTn 2 (phiStar n hn ω) : ℝ) ∧
      (wordLenTn 2 (phiStar n hn ω) : ℝ) ≤ 45 * ((n : ℝ) - 1) * (wordLenTn n ω : ℝ) + 6 := by
  let _ := nontrivial_fin_of_two_le hn; obtain ⟨g, rfl⟩ := MulOpposite.op_surjective ω
  rw [phiStar_op, wordLenTn_op, wordLenTn_op]
  have hint : 1 ≤ (allRightBinaryTree n).numInternal := by
    rw [allRightBinaryTree_def, numInternal_allRightTree]; omega
  have hb := caretEmbed_wordLength_bounds (allRightBinaryTree n)
    (numLeaves_allRightBinaryTree n (by omega)) hint (fun x ↦ by
      simpa [allRightBinaryTree_def] using numCarets_le_numCarets_caretEmbed_allRightTree
        (ι₁ := Fin n) (ι₂ := Fin 2) (l := n - 1)
        (by rw [← allRightBinaryTree_def]; exact numLeaves_allRightBinaryTree n (by omega)) x) g
  have h3 : ((allRightBinaryTree n).numInternal : ℝ) = (n : ℝ) - 1 := by
    rw [allRightBinaryTree_def, numInternal_allRightTree, Nat.cast_sub (by omega), Nat.cast_one]
  dsimp only at hb; rwa [show ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one,
    show (3 : ℝ) * (Fintype.card (Fin 2) : ℝ) = 6 by norm_num, h3,
    show (Fintype.card (Fin n) : ℝ) = n by simp] at hb

/-- **Theorem 3.8** (`paper00.tex:1022-1024`): For `2 ≤ n`, `phiStar n hn : TnGroup n →* TnGroup 2`
is a quasi-isometric embedding. -/
theorem theorem_3_8_tn_to_t2_qi (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩; let _ : Fact (Subgroup.closure (sigmaTn n) = ⊤) :=
      ⟨closure_sigmaTn_eq_top n hn⟩; let _ : Fact (Subgroup.closure (sigmaTn 2) = ⊤) :=
      ⟨closure_sigmaTn_eq_top 2 le_rfl⟩
    Metric.IsQuasiIsometricEmbedding (45 * ((n : ℝ) - 1)) (3 * (n : ℝ)) (fun g :
      WithWordDist (sigmaTn n) ↦ WithWordDist.ofGroup (A :=
        sigmaTn 2) (phiStar n hn g.toGroup)) := by
  intro _ _ _; have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (1 : ℝ) ≤ 45 * ((n : ℝ) - 1) := by linarith
  have hdiv : (3 * (n : ℝ)) / (45 * ((n : ℝ) - 1)) ≤ 3 * (n : ℝ) := div_le_self (by positivity) hL
  refine qi_of_wordLen_bounds (phiStar n hn) _ _ hL (by positivity) fun g ↦ ?_
  rw [← wordLenTn_def, ← wordLenTn_def]; obtain ⟨h1, h2⟩ := theorem_3_8_wordLen_bounds n hn g
  exact ⟨by linarith, by linarith⟩

/-- For `2 ≤ m` and `1 ≤ l`, `phiStarGeneral m l hm hl` is injective. -/
theorem phiStarGeneral_injective (m l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) [NeZero m] :
    Function.Injective (phiStarGeneral m l hm hl) := by
  let _ := nontrivial_fin_of_two_le hm
  let _ := nontrivial_fin_of_two_le
    (show 2 ≤ l * (m - 1) + 1 by have := Nat.mul_pos hl (by omega : 0 < m - 1); omega)
  intro a b hab
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
  rw [phiStarGeneral_op, phiStarGeneral_op] at hab
  have hinj := ThompsonGroupVn.caretEmbed_thompsonTn_injective
    (ArityTree.allRightTree (Fin m) l) (numLeaves_allRightTree_fin m l)
  exact congrArg op (hinj (MulOpposite.op_injective hab))

/-- **Corollary 3.8.1** (`paper00.tex:1043-1046`): Explicit word-length bounds for
`phiStarGeneral m l hm hl` (`2 ≤ m`, `1 ≤ l`). -/
theorem corollary_3_8_1_wordLen_bounds (m l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) [NeZero m]
    (ω : TnGroup (l * (m - 1) + 1)) :
    (1 / (45 * (l : ℝ) * ((m : ℝ) - 1))) * (wordLenTn (l * (m - 1) + 1) ω : ℝ) -
        (3 * ((l * (m - 1) + 1 : ℕ) : ℝ)) / (45 * (l : ℝ) * ((m : ℝ) - 1)) ≤
          (wordLenTn m (phiStarGeneral m l hm hl ω) : ℝ) ∧
      (wordLenTn m (phiStarGeneral m l hm hl ω) : ℝ) ≤
        45 * (l : ℝ) * ((m : ℝ) - 1) * (wordLenTn (l * (m - 1) + 1) ω : ℝ) + 3 * (m : ℝ) := by
  let _ := nontrivial_fin_of_two_le hm; let _ := nontrivial_fin_of_two_le
    (show 2 ≤ l * (m - 1) + 1 by have := Nat.mul_pos hl (by omega : 0 < m - 1); omega)
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective ω; rw [phiStarGeneral_op, wordLenTn_op, wordLenTn_op]
  have hb := caretEmbed_wordLength_bounds (allRightTree (Fin m) l) (numLeaves_allRightTree_fin m l)
    (by rw [numInternal_allRightTree]; exact hl)
    (fun x ↦ numCarets_le_numCarets_caretEmbed_allRightTree (numLeaves_allRightTree_fin m l) x) g
  simp only [numInternal_allRightTree, Fintype.card_fin] at hb
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at hb

/-- **Corollary 3.8.1** (`paper00.tex:1043-1046`): For `2 ≤ m` and `1 ≤ l`,
`phiStarGeneral m l hm hl` is a quasi-isometric embedding. -/
theorem corollary_3_8_1_general_qi (m l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) :
    let _ : NeZero m := ⟨by omega⟩; let _ : Fact (Subgroup.closure (sigmaTn (l * (m - 1) + 1)) =
      ⊤) := ⟨closure_sigmaTn_eq_top _ (by have := Nat.mul_pos hl (by omega : 0 < m - 1); omega)⟩
    let _ : Fact (Subgroup.closure (sigmaTn m) = ⊤) := ⟨closure_sigmaTn_eq_top m hm⟩
    Metric.IsQuasiIsometricEmbedding (45 * (l : ℝ) * ((m : ℝ) - 1)) (3 * ((l * (m - 1) + 1 : ℕ) :
      ℝ)) (fun g : WithWordDist (sigmaTn (l * (m - 1) + 1)) ↦ WithWordDist.ofGroup (A := sigmaTn m)
        (phiStarGeneral m l hm hl g.toGroup)) := by
  intro _ _ _; have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1lm : (1 : ℝ) ≤ (l : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hL : (1 : ℝ) ≤ 45 * (l : ℝ) * ((m : ℝ) - 1) := by linarith
  have hm_le : (m : ℝ) ≤ ((l * (m - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ l * (m - 1) + 1
    by have := Nat.le_mul_of_pos_left (m - 1) hl; omega)
  have hdiv : (3 * ((l * (m - 1) + 1 : ℕ) : ℝ)) / (45 * (l : ℝ) * ((m : ℝ) - 1)) ≤
      3 * ((l * (m - 1) + 1 : ℕ) : ℝ) := div_le_self (by positivity) hL
  refine qi_of_wordLen_bounds (phiStarGeneral m l hm hl) _ _ hL (by positivity) fun g ↦ ?_
  rw [← wordLenTn_def, ← wordLenTn_def]; obtain ⟨h1, h2⟩ := corollary_3_8_1_wordLen_bounds m l hm
    hl g; exact ⟨by linarith, by linarith⟩

/-- **Corollary 3.8.1** boundary check: outside the `2 ≤ m` hypothesis, `m = 1` gives
`l * (1 - 1) + 1 = 1` and `TnGroup 1` trivial. -/
theorem corollary_3_8_1_m_one_trivial (l : ℕ) : l * (1 - 1) + 1 = 1 ∧ Subsingleton (TnGroup 1) :=
  ⟨by simp, ⟨fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (Subtype.ext
    (Homeomorph.ext fun _ ↦ Subsingleton.elim _ _)))⟩⟩

/-! ### 2. Proof-step counterexamples -/
private def node2 (L R : ArityTree (Fin 2)) : ArityTree (Fin 2) :=
  .node fun b : Fin 2 ↦ if b = 0 then L else R
private lemma numLeaves_node2 (L R : ArityTree (Fin 2)) : (node2 L R).numLeaves =
    L.numLeaves + R.numLeaves := by simp [node2, numLeaves_node, Fin.sum_univ_two]
private lemma numInternal_node2 (L R : ArityTree (Fin 2)) : (node2 L R).numInternal =
    L.numInternal + R.numInternal + 1 := by simp [node2, numInternal_node, Fin.sum_univ_two]
private lemma allRightTree_two_succ (k : ℕ) : allRightTree (Fin 2) (k + 1) =
    node2 .leaf (allRightTree (Fin 2) k) := by
  have hmax : maxBranch (Fin 2) = 1 := Fin.ext (by have := le_maxBranch (1 : Fin 2); omega)
  rw [allRightTree_succ]; congr 1; funext b; fin_cases b <;> simp [hmax]
private lemma filter_lt_one_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Finset.univ.filter (· < (1 : Fin n)) = {0} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  rw [Fin.lt_def, Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_one_iff
private lemma graftAtLeaf_eq_of_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {s₁ s₂ : ArityTree ι}
    (hs : s₁ = s₂) {i₁ : Fin s₁.numLeaves} {i₂ : Fin s₂.numLeaves} (hi : i₁.1 = i₂.1)
    (S : ArityTree ι) : s₁.graftAtLeaf i₁ S = s₂.graftAtLeaf i₂ S := by
      subst hs; cases Fin.ext hi; rfl
private lemma leafAddr_eq_of_eq {ι : Type*} [LinearOrder ι] [Fintype ι] {s₁ s₂ : ArityTree ι}
    (hs : s₁ = s₂) {i₁ : Fin s₁.numLeaves} {i₂ : Fin s₂.numLeaves} (hi : i₁.1 = i₂.1) :
    s₁.leafAddr i₁ = s₂.leafAddr i₂ := by subst hs; cases Fin.ext hi; rfl
private lemma graftAtLeaf_node2_l (A B S : ArityTree (Fin 2)) (i : Fin (node2 A B).numLeaves)
    (j : Fin A.numLeaves) (hij : i.1 = j.1) :
    (node2 A B).graftAtLeaf i S = node2 (A.graftAtLeaf j S) B := by
  let c : Fin 2 → ArityTree (Fin 2) := fun b ↦ if b = 0 then A else B
  have hc : (node2 A B).graftAtLeaf i S = (node c).graftAtLeaf ((nodeLeafEquiv c).symm ⟨0, j⟩) S :=
    graftAtLeaf_eq_of_eq (rfl : node2 A B = .node c) (by rw [coe_nodeLeafEquiv_symm]; simp [hij]) S
  rw [hc, ArityTree.graftAtLeaf_node_symm]; congr 1; funext b; fin_cases b <;> rfl
private lemma graftAtLeaf_node2_r (A B S : ArityTree (Fin 2)) (i : Fin (node2 A B).numLeaves)
    (j : Fin B.numLeaves) (hij : i.1 = A.numLeaves + j.1) :
    (node2 A B).graftAtLeaf i S = node2 A (B.graftAtLeaf j S) := by
  let c : Fin 2 → ArityTree (Fin 2) := fun b ↦ if b = 0 then A else B
  have hc : (node2 A B).graftAtLeaf i S = (node c).graftAtLeaf ((nodeLeafEquiv c).symm ⟨1, j⟩) S :=
    graftAtLeaf_eq_of_eq (rfl : node2 A B = .node c) (by
      rw [coe_nodeLeafEquiv_symm, filter_lt_one_fin le_rfl, Finset.sum_singleton]; exact hij) S
  rw [hc, ArityTree.graftAtLeaf_node_symm]; congr 1; funext b; fin_cases b <;> rfl
private lemma leafAddr_node_zero {n : ℕ} [NeZero n] (c : Fin n → ArityTree (Fin n))
    (j : Fin (c 0).numLeaves) (h : j.1 < (node c).numLeaves) :
    (node c).leafAddr ⟨j.1, h⟩ = 0 :: (c 0).leafAddr j := by
  rw [show (⟨j.1, h⟩ : Fin (node c).numLeaves) = (nodeLeafEquiv c).symm ⟨0, j⟩ from
    Fin.ext (by rw [coe_nodeLeafEquiv_symm]; simp), leafAddr_node_symm]
private lemma leafAddr_node_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : Fin n → ArityTree (Fin n))
    (hc0 : c 0 = .leaf) (j : Fin (c 1).numLeaves) (h : 1 + j.1 < (node c).numLeaves) :
    (node c).leafAddr ⟨1 + j.1, h⟩ = 1 :: (c 1).leafAddr j := by
  rw [show (⟨1 + j.1, h⟩ : Fin (node c).numLeaves) = (nodeLeafEquiv c).symm ⟨1, j⟩ from Fin.ext
    (by rw [coe_nodeLeafEquiv_symm, filter_lt_one_fin hn, Finset.sum_singleton, hc0,
      numLeaves_leaf]), leafAddr_node_symm]
private lemma graftLeaves_node2 (L R : ArityTree (Fin 2))
    (f : Fin (node2 L R).numLeaves → ArityTree (Fin 2)) : (node2 L R).graftLeaves f =
      node2 (L.graftLeaves fun i ↦ f ⟨i.1, by rw [numLeaves_node2]; omega⟩)
        (R.graftLeaves fun j ↦ f ⟨L.numLeaves + j.1, by rw [numLeaves_node2]; omega⟩) := by
  let c : Fin 2 → ArityTree (Fin 2) := fun b ↦ if b = 0 then L else R
  change (node c).graftLeaves (fun p ↦ f ⟨p.1, p.2⟩) = _; rw [graftLeaves_node]; congr 1; funext b
  fin_cases b
  · congr 1; funext i; congr 1; exact Fin.ext (by rw [coe_nodeLeafEquiv_symm]; simp)
  · congr 1; funext j; congr 1; apply Fin.ext
    change ((nodeLeafEquiv c).symm ⟨1, j⟩).1 = L.numLeaves + j.1
    rw [coe_nodeLeafEquiv_symm, filter_lt_one_fin le_rfl, Finset.sum_singleton]; rfl
private lemma mkTreePair_congr_eq {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {D₁ D₂ R₁ R₂ : ArityTree ι}
    {σ₁ : Fin D₁.numLeaves ≃ Fin R₁.numLeaves} {σ₂ : Fin D₂.numLeaves ≃ Fin R₂.numLeaves}
    (hD : D₁ = D₂) (hR : R₁ = R₂) (hσ : ∀ (p₁ : Fin D₁.numLeaves) (p₂ : Fin D₂.numLeaves),
      p₁.1 = p₂.1 → (σ₁ p₁).1 = (σ₂ p₂).1) : mkTreePair D₁ R₁ σ₁ = mkTreePair D₂ R₂ σ₂ := by
  subst hD; subst hR; congr 1; exact Equiv.ext fun p ↦ Fin.ext (hσ p p rfl)

private lemma replaceLeafEquiv_fin_val {ι₂ : Type*} [Fintype ι₂]
    (β : ArityTree ι₂) {n : ℕ} (hβ : β.numLeaves = Fintype.card (Fin n)) (j : Fin β.numLeaves) :
    (replaceLeafEquiv β hβ j : ℕ) = j.1 := by
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans (branchOrderEquiv (Fin n)).symm
  have h1 : StrictMono e := fun x y h ↦ by
    have h2 := (List.pairwise_iff_getElem.mp (pairwise_orderedAlphabet (Fin n))) x.1 y.1
      (by rw [length_orderedAlphabet, Fintype.card_fin]; exact x.2)
      (by rw [length_orderedAlphabet, Fintype.card_fin]; exact y.2) h
    simpa [e, branchOrderEquiv_symm_apply, orderedAlphabet_fin, List.getElem_finRange] using h2
  have hle : ∀ (f : Fin n → Fin n), StrictMono f → ∀ k : ℕ, (hk : k < n) → k ≤ (f ⟨k, hk⟩).1 :=
    fun f hf k ↦ by induction k with | zero => exact fun _ ↦ Nat.zero_le _ | succ k ih =>
      intro hk; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))
  have h2 : StrictMono e.symm := fun a b hab ↦ by
    by_contra h; rcases lt_or_eq_of_le (not_lt.mp h) with hlt' | heq'
    · have := h1 hlt'; rw [e.apply_symm_apply, e.apply_symm_apply] at this; omega
    · exact hab.ne (e.symm.injective heq'.symm)
  have hjn : j.1 < n := by simpa [Fintype.card_fin, hβ] using j.2
  rw [replaceLeafEquiv_def, Equiv.trans_apply, show finCongr hβ j =
    finCongr (Fintype.card_fin n).symm ⟨j.1, hjn⟩ from Fin.ext rfl]
  have hup := hle e.symm h2 (e ⟨j.1, hjn⟩).1 (e ⟨j.1, hjn⟩).2
  rw [Fin.eta, e.symm_apply_apply] at hup; exact le_antisymm hup (hle e h1 j.1 hjn)

private lemma replaceCarets_allRightBinaryTree_node_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (hβ : (allRightBinaryTree n).numLeaves = Fintype.card (Fin n)) (t : ArityTree (Fin n)) :
    (allRightBinaryTree n).replaceCarets hβ (.node fun a : Fin n ↦ if a = 0 then t else .leaf) =
      node2 ((allRightBinaryTree n).replaceCarets hβ t) (allRightTree (Fin 2) (n - 2)) := by
  have hβ_eq : allRightBinaryTree n = node2 .leaf (allRightTree (Fin 2) (n - 2)) := by
    rw [allRightBinaryTree_def, show n - 1 = (n - 2) + 1 by omega, allRightTree_two_succ]
  have hg : ∀ {t₁ t₂ : ArityTree (Fin 2)} (ht : t₁ = t₂) (f₁ : Fin t₁.numLeaves → ArityTree (Fin 2))
      (f₂ : Fin t₂.numLeaves → ArityTree (Fin 2)), (∀ k h1 h2, f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩) →
        t₁.graftLeaves f₁ = t₂.graftLeaves f₂ := by
    intro t₁ t₂ ht f₁ f₂ hf; subst ht; congr 1; funext ⟨k, hk⟩; exact hf k hk hk
  rw [replaceCarets_node, hg hβ_eq _ (fun j ↦ (allRightBinaryTree n).replaceCarets hβ (if
    ((allRightBinaryTree n).replaceLeafEquiv hβ) ⟨j.1, by rw [hβ_eq]; exact j.2⟩ = 0 then t
    else .leaf)) (fun _ _ _ ↦ rfl), graftLeaves_node2]; congr 1
  · have heq : (allRightBinaryTree n).replaceLeafEquiv hβ
        ⟨0, by rw [hβ_eq, numLeaves_node2, numLeaves_leaf]; omega⟩ = 0 :=
      Fin.ext (replaceLeafEquiv_fin_val _ hβ _)
    rw [graftLeaves_leaf]; simp [heq]
  · rw [show (fun j : Fin (allRightTree (Fin 2) (n - 2)).numLeaves ↦
        (allRightBinaryTree n).replaceCarets hβ (if ((allRightBinaryTree n).replaceLeafEquiv hβ)
          ⟨ArityTree.leaf.numLeaves + j.1, by rw [hβ_eq, numLeaves_node2]; omega⟩ = 0 then t
          else .leaf)) = fun _ ↦ .leaf from funext fun j ↦ by
      have hne : (allRightBinaryTree n).replaceLeafEquiv hβ
          ⟨ArityTree.leaf.numLeaves + j.1, by rw [hβ_eq, numLeaves_node2]; omega⟩ ≠ 0 := by
        rw [Fin.ne_iff_vne, replaceLeafEquiv_fin_val]; simp [numLeaves_leaf]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, replaceCarets_leaf]]
    exact (allRightTree (Fin 2) (n - 2)).graftLeaves_const_leaf

private lemma mkTreePair_node2_smul (A B : ArityTree (Fin 2)) (hAB : A.numLeaves = B.numLeaves)
    (x : ℕ → Fin 2) : mkTreePair (node2 A .leaf) (node2 B .leaf) (finCongr (by rw [numLeaves_node2,
      numLeaves_node2, hAB])) • x = if x 0 = 0 then prependWord [0] (mkTreePair A B (finCongr hAB) •
        fun n ↦ x (1 + n)) else x := by
  let x' : ℕ → Fin 2 := fun n ↦ x (1 + n)
  have hx : prependWord [x 0] x' = x := prependWord_eq_self (w := [x 0]) (y := x) fun i hi ↦ by
    have : i = 0 := Nat.lt_one_iff.mp hi; subst this; rfl
  have hL0 : ∀ (T : ArityTree (Fin 2)) (k : Fin T.numLeaves) (h : k.1 < (node2 T .leaf).numLeaves),
      (node2 T .leaf).leafAddr ⟨k.1, h⟩ = 0 :: T.leafAddr k := fun T k h ↦ by
    let c : Fin 2 → ArityTree (Fin 2) := fun b ↦ if b = 0 then T else .leaf
    exact (leafAddr_eq_of_eq (rfl : node2 T .leaf = .node c) rfl).trans (leafAddr_node_zero c k h)
  have hL1 : ∀ (T : ArityTree (Fin 2)) (h : T.numLeaves < (node2 T .leaf).numLeaves),
      (node2 T .leaf).leafAddr ⟨T.numLeaves, h⟩ = [1] := fun T h ↦ by
    let c : Fin 2 → ArityTree (Fin 2) := fun b ↦ if b = 0 then T else .leaf
    have hidx : (⟨T.numLeaves, h⟩ : Fin (node c).numLeaves) = (nodeLeafEquiv c).symm
        ⟨1, ⟨0, numLeaves_pos _⟩⟩ := Fin.ext (by rw [coe_nodeLeafEquiv_symm,
          filter_lt_one_fin le_rfl, Finset.sum_singleton]; rfl)
    change (node c).leafAddr ⟨T.numLeaves, h⟩ = [1]; rw [hidx, leafAddr_node_symm,
      leafAddr_eq_of_eq (show c 1 = .leaf by rfl) (i₂ := ⟨0, numLeaves_pos _⟩) rfl, leafAddr_leaf]
  by_cases hx0 : x 0 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
    have hx0' : prependWord [(0 : Fin 2)] x' = x := hx0 ▸ hx
    let i := A.leafIdx x'; have hi := A.prependWord_leafAddr_leafTail x'
    have hltA : i.1 < (node2 A .leaf).numLeaves := by rw [numLeaves_node2]; omega
    have hltB : (finCongr hAB i).1 < (node2 B .leaf).numLeaves := by rw [numLeaves_node2]; omega
    conv_lhs => rw [show x = prependWord ((node2 A .leaf).leafAddr ⟨i.1, hltA⟩) (A.leafTail x')
      by rw [hL0 A i hltA, ← List.singleton_append, prependWord_append, hi, hx0'],
      mkTreePair_smul_prependWord]
    rw [show (finCongr (by rw [numLeaves_node2, numLeaves_node2, hAB]) ⟨i.1, hltA⟩ : Fin (node2 B
      .leaf).numLeaves) = ⟨(finCongr hAB i).1, hltB⟩ from rfl, hL0 B _ hltB,
      ← List.singleton_append, prependWord_append, ← mkTreePair_smul_prependWord, hi]
  · have hx1 : x 0 = 1 := Fin.ext (by have := (x 0).2; have := Fin.val_ne_of_ne hx0; omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
    have hx1' : prependWord [(1 : Fin 2)] x' = x := hx1 ▸ hx
    have hltA : A.numLeaves < (node2 A .leaf).numLeaves := by
      rw [numLeaves_node2, numLeaves_leaf]; omega
    have hltB : B.numLeaves < (node2 B .leaf).numLeaves := by
      rw [numLeaves_node2, numLeaves_leaf]; omega
    conv_lhs => rw [show x = prependWord ((node2 A .leaf).leafAddr ⟨A.numLeaves, hltA⟩) x' by
      rw [hL1 A hltA, hx1'], mkTreePair_smul_prependWord]
    rw [show (finCongr (by rw [numLeaves_node2, numLeaves_node2, hAB]) ⟨A.numLeaves, hltA⟩ : Fin
      (node2 B .leaf).numLeaves) = ⟨B.numLeaves, hltB⟩ from Fin.ext (by simp [hAB]), hL1 B hltB,
      hx1']

private lemma numCarets_node2_right_same (A B C : ArityTree (Fin 2))
    (hAB : A.numLeaves = B.numLeaves) : numCarets (mkTreePair (node2 A C) (node2 B C)
      (finCongr (by rw [numLeaves_node2, numLeaves_node2, hAB]))) ≤
    numCarets (mkTreePair A B (finCongr hAB)) + 1 := by
  have hgraft : ∀ T : ArityTree (Fin 2), (node2 T .leaf).graftAtLeaf ⟨T.numLeaves, by
      rw [numLeaves_node2, numLeaves_leaf]; omega⟩ C = node2 T C := fun T ↦ by
    rw [graftAtLeaf_node2_r T .leaf C _ ⟨0, numLeaves_pos _⟩ (Nat.add_zero _).symm,
      graftAtLeaf_leaf]
  let iA : Fin (node2 A .leaf).numLeaves :=
    ⟨A.numLeaves, by rw [numLeaves_node2, numLeaves_leaf]; omega⟩
  let σ := finCongr (by rw [numLeaves_node2, numLeaves_node2, hAB] :
    (node2 A .leaf).numLeaves = (node2 B .leaf).numLeaves)
  have hσiA : σ iA = ⟨B.numLeaves, by rw [numLeaves_node2, numLeaves_leaf]; omega⟩ :=
    Fin.ext (by simp [σ, iA, hAB])
  have hord := (isOrderEquiv_graftAtLeafEquiv_iff (node2 A .leaf) (node2 B .leaf) σ iA C).mpr
    (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)
  have h1 : mkTreePair (node2 A C) (node2 B C) (finCongr (by rw [numLeaves_node2, numLeaves_node2,
      hAB])) = mkTreePair (node2 A .leaf) (node2 B .leaf) σ := by
    refine Eq.trans ?_ (mkTreePair_graftAtLeaf _ _ σ iA C)
    exact mkTreePair_congr_eq (hgraft A).symm
      ((hgraft B).symm.trans (congrArg (fun idx ↦ (node2 B .leaf).graftAtLeaf idx C) hσiA.symm))
      fun p₁ p₂ hp ↦ by simpa using hp.trans (ThompsonGroupV.isOrderEquiv_iff.mp hord p₂).symm
  obtain ⟨A₀, B₀, σ₀, hred, hmk⟩ := exists_reducedTreePair (mkTreePair A B (finCongr hAB))
  have hord₀ : ThompsonGroupV.IsOrderEquiv σ₀ := mkTreePair_mem_thompsonFn_iff.mp
    (hmk ▸ mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl))
  have hA₀B₀ : A₀.numLeaves = B₀.numLeaves := by simpa using Fintype.card_congr σ₀
  have hσ₀ : σ₀ = finCongr hA₀B₀ :=
    Equiv.ext fun p ↦ Fin.ext (ThompsonGroupV.isOrderEquiv_iff.mp hord₀ p)
  have hmk' : mkTreePair A₀ B₀ (finCongr hA₀B₀) = mkTreePair A B (finCongr hAB) := by
    rw [← hσ₀, hmk]
  have h2 : mkTreePair (node2 A .leaf) (node2 B .leaf) σ = mkTreePair (node2 A₀ .leaf)
      (node2 B₀ .leaf) (finCongr (by rw [numLeaves_node2, numLeaves_node2, hA₀B₀])) := by
    apply Subtype.ext; apply Homeomorph.ext; intro x; change (mkTreePair (node2 A .leaf)
      (node2 B .leaf) _ • x) = (mkTreePair (node2 A₀ .leaf) (node2 B₀ .leaf) _ • x)
    rw [mkTreePair_node2_smul A B hAB, mkTreePair_node2_smul A₀ B₀ hA₀B₀, hmk']
  rw [h1, h2]; have hle : numCarets (mkTreePair (node2 A₀ .leaf) (node2 B₀ .leaf) (finCongr (by
      rw [numLeaves_node2, numLeaves_node2, hA₀B₀]))) ≤ (node2 A₀ .leaf).numInternal :=
    numCarets_le_of_mkTreePair rfl
  rw [numInternal_node2, numInternal_leaf, add_zero,
    ← numCarets_eq_of_isReduced hred hmk] at hle; exact hle

private lemma prependWord_replicate_const {α : Type*} (k : ℕ) (a : α) :
    prependWord (replicate k a) (fun _ ↦ a) = fun _ ↦ a := funext fun i ↦ by
  by_cases hi : i < k
  · rw [prependWord_apply_of_lt (by simpa using hi), getElem_replicate]
  · rw [prependWord_apply_of_le (by simpa using Nat.not_lt.mp hi)]

private def lSpine (n : ℕ) [NeZero n] : ℕ → ArityTree (Fin n)
  | 0 => .leaf | k + 1 => .node fun a ↦ if a = 0 then lSpine n k else .leaf
private def sOne (n : ℕ) [NeZero n] : ℕ → ArityTree (Fin n)
  | 0 => .node fun a ↦ if a = 1 then .corolla else .leaf
  | k + 1 => .node fun a ↦ if a = 0 then sOne n k else .leaf
private lemma numInternal_lSpine (n : ℕ) [NeZero n] (k : ℕ) : (lSpine n k).numInternal = k := by
  induction k with | zero => exact numInternal_leaf | succ k ih =>
    change (node fun a : Fin n ↦ if a = 0 then lSpine n k else .leaf).numInternal = k + 1
    rw [numInternal_node]; simp [apply_ite ArityTree.numInternal, ih, numInternal_leaf]
private lemma numInternal_sOne (n : ℕ) [NeZero n] (hn : 2 ≤ n) (k : ℕ) :
    (sOne n k).numInternal = k + 2 := by
  let _ := nontrivial_fin_of_two_le hn; induction k with
  | zero =>
    change (node fun a : Fin n ↦ if a = 1 then .corolla else .leaf).numInternal = 2
    rw [numInternal_node]; simp [apply_ite ArityTree.numInternal, numInternal_corolla,
      numInternal_leaf]
  | succ k ih =>
    change (node fun a : Fin n ↦ if a = 0 then sOne n k else .leaf).numInternal = k + 3
    rw [numInternal_node]; simp [apply_ite ArityTree.numInternal, ih, numInternal_leaf]
private lemma nl_lSpine_sOne (n : ℕ) [NeZero n] (hn : 2 ≤ n) (k : ℕ) :
    (lSpine n (k + 2)).numLeaves = (sOne n k).numLeaves := by
  have h1 := (lSpine n (k + 2)).numLeaves_add_numInternal; have h2 :=
    (sOne n k).numLeaves_add_numInternal
  rw [numInternal_lSpine] at h1; rw [numInternal_sOne n hn] at h2; omega

private lemma isReduced_lSpine_sOne {n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : ℕ) :
    IsReducedTreePair (lSpine n (k + 2)) (sOne n k) (finCongr (nl_lSpine_sOne n (by omega) k)) := by
  let _ := nontrivial_fin_of_two_le (by omega : 2 ≤ n)
  rw [isReducedTreePair_iff_not_isInternalPath_inAffineSet]
  intro u hu hv; rw [inAffineSet_iff] at hv; obtain ⟨v, hv⟩ := hv; rw [isConeAffine_iff] at hv
  have h01 : (0 : Fin n) ≠ 1 := Fin.ne_of_val_ne (by
    rw [Fin.val_zero, Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]; decide)
  have h20 : (2 : Fin n) ≠ 0 := Fin.ne_of_val_ne (by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), Fin.val_zero]; decide)
  have hu_rep : u = replicate u.length 0 := List.eq_replicate_iff.mpr ⟨rfl, by
    have hgen : ∀ j w, (lSpine n j).IsInternalPath w → ∀ a ∈ w, a = 0 := by
      intro j
      induction j with
      | zero => exact fun w hw ↦ absurd hw (isInternalPath_leaf w)
      | succ j ih =>
        intro w hw
        rcases w with _ | ⟨a, w⟩
        · simp
        · change (node fun b : Fin n ↦ if b = 0 then lSpine n j else .leaf).IsInternalPath
              (a :: w) at hw
          rw [isInternalPath_node_cons] at hw
          have ha0 : a = 0 := by
            by_contra hne
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hw
            exact isInternalPath_leaf w hw
          subst ha0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hw
          exact fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h) (fun h ↦ ih w hw b h)
    exact hgen (k + 2) u hu⟩
  have hulen : u.length ≤ k + 1 := by
    have hlt := length_lt_numInternal hu; rw [numInternal_lSpine] at hlt; omega
  have hlt1 : ∀ T : ArityTree (Fin n), 1 ≤ T.numInternal → 1 < T.numLeaves := fun T h ↦ by
    have := T.numLeaves_add_numInternal; rw [Fintype.card_fin] at this; nlinarith
  have hL0 : ∀ j, (lSpine n j).leafAddr ⟨0, numLeaves_pos _⟩ = replicate j (0 : Fin n) := by
    intro j; induction j with | zero => exact leafAddr_leaf _ | succ j ih =>
      exact (leafAddr_node_zero _ ⟨0, numLeaves_pos _⟩ (numLeaves_pos _)).trans
        (by simp [ih, replicate_succ])
  have hL1_lt : ∀ j, 1 < (lSpine n (j + 1)).numLeaves := fun j ↦
    hlt1 _ (by rw [numInternal_lSpine]; omega)
  have hL1 : ∀ j, (lSpine n (j + 1)).leafAddr ⟨1, hL1_lt j⟩ = replicate j 0 ++ [1] := by
    intro j; induction j with
    | zero =>
      let c : Fin n → ArityTree (Fin n) := fun a ↦ if a = 0 then .leaf else .leaf
      exact (leafAddr_node_one (by omega) c rfl ⟨0, numLeaves_pos _⟩ (hL1_lt 0)).trans (by
        rw [leafAddr_eq_of_eq (show c 1 = .leaf by simp [c]) (i₂ := ⟨0, numLeaves_pos _⟩) rfl,
          leafAddr_leaf]; rfl)
    | succ j ih =>
      exact (leafAddr_node_zero _ ⟨1, hL1_lt j⟩ (hL1_lt (j + 1))).trans
        (by simp [ih, replicate_succ])
  have hR0 : ∀ j, (sOne n j).leafAddr ⟨0, numLeaves_pos _⟩ = replicate (j + 1) (0 : Fin n) := by
    intro j; induction j with
    | zero =>
      let c : Fin n → ArityTree (Fin n) := fun a ↦ if a = 1 then .corolla else .leaf
      have hc0 : c 0 = .leaf := ite_eq_right_iff.mpr fun h ↦ absurd h h01
      exact (leafAddr_node_zero c ⟨0, numLeaves_pos _⟩ (numLeaves_pos _)).trans
        (by rw [leafAddr_eq_of_eq hc0 (i₂ := ⟨0, numLeaves_pos _⟩) rfl, leafAddr_leaf]; rfl)
    | succ j ih =>
      exact (leafAddr_node_zero _ ⟨0, numLeaves_pos _⟩ (numLeaves_pos _)).trans
        (by simp [ih, replicate_succ])
  have hR1_lt : ∀ j, 1 < (sOne n j).numLeaves := fun j ↦
    hlt1 _ (by rw [numInternal_sOne n (by omega)]; omega)
  have hR1 : ∀ j, (sOne n j).leafAddr ⟨1, hR1_lt j⟩ = replicate j 0 ++ [1, 0] := by
    intro j; induction j with
    | zero =>
      let c : Fin n → ArityTree (Fin n) := fun a ↦ if a = 1 then .corolla else .leaf
      have hc0 : c 0 = .leaf := ite_eq_right_iff.mpr fun h ↦ absurd h h01
      have hc1 : c 1 = .corolla := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hcor : (corolla : ArityTree (Fin n)).leafAddr ⟨0, numLeaves_pos _⟩ = [0] := by
        have h1 := leafAddr_node_zero (fun _ : Fin n ↦ (.leaf : ArityTree (Fin n))) ⟨0,
          numLeaves_pos _⟩ (numLeaves_pos _)
        rw [leafAddr_leaf] at h1
        exact (leafAddr_eq_of_eq (corolla_def : (corolla : ArityTree (Fin n)) = _) rfl).trans h1
      exact (leafAddr_node_one (by omega) c hc0 ⟨0, numLeaves_pos _⟩ (hR1_lt 0)).trans
        (by rw [leafAddr_eq_of_eq hc1 (i₂ := ⟨0, numLeaves_pos _⟩) rfl, hcor]; rfl)
    | succ j ih =>
      exact (leafAddr_node_zero _ ⟨1, hR1_lt j⟩ (hR1_lt (j + 1))).trans
        (by simp [ih, replicate_succ])
  let g := mkTreePair (lSpine n (k + 2)) (sOne n k) (finCongr (nl_lSpine_sOne n (by omega) k))
  have hsm : ∀ w : ℕ → Fin n, g • prependWord (replicate (k + 2) 0) w =
      prependWord (replicate (k + 1) 0) w := fun w ↦ by
    rw [← hL0 (k + 2)]; refine (mkTreePair_smul_prependWord _ _ _ _ _).trans ?_
    rw [show finCongr _ ⟨0, numLeaves_pos _⟩ = ⟨0, numLeaves_pos _⟩ from rfl, hR0 k]
  let w₀ : ℕ → Fin n := prependWord (replicate (k + 2 - u.length) 0) (fun _ ↦ 2)
  have h2at : ∀ m (a : Fin n), prependWord (replicate m a) (fun _ ↦ (2 : Fin n)) m = 2 :=
    fun m a ↦ by simpa [length_replicate] using prependWord_apply_length (replicate m a) _
  have h0eq : prependWord u w₀ = prependWord (replicate (k + 2) (0 : Fin n)) (fun _ ↦ 2) := by
    dsimp [w₀]; rw [← prependWord_append]; conv_lhs => rw [hu_rep, ← replicate_add]
    rw [length_replicate, show u.length + (k + 2 - u.length) = k + 2 by omega]
  have hv0 : prependWord v w₀ = prependWord (replicate (k + 1) (0 : Fin n)) (fun _ ↦ 2) :=
    (hv w₀).symm.trans (h0eq ▸ hsm _)
  have hv_len : v.length + (k + 2 - u.length) = k + 1 := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := congrFun hv0 (v.length + (k + 2 - u.length))
      rw [prependWord_apply_length_add, show w₀ (k + 2 - u.length) = 2 from h2at _ _,
        prependWord_apply_of_lt (by simpa using hlt), getElem_replicate] at h0; exact h20 h0
    · have h0 := congrFun hv0 (k + 1); rw [h2at] at h0; by_cases hkv : k + 1 < v.length
      · have hk1 : v[k + 1] = 0 := by
          have hz := congrFun (hv (fun _ ↦ 0)) (k + 1)
          have hD0' : prependWord u (fun _ ↦ (0 : Fin n)) = prependWord (replicate (k + 2)
              (0 : Fin n)) (fun _ ↦ 0) := by
            rw [hu_rep, prependWord_replicate_const, prependWord_replicate_const]
          have hsm0 : g • prependWord u (fun _ ↦ (0 : Fin n)) = fun _ ↦ 0 := by
            rw [hD0', hsm, prependWord_replicate_const]
          rw [hsm0, prependWord_apply_of_lt hkv] at hz; exact hz.symm
        rw [prependWord_apply_of_lt hkv] at h0; exact h20 (hk1 ▸ h0.symm)
      · have hle : v.length ≤ k + 1 := Nat.not_lt.mp hkv
        have hlt2 : k + 1 - v.length < k + 2 - u.length := by omega
        rw [prependWord_apply_of_le hle] at h0; dsimp [w₀] at h0
        rw [prependWord_apply_of_lt (by simpa using hlt2),
          getElem_replicate] at h0; exact h20 h0.symm
  have hu_pos : 1 ≤ u.length := by omega
  let w₁ : ℕ → Fin n := prependWord (replicate (k + 1 - u.length) 0 ++ [1]) (fun _ ↦ 2)
  have h1eq : prependWord u w₁ =
    prependWord (replicate (k + 1) (0 : Fin n) ++ [1]) (fun _ ↦ 2) := by
    dsimp [w₁]; rw [← prependWord_append]; conv_lhs => rw [hu_rep, ← List.append_assoc,
      ← replicate_add]
    rw [length_replicate, show u.length + (k + 1 - u.length) = k + 1 by omega]
  have h1_smul : g • prependWord u w₁ =
    prependWord (replicate k (0 : Fin n) ++ [1, 0]) (fun _ ↦ 2) :=
    by rw [h1eq, ← hL1 (k + 1)]; refine (mkTreePair_smul_prependWord _ _ _ _ _).trans ?_
       rw [show finCongr _ ⟨1, hL1_lt (k + 1)⟩ = ⟨1, hR1_lt k⟩ from rfl, hR1 k]
  have hv1 := congrFun ((hv w₁).symm.trans h1_smul) (k + 1)
  have hv1_l : prependWord v w₁ (k + 1) = 2 := by
    have hv1len : v.length + (replicate (k + 1 - u.length) (0 : Fin n) ++ [1]).length = k + 1 := by
      simp; omega
    rw [← hv1len, prependWord_apply_length_add]; exact prependWord_apply_length _ _
  have hv1_r : prependWord (replicate k (0 : Fin n) ++ [1, 0]) (fun _ ↦ 2) (k + 1) = 0 := by
    have hlen : (replicate k (0 : Fin n) ++ [1, 0]).length = k + 2 := by simp
    rw [prependWord_apply_of_lt (by omega)]; simp [List.getElem_append_right]
  rw [hv1_l, hv1_r] at hv1; exact h20 hv1

private lemma caretEmbed_lSpine_numCarets_le {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (hβ : (allRightBinaryTree n).numLeaves = Fintype.card (Fin n)) (k : ℕ) :
    numCarets (caretEmbed (allRightBinaryTree n) hβ (mkTreePair (lSpine n (k + 2)) (sOne n k)
      (finCongr (nl_lSpine_sOne n (by omega) k)))) ≤ (k + 1) + 2 * n - 3 := by
  let _ := nontrivial_fin_of_two_le (by omega : 2 ≤ n); induction k with
  | zero =>
    rw [caretEmbed_mkTreePair]
    have h1 := numCarets_caretEmbed_le (allRightBinaryTree n) hβ (mkTreePair (lSpine n 2) (sOne n 0)
      (finCongr (nl_lSpine_sOne n (by omega) 0)))
    have h2 : numCarets (mkTreePair (lSpine n 2) (sOne n 0)
        (finCongr (nl_lSpine_sOne n (by omega) 0))) ≤ 2 :=
      (numCarets_le_of_mkTreePair rfl).trans (by rw [numInternal_lSpine])
    have hint : (allRightBinaryTree n).numInternal = n - 1 := by
      rw [allRightBinaryTree_def, numInternal_allRightTree]
    rw [caretEmbed_mkTreePair, hint] at h1; have := Nat.mul_le_mul_left (n - 1) h2
    change numCarets (mkTreePair ((allRightBinaryTree n).replaceCarets hβ (lSpine n 2))
      ((allRightBinaryTree n).replaceCarets hβ (sOne n 0)) _) ≤ 0 + 1 + 2 * n - 3; omega
  | succ k ih =>
    rw [caretEmbed_mkTreePair]
    let D := (allRightBinaryTree n).replaceCarets hβ (lSpine n (k + 2))
    let R := (allRightBinaryTree n).replaceCarets hβ (sOne n k)
    have hrepD : (allRightBinaryTree n).replaceCarets hβ (lSpine n (k + 1 + 2)) =
        node2 D (allRightTree (Fin 2) (n - 2)) :=
      replaceCarets_allRightBinaryTree_node_zero (by omega) hβ _
    have hrepR : (allRightBinaryTree n).replaceCarets hβ (sOne n (k + 1)) =
        node2 R (allRightTree (Fin 2) (n - 2)) :=
      replaceCarets_allRightBinaryTree_node_zero (by omega) hβ _
    have hAB : D.numLeaves = R.numLeaves := by
      dsimp [D, R]; rw [numLeaves_replaceCarets, numLeaves_replaceCarets,
        nl_lSpine_sOne n (by omega) k]
    rw [mkTreePair_congr_eq (σ₂ := finCongr (by rw [numLeaves_node2, numLeaves_node2, hAB]))
      hrepD hrepR fun _ _ hp ↦ by simp [hp]]
    have hstep := numCarets_node2_right_same D R (allRightTree (Fin 2) (n - 2)) hAB
    have hcongr0 : mkTreePair D R (finCongr hAB) = caretEmbed (allRightBinaryTree n) hβ
        (mkTreePair (lSpine n (k + 2)) (sOne n k) (finCongr (nl_lSpine_sOne n (by omega) k))) := by
      rw [caretEmbed_mkTreePair]; exact mkTreePair_congr_eq rfl rfl fun _ _ hp ↦ by simp [hp]
    rw [hcongr0] at hstep; omega

/-- The claimed caret equality `(n - 1) * caretCount n ω = caretCount 2 (phiStar n hn ω)` fails in
general, as witnessed at `n = 4`. -/
theorem proof_step_1031_counterexample :
    ∃ (n : ℕ) (hn : 2 ≤ n), let _ : NeZero n := ⟨by omega⟩;
      ∃ ω : TnGroup n, (n - 1) * caretCount n ω ≠ caretCount 2 (phiStar n hn ω) := by
  refine ⟨4, by omega, ?_⟩; let _ : NeZero 4 := ⟨by decide⟩
  let _ := nontrivial_fin_of_two_le (n := 4) (by omega)
  let ω_vn : ThompsonGroupVn (Fin 4) := mkTreePair (lSpine 4 2) (sOne 4 0)
    (finCongr (nl_lSpine_sOne 4 (by omega) 0))
  have hmem : ω_vn ∈ thompsonTn (Fin 4) := thompsonFn_le_thompsonTn _
    (mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl))
  let ω : TnGroup 4 := op ⟨ω_vn, hmem⟩; refine ⟨ω, ?_⟩
  have hleft : caretCount 4 ω = 2 := by
    rw [caretCount_def, show ((unop ω : thompsonTn (Fin 4)) : ThompsonGroupVn (Fin 4)) = ω_vn from
      rfl, numCarets_eq_of_isReduced (isReduced_lSpine_sOne (by omega) 0) rfl, numInternal_lSpine]
  have hright_le : caretCount 2 (phiStar 4 (by omega) ω) ≤ 5 := by
    let hβ := numLeaves_allRightBinaryTree 4 (by omega)
    let C₂ : ArityTree (Fin 2) := node2 .leaf .leaf
    let β₀ : ArityTree (Fin 2) := node2 .leaf (node2 .leaf C₂)
    have h2_eq : allRightTree (Fin 2) 2 = node2 .leaf C₂ := by
      rw [allRightTree_two_succ, allRightTree_two_succ, allRightTree_zero]
    have hβ_eq : allRightBinaryTree 4 = β₀ := by
      rw [allRightBinaryTree_def, allRightTree_two_succ, h2_eq]
    have hcor4 : (allRightBinaryTree 4).replaceCarets hβ (.corolla : ArityTree (Fin 4)) = β₀ := by
      have hc4 : (.corolla : ArityTree (Fin 4)) = .node fun a : Fin 4 ↦ if a = 0 then .leaf
          else .leaf := by rw [corolla_def]; congr 1; funext a; split_ifs <;> rfl
      rw [hc4, replaceCarets_allRightBinaryTree_node_zero (by omega) hβ, replaceCarets_leaf, h2_eq]
    have hD₁ : (allRightBinaryTree 4).replaceCarets hβ (lSpine 4 2) =
      node2 β₀ (node2 .leaf C₂) := by
      have h1 : (allRightBinaryTree 4).replaceCarets hβ (lSpine 4 1) = β₀ := by
        change (allRightBinaryTree 4).replaceCarets hβ (.node fun a ↦ if a = 0 then .leaf else
          .leaf) = _; rw [replaceCarets_allRightBinaryTree_node_zero (by omega) hβ,
          replaceCarets_leaf, h2_eq]
      change (allRightBinaryTree 4).replaceCarets hβ (.node fun a ↦ if a = 0 then lSpine 4 1 else
        .leaf) = _; rw [replaceCarets_allRightBinaryTree_node_zero (by omega) hβ, h1, h2_eq]
    have hR₁ : (allRightBinaryTree 4).replaceCarets hβ (sOne 4 0) = node2 .leaf (node2 β₀ C₂) := by
      have hg : ∀ {t₁ t₂ : ArityTree (Fin 2)} (ht : t₁ = t₂) (f₁ : Fin t₁.numLeaves → ArityTree
          (Fin 2)) (f₂ : Fin t₂.numLeaves → ArityTree (Fin 2)), (∀ k h1 h2, f₁ ⟨k, h1⟩ =
            f₂ ⟨k, h2⟩) → t₁.graftLeaves f₁ = t₂.graftLeaves f₂ := by
        intro t₁ t₂ ht f₁ f₂ hf; subst ht; congr 1; funext ⟨k, hk⟩; exact hf k hk hk
      have hrl : ∀ j : Fin (allRightBinaryTree 4).numLeaves,
          ((allRightBinaryTree 4).replaceLeafEquiv hβ j : ℕ) = j.1 :=
        fun j ↦ replaceLeafEquiv_fin_val _ hβ j
      change (allRightBinaryTree 4).replaceCarets hβ (.node fun a : Fin 4 ↦ if a = 1 then .corolla
        else .leaf) = _
      rw [replaceCarets_node, hg hβ_eq _ (fun j ↦ (allRightBinaryTree 4).replaceCarets hβ (if
        ((allRightBinaryTree 4).replaceLeafEquiv hβ ⟨j.1, by rw [hβ_eq]; exact j.2⟩).1 = 1 then
        .corolla else .leaf)) (fun _ _ _ ↦ by simp only [Fin.ext_iff]; rfl), graftLeaves_node2,
        graftLeaves_leaf, graftLeaves_node2, graftLeaves_leaf, graftLeaves_node2, graftLeaves_leaf,
        graftLeaves_leaf]
      simp [hrl, replaceCarets_leaf, hcor4]; rfl
    let T₀ : ArityTree (Fin 2) := node2 β₀ C₂; let T₁ : ArityTree (Fin 2) :=
      node2 .leaf (node2 β₀ .leaf)
    have hβ₀_nl : β₀.numLeaves = 4 := by dsimp [β₀, C₂]; simp [numLeaves_node2, numLeaves_leaf]
    have hT₀_int : T₀.numInternal = 5 := by
      dsimp [T₀, β₀, C₂]; simp [numInternal_node2, numInternal_leaf]
    have hT₀_nl : T₀.numLeaves = 6 := by
      have h := T₀.numLeaves_add_numInternal; rw [hT₀_int, Fintype.card_fin] at h; omega
    have hT₁_nl : T₁.numLeaves = 6 := by
      have h := T₁.numLeaves_add_numInternal
      have hi : T₁.numInternal = 5 := by
        dsimp [T₁, β₀, C₂]; simp [numInternal_node2, numInternal_leaf]
      rw [hi, Fintype.card_fin] at h; omega
    have hcor2 : (.corolla : ArityTree (Fin 2)) = C₂ :=
      corolla_def.trans (by congr 1; funext y; fin_cases y <;> rfl)
    let i₅ : Fin T₀.numLeaves := ⟨5, by omega⟩; let σ := finCongr (hT₀_nl.trans hT₁_nl.symm)
    have hsplit₀ : T₀.splitLeaf i₅ = node2 β₀ (node2 .leaf C₂) := by
      have h12 : (1 : ℕ) < C₂.numLeaves := by
        dsimp [C₂]; rw [numLeaves_node2, numLeaves_leaf]; omega
      rw [splitLeaf_def, graftAtLeaf_node2_r _ _ .corolla _ ⟨1, h12⟩ (by simp [i₅, hβ₀_nl]),
        graftAtLeaf_node2_r _ _ .corolla _ ⟨0, numLeaves_pos _⟩ (by simp [numLeaves_leaf]),
        graftAtLeaf_leaf, hcor2]
    have hsplit₁ : T₁.splitLeaf (σ i₅) = node2 .leaf (node2 β₀ C₂) := by
      have h45 : (4 : ℕ) < (node2 β₀ .leaf).numLeaves := by
        rw [numLeaves_node2, hβ₀_nl, numLeaves_leaf]; omega
      rw [splitLeaf_def, graftAtLeaf_node2_r _ _ .corolla _ ⟨4, h45⟩ (by simp [σ, i₅,
        numLeaves_leaf]),
        graftAtLeaf_node2_r _ _ .corolla _ ⟨0, numLeaves_pos _⟩ (by simp [hβ₀_nl]),
        graftAtLeaf_leaf, hcor2]
    have hord := (isOrderEquiv_splitLeafEquiv_iff T₀ T₁ σ i₅).mpr
      (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl)
    rw [caretCount_def, phiStar_op, MulOpposite.unop_op, coe_caretEmbed_thompsonTn,
      show ((⟨ω_vn, hmem⟩ : thompsonTn (Fin 4)) : ThompsonGroupVn (Fin 4)) = ω_vn from rfl,
      caretEmbed_mkTreePair, mkTreePair_congr_eq (hD₁.trans hsplit₀.symm) (hR₁.trans hsplit₁.symm)
        (fun p₁ p₂ hp ↦ by simpa using hp.trans (ThompsonGroupV.isOrderEquiv_iff.mp hord p₂).symm),
      mkTreePair_splitLeaf T₀ T₁ σ i₅]
    exact (numCarets_le_of_mkTreePair rfl).trans (by rw [hT₀_int])
  rw [hleft]; omega

private lemma counterexample_1034_bounds (n k : ℕ) (hn : 3 ≤ n) [NeZero n] :
    ∃ ω : TnGroup n, k + 2 ≤ 3 * wordLenTn n ω ∧
      wordLenTn 2 (phiStar n (by omega) ω) ≤ 9 * ((k + 1) + 2 * n - 3) + 2 := by
  let _ := nontrivial_fin_of_two_le (by omega : 2 ≤ n)
  let ω_vn : ThompsonGroupVn (Fin n) := mkTreePair (lSpine n (k + 2)) (sOne n k)
    (finCongr (nl_lSpine_sOne n (by omega) k))
  have hmem : ω_vn ∈ thompsonTn (Fin n) := thompsonFn_le_thompsonTn _
    (mkTreePair_mem_thompsonFn_iff.mpr (ThompsonGroupV.isOrderEquiv_iff.mpr fun _ ↦ rfl))
  refine ⟨op ⟨ω_vn, hmem⟩, ?_, ?_⟩
  · have hcarets : ω_vn.numCarets = k + 2 := by
      rw [numCarets_eq_of_isReduced (isReduced_lSpine_sOne hn k) rfl, numInternal_lSpine]
    have h1 := numCarets_le_three_mul_wordLength_finiteGenSetTn (Fin n) ⟨ω_vn, hmem⟩
    rw [wordLenTn_op]; change ω_vn.numCarets ≤ _ at h1; omega
  · let hβ := numLeaves_allRightBinaryTree n (by omega)
    rw [phiStar_op, wordLenTn_op]
    have h1 := wordLength_finiteGenSetTn_le_nine_mul_numCarets_add (Fin 2)
      (caretEmbed_thompsonTn (allRightBinaryTree n) hβ ⟨ω_vn, hmem⟩)
    rw [coe_caretEmbed_thompsonTn, Fintype.card_fin] at h1
    have hcoe : (↑(⟨ω_vn, hmem⟩ : thompsonTn (Fin n)) : ThompsonGroupVn (Fin n)) = ω_vn := rfl
    rw [hcoe] at h1; have h2 := caretEmbed_lSpine_numCarets_le hn hβ k
    change numCarets (caretEmbed (allRightBinaryTree n) hβ ω_vn) ≤ _ at h2; omega

/-- The intermediate linear lower bound `((n - 1) / 45) * wordLenTn n ω - (n - 1)*(n + 3)/15 ≤`
`wordLenTn 2 (phiStar n hn ω)` fails in general (witnessed at `n = 1351`). -/
theorem proof_step_1034_counterexample :
    ∃ (n : ℕ) (hn : 2 ≤ n), let _ : NeZero n := ⟨by omega⟩;
      ∃ ω : TnGroup n, ¬ (((n : ℝ) - 1) / 45 * (wordLenTn n ω : ℝ) -
        ((n : ℝ) - 1) * ((n : ℝ) + 3) / 15 ≤ (wordLenTn 2 (phiStar n hn ω) : ℝ)) := by
  refine ⟨1351, by omega, ?_⟩; let _ : NeZero 1351 := ⟨by decide⟩
  obtain ⟨ω, h1, h2⟩ := counterexample_1034_bounds 1351 199999 (by omega)
  have hwl_nR : (66667 : ℝ) ≤ (wordLenTn 1351 ω : ℝ) := by exact_mod_cast (by omega : 66667 ≤ _)
  have hwl_2R : (wordLenTn 2 (phiStar 1351 (by omega) ω) : ℝ) ≤ 1824293 := by
    exact_mod_cast (by omega : wordLenTn 2 (phiStar 1351 (by omega) ω) ≤ 1824293)
  exact ⟨ω, by linarith⟩

end Papers.arxiv_1803_00866
