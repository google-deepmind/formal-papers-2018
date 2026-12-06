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

public import PaperLib.GroupTheory.Thompson.ArityWordMetric
public import PaperLib.GroupTheory.Thompson.ArityPiecewiseLinear
public import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Definitions, Generators, and Caret-Replacement Embeddings for $F_n$ and $T_n$

Right-action Thompson groups `FnGroup n`, `TnGroup n`, `ThompsonF`, and `ThompsonT`,
$n$-adic and dyadic subdivisions, piecewise-linear realizations, canonical generating sets,
word lengths, minimal caret counts (`numLeaves_allRightTree_fin`), and caret-replacement
homomorphisms (`psiStar`, `phiStar`, `phiStarGeneral`), with `@[simp]` and `_def` bridge lemmas
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1803_00866

open MulOpposite (op unop)
open PaperLib (ArityTree)

/-- **Definition 2.3** (`def1`, `paper00.tex:211-214`): Generalized Thompson's group $F_n$ under
right-action diagrammatic composition. -/
abbrev FnGroup (n : ℕ) [NeZero n] := (ThompsonGroupVn.thompsonFn (Fin n))ᵐᵒᵖ
/-- **Definition 2.6** (`paper00.tex:412-416`): Generalized Thompson's group $T_n$ under
right-action diagrammatic composition. -/
abbrev TnGroup (n : ℕ) [NeZero n] := (ThompsonGroupVn.thompsonTn (Fin n))ᵐᵒᵖ
/-- **Definition 2.2** (`paper00.tex:158-162`): Classical Thompson's group $F = F_2$ under
right-action composition. -/
abbrev ThompsonF := FnGroup 2
/-- **Definition 2.5** (`paper00.tex:343-346`): Classical Thompson's group $T = T_2$ under
right-action composition. -/
abbrev ThompsonT := TnGroup 2

/-- Group isomorphism identifying `ThompsonT` with `(ThompsonGroupV.thompsonT)ᵐᵒᵖ`. -/
def mulEquivThompsonT : ThompsonT ≃* (ThompsonGroupV.thompsonT)ᵐᵒᵖ :=
  MulEquiv.op ThompsonGroupVn.thompsonTnFinTwoEquivThompsonT
@[simp] theorem mulEquivThompsonT_apply (ω : ThompsonT) :
    mulEquivThompsonT ω = op (ThompsonGroupVn.thompsonTnFinTwoEquivThompsonT ω.unop) := by rfl

/-- An $n$-adic subdivision of `[0, 1]` into `M ≥ 1` subintervals. -/
abbrev IsNAdicSubdiv (n M : ℕ) (a : Fin (M + 1) → ℝ) : Prop :=
  ThompsonGroupVn.IsNAdicSubdiv n M a
/-- **Definition 2.1** (`paper00.tex:142-149`): A dyadic subdivision of `[0, 1]` into
`M ≥ 1` subintervals. -/
abbrev IsDyadicSubdiv (M : ℕ) (a : Fin (M + 1) → ℝ) : Prop :=
  ThompsonGroupVn.IsNAdicSubdiv 2 M a

/-- Strict `<` dyadic subdivision condition requiring `ℓ + 1 < 2 ^ k` on every subinterval. -/
def IsStrictLtDyadicSubdiv (M : ℕ) (a : Fin (M + 1) → ℝ) : Prop :=
  0 < M ∧ a 0 = 0 ∧ a ⟨M, Nat.lt_succ_self M⟩ = 1 ∧ StrictMono a ∧
    ∀ i : Fin M, ∃ k ℓ : ℕ, ℓ + 1 < 2 ^ k ∧
      a i.castSucc = (ℓ : ℝ) / (2 : ℝ) ^ k ∧ a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
theorem isStrictLtDyadicSubdiv_def (M : ℕ) (a : Fin (M + 1) → ℝ) :
    IsStrictLtDyadicSubdiv M a = (0 < M ∧ a 0 = 0 ∧ a ⟨M, Nat.lt_succ_self M⟩ = 1 ∧
      StrictMono a ∧ ∀ i : Fin M, ∃ k ℓ : ℕ, ℓ + 1 < 2 ^ k ∧
        a i.castSucc = (ℓ : ℝ) / (2 : ℝ) ^ k ∧
        a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by rfl

/-- Piecewise-linear realization of $F_n$ (`def1`, `paper00.tex:211-214`) as a subgroup of
`unitInterval ≃ₜ unitInterval`. -/
noncomputable abbrev ThompsonFInterval (n : ℕ) (hn : 2 ≤ n) :=
  ThompsonGroupVn.thompsonFnIntervalSubgroup n hn
/-- Piecewise-linear realization of $T_n$ (`paper00.tex:412-416`) as a subgroup of
`UnitAddCircle ≃ₜ UnitAddCircle`. -/
noncomputable abbrev ThompsonTCircle (n : ℕ) (hn : 2 ≤ n) :=
  ThompsonGroupVn.thompsonTnCircleSubgroup n hn

/-- Group isomorphism between `FnGroup n` and `(ThompsonFInterval n hn)ᵐᵒᵖ`. -/
noncomputable def fnGroupEquivInterval (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    FnGroup n ≃* (ThompsonFInterval n hn)ᵐᵒᵖ :=
  MulEquiv.op (ThompsonGroupVn.thompsonFnEquivIntervalSubgroup hn)
@[simp] theorem fnGroupEquivInterval_apply (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : FnGroup n) :
    fnGroupEquivInterval n hn ω =
      op (ThompsonGroupVn.thompsonFnEquivIntervalSubgroup hn ω.unop) := by rfl

/-- Group isomorphism between `TnGroup n` and `(ThompsonTCircle n hn)ᵐᵒᵖ`. -/
noncomputable def tnGroupEquivCircle (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    TnGroup n ≃* (ThompsonTCircle n hn)ᵐᵒᵖ :=
  MulEquiv.op (ThompsonGroupVn.thompsonTnEquivCircleSubgroup hn)
@[simp] theorem tnGroupEquivCircle_apply (n : ℕ) (hn : 2 ≤ n) [NeZero n] (ω : TnGroup n) :
    tnGroupEquivCircle n hn ω =
      op (ThompsonGroupVn.thompsonTnEquivCircleSubgroup hn ω.unop) := by rfl

/-- Nontriviality of `Fin n` whenever `2 ≤ n`. -/
theorem nontrivial_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) :=
  ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
private lemma two_le_of_nontrivial_fin {n : ℕ} [Nontrivial (Fin n)] : 2 ≤ n := by
  have h := Fintype.one_lt_card (α := Fin n); rw [Fintype.card_fin] at h; omega

/-- Canonical generator $x_i \in F_n$ (`i : ℕ`), defaulting to `1` when `n = 1`. -/
def xGen (n : ℕ) [NeZero n] (i : ℕ) : FnGroup n :=
  if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; op (ThompsonGroupVn.xGen (Fin n) i) else 1
theorem xGen_def (n : ℕ) [NeZero n] (i : ℕ) : xGen n i = if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; op (ThompsonGroupVn.xGen (Fin n) i) else 1 := by rfl
@[simp] theorem xGen_eq_op (n : ℕ) [NeZero n] [Nontrivial (Fin n)] (i : ℕ) :
    xGen n i = op (ThompsonGroupVn.xGen (Fin n) i) := by
  rw [xGen_def]; split_ifs <;> [rfl; exact absurd (two_le_of_nontrivial_fin (n := n)) ‹_›]

/-- Canonical torsion generator $c_k \in T_n$ (`k : ℕ`). -/
def cGen (n : ℕ) [NeZero n] (k : ℕ) : TnGroup n := op (ThompsonGroupVn.cGen (Fin n) k)
theorem cGen_def (n : ℕ) [NeZero n] (k : ℕ) :
    cGen n k = op (ThompsonGroupVn.cGen (Fin n) k) := by rfl

/-- Canonical subgroup inclusion `FnGroup n →* TnGroup n`. -/
def fnInclTn (n : ℕ) [NeZero n] : FnGroup n →* TnGroup n :=
  MonoidHom.op (Subgroup.inclusion (ThompsonGroupVn.thompsonFn_le_thompsonTn (Fin n)))
@[simp] theorem fnInclTn_op (n : ℕ) [NeZero n] (g : ThompsonGroupVn.thompsonFn (Fin n)) :
    fnInclTn n (op g) =
      op (Subgroup.inclusion (ThompsonGroupVn.thompsonFn_le_thompsonTn (Fin n)) g) := by rfl

/-- Piecewise-linear generator $A(t) = x_0^{-1} \in F_2$. -/
def genA : FnGroup 2 := (xGen 2 0)⁻¹
theorem genA_def : genA = (xGen 2 0)⁻¹ := by rfl
/-- Piecewise-linear generator $B(t) = x_1^{-1} \in F_2$. -/
def genB : FnGroup 2 := (xGen 2 1)⁻¹
theorem genB_def : genB = (xGen 2 1)⁻¹ := by rfl

/-- Finite generating set $\Sigma_n = \{x_0, \dots, x_{n-1}\}$ of `FnGroup n`. -/
def sigmaFn (n : ℕ) [NeZero n] : Set (FnGroup n) :=
  if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; unop ⁻¹' ThompsonGroupVn.finiteGenSetFn (Fin n) else ∅
@[simp] theorem sigmaFn_eq_preimage (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    sigmaFn n = unop ⁻¹' ThompsonGroupVn.finiteGenSetFn (Fin n) := by
  unfold sigmaFn; split_ifs <;> [rfl; exact absurd (two_le_of_nontrivial_fin (n := n)) ‹_›]

/-- Infinite generating set $\Sigma_n' = \{x_i \mid i \ge 0\}$ of `FnGroup n`. -/
def sigmaFnInf (n : ℕ) [NeZero n] : Set (FnGroup n) :=
  if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; unop ⁻¹' ThompsonGroupVn.infGenSetFn (Fin n) else ∅
@[simp] theorem sigmaFnInf_eq_preimage (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    sigmaFnInf n = unop ⁻¹' ThompsonGroupVn.infGenSetFn (Fin n) := by
  unfold sigmaFnInf; split_ifs <;> [rfl; exact absurd (two_le_of_nontrivial_fin (n := n)) ‹_›]

/-- Finite generating set $\Sigma = \Sigma_n \cup \{c_0\}$ of `TnGroup n`. -/
def sigmaTn (n : ℕ) [NeZero n] : Set (TnGroup n) :=
  if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; unop ⁻¹' ThompsonGroupVn.finiteGenSetTn (Fin n) else ∅
@[simp] theorem sigmaTn_eq_preimage (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    sigmaTn n = unop ⁻¹' ThompsonGroupVn.finiteGenSetTn (Fin n) := by
  unfold sigmaTn; split_ifs <;> [rfl; exact absurd (two_le_of_nontrivial_fin (n := n)) ‹_›]

/-- Infinite generating set $\Sigma' = \Sigma_n' \cup \{c_k \mid k \ge 0\}$ of `TnGroup n`. -/
def sigmaTnInf (n : ℕ) [NeZero n] : Set (TnGroup n) :=
  if h : 2 ≤ n then
    let _ := nontrivial_fin_of_two_le h; unop ⁻¹' ThompsonGroupVn.infGenSetTn (Fin n) else ∅
@[simp] theorem sigmaTnInf_eq_preimage (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    sigmaTnInf n = unop ⁻¹' ThompsonGroupVn.infGenSetTn (Fin n) := by
  unfold sigmaTnInf; split_ifs <;> [rfl; exact absurd (two_le_of_nontrivial_fin (n := n)) ‹_›]

/-- Word length in `FnGroup n` with respect to `sigmaFn n`. -/
noncomputable def wordLenFn (n : ℕ) [NeZero n] (ω : FnGroup n) : ℕ :=
  Group.wordLength (sigmaFn n) ω
theorem wordLenFn_def (n : ℕ) [NeZero n] (ω : FnGroup n) :
    wordLenFn n ω = Group.wordLength (sigmaFn n) ω := by rfl
/-- Word length in `TnGroup n` with respect to `sigmaTn n`. -/
noncomputable def wordLenTn (n : ℕ) [NeZero n] (ω : TnGroup n) : ℕ :=
  Group.wordLength (sigmaTn n) ω
theorem wordLenTn_def (n : ℕ) [NeZero n] (ω : TnGroup n) :
    wordLenTn n ω = Group.wordLength (sigmaTn n) ω := by rfl

private lemma wordLength_op {G : Type*} [Group G] (S : Set G) (g : G) :
    Group.wordLength (unop ⁻¹' S) (op g) = Group.wordLength S g := by
  have h1 : ∀ w : List G, (w.reverse.map op).prod = op w.prod := fun w ↦ by
    induction w with
    | nil => simp
    | cons _ _ ih => simp only [List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih, MulOpposite.op_mul]
  have h2 : ∀ w : List Gᵐᵒᵖ, (w.reverse.map unop).prod = unop w.prod := fun w ↦ by
    induction w with
    | nil => simp
    | cons _ _ ih => simp only [List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih,
        MulOpposite.unop_mul]
  simp only [Group.wordLength_def, Monoid.setWordLength_def]; congr 1; ext k; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.reverse.map unop, ⟨fun a ha ↦ ?_, by rw [h2, hw.2]; rfl⟩, by simp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    rcases Group.mem_symmUnit_iff.mp (hw.1 x (List.mem_reverse.mp hx)) with hxS | hxS | hx1
    · exact Group.subset_symmUnit S hxS
    · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (by simpa using hxS)))
    · rw [hx1]; exact Group.one_mem_symmUnit S
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.reverse.map op, ⟨fun a ha ↦ ?_, by rw [h1, hw.2]⟩, by simp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    rcases Group.mem_symmUnit_iff.mp (hw.1 x (List.mem_reverse.mp hx)) with hxS | hxS | rfl
    · exact Group.subset_symmUnit _ hxS
    · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (by simpa using hxS)))
    · exact Group.one_mem_symmUnit _

@[simp] theorem wordLenFn_op (n : ℕ) [NeZero n] [Nontrivial (Fin n)]
    (g : ThompsonGroupVn.thompsonFn (Fin n)) :
    wordLenFn n (op g) = Group.wordLength (ThompsonGroupVn.finiteGenSetFn (Fin n)) g := by
  rw [wordLenFn_def, sigmaFn_eq_preimage, wordLength_op]
@[simp] theorem wordLenTn_op (n : ℕ) [NeZero n] [Nontrivial (Fin n)]
    (g : ThompsonGroupVn.thompsonTn (Fin n)) :
    wordLenTn n (op g) = Group.wordLength (ThompsonGroupVn.finiteGenSetTn (Fin n)) g := by
  rw [wordLenTn_def, sigmaTn_eq_preimage, wordLength_op]
/-- Minimal number of carets in a reduced tree-pair representative of `ω : TnGroup n`. -/
noncomputable def caretCount (n : ℕ) [NeZero n] (ω : TnGroup n) : ℕ :=
  ThompsonGroupVn.numCarets
    ((ω.unop : ThompsonGroupVn.thompsonTn (Fin n)) : ThompsonGroupVn (Fin n))
theorem caretCount_def (n : ℕ) [NeZero n] (ω : TnGroup n) : caretCount n ω =
    ThompsonGroupVn.numCarets
      ((ω.unop : ThompsonGroupVn.thompsonTn (Fin n)) : ThompsonGroupVn (Fin n)) := by rfl
@[simp] theorem caretCount_op (n : ℕ) [NeZero n] (g : ThompsonGroupVn.thompsonTn (Fin n)) :
    caretCount n (op g) = ThompsonGroupVn.numCarets (g : ThompsonGroupVn (Fin n)) := by rfl
/-- All-right binary tree with `n` leaves (for `1 ≤ n`). -/
def allRightBinaryTree (n : ℕ) : ArityTree (Fin 2) := ArityTree.allRightTree (Fin 2) (n - 1)
theorem allRightBinaryTree_def (n : ℕ) :
    allRightBinaryTree n = ArityTree.allRightTree (Fin 2) (n - 1) := by rfl
theorem numLeaves_allRightBinaryTree (n : ℕ) (hn : 1 ≤ n) :
    (allRightBinaryTree n).numLeaves = Fintype.card (Fin n) := by
  rw [allRightBinaryTree_def, ArityTree.numLeaves_allRightTree, Fintype.card_fin, Fintype.card_fin]
  omega
theorem numLeaves_allRightTree_fin (m l : ℕ) [NeZero m] :
    (ArityTree.allRightTree (Fin m) l).numLeaves = Fintype.card (Fin (l * (m - 1) + 1)) := by
  rw [ArityTree.numLeaves_allRightTree, Fintype.card_fin, Fintype.card_fin]
/-- Caret-replacement homomorphism `psiStar n hn : FnGroup n →* FnGroup 2`. -/
noncomputable def psiStar (n : ℕ) (hn : 2 ≤ n) [NeZero n] : FnGroup n →* FnGroup 2 :=
  MonoidHom.op (ThompsonGroupVn.caretEmbed_thompsonFn (allRightBinaryTree n)
    (numLeaves_allRightBinaryTree n (by omega)))
@[simp] theorem psiStar_op (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (g : ThompsonGroupVn.thompsonFn (Fin n)) :
    psiStar n hn (op g) = op (ThompsonGroupVn.caretEmbed_thompsonFn (allRightBinaryTree n)
      (numLeaves_allRightBinaryTree n (by omega)) g) := by rfl
/-- Caret-replacement homomorphism `phiStar n hn : TnGroup n →* TnGroup 2`. -/
noncomputable def phiStar (n : ℕ) (hn : 2 ≤ n) [NeZero n] : TnGroup n →* TnGroup 2 :=
  MonoidHom.op (ThompsonGroupVn.caretEmbed_thompsonTn (allRightBinaryTree n)
    (numLeaves_allRightBinaryTree n (by omega)))
@[simp] theorem phiStar_op (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (g : ThompsonGroupVn.thompsonTn (Fin n)) :
    phiStar n hn (op g) = op (ThompsonGroupVn.caretEmbed_thompsonTn (allRightBinaryTree n)
      (numLeaves_allRightBinaryTree n (by omega)) g) := by rfl
/-- General caret-replacement homomorphism `TnGroup (l * (m - 1) + 1) →* TnGroup m`. -/
noncomputable def phiStarGeneral (m l : ℕ) (_hm : 2 ≤ m) (_hl : 1 ≤ l) [NeZero m] :
    TnGroup (l * (m - 1) + 1) →* TnGroup m :=
  MonoidHom.op (ThompsonGroupVn.caretEmbed_thompsonTn (ArityTree.allRightTree (Fin m) l)
    (numLeaves_allRightTree_fin m l))
@[simp] theorem phiStarGeneral_op (m l : ℕ) (hm : 2 ≤ m) (hl : 1 ≤ l) [NeZero m]
    (g : ThompsonGroupVn.thompsonTn (Fin (l * (m - 1) + 1))) :
    phiStarGeneral m l hm hl (op g) = op (ThompsonGroupVn.caretEmbed_thompsonTn
      (ArityTree.allRightTree (Fin m) l) (numLeaves_allRightTree_fin m l) g) := by rfl
end Papers.arxiv_1803_00866
