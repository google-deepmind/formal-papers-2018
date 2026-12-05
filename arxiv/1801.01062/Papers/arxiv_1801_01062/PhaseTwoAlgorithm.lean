module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_01062.Defs

/-!
# Phase 2 of the Extending Window Method: Greedy Selection and Weight Functions

Formalization of Phase 2 of the Extending Window Method (EWM) for constructing parallel addition
algorithms in complex numeration systems $(\beta, \mathcal{A})$ from Jan Legerský and Milena
Svobodová, *Construction of Algorithms for Parallel Addition* (`arXiv:1801.01062v2`, Section 4.2).
Starting from a finite weight-coefficient set $\mathcal{Q}_0$ obtained in Phase 1, Phase 2
iteratively shrinks tuple-indexed candidate weight sets $\mathcal{Q}_{[w_0,\ldots,w_{-k}]}$ via a
deterministic greedy covering procedure until every input window has a unique weight coefficient,
yielding a weight function $q : \mathcal{B}^r \to \mathcal{Q}_0$ and a zero-anticipation parallel
conversion $\mathcal{B} \to \mathcal{A}$.

## Main declarations

- **Phase 2 candidate families**: `IsPhaseTwoFamily`, `IsPhaseTwoFamily.subset_zero`,
  `IsPhaseTwoFamily.cover_zero`, `IsPhaseTwoFamily.subset_succ`, `IsPhaseTwoFamily.cover_succ`,
  `IsPhaseTwoFamily.subset_of_le`, `IsPhaseTwoFamily.subset_base`, `IsPhaseTwoFamily.nonempty`.
- **Greedy minimal-set selection**: `candSet`, `centerOfGravity`, `complexLexMin`,
  `minimalStepChoice`, `minimalSetLoop`, `minimalSet`, `minimalSet_subset`, `minimalSet_covers`,
  `minimalSetCenterOfGravity`, `minimalSetFamily`, `isPhaseTwoFamily_minimalSetFamily`,
  `isPhaseTwoFamily_minimalSetFamily_of_isWeightCoeffSet`,
  `exists_phaseTwoFamily_of_weightCoeffSet`, `exists_phaseTwoFamily_of_isWeightCoeffSet`.
- **Convergence, extracted weight functions, soundness, and parallel conversions**:
  `PhaseTwoConvergesAt`, `PhaseTwoConvergesAt.mono`, `phaseTwoConvergesAt_of_card_le_one`,
  `PhaseTwoConverges`, `phaseTwoWeightFunction`, `phaseTwoWeightFunction_sound`,
  `phaseTwoWeightFunction_sound_of_card_le_one`, `isWeightFunction_phaseTwoWeightFunction`,
  `zero_mem_phaseTwoFamily_zero_of_unique_zero_cover`,
  `isParallelConversion_of_phaseTwoConvergesAt`,
  `allowsParallelAdditionZeroAnticipation_of_phaseTwoConvergesAt`, `sum_pow_succ_mul_pred`,
  `phaseTwoConvergesAt_minimalSetFamily_not_isWeightFunction`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 4.2 (Algorithm 3)**:
  `IsPhaseTwoFamily`, `IsPhaseTwoFamily.subset_of_le`, `IsPhaseTwoFamily.nonempty`,
  `PhaseTwoConvergesAt`, `PhaseTwoConverges`, `phaseTwoWeightFunction`,
  `phaseTwoWeightFunction_sound`, `isWeightFunction_phaseTwoWeightFunction`,
  `zero_mem_phaseTwoFamily_zero_of_unique_zero_cover`,
  `isParallelConversion_of_phaseTwoConvergesAt`,
  `allowsParallelAdditionZeroAnticipation_of_phaseTwoConvergesAt`, `sum_pow_succ_mul_pred`,
  `phaseTwoConvergesAt_minimalSetFamily_not_isWeightFunction`.
- **Section 4.2, greedy selection (Algorithm 4)**: `candSet`, `centerOfGravity`,
  `complexLexMin`, `minimalStepChoice`, `minimalSetLoop`, `minimalSet`, `minimalSet_subset`,
  `minimalSet_covers`, `minimalSetCenterOfGravity`, `minimalSetFamily`,
  `isPhaseTwoFamily_minimalSetFamily`, `exists_phaseTwoFamily_of_weightCoeffSet`,
  `exists_phaseTwoFamily_of_isWeightCoeffSet`.

## Formalization Notes

In `arXiv:1801.01062v2`, Algorithm 3 combined with Algorithm 4 specifies as output a weight
function (Definition 4.2, requiring $q(0,\ldots,0) = 0$) whenever every
$\mathcal{Q}_{[w_0,\ldots,w_{-(r-1)}]}$ has cardinality $1$, without enforcing
$0 \in \mathcal{Q}_{[0,\ldots,0]}$. On $\beta = -3$, $\mathcal{A} = \{0,1,3,4,5,6,7\}$,
$\mathcal{B} = \mathcal{A} + \mathcal{A}$, and $\mathcal{Q}_0 = \{-3,-2,-1,0,1,2\}$, Phase 2
converges at $r = 2$ with $\mathcal{Q}_{[0,0]} = \{1\}$ for every tie-breaking score
(`phaseTwoConvergesAt_minimalSetFamily_not_isWeightFunction`); hence our soundness theorems include
the explicit hypothesis `(0 : ℂ) ∈ Qset k (fun _ ↦ 0)`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open scoped Pointwise

section PhaseTwoFamily

/-- A family `Qset` of candidate weight-coefficient sets for Phase 2 of the Extending Window
Method over base `β`, target alphabet `A`, input alphabet `B`, and initial weight-coefficient
set `Q₀`: for length `1`, `Qset 0 w ⊆ Q₀` covers `w 0 + Q₀` into `A + β • Qset 0 w`; for
length `k + 2`, `Qset (k + 1) w` shrinks from the prefix set `Qset k (w ∘ castSucc)` and covers
`w 0 + Qset k (w ∘ succ)` into `A + β • Qset (k + 1) w`. -/
def IsPhaseTwoFamily (β : ℂ) (A B : Set ℂ) (Q₀ : Finset ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) : Prop :=
  (∀ w : Fin 1 → ℂ, w 0 ∈ B →
    Qset 0 w ⊆ Q₀ ∧ ∀ qPrev ∈ Q₀, ∃ qCur ∈ Qset 0 w, w 0 + qPrev - β * qCur ∈ A) ∧
  ∀ k : ℕ, ∀ w : Fin (k + 2) → ℂ, (∀ i, w i ∈ B) →
    Qset (k + 1) w ⊆ Qset k (fun i ↦ w i.castSucc) ∧
    ∀ qPrev ∈ Qset k (fun i ↦ w i.succ),
      ∃ qCur ∈ Qset (k + 1) w, w 0 + qPrev - β * qCur ∈ A
/-- Definitional unfolding of `IsPhaseTwoFamily`. -/
lemma isPhaseTwoFamily_def (β : ℂ) (A B : Set ℂ) (Q₀ : Finset ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) :
    IsPhaseTwoFamily β A B Q₀ Qset =
      ((∀ w : Fin 1 → ℂ, w 0 ∈ B →
        Qset 0 w ⊆ Q₀ ∧ ∀ qPrev ∈ Q₀, ∃ qCur ∈ Qset 0 w, w 0 + qPrev - β * qCur ∈ A) ∧
      ∀ k : ℕ, ∀ w : Fin (k + 2) → ℂ, (∀ i, w i ∈ B) →
        Qset (k + 1) w ⊆ Qset k (fun i ↦ w i.castSucc) ∧
        ∀ qPrev ∈ Qset k (fun i ↦ w i.succ),
          ∃ qCur ∈ Qset (k + 1) w, w 0 + qPrev - β * qCur ∈ A) := rfl
/-- Characterization of `IsPhaseTwoFamily`. -/
@[grind =] theorem isPhaseTwoFamily_iff {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} :
    IsPhaseTwoFamily β A B Q₀ Qset ↔
      (∀ w : Fin 1 → ℂ, w 0 ∈ B →
        Qset 0 w ⊆ Q₀ ∧ ∀ qPrev ∈ Q₀, ∃ qCur ∈ Qset 0 w, w 0 + qPrev - β * qCur ∈ A) ∧
      ∀ k : ℕ, ∀ w : Fin (k + 2) → ℂ, (∀ i, w i ∈ B) →
        Qset (k + 1) w ⊆ Qset k (fun i ↦ w i.castSucc) ∧
        ∀ qPrev ∈ Qset k (fun i ↦ w i.succ),
          ∃ qCur ∈ Qset (k + 1) w, w 0 + qPrev - β * qCur ∈ A := .rfl

/-- Base-step inclusion `Qset 0 w ⊆ Q₀` for a Phase 2 family. -/
theorem IsPhaseTwoFamily.subset_zero {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {w : Fin 1 → ℂ} (hw : w 0 ∈ B) : Qset 0 w ⊆ Q₀ := (hP.1 w hw).1
/-- Base-step covering property of `Qset 0 w` over `w 0 + Q₀`. -/
theorem IsPhaseTwoFamily.cover_zero {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {w : Fin 1 → ℂ} (hw : w 0 ∈ B) {qPrev : ℂ} (hq : qPrev ∈ Q₀) :
    ∃ qCur ∈ Qset 0 w, w 0 + qPrev - β * qCur ∈ A := (hP.1 w hw).2 qPrev hq
/-- Inductive inclusion `Qset (k + 1) w ⊆ Qset k (fun i ↦ w i.castSucc)` for a Phase 2 family. -/
theorem IsPhaseTwoFamily.subset_succ {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} {w : Fin (k + 2) → ℂ} (hw : ∀ i, w i ∈ B) :
    Qset (k + 1) w ⊆ Qset k (fun i ↦ w i.castSucc) := (hP.2 k w hw).1
/-- Inductive covering property of `Qset (k + 1) w` over `w 0 + Qset k (fun i ↦ w i.succ)`. -/
theorem IsPhaseTwoFamily.cover_succ {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} {w : Fin (k + 2) → ℂ} (hw : ∀ i, w i ∈ B)
    {qPrev : ℂ} (hq : qPrev ∈ Qset k (fun i ↦ w i.succ)) :
    ∃ qCur ∈ Qset (k + 1) w, w 0 + qPrev - β * qCur ∈ A := (hP.2 k w hw).2 qPrev hq

/-- Monotonicity of a Phase 2 family along prefix truncation: for `i ≤ j` and `w` taking values
in `B`, `Qset j w` is a subset of `Qset i` evaluated on the length-`i + 1` prefix of `w`. -/
theorem IsPhaseTwoFamily.subset_of_le {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {i j : ℕ} (hij : i ≤ j) (w : Fin (j + 1) → ℂ) (hw : ∀ m, w m ∈ B) :
    Qset j w ⊆ Qset i (fun m ↦ w ⟨m.1, by omega⟩) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    rw [show (fun m : Fin 1 ↦ w ⟨m.1, by omega⟩) = w from funext fun m ↦ congrArg w (Fin.ext rfl)]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [show (fun m : Fin (j + 2) ↦ w ⟨m.1, by omega⟩) = w from
        funext fun m ↦ congrArg w (Fin.ext rfl)]
    · have hsub2 := ih (Nat.lt_succ_iff.mp hlt) (fun m ↦ w m.castSucc) (fun m ↦ hw m.castSucc)
      have hfun : (fun m : Fin (i + 1) ↦ w (⟨m.1, by omega⟩ : Fin (j + 1)).castSucc) =
          fun m : Fin (i + 1) ↦ w ⟨m.1, by omega⟩ :=
        funext fun m ↦ congrArg w (Fin.ext (Fin.val_castSucc _))
      exact (hP.subset_succ hw).trans (hfun ▸ hsub2)
/-- Every set `Qset k w` in a Phase 2 family is contained in the initial set `Q₀`. -/
theorem IsPhaseTwoFamily.subset_base {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} (w : Fin (k + 1) → ℂ) (hw : ∀ i, w i ∈ B) : Qset k w ⊆ Q₀ :=
  (hP.subset_of_le (Nat.zero_le k) w hw).trans
    (hP.subset_zero (w := fun m : Fin 1 ↦ w ⟨m.1, by omega⟩) (hw ⟨0, by omega⟩))
/-- For nonempty `Q₀`, every `Qset k w` in a Phase 2 family is nonempty on `B`-tuples `w`. -/
theorem IsPhaseTwoFamily.nonempty {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ}
    (hP : IsPhaseTwoFamily β A B Q₀ Qset) (hQ₀ : Q₀.Nonempty) :
    ∀ (k : ℕ) (w : Fin (k + 1) → ℂ), (∀ i, w i ∈ B) → (Qset k w).Nonempty
  | 0, _, hw => let ⟨_, hq₀⟩ := hQ₀; let ⟨qCur, hmem, _⟩ := hP.cover_zero (hw 0) hq₀; ⟨qCur, hmem⟩
  | k + 1, w, hw =>
    let ⟨_, hqPrev⟩ := hP.nonempty hQ₀ k (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
    let ⟨qCur, hmem, _⟩ := hP.cover_succ hw hqPrev; ⟨qCur, hmem⟩

end PhaseTwoFamily

section MinimalSet

/-- The candidate subset of `QPrev` consisting of coefficients `q₀` covering `x` modulo `β` into
`A`, i.e., `x - β * q₀ ∈ A`. -/
noncomputable def candSet (β : ℂ) (A : Set ℂ) (QPrev : Finset ℂ) (x : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun q₀ ↦ x - β * q₀ ∈ A) (Classical.decPred _) QPrev
/-- Definitional unfolding of `candSet`. -/
lemma candSet_def (β : ℂ) (A : Set ℂ) (QPrev : Finset ℂ) (x : ℂ) :
    candSet β A QPrev x =
      @Finset.filter ℂ (fun q₀ ↦ x - β * q₀ ∈ A) (Classical.decPred _) QPrev := rfl
/-- Membership characterization for `candSet`. -/
@[simp, grind =] theorem mem_candSet_iff {β : ℂ} {A : Set ℂ} {QPrev : Finset ℂ} {x q₀ : ℂ} :
    q₀ ∈ candSet β A QPrev x ↔ q₀ ∈ QPrev ∧ x - β * q₀ ∈ A := by
  classical simp only [candSet, Finset.mem_filter]

/-- Center of gravity `(∑ q ∈ S, q) / S.card` of a finite complex set `S`, guarded to `0` when
`S` is empty. -/
noncomputable def centerOfGravity (S : Finset ℂ) : ℂ :=
  if S.Nonempty then (∑ q ∈ S, q) / (S.card : ℂ) else 0
/-- Definitional unfolding of `centerOfGravity`. -/
lemma centerOfGravity_def (S : Finset ℂ) :
    centerOfGravity S = if S.Nonempty then (∑ q ∈ S, q) / (S.card : ℂ) else 0 := rfl

/-- Lexicographically smallest element `(re, im)` of a nonempty finite set `S : Finset ℂ`. -/
noncomputable def complexLexMin (S : Finset ℂ) (hS : S.Nonempty) : ℂ :=
  let x₀ : ℝ := (S.image Complex.re).min' (hS.image Complex.re)
  let Sx : Finset ℂ := S.filter (fun z ↦ z.re = x₀)
  have hx₀ : x₀ ∈ S.image Complex.re := Finset.min'_mem _ (hS.image Complex.re)
  have hSx : Sx.Nonempty := by
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx₀; exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzx⟩⟩
  ⟨x₀, (Sx.image Complex.im).min' (hSx.image Complex.im)⟩

/-- `complexLexMin S hS` belongs to `S`. -/
theorem complexLexMin_mem {S : Finset ℂ} (hS : S.Nonempty) : complexLexMin S hS ∈ S := by
  dsimp only [complexLexMin]
  set x₀ : ℝ := (S.image Complex.re).min' (hS.image Complex.re)
  set Sx : Finset ℂ := S.filter (fun z ↦ z.re = x₀)
  have hSx : Sx.Nonempty := by
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image Complex.re))
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hzx⟩⟩
  obtain ⟨z, hzSx, hzim⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hSx.image Complex.im))
  obtain ⟨hzS, hzre⟩ := Finset.mem_filter.mp hzSx
  have hz_eq : (⟨x₀, (Sx.image Complex.im).min' (hSx.image Complex.im)⟩ : ℂ) = z :=
    Complex.ext hzre.symm hzim.symm
  rwa [hz_eq]
/-- `complexLexMin S hS` minimizes the real part over `S`. -/
theorem complexLexMin_re_le {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} (hz : z ∈ S) :
    (complexLexMin S hS).re ≤ z.re :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem Complex.re hz)
/-- Among elements of `S` with minimal real part, `complexLexMin S hS` minimizes `im`. -/
theorem complexLexMin_im_le {S : Finset ℂ} (hS : S.Nonempty) {z : ℂ} (hz : z ∈ S)
    (hre : z.re = (complexLexMin S hS).re) : (complexLexMin S hS).im ≤ z.im := by
  dsimp only [complexLexMin] at hre ⊢
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Complex.im (Finset.mem_filter.mpr ⟨hz, hre⟩))

/-- Single deterministic selection step of the Phase 2 greedy minimal-set construction: choose the
lexicographically smallest element across minimal-cardinality sets in `D` minimizing
`score Qcur`. -/
noncomputable def minimalStepChoice (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) (hD : D.Nonempty)
    (hU : ((D.filter
      (fun s ↦ s.card = (D.image Finset.card).min' (hD.image Finset.card))).biUnion id).Nonempty) :
    ℂ :=
  let m : ℕ := (D.image Finset.card).min' (hD.image Finset.card)
  let U : Finset ℂ := (D.filter (fun s ↦ s.card = m)).biUnion id
  let minScore : ℝ := (U.image (score Qcur)).min' (hU.image (score Qcur))
  let T : Finset ℂ := U.filter (fun q ↦ score Qcur q = minScore)
  have hT : T.Nonempty := by
    obtain ⟨q, hqU, hqs⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hU.image (score Qcur)))
    exact ⟨q, Finset.mem_filter.mpr ⟨hqU, hqs⟩⟩
  complexLexMin T hT
/-- `minimalStepChoice` selects an element from the union of minimal-cardinality sets in `D`. -/
theorem minimalStepChoice_mem (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) (hD : D.Nonempty)
    (hU : ((D.filter
      (fun s ↦ s.card = (D.image Finset.card).min' (hD.image Finset.card))).biUnion id).Nonempty) :
    minimalStepChoice score Qcur D hD hU ∈
      (D.filter (fun s ↦ s.card = (D.image Finset.card).min' (hD.image Finset.card))).biUnion
        id := by
  dsimp only [minimalStepChoice]; exact (Finset.mem_filter.mp (complexLexMin_mem _)).1

/-- Greedy loop of the Phase 2 minimal-set construction, adding one selected element `q` per step
and filtering out every candidate set `s ∈ D` hit by `q`. -/
noncomputable def minimalSetLoop (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) : Finset ℂ :=
  if hD : D.Nonempty then
    let m : ℕ := (D.image Finset.card).min' (hD.image Finset.card)
    let U : Finset ℂ := (D.filter (fun s ↦ s.card = m)).biUnion id
    if hU : U.Nonempty then
      let q : ℂ := minimalStepChoice score Qcur D hD hU
      let Qcur' : Finset ℂ := insert q Qcur
      let D' : Finset (Finset ℂ) := D.filter (fun s ↦ Disjoint s Qcur')
      minimalSetLoop score Qcur' D'
    else Qcur
  else Qcur
termination_by D.card
decreasing_by
  obtain ⟨s, hsD', hqs⟩ := Finset.mem_biUnion.mp (minimalStepChoice_mem score Qcur D hD hU)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hsD'' : s ∈ D' := by dsimp only [D']; rw [heq]; exact (Finset.mem_filter.mp hsD').1
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hsD'').2 hqs (Finset.mem_insert_self q Qcur)

private theorem subset_minimalSetLoop (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) : Qcur ⊆ minimalSetLoop score Qcur D := by
  fun_induction minimalSetLoop score Qcur D with
  | case1 _ _ _ _ _ _ _ _ _ ih => exact fun _ hx ↦ ih (Finset.mem_insert_of_mem hx)
  | case2 | case3 => exact Finset.Subset.rfl

private theorem minimalSetLoop_subset (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) :
    minimalSetLoop score Qcur D ⊆ Qcur ∪ D.biUnion id := by
  fun_induction minimalSetLoop score Qcur D with
  | case1 Qcur D hD m U hU q Qcur' D' ih =>
    intro x hx
    rcases Finset.mem_union.mp (ih hx) with hxQ | hxD'
    · rcases Finset.mem_insert.mp hxQ with rfl | hxQ0
      · obtain ⟨s, hsD', hqs⟩ := Finset.mem_biUnion.mp (minimalStepChoice_mem score Qcur D hD hU)
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, (Finset.mem_filter.mp hsD').1, hqs⟩)
      · exact Finset.mem_union_left _ hxQ0
    · obtain ⟨s, hsD', hxs⟩ := Finset.mem_biUnion.mp hxD'
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, (Finset.mem_filter.mp hsD').1, hxs⟩)
  | case2 | case3 => exact Finset.subset_union_left

private theorem minimalSetLoop_covers (score : Finset ℂ → ℂ → ℝ)
    (Qcur : Finset ℂ) (D : Finset (Finset ℂ)) (hD_ne : ∀ s ∈ D, s.Nonempty) :
    ∀ s ∈ D, ∃ q ∈ minimalSetLoop score Qcur D, q ∈ s := by
  fun_induction minimalSetLoop score Qcur D with
  | case1 Qcur D hD m U hU q Qcur' D' ih =>
    intro s hsD
    by_cases hdisj : Disjoint s Qcur'
    · exact ih (fun t ht ↦ hD_ne t (Finset.mem_filter.mp ht).1) s
        (Finset.mem_filter.mpr ⟨hsD, hdisj⟩)
    · obtain ⟨x, hxs, hxQ'⟩ := Finset.not_disjoint_iff.mp hdisj
      exact ⟨x, subset_minimalSetLoop score Qcur' D' hxQ', hxs⟩
  | case2 Qcur D hD m U hU =>
    exfalso
    obtain ⟨s, hsD, hscard⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hD.image Finset.card))
    obtain ⟨x, hxs⟩ := hD_ne s hsD
    exact hU ⟨x, Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hsD, hscard⟩, hxs⟩⟩
  | case3 _ _ hD => exact fun s hsD ↦ (hD ⟨s, hsD⟩).elim

/-- One-step Phase 2 greedy selection producing a subset of `QPrev` that covers `w₀ + QCarry`
modulo `β` into `A`, parameterized by the scoring function `score : Finset ℂ → ℂ → ℝ`. -/
noncomputable def minimalSet (β : ℂ) (A : Set ℂ) (w₀ : ℂ) (QCarry QPrev : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) : Finset ℂ :=
  let D₀ : Finset (Finset ℂ) := (QCarry.image (fun qPrev ↦ w₀ + qPrev)).image (candSet β A QPrev)
  let QInit : Finset ℂ := D₀.biUnion (fun s ↦ if s.card = 1 then s else ∅)
  minimalSetLoop score QInit (D₀.filter (fun s ↦ Disjoint s QInit))
/-- Definitional unfolding of `minimalSet`. -/
lemma minimalSet_def (β : ℂ) (A : Set ℂ) (w₀ : ℂ) (QCarry QPrev : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) :
    minimalSet β A w₀ QCarry QPrev score =
      let D₀ := (QCarry.image (fun qPrev ↦ w₀ + qPrev)).image (candSet β A QPrev)
      let QInit := D₀.biUnion (fun s ↦ if s.card = 1 then s else ∅)
      minimalSetLoop score QInit (D₀.filter (fun s ↦ Disjoint s QInit)) := rfl

/-- The set produced by `minimalSet` is always a subset of the previous candidate set `QPrev`. -/
theorem minimalSet_subset (β : ℂ) (A : Set ℂ) (w₀ : ℂ) (QCarry QPrev : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) : minimalSet β A w₀ QCarry QPrev score ⊆ QPrev := by
  dsimp only [minimalSet]; intro q hq
  rcases Finset.mem_union.mp (minimalSetLoop_subset score _ _ hq) with hqInit | hqD₁
  · obtain ⟨s, hsD₀, hqs⟩ := Finset.mem_biUnion.mp hqInit
    split_ifs at hqs with hcard
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hsD₀; exact (mem_candSet_iff.mp hqs).1
    · exact (Finset.notMem_empty q hqs).elim
  · obtain ⟨s, hsD₁, hqs⟩ := Finset.mem_biUnion.mp hqD₁
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hsD₁).1
    exact (mem_candSet_iff.mp hqs).1

/-- If `QPrev` covers `w₀ + QCarry` modulo `β` into `A`, then `minimalSet` also covers
`w₀ + QCarry` modulo `β` into `A`. -/
theorem minimalSet_covers {β : ℂ} {A : Set ℂ} {w₀ : ℂ} {QCarry QPrev : Finset ℂ}
    (score : Finset ℂ → ℂ → ℝ)
    (hcov : ∀ qPrev ∈ QCarry, ∃ qCur ∈ QPrev, w₀ + qPrev - β * qCur ∈ A) :
    ∀ qPrev ∈ QCarry,
      ∃ qCur ∈ minimalSet β A w₀ QCarry QPrev score, w₀ + qPrev - β * qCur ∈ A := by
  dsimp only [minimalSet]
  set D₀ : Finset (Finset ℂ) := (QCarry.image (fun qPrev ↦ w₀ + qPrev)).image (candSet β A QPrev)
  set QInit : Finset ℂ := D₀.biUnion (fun s ↦ if s.card = 1 then s else ∅)
  set D₁ : Finset (Finset ℂ) := D₀.filter (fun s ↦ Disjoint s QInit)
  have hD₀_ne : ∀ s ∈ D₀, s.Nonempty := fun s hsD₀ ↦ by
    obtain ⟨_, hxX, rfl⟩ := Finset.mem_image.mp hsD₀
    obtain ⟨qPrev, hqPrev, rfl⟩ := Finset.mem_image.mp hxX
    obtain ⟨qCur, hqCur, hA⟩ := hcov qPrev hqPrev
    exact ⟨qCur, mem_candSet_iff.mpr ⟨hqCur, hA⟩⟩
  intro qPrev hqPrev
  let s : Finset ℂ := candSet β A QPrev (w₀ + qPrev)
  have hsD₀ : s ∈ D₀ :=
    Finset.mem_image.mpr ⟨w₀ + qPrev, Finset.mem_image.mpr ⟨qPrev, hqPrev, rfl⟩, rfl⟩
  by_cases hdisj : Disjoint s QInit
  · obtain ⟨qCur, hqLoop, hqs⟩ := minimalSetLoop_covers score QInit D₁
      (fun t ht ↦ hD₀_ne t (Finset.mem_filter.mp ht).1) s (Finset.mem_filter.mpr ⟨hsD₀, hdisj⟩)
    exact ⟨qCur, hqLoop, (mem_candSet_iff.mp hqs).2⟩
  · obtain ⟨qCur, hqs, hqInit⟩ := Finset.not_disjoint_iff.mp hdisj
    exact ⟨qCur, subset_minimalSetLoop score QInit D₁ hqInit, (mem_candSet_iff.mp hqs).2⟩

/-- Specialization of `minimalSet` scoring candidates by Euclidean distance to the center of
gravity of the current selection. -/
noncomputable def minimalSetCenterOfGravity (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) : Finset ℂ :=
  minimalSet β A w₀ QCarry QPrev (fun S q ↦ ‖q - centerOfGravity S‖)
/-- Definitional unfolding of `minimalSetCenterOfGravity`. -/
lemma minimalSetCenterOfGravity_def (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) :
    minimalSetCenterOfGravity β A w₀ QCarry QPrev =
      minimalSet β A w₀ QCarry QPrev (fun S q ↦ ‖q - centerOfGravity S‖) := rfl
/-- `minimalSetCenterOfGravity` returns a subset of `QPrev`. -/
theorem minimalSetCenterOfGravity_subset (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) : minimalSetCenterOfGravity β A w₀ QCarry QPrev ⊆ QPrev :=
  minimalSet_subset β A w₀ QCarry QPrev _
/-- `minimalSetCenterOfGravity` preserves the covering property of `QPrev` over `w₀ + QCarry`. -/
theorem minimalSetCenterOfGravity_covers {β : ℂ} {A : Set ℂ} {w₀ : ℂ} {QCarry QPrev : Finset ℂ}
    (hcov : ∀ qPrev ∈ QCarry, ∃ qCur ∈ QPrev, w₀ + qPrev - β * qCur ∈ A) :
    ∀ qPrev ∈ QCarry,
      ∃ qCur ∈ minimalSetCenterOfGravity β A w₀ QCarry QPrev, w₀ + qPrev - β * qCur ∈ A :=
  minimalSet_covers _ hcov

/-- Inductive Phase 2 family built by iterating `minimalSet` from an initial weight-coefficient
set `Q₀`. -/
noncomputable def minimalSetFamily (β : ℂ) (A : Set ℂ) (Q₀ : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ
  | 0, w => minimalSet β A (w 0) Q₀ Q₀ score
  | k + 1, w => minimalSet β A (w 0) (minimalSetFamily β A Q₀ score k (fun i ↦ w i.succ))
      (minimalSetFamily β A Q₀ score k (fun i ↦ w i.castSucc)) score

private noncomputable def minimalSetCarry (β : ℂ) (A : Set ℂ) (Q₀ : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ
  | 0, _ => Q₀ | k + 1, w => minimalSetFamily β A Q₀ score k (fun i ↦ w i.succ)
private noncomputable def minimalSetPrev (β : ℂ) (A : Set ℂ) (Q₀ : Finset ℂ)
    (score : Finset ℂ → ℂ → ℝ) : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ
  | 0, _ => Q₀ | k + 1, w => minimalSetFamily β A Q₀ score k (fun i ↦ w i.castSucc)

private theorem minimalSetFamily_spec {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (score : Finset ℂ → ℂ → ℝ)
    (hQ₀ : ∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A) :
    ∀ (k : ℕ) (w : Fin (k + 1) → ℂ), (∀ i, w i ∈ B) →
      minimalSetFamily β A Q₀ score k w ⊆ minimalSetPrev β A Q₀ score k w ∧
      ∀ qPrev ∈ minimalSetCarry β A Q₀ score k w,
        ∃ qCur ∈ minimalSetFamily β A Q₀ score k w, w 0 + qPrev - β * qCur ∈ A
  | 0, w, hw => ⟨minimalSet_subset _ _ _ _ _ _, minimalSet_covers score (hQ₀ (w 0) (hw 0))⟩
  | k + 1, w, hw => by
    let wCast : Fin (k + 1) → ℂ := fun i ↦ w i.castSucc
    let wSucc : Fin (k + 1) → ℂ := fun i ↦ w i.succ
    have hCarrySub : minimalSetCarry β A Q₀ score (k + 1) w ⊆
        minimalSetCarry β A Q₀ score k wCast := by
      cases k with
      | zero => exact (minimalSetFamily_spec score hQ₀ 0 wSucc fun i ↦ hw i.succ).1
      | succ m =>
        have heq : (fun i : Fin (m + 1) ↦ wSucc i.castSucc) =
            (fun i : Fin (m + 1) ↦ wCast i.succ) := funext fun i ↦ congrArg w (Fin.ext rfl)
        have hsub := (minimalSetFamily_spec score hQ₀ (m + 1) wSucc fun i ↦ hw i.succ).1
        dsimp only [minimalSetCarry, minimalSetPrev] at hsub ⊢; rwa [heq] at hsub
    exact ⟨minimalSet_subset _ _ _ _ _ _, minimalSet_covers score fun qPrev hqPrev ↦
      (minimalSetFamily_spec score hQ₀ k wCast fun i ↦ hw i.castSucc).2 qPrev (hCarrySub hqPrev)⟩

/-- Iterating `minimalSet` from any `Q₀` covering `B + Q₀` into `A + β • Q₀` produces a Phase 2
family `IsPhaseTwoFamily β A B Q₀`. -/
theorem isPhaseTwoFamily_minimalSetFamily {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (score : Finset ℂ → ℂ → ℝ)
    (hQ₀ : ∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A) :
    IsPhaseTwoFamily β A B Q₀ (minimalSetFamily β A Q₀ score) :=
  ⟨fun w hw ↦ minimalSetFamily_spec score hQ₀ 0 w (fun i ↦ Fin.eq_zero i ▸ hw),
   fun k w hw ↦ minimalSetFamily_spec score hQ₀ (k + 1) w hw⟩
/-- Existence of a Phase 2 family whenever `Q₀` satisfies the weight-coefficient covering property
`∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A`. -/
theorem exists_phaseTwoFamily_of_weightCoeffSet {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (hQ₀ : ∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A) :
    ∃ Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ, IsPhaseTwoFamily β A B Q₀ Qset :=
  ⟨minimalSetFamily β A Q₀ (fun S q ↦ ‖q - centerOfGravity S‖),
    isPhaseTwoFamily_minimalSetFamily _ hQ₀⟩

private lemma cover_of_isWeightCoeffSet {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (hQ₀ : IsWeightCoeffSet β A B (Q₀ : Set ℂ)) :
    ∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A := fun b hb qPrev hqPrev ↦ by
  obtain ⟨a, ha, _, ⟨qCur, hqCur, rfl⟩, heq⟩ :=
    hQ₀.2.2.2 (Set.add_mem_add hb (Finset.mem_coe.mpr hqPrev))
  exact ⟨qCur, Finset.mem_coe.mp hqCur, by dsimp only at heq; rwa [← heq, smul_eq_mul,
    add_sub_cancel_right]⟩

/-- Iterating `minimalSet` from any finite weight-coefficient set `Q₀` satisfying
`IsWeightCoeffSet β A B (Q₀ : Set ℂ)` produces a valid Phase 2 family. -/
theorem isPhaseTwoFamily_minimalSetFamily_of_isWeightCoeffSet {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (score : Finset ℂ → ℂ → ℝ) (hQ₀ : IsWeightCoeffSet β A B (Q₀ : Set ℂ)) :
    IsPhaseTwoFamily β A B Q₀ (minimalSetFamily β A Q₀ score) :=
  isPhaseTwoFamily_minimalSetFamily score (cover_of_isWeightCoeffSet hQ₀)
/-- Every finite weight-coefficient set `Q₀` satisfying `IsWeightCoeffSet β A B (Q₀ : Set ℂ)`
admits an Extending Window Method Phase 2 family `IsPhaseTwoFamily β A B Q₀ Qset`. -/
theorem exists_phaseTwoFamily_of_isWeightCoeffSet {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    (hQ₀ : IsWeightCoeffSet β A B (Q₀ : Set ℂ)) :
    ∃ Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ, IsPhaseTwoFamily β A B Q₀ Qset :=
  exists_phaseTwoFamily_of_weightCoeffSet (cover_of_isWeightCoeffSet hQ₀)

end MinimalSet

section ConvergenceAndSoundness

/-- Phase 2 converges at depth `k` (window length `k + 1`) if `Qset k w` is a singleton for
every tuple `w : Fin (k + 1) → ℂ` with entries in `B`. -/
def PhaseTwoConvergesAt (B : Set ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) : Prop :=
  ∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) → (Qset k w).card = 1
/-- Definitional unfolding of `PhaseTwoConvergesAt`. -/
lemma phaseTwoConvergesAt_def (B : Set ℂ)
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) :
    PhaseTwoConvergesAt B Qset k =
      ∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) → (Qset k w).card = 1 := rfl
/-- Characterization of `PhaseTwoConvergesAt`. -/
@[simp, grind =] theorem phaseTwoConvergesAt_iff {B : Set ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} {k : ℕ} :
    PhaseTwoConvergesAt B Qset k ↔
      ∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) → (Qset k w).card = 1 := .rfl

/-- Upward persistence of `PhaseTwoConvergesAt` when `Q₀` is nonempty. -/
theorem PhaseTwoConvergesAt.mono {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    (hQ₀ : Q₀.Nonempty) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hconv : PhaseTwoConvergesAt B Qset k₁) :
    PhaseTwoConvergesAt B Qset k₂ := fun w hw ↦ by
  have hne : 1 ≤ (Qset k₂ w).card := (hP.nonempty hQ₀ k₂ w hw).card_pos
  have hle : (Qset k₂ w).card ≤ 1 :=
    (Finset.card_le_card (hP.subset_of_le hk w hw)).trans_eq (hconv _ fun m ↦ hw ⟨m.1, by omega⟩)
  omega
/-- If every `Qset k w` has cardinality at most `1` and `Q₀` is nonempty, then Phase 2
converges at `k`. -/
theorem phaseTwoConvergesAt_of_card_le_one {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    (hQ₀ : Q₀.Nonempty) {k : ℕ}
    (hle : ∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) → (Qset k w).card ≤ 1) :
    PhaseTwoConvergesAt B Qset k := fun w hw ↦ by
  have hne := (hP.nonempty hQ₀ k w hw).card_pos; have hle' := hle w hw; omega

/-- Phase 2 converges if `PhaseTwoConvergesAt B Qset k` holds for some depth `k : ℕ`. -/
def PhaseTwoConverges (B : Set ℂ) (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) : Prop :=
  ∃ k : ℕ, PhaseTwoConvergesAt B Qset k
/-- Definitional unfolding of `PhaseTwoConverges`. -/
lemma phaseTwoConverges_def (B : Set ℂ) (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) :
    PhaseTwoConverges B Qset = ∃ k : ℕ, PhaseTwoConvergesAt B Qset k := rfl
/-- Characterization of `PhaseTwoConverges`. -/
@[simp, grind =] theorem phaseTwoConverges_iff {B : Set ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} :
    PhaseTwoConverges B Qset ↔ ∃ k : ℕ, PhaseTwoConvergesAt B Qset k := .rfl

/-- Weight function `q : (Fin (k + 1) → ℂ) → ℂ` extracted from `Qset k u` by taking its unique
element when `(Qset k u).card = 1` (and `0` otherwise). -/
noncomputable def phaseTwoWeightFunction
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) (u : Fin (k + 1) → ℂ) : ℂ :=
  if h : (Qset k u).card = 1 then (Finset.card_eq_one.mp h).choose else 0
/-- Definitional unfolding of `phaseTwoWeightFunction`. -/
lemma phaseTwoWeightFunction_def
    (Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ) (k : ℕ) (u : Fin (k + 1) → ℂ) :
    phaseTwoWeightFunction Qset k u =
      if h : (Qset k u).card = 1 then (Finset.card_eq_one.mp h).choose else 0 := rfl
/-- When `(Qset k u).card = 1`, `Qset k u` is the singleton `{phaseTwoWeightFunction Qset k u}`. -/
theorem singleton_phaseTwoWeightFunction_of_card_eq_one
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} {k : ℕ} {u : Fin (k + 1) → ℂ}
    (hcard : (Qset k u).card = 1) : Qset k u = {phaseTwoWeightFunction Qset k u} := by
  simp only [phaseTwoWeightFunction, hcard, ↓reduceDIte]
  exact (Finset.card_eq_one.mp hcard).choose_spec
/-- When `(Qset k u).card = 1`, `phaseTwoWeightFunction Qset k u` belongs to `Qset k u`. -/
theorem phaseTwoWeightFunction_mem_of_card_eq_one
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} {k : ℕ} {u : Fin (k + 1) → ℂ}
    (hcard : (Qset k u).card = 1) : phaseTwoWeightFunction Qset k u ∈ Qset k u :=
  (singleton_phaseTwoWeightFunction_of_card_eq_one hcard).symm ▸ Finset.mem_singleton_self _
/-- When `(Qset k u).card = 1`, every element of `Qset k u` is `phaseTwoWeightFunction Qset k u`. -/
theorem eq_phaseTwoWeightFunction_of_mem
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} {k : ℕ} {u : Fin (k + 1) → ℂ}
    (hcard : (Qset k u).card = 1) {x : ℂ} (hx : x ∈ Qset k u) :
    x = phaseTwoWeightFunction Qset k u := by
  rwa [singleton_phaseTwoWeightFunction_of_card_eq_one hcard, Finset.mem_singleton] at hx

/-- **Phase 2 soundness**: if Phase 2 converges at `k` (`PhaseTwoConvergesAt B Qset k`), then the
extracted weight function `q := phaseTwoWeightFunction Qset k` maps every `B`-tuple into `Q₀`,
satisfies the local digit-conversion rule `w 0 + q (w ∘ succ) - β * q (w ∘ castSucc) ∈ A` for
every `(k + 2)`-tuple `w` in `B`, and maps `(0, ..., 0)` to `0` whenever `0 ∈ B` and
`0 ∈ Qset k (fun _ ↦ 0)`. -/
theorem phaseTwoWeightFunction_sound {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} (hconv : PhaseTwoConvergesAt B Qset k) :
    let q := phaseTwoWeightFunction Qset k
    (∀ u, (∀ i, u i ∈ B) → q u ∈ Q₀) ∧
    (∀ w : Fin (k + 2) → ℂ, (∀ i, w i ∈ B) →
      w 0 + q (fun i ↦ w i.succ) - β * q (fun i ↦ w i.castSucc) ∈ A) ∧
    (0 ∈ B → (0 : ℂ) ∈ Qset k (fun _ ↦ 0) → q (fun _ ↦ 0) = 0) := by
  refine ⟨fun u hu ↦ hP.subset_base u hu (phaseTwoWeightFunction_mem_of_card_eq_one (hconv u hu)),
    fun w hw ↦ ?_, fun h0B h0Q ↦ (eq_phaseTwoWeightFunction_of_mem (hconv _ fun _ ↦ h0B) h0Q).symm⟩
  obtain ⟨qCur, hqCur_mem, hA⟩ :=
    hP.cover_succ hw (phaseTwoWeightFunction_mem_of_card_eq_one (hconv _ fun i ↦ hw i.succ))
  rwa [eq_phaseTwoWeightFunction_of_mem (hconv _ fun i ↦ hw i.castSucc)
    (hP.subset_succ hw hqCur_mem)] at hA
/-- **Phase 2 soundness (cardinality-bound form)**: version assuming `Q₀.Nonempty` and
`(Qset k w).card ≤ 1` for all `B`-tuples `w`. -/
theorem phaseTwoWeightFunction_sound_of_card_le_one {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    (hQ₀ : Q₀.Nonempty) {k : ℕ}
    (hle : ∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ B) → (Qset k w).card ≤ 1) :
    let q := phaseTwoWeightFunction Qset k
    (∀ u, (∀ i, u i ∈ B) → q u ∈ Q₀) ∧
    (∀ w : Fin (k + 2) → ℂ, (∀ i, w i ∈ B) →
      w 0 + q (fun i ↦ w i.succ) - β * q (fun i ↦ w i.castSucc) ∈ A) ∧
    (0 ∈ B → (0 : ℂ) ∈ Qset k (fun _ ↦ 0) → q (fun _ ↦ 0) = 0) :=
  phaseTwoWeightFunction_sound hP (phaseTwoConvergesAt_of_card_le_one hP hQ₀ hle)

/-- When `0 ∈ B`, `0 ∈ Q₀`, and `0` is the unique element `q ∈ Q₀` with `-β * q ∈ A`, `0` remains
in `Qset k (fun _ ↦ 0)` at every depth `k` of a Phase 2 family. -/
theorem zero_mem_phaseTwoFamily_zero_of_unique_zero_cover {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    (h0B : (0 : ℂ) ∈ B) (h0Q₀ : (0 : ℂ) ∈ Q₀) (huniq : ∀ q ∈ Q₀, -β * q ∈ A → q = 0) :
    ∀ k : ℕ, (0 : ℂ) ∈ Qset k (fun _ ↦ 0)
  | 0 => by
    obtain ⟨qCur, hqCur, hA⟩ := hP.cover_zero (w := fun _ ↦ 0) h0B h0Q₀
    exact huniq qCur (hP.subset_zero (w := fun _ ↦ 0) h0B hqCur) (by simpa using hA) ▸ hqCur
  | k + 1 => by
    have ih := zero_mem_phaseTwoFamily_zero_of_unique_zero_cover hP h0B h0Q₀ huniq k
    obtain ⟨qCur, hqCur, hA⟩ := hP.cover_succ (w := fun _ ↦ 0) (fun _ ↦ h0B) ih
    exact huniq qCur (hP.subset_base (fun _ ↦ 0) (fun _ ↦ h0B) hqCur) (by simpa using hA) ▸ hqCur

/-- If Phase 2 converges at depth `k` with `0 ∈ B` and `0 ∈ Qset k (fun _ ↦ 0)`, the extracted map
`phaseTwoWeightFunction Qset k` is a valid weight function of length `k + 1` into `Q₀`. -/
theorem isWeightFunction_phaseTwoWeightFunction {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} (hconv : PhaseTwoConvergesAt B Qset k) (h0B : (0 : ℂ) ∈ B)
    (h0Q : (0 : ℂ) ∈ Qset k (fun _ ↦ 0)) :
    IsWeightFunction β A B (Q₀ : Set ℂ) (k + 1) (phaseTwoWeightFunction Qset k) := by
  obtain ⟨hmem, hloc, hzero⟩ := phaseTwoWeightFunction_sound hP hconv
  exact ⟨Nat.succ_pos k, fun u hu ↦ Finset.mem_coe.mpr (hmem u hu), hzero h0B h0Q, hloc⟩
/-- For `β ≠ 0`, `0 ∈ A`, and `0 ∈ B`, Phase 2 convergence at depth `k` with
`0 ∈ Qset k (fun _ ↦ 0)` yields a `(k + 2)`-local parallel conversion from `B` to `A`. -/
theorem isParallelConversion_of_phaseTwoConvergesAt {β : ℂ} (hβ : β ≠ 0) {A B : Set ℂ}
    (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B) {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} (hconv : PhaseTwoConvergesAt B Qset k) (h0Q : (0 : ℂ) ∈ Qset k (fun _ ↦ 0)) :
    IsParallelConversion β B A
      (localConversionOfWeight β (k + 1) (phaseTwoWeightFunction Qset k)) :=
  isParallelConversion_localConversionOfWeight hβ h0A h0B
    (isWeightFunction_phaseTwoWeightFunction hP hconv h0B h0Q)
/-- For `β ≠ 0`, `0 ∈ A`, and `A + A ⊆ B`, Phase 2 convergence at depth `k` with
`0 ∈ Qset k (fun _ ↦ 0)` yields parallel addition with zero anticipation on `(β, A)`. -/
theorem allowsParallelAdditionZeroAnticipation_of_phaseTwoConvergesAt {β : ℂ} (hβ : β ≠ 0)
    {A B : Set ℂ} (h0A : (0 : ℂ) ∈ A) (hAAB : A + A ⊆ B) {Q₀ : Finset ℂ}
    {Qset : ∀ k : ℕ, (Fin (k + 1) → ℂ) → Finset ℂ} (hP : IsPhaseTwoFamily β A B Q₀ Qset)
    {k : ℕ} (hconv : PhaseTwoConvergesAt B Qset k) (h0Q : (0 : ℂ) ∈ Qset k (fun _ ↦ 0)) :
    AllowsParallelAdditionZeroAnticipation β A := by
  have h0B : (0 : ℂ) ∈ B := by simpa using hAAB (Set.add_mem_add h0A h0A)
  obtain ⟨hr, hmem, hzero, hloc⟩ := isWeightFunction_phaseTwoWeightFunction hP hconv h0B h0Q
  exact allowsParallelAdditionZeroAnticipation_of_weightFunction hβ h0A
    (Q := (Q₀ : Set ℂ)) (r := k + 1) (q := phaseTwoWeightFunction Qset k)
    ⟨hr, fun u hu ↦ hmem u fun i ↦ hAAB (hu i), hzero, fun w hw ↦ hloc w fun i ↦ hAAB (hw i)⟩

/-- Complexity identity for the total number of greedy minimal-set calls across window lengths
`1, ..., r`: `(∑ k ∈ Finset.range r, b ^ (k + 1)) * (b - 1) = b * (b ^ r - 1)` for `1 ≤ b`. -/
theorem sum_pow_succ_mul_pred {b : ℕ} (hb : 1 ≤ b) :
    ∀ r : ℕ, (∑ k ∈ Finset.range r, b ^ (k + 1)) * (b - 1) = b * (b ^ r - 1)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, sum_pow_succ_mul_pred hb r]
    zify [hb, Nat.one_le_pow r b hb, Nat.one_le_pow (r + 1) b hb]; ring

end ConvergenceAndSoundness

section Counterexample

private lemma minimalSet_eq_of_forced {β : ℂ} {A : Set ℂ} {w₀ : ℂ} {QCarry QPrev S : Finset ℂ}
    (score : Finset ℂ → ℂ → ℝ)
    (hforced : ∀ q ∈ S, ∃ qp ∈ QCarry, candSet β A QPrev (w₀ + qp) = {q})
    (hcov : ∀ qp ∈ QCarry, ∃ q ∈ S, q ∈ candSet β A QPrev (w₀ + qp)) :
    minimalSet β A w₀ QCarry QPrev score = S := by
  dsimp only [minimalSet]; set D₀ := (QCarry.image (w₀ + ·)).image (candSet β A QPrev)
  have hhit : ∀ s ∈ D₀, ∃ q ∈ S, q ∈ s := fun s hs ↦ by
    obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp hx; exact hcov qp hqp
  have hInit : D₀.biUnion (fun s ↦ if s.card = 1 then s else ∅) = S := by
    ext q; simp only [Finset.mem_biUnion]; refine ⟨fun ⟨s, hs, hqs⟩ ↦ ?_, fun hqS ↦ ?_⟩
    · split_ifs at hqs with hc; swap; · exact (Finset.notMem_empty q hqs).elim
      obtain ⟨q', hq'S, hq's⟩ := hhit s hs; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; simp_all
    · obtain ⟨qp, hqp, hsing⟩ := hforced q hqS
      exact ⟨{q}, hsing ▸ Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨qp, hqp, rfl⟩, rfl⟩,
        Finset.mem_singleton_self q⟩
  rw [hInit, Finset.filter_eq_empty_iff.mpr fun s hs ↦
    let ⟨q, hqS, hqs⟩ := hhit s hs; Finset.not_disjoint_iff.mpr ⟨q, hqs, hqS⟩, minimalSetLoop]; simp

private lemma card_minimalSet_le_one_of_single_cover {β : ℂ} {A : Set ℂ} {w₀ : ℂ}
    {QCarry QPrev : Finset ℂ} (score : Finset ℂ → ℂ → ℝ) (hPrev : QPrev.card ≤ 2)
    {q₀ : ℂ} (hcov : ∀ qp ∈ QCarry, q₀ ∈ candSet β A QPrev (w₀ + qp)) :
    (minimalSet β A w₀ QCarry QPrev score).card ≤ 1 := by
  dsimp only [minimalSet]; set D₀ := (QCarry.image (w₀ + ·)).image (candSet β A QPrev)
  set QInit := D₀.biUnion (fun s ↦ if s.card = 1 then s else ∅)
  have hs : ∀ s ∈ D₀, q₀ ∈ s ∧ s ⊆ QPrev := fun s hs ↦ by
    obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hs; obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hcov qp hqp, fun _ h ↦ (mem_candSet_iff.mp h).1⟩
  have hsub : QInit ⊆ {q₀} := fun q hq ↦ by
    obtain ⟨s, hsD, hqs⟩ := Finset.mem_biUnion.mp hq
    split_ifs at hqs with hc; swap; · exact (Finset.notMem_empty q hqs).elim
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.mem_singleton] at hqs ⊢; exact hqs.trans (Finset.mem_singleton.mp (hs _ hsD).1).symm
  rcases Finset.subset_singleton_iff.mp hsub with hInit | hInit
  · rw [hInit, show D₀.filter (fun s ↦ Disjoint s ∅) = D₀ by simp, minimalSetLoop]
    by_cases hD : D₀.Nonempty; swap; · simp [hD]
    by_cases hU : ((D₀.filter (fun s ↦ s.card = (D₀.image Finset.card).min'
        (hD.image Finset.card))).biUnion id).Nonempty; swap; · simp [hD, hU]
    simp only [hD, hU, ↓reduceDIte]
    have hq₁ : minimalStepChoice score ∅ D₀ hD hU ∈ QPrev :=
      let ⟨s, hsF, hq⟩ := Finset.mem_biUnion.mp (minimalStepChoice_mem score ∅ D₀ hD hU)
      (hs s (Finset.mem_filter.mp hsF).1).2 hq
    have hs_eq : ∀ s ∈ D₀, s = QPrev := fun s hsD ↦ Finset.eq_of_subset_of_card_le (hs s hsD).2
      (by have hc : s.card ≠ 1 := fun hc ↦ Finset.notMem_empty q₀ (hInit ▸ Finset.mem_biUnion.mpr
            ⟨s, hsD, by simp [hc, (hs s hsD).1]⟩)
          have := Finset.card_pos.mpr ⟨q₀, (hs s hsD).1⟩
          have := Finset.card_le_card (hs s hsD).2; omega)
    rw [Finset.filter_eq_empty_iff.mpr fun s hsD ↦ Finset.not_disjoint_iff.mpr
      ⟨_, (hs_eq s hsD).symm ▸ hq₁, Finset.mem_insert_self _ ∅⟩, minimalSetLoop]; simp
  · rw [hInit, Finset.filter_eq_empty_iff.mpr fun s hsD ↦
      Finset.not_disjoint_iff.mpr ⟨q₀, (hs s hsD).1, by simp⟩, minimalSetLoop]; simp

private def ceAZ : Finset ℤ := {0, 1, 3, 4, 5, 6, 7}
private def ceBZ : Finset ℤ := Finset.Icc 0 14
private def ceQZ : Finset ℤ := {-3, -2, -1, 0, 1, 2}
private def ceS0 (b : ℤ) : Finset ℤ := {1 - b / 3, 2 - b / 3}
private lemma mem_ceA_int_iff (n : ℤ) :
    (n : ℂ) ∈ ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) ↔ n ∈ ceAZ := by
  simp only [ceAZ, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton]; norm_cast
private lemma candSet_ce_image (S : Finset ℤ) (b qp : ℤ) :
    candSet (-3) ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) (S.image ((↑) : ℤ → ℂ)) ((b : ℂ) + (qp : ℂ)) =
      (S.filter (fun q ↦ b + qp + 3 * q ∈ ceAZ)).image ((↑) : ℤ → ℂ) := by
  ext z; simp only [mem_candSet_iff, Finset.mem_image, Finset.mem_filter]; constructor
  · rintro ⟨⟨q, hq, rfl⟩, hA⟩; refine ⟨q, ⟨hq, (mem_ceA_int_iff _).mp ?_⟩, rfl⟩
    convert hA using 1; push_cast; ring
  · rintro ⟨q, ⟨hq, hA⟩, rfl⟩; refine ⟨⟨q, hq, rfl⟩, ?_⟩
    convert (mem_ceA_int_iff _).mpr hA using 1; push_cast; ring
private lemma minimalSet_ce_eq (score : Finset ℂ → ℂ → ℝ) (b : ℤ) (Carry Prev S : Finset ℤ)
    (hf : ∀ q ∈ S, ∃ qp ∈ Carry, Prev.filter (fun qc ↦ b + qp + 3 * qc ∈ ceAZ) = {q})
    (hc : ∀ qp ∈ Carry, ∃ qc ∈ S, qc ∈ Prev ∧ b + qp + 3 * qc ∈ ceAZ) :
    minimalSet (-3) ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) (b : ℂ)
      (Carry.image ((↑) : ℤ → ℂ)) (Prev.image ((↑) : ℤ → ℂ)) score = S.image ((↑) : ℤ → ℂ) := by
  refine minimalSet_eq_of_forced score (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨qp, hqp, hs⟩ := hf q hq
    exact ⟨qp, Finset.mem_image_of_mem _ hqp, by rw [candSet_ce_image, hs]; simp⟩
  · obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨qc, hqcS, hqcP, hA⟩ := hc qp hqp
    exact ⟨qc, Finset.mem_image_of_mem _ hqcS, by
      rw [candSet_ce_image]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqcP, hA⟩)⟩

/-- Concrete counterexample on `β = -3`, `A = {0, 1, 3, 4, 5, 6, 7}`, `B = A + A`, and
`Q₀ = {-3, -2, -1, 0, 1, 2}`: for every tie-breaking `score`, `Q₀` is a weight-coefficient set and
`minimalSetFamily (-3) A Q₀ score` converges at depth `1` with `{1}` on `(0, 0)`, so the extracted
map fails `q(0, 0) = 0` (`¬ IsWeightFunction`) and its local conversion fails finite support on `0`
(`¬ IsDigitSetConversion`). -/
theorem phaseTwoConvergesAt_minimalSetFamily_not_isWeightFunction (score : Finset ℂ → ℂ → ℝ) :
    let A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}; let B : Set ℂ := A + A
    let Q₀ : Finset ℂ := {-3, -2, -1, 0, 1, 2}
    IsWeightCoeffSet (-3) A B (Q₀ : Set ℂ) ∧
    PhaseTwoConvergesAt B (minimalSetFamily (-3) A Q₀ score) 1 ∧
    minimalSetFamily (-3) A Q₀ score 1 (fun _ ↦ 0) = {1} ∧
    ¬ IsWeightFunction (-3) A B (Q₀ : Set ℂ) 2
        (phaseTwoWeightFunction (minimalSetFamily (-3) A Q₀ score) 1) ∧
    ¬ IsDigitSetConversion (-3) B A (localConversionOfWeight (-3) 2
        (phaseTwoWeightFunction (minimalSetFamily (-3) A Q₀ score) 1)) := by
  dsimp only
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}; set B : Set ℂ := A + A
  set Q₀ : Finset ℂ := {-3, -2, -1, 0, 1, 2}
  have hA_img : A = ↑(ceAZ.image ((↑) : ℤ → ℂ)) := by ext z; simp [A, ceAZ]
  have hQ₀_img : Q₀ = ceQZ.image ((↑) : ℤ → ℂ) := by ext z; simp [Q₀, ceQZ]
  have hmemB : ∀ z ∈ B, ∃ b ∈ ceBZ, z = (b : ℂ) := by
    rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (hA_img ▸ hz₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (hA_img ▸ hz₂)
    exact ⟨a₁ + a₂, (by decide : ∀ x ∈ ceAZ, ∀ y ∈ ceAZ, x + y ∈ ceBZ) a₁ ha₁ a₂ ha₂, by simp⟩
  have hQ₀_wc : IsWeightCoeffSet (-3) A B (Q₀ : Set ℂ) := by
    refine ⟨Q₀.finite_toSet, by simp [Q₀], fun z hz ↦ ?_, ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (hQ₀_img ▸ Finset.mem_coe.mp hz)
      exact Subalgebra.intCast_mem _ q
    · rintro _ ⟨zb, hzb, zq, hzq, rfl⟩; obtain ⟨b, hb, rfl⟩ := hmemB zb hzb
      obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp (hQ₀_img ▸ Finset.mem_coe.mp hzq)
      obtain ⟨qc, hqc, hA⟩ :=
        (by decide : ∀ b ∈ ceBZ, ∀ qp ∈ ceQZ, ∃ qc ∈ ceQZ, b + qp + 3 * qc ∈ ceAZ) b hb qp hqp
      convert Set.add_mem_add ((mem_ceA_int_iff _).mpr hA) (Set.smul_mem_smul_set (a := (-3 : ℂ))
        (Finset.mem_coe.mpr (hQ₀_img ▸ Finset.mem_image_of_mem _ hqc))) using 1
      simp only [smul_eq_mul]; push_cast; ring
  have hd0 : ∀ b ∈ ceBZ, minimalSet (-3) A (b : ℂ) Q₀ Q₀ score = (ceS0 b).image ((↑) : ℤ → ℂ) :=
    fun b hb ↦ hQ₀_img ▸ minimalSet_ce_eq score b ceQZ ceQZ (ceS0 b)
      ((by decide : ∀ b ∈ ceBZ, ∀ q ∈ ceS0 b, ∃ qp ∈ ceQZ,
        ceQZ.filter (fun qc ↦ b + qp + 3 * qc ∈ ceAZ) = {q}) b hb)
      ((by decide : ∀ b ∈ ceBZ, ∀ qp ∈ ceQZ,
        ∃ qc ∈ ceS0 b, qc ∈ ceQZ ∧ b + qp + 3 * qc ∈ ceAZ) b hb)
  have hconv1 : PhaseTwoConvergesAt B (minimalSetFamily (-3) A Q₀ score) 1 := by
    refine phaseTwoConvergesAt_of_card_le_one
      (isPhaseTwoFamily_minimalSetFamily_of_isWeightCoeffSet score hQ₀_wc) ⟨0, by simp [Q₀]⟩
      fun w hw ↦ ?_
    obtain ⟨b₀, hb₀, hw0⟩ := hmemB (w 0) (hw 0); obtain ⟨b₁, hb₁, hw1⟩ := hmemB (w 1) (hw 1)
    dsimp only [minimalSetFamily, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    rw [hw0, hw1, hd0 b₁ hb₁, hd0 b₀ hb₀]
    obtain ⟨qc, hqc, hcov⟩ := (by decide : ∀ b₀ ∈ ceBZ, ∀ b₁ ∈ ceBZ, ∃ qc ∈ ceS0 b₀,
      ∀ qp ∈ ceS0 b₁, b₀ + qp + 3 * qc ∈ ceAZ) b₀ hb₀ b₁ hb₁
    refine card_minimalSet_le_one_of_single_cover score
      ((Finset.card_image_le).trans ((by decide : ∀ b ∈ ceBZ, (ceS0 b).card ≤ 2) b₀ hb₀))
      (q₀ := (qc : ℂ)) fun z hz ↦ ?_
    obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp hz; rw [candSet_ce_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqc, hcov qp hqp⟩)
  have h00 : minimalSetFamily (-3) A Q₀ score 1 (fun _ ↦ 0) = {1} := by
    dsimp only [minimalSetFamily]; rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp, hd0 0 (by decide),
      show ({1} : Finset ℂ) = ({1} : Finset ℤ).image ((↑) : ℤ → ℂ) by simp]
    exact minimalSet_ce_eq score 0 (ceS0 0) (ceS0 0) {1} (by decide) (by decide)
  set q := phaseTwoWeightFunction (minimalSetFamily (-3) A Q₀ score) 1
  have hq0 : q (fun _ ↦ 0) = 1 :=
    (eq_phaseTwoWeightFunction_of_mem (by simp [h00]) (by simp [h00])).symm
  refine ⟨hQ₀_wc, hconv1, h00,
    fun hwf ↦ by have := hwf.2.2.1; norm_num [hq0] at this, fun hdc ↦ ?_⟩
  have h0B : (0 : ℂ) ∈ B := ⟨0, by simp [A], 0, by simp [A], by simp⟩
  have huniv : Function.support (localConversionOfWeight (-3) 2 q 0) = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ by simp [localConversionOfWeight_apply, hq0]; norm_num
  exact Set.infinite_univ (huniv ▸ (hdc.2.2.2 0 (fun _ ↦ h0B) (by simp)).1)

end Counterexample

end Papers.arxiv_1801_01062
