module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import Papers.arxiv_1809_00828.SpectralStabilization

/-!
# Shared-Memory Graph-Coloring Assembly and Two-Layer MPI Ghost-Element Invariance

OpenMP conflict-free graph-coloring block assembly (Section 4.1 / Section 5.2), two-layer MPI
ghost-element partition invariance for the stiffness matrix `A`, stabilized Additive-Schwarz/Jacobi
preconditioner `S`, Krylov subspaces, and PCG iterates (Section 4.2), and the 1D 4-element `P¹`
chain sharpness witness showing that one ghost layer suffices for `A` yet fails for `S` while two
ghost layers match `S` exactly, proved under standard Lean axioms.

## Main declarations

- **OpenMP conflict-free assembly**: `stabilizedBlockSum_eq_sum_colors_conflictFree`,
  `stabilizedBlockSum_color_apply_eq_of_mem`, `stabilizedBlockSum_color_apply_eq_zero`.
- **Two-layer MPI ghost-element assembly**: `firstGhostLayer`, `firstGhostLayer_def`,
  `mem_firstGhostLayer_iff`, `secondGhostLayer`, `secondGhostLayer_def`,
  `mem_secondGhostLayer_iff`, `localSelectedBlocks`, `localSelectedBlocks_def`,
  `mem_localSelectedBlocks_iff`, `firstGhostLayer_sum_apply_eq`,
  `computePreconditioner_secondGhostLayer_eq`,
  `mpiAssembledPreconditioner_eq_and_krylov_invariant`.
- **1D `P¹` chain sharpness witness**: `fig4ElemDOFs`, `fig4ElemDOFs_def`,
  `fig4ElemStiffness`, `fig4ElemStiffness_def`, `fig4GlobalStiffness`, `fig4GlobalStiffness_def`,
  `fig4GhostSharpness_one_layer_ne`, `fig4GhostSharpness_one_layer_ne_paper_eps`.

## Source correspondence

- `algorithm/algorithm.tex` (`arXiv:1809.00828v1`):
  Section 4.1 (lines 10–12: `stabilizedBlockSum_eq_sum_colors_conflictFree`,
  `stabilizedBlockSum_color_apply_eq_of_mem`, `stabilizedBlockSum_color_apply_eq_zero`),
  Section 4.2 & Figure 4 (lines 13–31: `firstGhostLayer`,
  `secondGhostLayer`, `localSelectedBlocks`, `firstGhostLayer_sum_apply_eq`,
  `computePreconditioner_secondGhostLayer_eq`, `mpiAssembledPreconditioner_eq_and_krylov_invariant`,
  `fig4ElemDOFs`, `fig4ElemStiffness`, `fig4GlobalStiffness`, `fig4GhostSharpness_one_layer_ne`,
  `fig4GhostSharpness_one_layer_ne_paper_eps`),
  Algorithm 1 (lines 33–58).
- `numericalresults/numericalresults.tex` (`arXiv:1809.00828v1`):
  Section 5.2 (lines 211–219: `stabilizedBlockSum_eq_sum_colors_conflictFree`).
-/

public section

namespace Papers.arxiv_1809_00828

noncomputable section

open scoped Matrix MatrixOrder
open Matrix (pcgIterate)

/-! ### 1. Shared-Memory Graph-Coloring Conflict-Free Assembly -/
section GraphColoringAssembly

variable {I κ : Type*} [Fintype I] [DecidableEq I]

/-- **Conflict-free graph-coloring assembly**: partitioning `selected` into `nc` color classes
whose distinct same-color blocks are disjoint splits `stabilizedBlockSum` across colors so that
within any single color class `c`, at most one block covers or contributes a nonzero value to any
entry `(i, j)`. -/
theorem stabilizedBlockSum_eq_sum_colors_conflictFree (A : Matrix I I ℝ) (selected : Finset κ)
    (blocks : κ → Finset I) (ε : ℝ) {nc : ℕ} (color : κ → Fin nc)
    (hdisj : ∀ b₁ ∈ selected, ∀ b₂ ∈ selected,
      color b₁ = color b₂ → b₁ ≠ b₂ → blocks b₁ ∩ blocks b₂ = ∅) :
    stabilizedBlockSum A selected blocks ε =
        ∑ c : Fin nc, stabilizedBlockSum A (selected.filter fun b ↦ color b = c) blocks ε ∧
      (∀ (c : Fin nc) (i j : I),
        ∀ b₁ ∈ selected.filter (fun b ↦ color b = c),
        ∀ b₂ ∈ selected.filter (fun b ↦ color b = c),
          (i ∈ blocks b₁ ∧ j ∈ blocks b₁) → (i ∈ blocks b₂ ∧ j ∈ blocks b₂) → b₁ = b₂) ∧
      (∀ (c : Fin nc) (i j : I),
        ∀ b₁ ∈ selected.filter (fun b ↦ color b = c),
        ∀ b₂ ∈ selected.filter (fun b ↦ color b = c),
          ((blockRestrict (blocks b₁))ᵀ * thresholdPseudoInv (blockSubmatrix A (blocks b₁)) ε *
              blockRestrict (blocks b₁)) i j ≠ 0 →
          ((blockRestrict (blocks b₂))ᵀ * thresholdPseudoInv (blockSubmatrix A (blocks b₂)) ε *
              blockRestrict (blocks b₂)) i j ≠ 0 →
          b₁ = b₂) := by
  have hpart : stabilizedBlockSum A selected blocks ε =
      ∑ c : Fin nc, stabilizedBlockSum A (selected.filter fun b ↦ color b = c) blocks ε := by
    simp_rw [stabilizedBlockSum_def]
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have huniq : ∀ (c : Fin nc) (i j : I),
      ∀ b₁ ∈ selected.filter (fun b ↦ color b = c),
      ∀ b₂ ∈ selected.filter (fun b ↦ color b = c),
        (i ∈ blocks b₁ ∧ j ∈ blocks b₁) → (i ∈ blocks b₂ ∧ j ∈ blocks b₂) → b₁ = b₂ := by
    intro c i _ b₁ hb₁ b₂ hb₂ ⟨hi₁, _⟩ ⟨hi₂, _⟩
    obtain ⟨hb₁_sel, hc₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂_sel, hc₂⟩ := Finset.mem_filter.mp hb₂
    by_contra hne
    have hempty := hdisj b₁ hb₁_sel b₂ hb₂_sel (hc₁.trans hc₂.symm) hne
    exact Finset.notMem_empty i (hempty ▸ Finset.mem_inter.mpr ⟨hi₁, hi₂⟩)
  have hsupp : ∀ (b : κ) {i j : I},
      ((blockRestrict (blocks b))ᵀ * thresholdPseudoInv (blockSubmatrix A (blocks b)) ε *
          blockRestrict (blocks b)) i j ≠ 0 → i ∈ blocks b ∧ j ∈ blocks b := fun b {i j} hne ↦ by
    rw [transpose_blockRestrict_mul_apply] at hne
    by_contra hnot; rw [not_and_or] at hnot
    exact hnot.elim (fun hi ↦ hne (by simp [hi])) (fun hj ↦ hne (by simp [hj]))
  exact ⟨hpart, huniq, fun c i j b₁ hb₁ b₂ hb₂ h₁ h₂ ↦
    huniq c i j b₁ hb₁ b₂ hb₂ (hsupp b₁ h₁) (hsupp b₂ h₂)⟩

/-- Within a conflict-free color class `c`, if `b₀ ∈ selected` has color `c` and covers both `i`
and `j`, the color-`c` partial block sum at `(i, j)` equals the single contribution from `b₀`. -/
theorem stabilizedBlockSum_color_apply_eq_of_mem (A : Matrix I I ℝ) (selected : Finset κ)
    (blocks : κ → Finset I) (ε : ℝ) {nc : ℕ} (color : κ → Fin nc)
    (hdisj : ∀ b₁ ∈ selected, ∀ b₂ ∈ selected,
      color b₁ = color b₂ → b₁ ≠ b₂ → blocks b₁ ∩ blocks b₂ = ∅)
    {c : Fin nc} {b₀ : κ} (hb₀ : b₀ ∈ selected) (hc₀ : color b₀ = c)
    {i j : I} (hi : i ∈ blocks b₀) (hj : j ∈ blocks b₀) :
    stabilizedBlockSum A (selected.filter fun b ↦ color b = c) blocks ε i j =
      thresholdPseudoInv (blockSubmatrix A (blocks b₀)) ε ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  rw [stabilizedBlockSum_def, Matrix.sum_apply]
  rw [Finset.sum_eq_single b₀]
  · simp [transpose_blockRestrict_mul_apply, hi, hj]
  · intro b hb hne
    obtain ⟨hb_sel, hcb⟩ := Finset.mem_filter.mp hb
    have hempty := hdisj b hb_sel b₀ hb₀ (hcb.trans hc₀.symm) hne
    have hni : i ∉ blocks b := fun hib ↦
      Finset.notMem_empty i (hempty ▸ Finset.mem_inter.mpr ⟨hib, hi⟩)
    simp [transpose_blockRestrict_mul_apply, hni]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨hb₀, hc₀⟩)).elim

/-- Within a conflict-free color class `c`, if no block of color `c` covers both `i` and `j`, the
color-`c` partial block sum vanishes at `(i, j)`. -/
theorem stabilizedBlockSum_color_apply_eq_zero (A : Matrix I I ℝ) (selected : Finset κ)
    (blocks : κ → Finset I) (ε : ℝ) {nc : ℕ} (color : κ → Fin nc) {c : Fin nc} {i j : I}
    (hnone : ∀ b ∈ selected, color b = c → ¬ (i ∈ blocks b ∧ j ∈ blocks b)) :
    stabilizedBlockSum A (selected.filter fun b ↦ color b = c) blocks ε i j = 0 := by
  rw [stabilizedBlockSum_def, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  obtain ⟨hb_sel, hcb⟩ := Finset.mem_filter.mp hb
  have hnot := hnone b hb_sel hcb
  rw [not_and_or] at hnot
  rcases hnot with h | h <;> simp [transpose_blockRestrict_mul_apply, h]

end GraphColoringAssembly

/-! ### 2. Two-Layer MPI Ghost-Element Partition Invariance -/
section GhostLayerInvariance

/-- First ghost-element layer: elements sharing a supported DOF with some `T₀ ∈ T_rank`. -/
def firstGhostLayer {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) : Finset Elem :=
  Finset.univ.filter fun T ↦ ∃ T₀ ∈ T_rank, (elemDOFs T ∩ elemDOFs T₀).Nonempty

/-- Definitional expansion of `firstGhostLayer`. -/
theorem firstGhostLayer_def {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) :
    firstGhostLayer elemDOFs T_rank =
      Finset.univ.filter fun T ↦ ∃ T₀ ∈ T_rank, (elemDOFs T ∩ elemDOFs T₀).Nonempty := by rfl

/-- Membership criterion for `firstGhostLayer`. -/
@[grind =] theorem mem_firstGhostLayer_iff {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    {elemDOFs : Elem → Finset I} {T_rank : Finset Elem} {T : Elem} :
    T ∈ firstGhostLayer elemDOFs T_rank ↔
      ∃ T₀ ∈ T_rank, (elemDOFs T ∩ elemDOFs T₀).Nonempty := by simp [firstGhostLayer_def]

/-- Second ghost-element layer: `firstGhostLayer` iterated twice on `T_rank`. -/
def secondGhostLayer {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) : Finset Elem :=
  firstGhostLayer elemDOFs (firstGhostLayer elemDOFs T_rank)

/-- Definitional expansion of `secondGhostLayer`. -/
theorem secondGhostLayer_def {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) :
    secondGhostLayer elemDOFs T_rank =
      firstGhostLayer elemDOFs (firstGhostLayer elemDOFs T_rank) := by rfl

/-- Membership criterion for `secondGhostLayer`. -/
@[grind =] theorem mem_secondGhostLayer_iff {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    {elemDOFs : Elem → Finset I} {T_rank : Finset Elem} {T : Elem} :
    T ∈ secondGhostLayer elemDOFs T_rank ↔
      ∃ T₁ ∈ firstGhostLayer elemDOFs T_rank, (elemDOFs T ∩ elemDOFs T₁).Nonempty := by
  rw [secondGhostLayer_def, mem_firstGhostLayer_iff]

/-- Rank-local selected block subset touching `firstGhostLayer elemDOFs T_rank`. -/
def localSelectedBlocks {I Elem κ : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) (selected : Finset κ)
    (blocks : κ → Finset I) : Finset κ :=
  selected.filter fun b ↦
    ∃ T₁ ∈ firstGhostLayer elemDOFs T_rank, (blocks b ∩ elemDOFs T₁).Nonempty

/-- Definitional expansion of `localSelectedBlocks`. -/
theorem localSelectedBlocks_def {I Elem κ : Type*} [DecidableEq I] [Fintype Elem]
    (elemDOFs : Elem → Finset I) (T_rank : Finset Elem) (selected : Finset κ)
    (blocks : κ → Finset I) :
    localSelectedBlocks elemDOFs T_rank selected blocks =
      selected.filter fun b ↦
        ∃ T₁ ∈ firstGhostLayer elemDOFs T_rank, (blocks b ∩ elemDOFs T₁).Nonempty := by rfl

/-- Membership criterion for `localSelectedBlocks`. -/
@[grind =] theorem mem_localSelectedBlocks_iff {I Elem κ : Type*} [DecidableEq I]
    [Fintype Elem] {elemDOFs : Elem → Finset I} {T_rank : Finset Elem} {selected : Finset κ}
    {blocks : κ → Finset I} {b : κ} :
    b ∈ localSelectedBlocks elemDOFs T_rank selected blocks ↔
      b ∈ selected ∧ ∃ T₁ ∈ firstGhostLayer elemDOFs T_rank, (blocks b ∩ elemDOFs T₁).Nonempty :=
  Finset.mem_filter

/-- **First ghost-layer stiffness exactness**: for any DOF `i` supported on `T₀ ∈ T_rank`, row `i`
and column `i` of the 1-ghost-layer sum match the global stiffness matrix. -/
theorem firstGhostLayer_sum_apply_eq {I Elem : Type*} [DecidableEq I] [Fintype Elem]
    {elemDOFs : Elem → Finset I} {A_elem : Elem → Matrix I I ℝ}
    (hloc : ∀ T i j, (i ∉ elemDOFs T ∨ j ∉ elemDOFs T) → A_elem T i j = 0)
    {T_rank : Finset Elem} {i : I} (hi : ∃ T₀ ∈ T_rank, i ∈ elemDOFs T₀) (j : I) :
    (∑ T ∈ firstGhostLayer elemDOFs T_rank, A_elem T) i j = (∑ T : Elem, A_elem T) i j ∧
      (∑ T ∈ firstGhostLayer elemDOFs T_rank, A_elem T) j i = (∑ T : Elem, A_elem T) j i := by
  obtain ⟨T₀, hT₀, hi₀⟩ := hi
  have hout : ∀ T : Elem, T ∉ firstGhostLayer elemDOFs T_rank → i ∉ elemDOFs T :=
    fun T hnot hiT ↦ hnot (mem_firstGhostLayer_iff.mpr ⟨T₀, hT₀, ⟨i, Finset.mem_inter.mpr
      ⟨hiT, hi₀⟩⟩⟩)
  rw [Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
  exact ⟨Finset.sum_subset (Finset.subset_univ _) fun T _ hnot ↦ hloc T i j (Or.inl (hout T hnot)),
    Finset.sum_subset (Finset.subset_univ _) fun T _ hnot ↦ hloc T j i (Or.inr (hout T hnot))⟩

/-- **Second ghost-layer preconditioner exactness**: when every selected block is supported on a
single element, assembling `A_loc` on `secondGhostLayer elemDOFs T_rank` and `selected_loc =
localSelectedBlocks ...` reproduces row `i` of `computePreconditioner A selected blocks ε`. -/
theorem computePreconditioner_secondGhostLayer_eq {I Elem κ : Type*} [Fintype I] [DecidableEq I]
    [Fintype Elem] {elemDOFs : Elem → Finset I} {A_elem : Elem → Matrix I I ℝ}
    (hloc : ∀ T i j, (i ∉ elemDOFs T ∨ j ∉ elemDOFs T) → A_elem T i j = 0)
    {selected : Finset κ} {blocks : κ → Finset I}
    (hsupp : ∀ b ∈ selected, ∃ T : Elem, blocks b ⊆ elemDOFs T)
    (T_rank : Finset Elem) (ε : ℝ) {i : I} (hi : ∃ T₀ ∈ T_rank, i ∈ elemDOFs T₀) (j : I) :
    let A := ∑ T : Elem, A_elem T
    let A_loc := ∑ T ∈ secondGhostLayer elemDOFs T_rank, A_elem T
    let selected_loc := localSelectedBlocks elemDOFs T_rank selected blocks
    computePreconditioner A_loc selected_loc blocks ε i j =
      computePreconditioner A selected blocks ε i j := by
  intro A A_loc selected_loc
  obtain ⟨T₀, hT₀, hi₀⟩ := hi
  have hT₀_g1 : T₀ ∈ firstGhostLayer elemDOFs T_rank :=
    mem_firstGhostLayer_iff.mpr ⟨T₀, hT₀, ⟨i, Finset.mem_inter.mpr ⟨hi₀, hi₀⟩⟩⟩
  have hS0_row : ∀ q : I, stabilizedBlockSum A_loc selected_loc blocks ε i q =
      stabilizedBlockSum A selected blocks ε i q := fun q ↦ by
    rw [stabilizedBlockSum_def, stabilizedBlockSum_def, Matrix.sum_apply, Matrix.sum_apply]
    have hsub_eq : ∀ b ∈ selected, i ∈ blocks b →
        blockSubmatrix A_loc (blocks b) = blockSubmatrix A (blocks b) := fun b hb hib ↦ by
      obtain ⟨Tb, hTb⟩ := hsupp b hb
      have hTb_g1 : Tb ∈ firstGhostLayer elemDOFs T_rank :=
        mem_firstGhostLayer_iff.mpr ⟨T₀, hT₀, ⟨i, Finset.mem_inter.mpr ⟨hTb hib, hi₀⟩⟩⟩
      ext p r; rw [blockSubmatrix_apply, blockSubmatrix_apply]
      exact (firstGhostLayer_sum_apply_eq hloc ⟨Tb, hTb_g1, hTb p.2⟩ (r : I)).1
    have hsum_same : ∑ b ∈ selected_loc,
        ((blockRestrict (blocks b))ᵀ * thresholdPseudoInv (blockSubmatrix A_loc (blocks b)) ε *
          blockRestrict (blocks b)) i q =
      ∑ b ∈ selected_loc,
        ((blockRestrict (blocks b))ᵀ * thresholdPseudoInv (blockSubmatrix A (blocks b)) ε *
          blockRestrict (blocks b)) i q := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      by_cases hib : i ∈ blocks b
      · rw [hsub_eq b (mem_localSelectedBlocks_iff.mp hb).1 hib]
      · simp [transpose_blockRestrict_mul_apply, hib]
    rw [hsum_same]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_
    have hib : i ∉ blocks b := fun hib ↦ hnot (mem_localSelectedBlocks_iff.mpr
      ⟨hb, ⟨T₀, hT₀_g1, ⟨i, Finset.mem_inter.mpr ⟨hib, hi₀⟩⟩⟩⟩)
    simp [transpose_blockRestrict_mul_apply, hib]
  have hAii : A_loc i i = A i i := (firstGhostLayer_sum_apply_eq hloc ⟨T₀, hT₀_g1, hi₀⟩ i).1
  rw [computePreconditioner_def, computePreconditioner_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, hS0_row j, hS0_row i, hAii]

/-- **MPI partition invariance**: row-wise local assembly on `firstGhostLayer` and
`secondGhostLayer` reconstructs the exact global `A` and `S`, leaving all Krylov powers and PCG
iterates invariant to the MPI rank partition. -/
theorem mpiAssembledPreconditioner_eq_and_krylov_invariant {I Elem κ Rank : Type*}
    [Fintype I] [DecidableEq I] [Fintype Elem] {elemDOFs : Elem → Finset I}
    {A_elem : Elem → Matrix I I ℝ}
    (hloc : ∀ T i j, (i ∉ elemDOFs T ∨ j ∉ elemDOFs T) → A_elem T i j = 0)
    {selected : Finset κ} {blocks : κ → Finset I}
    (hsupp : ∀ b ∈ selected, ∃ T : Elem, blocks b ⊆ elemDOFs T)
    (rankOf : I → Rank) (T_rank : Rank → Finset Elem)
    (hown : ∀ i : I, ∃ T₀ ∈ T_rank (rankOf i), i ∈ elemDOFs T₀)
    (ε : ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    let A := ∑ T : Elem, A_elem T
    let S := computePreconditioner A selected blocks ε
    let A_mpi : Matrix I I ℝ := Matrix.of fun i j ↦
      (∑ T ∈ firstGhostLayer elemDOFs (T_rank (rankOf i)), A_elem T) i j
    let S_mpi : Matrix I I ℝ := Matrix.of fun i j ↦
      computePreconditioner (∑ T ∈ secondGhostLayer elemDOFs (T_rank (rankOf i)), A_elem T)
        (localSelectedBlocks elemDOFs (T_rank (rankOf i)) selected blocks) blocks ε i j
    A_mpi = A ∧ S_mpi = S ∧
      ((S_mpi * A_mpi).toEuclideanLin ^ m) (S_mpi.toEuclideanLin b) =
        ((S * A).toEuclideanLin ^ m) (S.toEuclideanLin b) ∧
      pcgIterate A_mpi S_mpi b x₀ m = pcgIterate A S b x₀ m := by
  intro A S A_mpi S_mpi
  have hA_eq : A_mpi = A := Matrix.ext fun i j ↦
    (firstGhostLayer_sum_apply_eq hloc (hown i) j).1
  have hS_eq : S_mpi = S := Matrix.ext fun i j ↦
    computePreconditioner_secondGhostLayer_eq hloc hsupp (T_rank (rankOf i)) ε (hown i) j
  exact ⟨hA_eq, hS_eq, by rw [hA_eq, hS_eq], by rw [hA_eq, hS_eq]⟩

end GhostLayerInvariance

/-! ### 3. 1D 4-Element `P¹` Chain Sharpness Witness for Ghost Layers -/
section GhostLayerSharpnessWitness

/-- 1D 4-element `P¹` chain degree-of-freedom map `elemDOFs e = {e.castSucc, e.succ}` on `Fin 5`. -/
def fig4ElemDOFs (e : Fin 4) : Finset (Fin 5) := {e.castSucc, e.succ}

/-- Definitional expansion of `fig4ElemDOFs`. -/
theorem fig4ElemDOFs_def (e : Fin 4) : fig4ElemDOFs e = {e.castSucc, e.succ} := by rfl

/-- Element stiffness + mass matrix on `e : Fin 4` with `2 × 2` SPD stencil `[[2, -1], [-1, 2]]`. -/
def fig4ElemStiffness (e : Fin 4) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i ∈ fig4ElemDOFs e ∧ j ∈ fig4ElemDOFs e then (if i = j then 2 else -1) else 0

/-- Definitional expansion of `fig4ElemStiffness`. -/
theorem fig4ElemStiffness_def (e : Fin 4) :
    fig4ElemStiffness e = Matrix.of fun i j ↦
      if i ∈ fig4ElemDOFs e ∧ j ∈ fig4ElemDOFs e then (if i = j then 2 else -1) else 0 := by rfl

/-- Global assembled stiffness matrix `A = ∑ e : Fin 4, fig4ElemStiffness e` on `Fin 5`. -/
def fig4GlobalStiffness : Matrix (Fin 5) (Fin 5) ℝ := ∑ e : Fin 4, fig4ElemStiffness e

/-- Definitional expansion of `fig4GlobalStiffness`. -/
theorem fig4GlobalStiffness_def : fig4GlobalStiffness = ∑ e : Fin 4, fig4ElemStiffness e := by rfl

private lemma fig4ElemStiffness_local :
    ∀ (e : Fin 4) (i j : Fin 5),
      (i ∉ fig4ElemDOFs e ∨ j ∉ fig4ElemDOFs e) → fig4ElemStiffness e i j = 0 :=
  fun _ _ _ h ↦ h.elim (fun hi ↦ by simp [fig4ElemStiffness_def, hi])
    (fun hj ↦ by simp [fig4ElemStiffness_def, hj])

private lemma fig4GlobalStiffness_posDef : fig4GlobalStiffness.PosDef := by
  have hsymm : fig4GlobalStiffness.IsSymm := by
    ext i j; simp only [fig4GlobalStiffness_def, fig4ElemStiffness_def, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hij : j = i
    · subst hij; rfl
    · simp [hij, Ne.symm hij, and_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  rw [star_trivial]
  have hxx_pos : 0 < dotProduct x x := by
    by_contra hle
    have hsum : ∑ j : Fin 5, (x j) ^ 2 ≤ 0 := by simpa [dotProduct, sq] using not_lt.mp hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp
      (le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)))
    exact hx (funext fun i ↦ sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
  have hle : dotProduct x x ≤ dotProduct x (fig4GlobalStiffness *ᵥ x) := by
    simp only [fig4GlobalStiffness_def, fig4ElemStiffness_def, fig4ElemDOFs_def, dotProduct,
      Matrix.mulVec, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.add_apply, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 3),
      sq_nonneg (x 3 - x 4), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  exact hxx_pos.trans_le hle

private lemma twoByTwo_block_inv_diag {M : Matrix (Fin 5) (Fin 5) ℝ} {B : Finset (Fin 5)}
    {a b : Fin 5} (hB : B = {a, b}) (hab : a ≠ b) {d₁ d₂ : ℝ} (hd₁ : 4 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hd₁_le : d₁ ≤ 4) (hd₂_le : d₂ ≤ 4)
    (h11 : M a a = d₁) (h22 : M b b = d₂) (h12 : M a b = -1) (h21 : M b a = -1)
    (ha : a ∈ B) (hb : b ∈ B) :
    (blockSubmatrix M B).PosDef ∧
      (blockSubmatrix M B)⁻¹ ⟨a, ha⟩ ⟨a, ha⟩ = d₂ / (d₁ * d₂ - 1) ∧
      (blockSubmatrix M B)⁻¹ ⟨b, hb⟩ ⟨b, hb⟩ = d₁ / (d₁ * d₂ - 1) ∧
      (∀ {ε : ℝ}, ε < 1 / 4 →
        thresholdPseudoInv (blockSubmatrix M B) ε = (blockSubmatrix M B)⁻¹) := by
  subst hB
  let M_B := blockSubmatrix M ({a, b} : Finset (Fin 5))
  have hsum_B : ∀ f : ({a, b} : Finset (Fin 5)) → ℝ, ∑ p, f p = f ⟨a, ha⟩ + f ⟨b, hb⟩ := fun f ↦ by
    let g : Fin 5 → ℝ := fun x ↦ if hx : x ∈ ({a, b} : Finset (Fin 5)) then f ⟨x, hx⟩ else 0
    calc ∑ p, f p = ∑ p : ({a, b} : Finset (Fin 5)), g p.1 :=
            Finset.sum_congr rfl fun p _ ↦ by simp only [g, p.2, ↓reduceDIte]
      _ = ∑ x ∈ ({a, b} : Finset (Fin 5)), g x := Finset.sum_coe_sort _ g
      _ = g a + g b := Finset.sum_pair hab
      _ = f ⟨a, ha⟩ + f ⟨b, hb⟩ := by simp only [g, ha, hb, ↓reduceDIte]
  have hp_cases : ∀ p : ({a, b} : Finset (Fin 5)), p = ⟨a, ha⟩ ∨ p = ⟨b, hb⟩ := fun ⟨p, hp⟩ ↦
    (Finset.mem_insert.mp hp).imp Subtype.ext (fun hp' ↦ Subtype.ext (Finset.mem_singleton.mp hp'))
  have hMB_val : ∀ p q : ({a, b} : Finset (Fin 5)), M_B p q = M p.1 q.1 :=
    fun p q ↦ blockSubmatrix_apply M _ p q
  have hsymm : M_B.IsSymm := by
    ext p q; rw [Matrix.transpose_apply, hMB_val, hMB_val]
    rcases hp_cases p with rfl | rfl <;> rcases hp_cases q with rfl | rfl <;> simp [h12, h21]
  have hposDef : M_B.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun y hy ↦ by
      rw [star_trivial, dotProduct, hsum_B]
      simp only [Matrix.mulVec, dotProduct, hsum_B, hMB_val, h11, h22, h12, h21]
      have hynz : y ⟨a, ha⟩ ≠ 0 ∨ y ⟨b, hb⟩ ≠ 0 := by
        by_contra h0; push Not at h0
        exact hy (funext fun p ↦ by rcases hp_cases p with rfl | rfl <;> simp [h0.1, h0.2])
      rcases hynz with hya | hyb
      · nlinarith [sq_pos_of_ne_zero hya, sq_nonneg (y ⟨b, hb⟩), sq_nonneg (y ⟨a, ha⟩ - y ⟨b, hb⟩)]
      · nlinarith [sq_pos_of_ne_zero hyb, sq_nonneg (y ⟨a, ha⟩), sq_nonneg (y ⟨a, ha⟩ - y ⟨b, hb⟩)]
  have hdet_pos : 0 < d₁ * d₂ - 1 := by nlinarith
  have hdet_ne : d₁ * d₂ - 1 ≠ 0 := hdet_pos.ne'
  let N : Matrix ({a, b} : Finset (Fin 5)) ({a, b} : Finset (Fin 5)) ℝ := Matrix.of fun p q ↦
    (if p = q then (if (p : Fin 5) = a then d₂ else d₁) else 1) / (d₁ * d₂ - 1)
  have hinv : M_B⁻¹ = N := Matrix.inv_eq_right_inv <| by
    ext p q; rw [Matrix.mul_apply, hsum_B]
    simp only [hMB_val, N, Matrix.of_apply, Matrix.one_apply]
    rcases hp_cases p with rfl | rfl <;> rcases hp_cases q with rfl | rfl <;>
      (simp only [Subtype.mk.injEq, hab, hab.symm, ↓reduceIte, h11, h12, h21, h22]
       field_simp; ring)
  have : Nonempty ({a, b} : Finset (Fin 5)) := ⟨⟨a, ha⟩⟩
  have hmin_ge : (5 / 4 : ℝ) ≤ hposDef.isHermitian.isSymm.minEigenvalue := by
    refine hposDef.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun y ↦ ?_
    rw [dotProduct, dotProduct, hsum_B, hsum_B]
    simp only [Matrix.mulVec, dotProduct, hsum_B, hMB_val, h11, h22, h12, h21]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd₁) (sq_nonneg (y ⟨a, ha⟩)),
      mul_nonneg (sub_nonneg.mpr hd₂) (sq_nonneg (y ⟨b, hb⟩)),
      sq_nonneg (y ⟨a, ha⟩), sq_nonneg (4 * y ⟨a, ha⟩ - 3 * y ⟨b, hb⟩)]
  have hmax_le : hposDef.isHermitian.isSymm.maxEigenvalue ≤ 5 := by
    refine hposDef.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun y ↦ ?_
    rw [dotProduct, dotProduct, hsum_B, hsum_B]
    simp only [Matrix.mulVec, dotProduct, hsum_B, hMB_val, h11, h22, h12, h21]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd₁_le) (sq_nonneg (y ⟨a, ha⟩)),
      mul_nonneg (sub_nonneg.mpr hd₂_le) (sq_nonneg (y ⟨b, hb⟩)),
      sq_nonneg (y ⟨a, ha⟩ + y ⟨b, hb⟩)]
  have hpseud : ∀ {ε : ℝ}, ε < 1 / 4 → thresholdPseudoInv M_B ε = M_B⁻¹ := fun {ε} hε ↦ by
    refine thresholdPseudoInv_eq_inv_of_posDef hposDef ?_
    rw [spectralThreshold_of_isSymm hposDef.isHermitian.isSymm]
    rcases le_or_gt ε 0 with hle0 | hpos0
    · exact (mul_nonpos_of_nonpos_of_nonneg hle0 hposDef.maxEigenvalue_pos.le).trans_lt
        hposDef.isSymm_minEigenvalue_pos
    · have hmul : ε * hposDef.isHermitian.isSymm.maxEigenvalue < (5 / 4 : ℝ) := by nlinarith
      exact hmul.trans_le hmin_ge
  exact ⟨hposDef, by rw [hinv]; simp [N], by rw [hinv]; simp [N, hab.symm], hpseud⟩

/-- **Single-Ghost-Layer Insufficiency on a 1D `P¹` Chain**: on the 4-element 1D `P¹` chain with
SPD global matrix `fig4GlobalStiffness` and rank-0 mesh `T_0 = {0, 1}` (owning DOF `2`),
`firstGhostLayer` is `{0, 1, 2}` and reproduces row `2` of `A`, yet for every tolerance `ε < 1 / 4`
(in particular `ε = 10⁻¹³`) the 1-ghost-layer local preconditioner at `(2, 2)` equals
`58 / 105 ≠ 8 / 15 = computePreconditioner A ... 2 2`, whereas `secondGhostLayer` is `{0, 1, 2, 3}`
and reproduces row `2` of the global preconditioner identically. -/
theorem fig4GhostSharpness_one_layer_ne {ε : ℝ} (hε : ε < 1 / 4) :
    let T_0 : Finset (Fin 4) := {0, 1}
    let G_1 := firstGhostLayer fig4ElemDOFs T_0; let G_2 := secondGhostLayer fig4ElemDOFs T_0
    let A := fig4GlobalStiffness
    let A_1 := ∑ e ∈ G_1, fig4ElemStiffness e; let A_2 := ∑ e ∈ G_2, fig4ElemStiffness e
    let sel_1 := (Finset.univ : Finset (Fin 4)).filter fun b ↦
      ∃ T₀ ∈ T_0, (fig4ElemDOFs b ∩ fig4ElemDOFs T₀).Nonempty
    let sel_2 := localSelectedBlocks fig4ElemDOFs T_0 Finset.univ fig4ElemDOFs
    A.PosDef ∧ G_1 = {0, 1, 2} ∧ G_2 = {0, 1, 2, 3} ∧ (∀ j : Fin 5, A_1 2 j = A 2 j) ∧
      computePreconditioner A_1 sel_1 fig4ElemDOFs ε 2 2 ≠
        computePreconditioner A Finset.univ fig4ElemDOFs ε 2 2 ∧
      (∀ j : Fin 5, computePreconditioner A_2 sel_2 fig4ElemDOFs ε 2 j =
          computePreconditioner A Finset.univ fig4ElemDOFs ε 2 j) := by
  intro T_0 G_1 G_2 A A_1 A_2 sel_1 sel_2
  obtain ⟨hG1, hG2, hsel1⟩ : G_1 = {0, 1, 2} ∧ G_2 = {0, 1, 2, 3} ∧ sel_1 = {0, 1, 2} := by decide
  have hown2 : ∃ T₀ ∈ T_0, (2 : Fin 5) ∈ fig4ElemDOFs T₀ := ⟨1, by decide, by decide⟩
  have hrowA : ∀ j : Fin 5, A_1 2 j = A 2 j := fun j ↦
    (firstGhostLayer_sum_apply_eq fig4ElemStiffness_local hown2 j).1
  have hrowS2 : ∀ j : Fin 5, computePreconditioner A_2 sel_2 fig4ElemDOFs ε 2 j =
      computePreconditioner A Finset.univ fig4ElemDOFs ε 2 j := fun j ↦
    computePreconditioner_secondGhostLayer_eq fig4ElemStiffness_local
      (fun b _ ↦ ⟨b, Finset.Subset.rfl⟩) T_0 ε hown2 j
  have hA_ent : A 1 1 = 4 ∧ A 2 2 = 4 ∧ A 3 3 = 4 ∧ A 1 2 = -1 ∧ A 2 1 = -1 ∧
      A 2 3 = -1 ∧ A 3 2 = -1 := by
    simp only [A, fig4GlobalStiffness_def, Fin.sum_univ_four, fig4ElemStiffness_def,
      fig4ElemDOFs_def, Matrix.add_apply, Matrix.of_apply]; norm_num
  have hA1_ent : A_1 1 1 = 4 ∧ A_1 2 2 = 4 ∧ A_1 3 3 = 2 ∧ A_1 1 2 = -1 ∧ A_1 2 1 = -1 ∧
      A_1 2 3 = -1 ∧ A_1 3 2 = -1 := by
    simp only [A_1, hG1, fig4ElemStiffness_def, fig4ElemDOFs_def, Matrix.sum_apply,
      Matrix.of_apply]; norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hmem : (2 : Fin 5) ∉ fig4ElemDOFs 0 ∧ (2 : Fin 5) ∉ fig4ElemDOFs 3 ∧
      (1 : Fin 5) ∈ fig4ElemDOFs 1 ∧ (2 : Fin 5) ∈ fig4ElemDOFs 1 ∧
      (2 : Fin 5) ∈ fig4ElemDOFs 2 ∧ (3 : Fin 5) ∈ fig4ElemDOFs 2 := by decide
  obtain ⟨hnot0, hnot3, h1_in1, h2_in1, h2_in2, h3_in2⟩ := hmem
  have hB1_A := twoByTwo_block_inv_diag (M := A) (B := fig4ElemDOFs 1) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA_ent.1 hA_ent.2.1 hA_ent.2.2.2.1 hA_ent.2.2.2.2.1 h1_in1 h2_in1
  have hB2_A := twoByTwo_block_inv_diag (M := A) (B := fig4ElemDOFs 2) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA_ent.2.1 hA_ent.2.2.1 hA_ent.2.2.2.2.2.1 hA_ent.2.2.2.2.2.2 h2_in2 h3_in2
  have hB1_A1 := twoByTwo_block_inv_diag (M := A_1) (B := fig4ElemDOFs 1) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA1_ent.1 hA1_ent.2.1 hA1_ent.2.2.2.1 hA1_ent.2.2.2.2.1 h1_in1 h2_in1
  have hB2_A1 := twoByTwo_block_inv_diag (M := A_1) (B := fig4ElemDOFs 2) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA1_ent.2.1 hA1_ent.2.2.1 hA1_ent.2.2.2.2.2.1 hA1_ent.2.2.2.2.2.2 h2_in2 h3_in2
  have hS0_A : stabilizedBlockSum A Finset.univ fig4ElemDOFs ε 2 2 = 8 / 15 := by
    rw [stabilizedBlockSum_def, Matrix.sum_apply, Fin.sum_univ_four]
    simp only [transpose_blockRestrict_mul_apply, hnot0, hnot3, h2_in1, h2_in2, ↓reduceDIte]
    rw [hB1_A.2.2.2 hε, hB2_A.2.2.2 hε, hB1_A.2.2.1, hB2_A.2.1]; norm_num
  have hS0_A1 : stabilizedBlockSum A_1 sel_1 fig4ElemDOFs ε 2 2 = 58 / 105 := by
    rw [stabilizedBlockSum_def, hsel1, Matrix.sum_apply,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [transpose_blockRestrict_mul_apply, hnot0, h2_in1, h2_in2, ↓reduceDIte]
    rw [hB1_A1.2.2.2 hε, hB2_A1.2.2.2 hε, hB1_A1.2.2.1, hB2_A1.2.1]; norm_num
  have hne : computePreconditioner A_1 sel_1 fig4ElemDOFs ε 2 2 ≠
      computePreconditioner A Finset.univ fig4ElemDOFs ε 2 2 := by
    rw [computePreconditioner_def, computePreconditioner_def]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, hS0_A, hS0_A1]; norm_num
  exact ⟨fig4GlobalStiffness_posDef, hG1, hG2, hrowA, hne, hrowS2⟩

/-- Paper tolerance `ε = 10⁻¹³` specialization of `fig4GhostSharpness_one_layer_ne`. -/
theorem fig4GhostSharpness_one_layer_ne_paper_eps :
    let ε : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let T_0 : Finset (Fin 4) := {0, 1}
    let G_1 := firstGhostLayer fig4ElemDOFs T_0; let G_2 := secondGhostLayer fig4ElemDOFs T_0
    let A := fig4GlobalStiffness
    let A_1 := ∑ e ∈ G_1, fig4ElemStiffness e; let A_2 := ∑ e ∈ G_2, fig4ElemStiffness e
    let sel_1 := (Finset.univ : Finset (Fin 4)).filter fun b ↦
      ∃ T₀ ∈ T_0, (fig4ElemDOFs b ∩ fig4ElemDOFs T₀).Nonempty
    let sel_2 := localSelectedBlocks fig4ElemDOFs T_0 Finset.univ fig4ElemDOFs
    A.PosDef ∧ G_1 = {0, 1, 2} ∧ G_2 = {0, 1, 2, 3} ∧ (∀ j : Fin 5, A_1 2 j = A 2 j) ∧
      computePreconditioner A_1 sel_1 fig4ElemDOFs ε 2 2 ≠
        computePreconditioner A Finset.univ fig4ElemDOFs ε 2 2 ∧
      (∀ j : Fin 5, computePreconditioner A_2 sel_2 fig4ElemDOFs ε 2 j =
          computePreconditioner A Finset.univ fig4ElemDOFs ε 2 j) :=
  fig4GhostSharpness_one_layer_ne (by norm_num)

end GhostLayerSharpnessWitness

end

end Papers.arxiv_1809_00828
