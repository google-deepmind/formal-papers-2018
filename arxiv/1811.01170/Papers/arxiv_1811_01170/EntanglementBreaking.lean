module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Papers.arxiv_1811_01170.HilbertUnitalCone

/-!
# Operator Hilbert Systems and Entanglement Breaking Mappings (Section 4.9)

Formalization of Section 4.9 (`main.tex`, lines 4287–4406) of
Anar Dosi's paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and
entanglement breaking maps* (`arXiv:1811.01170v2`): quantization state spaces and dual
amplification, entanglement breaking mappings, the Paulsen–Todorov–Tomforde characterization,
canonical matrix positivity for finite-dimensional von Neumann algebras, and the characterization
proposition for entanglement breaking mappings between operator Hilbert systems and
finite-dimensional von Neumann algebras or other operator Hilbert systems.

## Main declarations

* `Papers.«arxiv-1811.01170».quantumConePosFunctionals`,
  `Papers.«arxiv-1811.01170».quantumConeStateSpace`,
  `Papers.«arxiv-1811.01170».IsMatrixPositive`,
  `Papers.«arxiv-1811.01170».dualAmplification_posFunctionals_paired`,
  `Papers.«arxiv-1811.01170».dualAmplification_stateSpace_paired`: quantization state spaces and
  dual amplification of matrix positive and unital matrix positive maps.
* `Papers.«arxiv-1811.01170».IsClosedQuantization`,
  `Papers.«arxiv-1811.01170».IsEntanglementBreaking`,
  `Papers.«arxiv-1811.01170».isEntanglementBreaking_of_maxQuantization`,
  `Papers.«arxiv-1811.01170».isEntanglementBreaking_iff_min_matrixPositive`: entanglement breaking
  mappings, monotonicity from `max`, and equivalence with matrix positivity from `min`.
* `Papers.«arxiv-1811.01170».StarLinearDual`, `Papers.«arxiv-1811.01170».evalPairing`,
  `Papers.«arxiv-1811.01170».vonNeumannBlockOp`,
  `Papers.«arxiv-1811.01170».vonNeumannMatrixPosCone`,
  `Papers.«arxiv-1811.01170».isUnitalQuantumCone_vonNeumannMatrixPosCone`,
  `Papers.«arxiv-1811.01170».isClosed_vonNeumannMatrixPosCone`,
  `Papers.«arxiv-1811.01170».vonNeumannMatrixPosCone_bipolar`: canonical dual `*`-pair and matrix
  positivity on a finite-dimensional `VonNeumannAlgebra`.
* `Papers.«arxiv-1811.01170».propEB_vonNeumann_from_hilbert`,
  `Papers.«arxiv-1811.01170».propEB_vonNeumann_to_hilbert`,
  `Papers.«arxiv-1811.01170».propEB_hilbert_from_hilbert`,
  `Papers.«arxiv-1811.01170».propEB_hilbert_to_hilbert`: Proposition (Section 4.9, lines
  4360–4405) in both directions for finite-dimensional von Neumann algebras and operator Hilbert
  systems.

## Source correspondence

* `main.tex`, Section 4.9 (lines 4287–4406).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Quantization State Spaces and Dual Amplification (Lines 4289–4332) -/

section StateSpacesAndAmplification

variable {V W V₁ W₁ V₂ W₂ : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]

/-- The quantum set `ℝ_+ S(C) = C^⊞` of positive matrix functionals on a quantum cone `C`. -/
def quantumConePosFunctionals [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (C : QuantumSet V) :
    QuantumSet W :=
  quantumPolar pair C

/-- The matrix state space `S_n(C) = {s ∈ C^⊞_n | ⟨e^{⊕ n}, s⟩ = 1}` of a quantization `C` on
`(V, e)` with respect to a dual `*`-pair `(V, W, pair)`. -/
def quantumConeStateSpace [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V)
    (C : QuantumSet V) : QuantumSet W :=
  fun n ↦ {s : Matrix (Fin n) (Fin n) W |
    s ∈ quantumPolar pair C n ∧
      scalarMatrixPairing pair n n (Matrix.diagonal fun _ : Fin n ↦ e) s = 1}

theorem quantumConePosFunctionals_def [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (C : QuantumSet V) : quantumConePosFunctionals pair C = quantumPolar pair C := rfl

@[simp] theorem mem_quantumConePosFunctionals_iff [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (C : QuantumSet V) {n : ℕ} (s : Matrix (Fin n) (Fin n) W) :
    s ∈ quantumConePosFunctionals pair C n ↔ s ∈ quantumPolar pair C n := Iff.rfl

@[simp] theorem mem_quantumConeStateSpace_iff [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (e : V) (C : QuantumSet V) {n : ℕ} (s : Matrix (Fin n) (Fin n) W) :
    s ∈ quantumConeStateSpace pair e C n ↔
      s ∈ quantumPolar pair C n ∧
        scalarMatrixPairing pair n n (Matrix.diagonal fun _ : Fin n ↦ e) s = 1 := Iff.rfl

theorem mem_quantumConeStateSpace_iff_scalarMatrixPairing [StarAddMonoid V] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hp : IsDualStarPair pair) {e : V} {C : QuantumSet V}
    (hC : IsQuantumCone C) {n : ℕ} (s : Matrix (Fin n) (Fin n) W) :
    s ∈ quantumConeStateSpace pair e C n ↔
      sᴴ = s ∧
        scalarMatrixPairing pair n n (Matrix.diagonal fun _ : Fin n ↦ e) s = 1 ∧
        ∀ x ∈ C n, 0 ≤ scalarMatrixPairing pair n n x s := by
  rw [mem_quantumConeStateSpace_iff]
  exact ⟨fun ⟨hs, hu⟩ ↦ ⟨hs.1, hu, (mem_quantumPolar_iff_scalarMatrixPairing hp hC hs.1).mp hs⟩,
    fun ⟨hh, hu, hp'⟩ ↦ ⟨(mem_quantumPolar_iff_scalarMatrixPairing hp hC hh).mpr hp', hu⟩⟩

theorem quantumConeStateSpace_subset_posFunctionals [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (e : V) (C : QuantumSet V) :
    quantumConeStateSpace pair e C ⊆q quantumConePosFunctionals pair C :=
  fun _ _ hs ↦ hs.1

theorem quantumConePosFunctionals_antitone [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {C₁ C₂ : QuantumSet V} (h : C₁ ⊆q C₂) :
    quantumConePosFunctionals pair C₂ ⊆q quantumConePosFunctionals pair C₁ :=
  quantumPolar_antitone pair h

theorem quantumConeStateSpace_antitone [StarAddMonoid W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : V)
    {C₁ C₂ : QuantumSet V} (h : C₁ ⊆q C₂) :
    quantumConeStateSpace pair e C₂ ⊆q quantumConeStateSpace pair e C₁ :=
  fun n _ hs ↦ ⟨quantumPolar_antitone pair h n hs.1, hs.2⟩

/-- Matrix (completely) positive linear map `φ^{(∞)}(C₁) ⊆ C₂`. -/
def IsMatrixPositive (φ : V₁ →ₗ[ℂ] V₂) (C₁ : QuantumSet V₁) (C₂ : QuantumSet V₂) : Prop :=
  QuantumSet.map φ C₁ ⊆q C₂

theorem isMatrixPositive_def (φ : V₁ →ₗ[ℂ] V₂) (C₁ : QuantumSet V₁) (C₂ : QuantumSet V₂) :
    IsMatrixPositive φ C₁ C₂ ↔ QuantumSet.map φ C₁ ⊆q C₂ := Iff.rfl

theorem isMatrixPositive_iff (φ : V₁ →ₗ[ℂ] V₂) (C₁ : QuantumSet V₁) (C₂ : QuantumSet V₂) :
    IsMatrixPositive φ C₁ C₂ ↔ ∀ n : ℕ, (Matrix.map · φ) '' C₁ n ⊆ C₂ n := Iff.rfl

/-- Every matrix positive map is positive on level-`1` slices (lines 4306–4308). -/
theorem IsMatrixPositive.levelOneSlice {φ : V₁ →ₗ[ℂ] V₂} {C₁ : QuantumSet V₁}
    {C₂ : QuantumSet V₂} (hφ : IsMatrixPositive φ C₁ C₂) :
    φ '' levelOneSlice C₁ ⊆ levelOneSlice C₂ := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_levelOneSlice_iff] at hv ⊢
  exact (show (Matrix.of fun (_ _ : Fin 1) ↦ v).map φ = Matrix.of fun (_ _ : Fin 1) ↦ φ v by
    ext i j; rfl) ▸ hφ 1 ⟨Matrix.of fun _ _ ↦ v, hv, rfl⟩

/-- Scalar matrix pairing adjoint identity `⟨φ^{(n)}(x), y⟩ = ⟨x, (φ*)^{(n)}(y)⟩`. -/
theorem scalarMatrixPairing_adjoint {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ} {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ}
    (φ : V₁ →ₗ[ℂ] V₂) (φ_adj : W₂ →ₗ[ℂ] W₁)
    (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂)) {m n : ℕ}
    (x₁ : Matrix (Fin m) (Fin n) V₁) (y₂ : Matrix (Fin m) (Fin n) W₂) :
    scalarMatrixPairing pair₂ m n (x₁.map φ) y₂ =
      scalarMatrixPairing pair₁ m n x₁ (y₂.map φ_adj) := by
  simp only [scalarMatrixPairing_apply, Matrix.map_apply, hadj]

/-- Dual amplification of a matrix positive `*`-linear map preserves positive matrix functionals
(lines 4310–4321). -/
theorem dualAmplification_posFunctionals_paired [StarAddMonoid V₁] [StarAddMonoid W₁]
    [StarAddMonoid V₂] [StarAddMonoid W₂] {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂)
    (hsep₁ : pair₁.SeparatingRight) (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂} (hpos : IsMatrixPositive φ C₁ C₂) :
    QuantumSet.map φ_adj (quantumConePosFunctionals pair₂ C₂) ⊆q
      quantumConePosFunctionals pair₁ C₁ :=
  lDualM_left_paired hp₁ hp₂ hsep₁ φ hstar φ_adj hadj hpos

/-- Dual amplification of a unital matrix positive `*`-linear map maps matrix states to matrix
states (lines 4322–4331). -/
theorem dualAmplification_stateSpace_paired [StarAddMonoid V₁] [StarAddMonoid W₁]
    [StarAddMonoid V₂] [StarAddMonoid W₂] {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂)
    (hsep₁ : pair₁.SeparatingRight) (φ : V₁ →ₗ[ℂ] V₂) (hstar : ∀ x : V₁, φ (star x) = star (φ x))
    (φ_adj : W₂ →ₗ[ℂ] W₁) (hadj : ∀ (x₁ : V₁) (y₂ : W₂), pair₂ (φ x₁) y₂ = pair₁ x₁ (φ_adj y₂))
    {e₁ : V₁} {e₂ : V₂} (hunital : φ e₁ = e₂) {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂}
    (hpos : IsMatrixPositive φ C₁ C₂) :
    QuantumSet.map φ_adj (quantumConeStateSpace pair₂ e₂ C₂) ⊆q
      quantumConeStateSpace pair₁ e₁ C₁ := by
  rintro n _ ⟨s, hs, rfl⟩
  refine ⟨dualAmplification_posFunctionals_paired hp₁ hp₂ hsep₁ φ hstar φ_adj hadj hpos n
    ⟨s, hs.1, rfl⟩, ?_⟩
  rw [← scalarMatrixPairing_adjoint φ φ_adj hadj]
  have hdiag : (Matrix.diagonal fun _ : Fin n ↦ e₁).map φ = Matrix.diagonal fun _ : Fin n ↦ e₂ := by
    ext i j; by_cases hij : i = j <;> simp [hij, hunital]
  rw [hdiag, hs.2]

/-- Weak-adjoint version of `dualAmplification_posFunctionals_paired`. -/
theorem dualAmplification_posFunctionals_weakAdjoint [StarAddMonoid V₁] [StarAddMonoid W₁]
    [StarAddMonoid V₂] [StarAddMonoid W₂] {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂)
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂}
    (hpos : QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) C₁ ⊆q C₂) :
    QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) (quantumConePosFunctionals pair₂ C₂) ⊆q
      quantumConePosFunctionals pair₁ C₁ :=
  lDualM_left hp₁ hp₂ hsep₁ φ hstar hpos

/-- Weak-adjoint version of `dualAmplification_stateSpace_paired`. -/
theorem dualAmplification_stateSpace_weakAdjoint [StarAddMonoid V₁] [StarAddMonoid W₁]
    [StarAddMonoid V₂] [StarAddMonoid W₂] {pair₁ : V₁ →ₗ[ℂ] W₁ →ₗ[ℂ] ℂ}
    {pair₂ : V₂ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ} (hp₁ : IsDualStarPair pair₁) (hp₂ : IsDualStarPair pair₂)
    (hsep₁ : pair₁.SeparatingRight) (φ : WeakBilin pair₁ →L[ℂ] WeakBilin pair₂)
    (hstar : ∀ x : V₁, (φ (star x : V₁) : V₂) = (star (φ x) : V₂))
    {e₁ : V₁} {e₂ : V₂} (hunital : (φ e₁ : V₂) = e₂)
    {C₁ : QuantumSet V₁} {C₂ : QuantumSet V₂}
    (hpos : QuantumSet.map (W := V₂) (fun x : V₁ ↦ (φ x : V₂)) C₁ ⊆q C₂) :
    QuantumSet.map (weakAdjoint pair₁ pair₂ hsep₁ φ) (quantumConeStateSpace pair₂ e₂ C₂) ⊆q
      quantumConeStateSpace pair₁ e₁ C₁ :=
  dualAmplification_stateSpace_paired hp₁ hp₂ hsep₁
    { toFun := fun x ↦ (φ x : V₂), map_add' := φ.map_add, map_smul' := φ.map_smul }
    hstar (weakAdjoint pair₁ pair₂ hsep₁ φ)
    (fun x₁ y₂ ↦ (weakAdjoint_pair_apply pair₁ pair₂ hsep₁ φ x₁ y₂).symm) hunital hpos

end StateSpacesAndAmplification

/-! ### 2. Entanglement Breaking Mappings and Characterization (Lines 4333–4353) -/

section EntanglementBreaking

variable {V V' W W' : Type*}
  [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
  [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

/-- A closed unital quantization of a scalar cone `cV ⊆ V` with respect to `(V, V', pairV)` and
unit `eV : V`: a weakly closed unital quantum cone `C` with `levelOneSlice C = cV` contained in
`minQuantization pairV eV cV`. -/
def IsClosedQuantization (pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (eV : V) (cV : Set V)
    (C : QuantumSet V) : Prop :=
  IsUnitalQuantumCone eV C ∧
  (∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairV)) (C n)) ∧
  levelOneSlice C = cV ∧
  C ⊆q minQuantization pairV eV cV

theorem isClosedQuantization_def (pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (eV : V) (cV : Set V)
    (C : QuantumSet V) :
    IsClosedQuantization pairV eV cV C ↔
      IsUnitalQuantumCone eV C ∧
      (∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairV)) (C n)) ∧
      levelOneSlice C = cV ∧
      C ⊆q minQuantization pairV eV cV := Iff.rfl

/-- Entanglement breaking mapping (lines 4333–4338): `φ` (represented via its dual map `φ_adj`) is
entanglement breaking from `(V, eV, cV)` into `(W, K)` if `(φ*)^{(∞)}(K^⊞) ⊆ C^⊞` for every closed
unital quantization `C` of `cV`. -/
def IsEntanglementBreaking [StarAddMonoid V'] [StarAddMonoid W'] (pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ)
    (pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ) (eV : V) (cV : Set V) (K : QuantumSet W)
    (φ_adj : W' →ₗ[ℂ] V') : Prop :=
  ∀ C : QuantumSet V, IsClosedQuantization pairV eV cV C →
    QuantumSet.map φ_adj (quantumPolar pairW K) ⊆q quantumPolar pairV C

theorem isEntanglementBreaking_def [StarAddMonoid V'] [StarAddMonoid W']
    (pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ) (eV : V) (cV : Set V)
    (K : QuantumSet W) (φ_adj : W' →ₗ[ℂ] V') :
    IsEntanglementBreaking pairV pairW eV cV K φ_adj ↔
      ∀ C : QuantumSet V, IsClosedQuantization pairV eV cV C →
        QuantumSet.map φ_adj (quantumPolar pairW K) ⊆q quantumPolar pairV C := Iff.rfl

/-- Equivalence of `IsEntanglementBreaking` with the state-space formulation
`(φ*)^{(∞)}(S(K)) ⊆ ℝ_+ S(C)` for every closed unital quantization `C` of `cV` (lines 4334–4337),
whenever `K` is a unital quantum cone and `pairW` separates `W'`. -/
theorem isEntanglementBreaking_iff_stateSpace [StarAddMonoid V'] [StarModule ℂ V']
    [StarAddMonoid W] [StarModule ℂ W] [StarAddMonoid W'] [StarModule ℂ W']
    {pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ} {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} (hpW : IsDualStarPair pairW)
    (hsepW : pairW.SeparatingRight) {eV : V} {cV : Set V} {eW : W} {K : QuantumSet W}
    (hK : IsUnitalQuantumCone eW K) (φ_adj : W' →ₗ[ℂ] V') :
    IsEntanglementBreaking pairV pairW eV cV K φ_adj ↔
      ∀ C : QuantumSet V, IsClosedQuantization pairV eV cV C →
        QuantumSet.map φ_adj (quantumConeStateSpace pairW eW K) ⊆q
          quantumConePosFunctionals pairV C := by
  constructor
  · intro hEB C hC
    rintro n _ ⟨y, hy, rfl⟩
    exact hEB C hC n ⟨y, hy.1, rfl⟩
  · intro hS C hC
    rintro n _ ⟨s, hs, rfl⟩
    let c : ℂ := scalarMatrixPairing pairW n n (Matrix.diagonal fun _ : Fin n ↦ eW) s
    have hc_nonneg : 0 ≤ c :=
      (mem_quantumPolar_iff_scalarMatrixPairing hpW hK.1 hs.1).mp hs _ (hK.unit_mem_level n)
    have hc_re : 0 ≤ c.re := (Complex.nonneg_iff.mp hc_nonneg).1
    have hc_im : c.im = 0 := (Complex.nonneg_iff.mp hc_nonneg).2.symm
    rcases eq_or_lt_of_le hc_re with hc0 | hcpos
    · have hc_zero : c = 0 := Complex.ext hc0.symm hc_im
      have hs0 : s = 0 := by
        have hherm_zero : ∀ x : Matrix (Fin n) (Fin n) W, xᴴ = x →
            scalarMatrixPairing pairW n n x s = 0 := fun x hx ↦ by
          obtain ⟨r₁, _, h₁⟩ := hK.2 n x hx
          obtain ⟨r₂, _, h₂⟩ := hK.2 n (-x) (by rw [Matrix.conjTranspose_neg, hx])
          have hp₁ := (mem_quantumPolar_iff_scalarMatrixPairing hpW hK.1 hs.1).mp hs _ h₁
          have hp₂ := (mem_quantumPolar_iff_scalarMatrixPairing hpW hK.1 hs.1).mp hs _ h₂
          have hval₁ : scalarMatrixPairing pairW n n
              (x + (r₁ : ℂ) • Matrix.diagonal fun _ : Fin n ↦ eW) s =
              scalarMatrixPairing pairW n n x s := by
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            change scalarMatrixPairing pairW n n x s + (r₁ : ℂ) * c = _
            rw [hc_zero, mul_zero, add_zero]
          have hval₂ : scalarMatrixPairing pairW n n
              (-x + (r₂ : ℂ) • Matrix.diagonal fun _ : Fin n ↦ eW) s =
              -scalarMatrixPairing pairW n n x s := by
            rw [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul]
            change -scalarMatrixPairing pairW n n x s + (r₂ : ℂ) * c = _
            rw [hc_zero, mul_zero, add_zero]
          rw [hval₁] at hp₁; rw [hval₂] at hp₂
          have h1 := Complex.nonneg_iff.mp hp₁; have h2 := Complex.nonneg_iff.mp hp₂
          rw [Complex.neg_re] at h2
          exact Complex.ext (by simp only [Complex.zero_re]; linarith [h1.1, h2.1])
            (by simp only [Complex.zero_im]; exact h1.2.symm)
        ext i j
        refine hsepW (s i j) fun w ↦ ?_
        have hpair : pairW w (s i j) = scalarMatrixPairing pairW n n (Matrix.single i j w) s := by
          rw [scalarMatrixPairing_apply, Finset.sum_eq_single i
            (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
            (by simp), Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
          simp
        rw [hpair, ← realPart_add_I_smul_imaginaryPart (Matrix.single i j w), map_add,
          LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          hherm_zero _ (mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace _)),
          hherm_zero _ (mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace _)),
          smul_zero, add_zero]
      dsimp only
      rw [hs0, show (0 : Matrix (Fin n) (Fin n) W').map φ_adj = 0 by ext i j; simp]
      exact (isQuantumCone_quantumPolar pairV C).zero_mem ⟨0, 0, by
        rw [mem_quantumPolar_iff]
        exact ⟨Matrix.conjTranspose_zero, fun m x _ ↦ by
          have : matrixPairingProd pairV x (0 : Matrix (Fin 0) (Fin 0) V') = 0 := by
            ext ⟨_, a⟩ _; exact Fin.elim0 a
          rw [this]; exact Matrix.PosSemidef.zero⟩⟩ n
    · let r : ℝ := c.re
      have hr : 0 < r := hcpos
      let s' : Matrix (Fin n) (Fin n) W' := r⁻¹ • s
      have hs'_mem : s' ∈ quantumConeStateSpace pairW eW K n := by
        refine ⟨(isQuantumCone_quantumPolar pairW K).smul_mem (inv_nonneg.mpr hr.le) hs, ?_⟩
        rw [show s' = ((r⁻¹ : ℝ) : ℂ) • s by ext i j; exact (Complex.coe_smul r⁻¹ (s i j)).symm,
          map_smul, smul_eq_mul]
        change ((r⁻¹ : ℝ) : ℂ) * c = 1
        rw [show c = (r : ℂ) from Complex.ext rfl hc_im, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
      have hmap : s.map φ_adj = r • (s'.map φ_adj) := by
        ext i j
        change φ_adj (s i j) = r • φ_adj (r⁻¹ • s i j)
        rw [LinearMap.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      dsimp only
      rw [hmap]
      exact (isQuantumCone_quantumPolar pairV C).smul_mem hr.le (hS C hC n ⟨s', hs'_mem, rfl⟩)

/-- Monotonicity of entanglement breaking in the target quantization `K`: if `K₁ ⊆q K₂` and `φ` is
entanglement breaking into `K₁`, then `φ` is entanglement breaking into `K₂`. -/
theorem IsEntanglementBreaking.mono [StarAddMonoid V'] [StarAddMonoid W']
    {pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ} {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} {eV : V} {cV : Set V}
    {K₁ K₂ : QuantumSet W} {φ_adj : W' →ₗ[ℂ] V'}
    (hEB : IsEntanglementBreaking pairV pairW eV cV K₁ φ_adj) (hsub : K₁ ⊆q K₂) :
    IsEntanglementBreaking pairV pairW eV cV K₂ φ_adj := by
  intro C hC
  rintro n _ ⟨s, hs, rfl⟩
  exact hEB C hC n ⟨s, quantumPolar_antitone pairW hsub n hs, rfl⟩

/-- Monotonicity from `max W_+` (lines 4340–4352): if `φ : V → (W, max W_+)` is entanglement
breaking, then so is `φ : V → (W, K)` for any closed quantum cone `K` containing `W_+` at level
`1`. -/
theorem isEntanglementBreaking_of_maxQuantization [StarAddMonoid V'] [StarAddMonoid W]
    [StarAddMonoid W'] [StarModule ℂ W'] {pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ}
    {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} (hpW : IsDualStarPair pairW) {eV : V} {cV : Set V}
    {cW : Set W} (hcW_ne : cW.Nonempty) {K : QuantumSet W} (hK : IsQuantumCone K)
    (hK_closed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairW)) (K n))
    (hslice : cW ⊆ levelOneSlice K) {φ_adj : W' →ₗ[ℂ] V'}
    (hEB : IsEntanglementBreaking pairV pairW eV cV (maxQuantization pairW cW) φ_adj) :
    IsEntanglementBreaking pairV pairW eV cV K φ_adj :=
  hEB.mono (maxQuantization_subset_of_quantization hpW hcW_ne hK hK_closed
    (levelOneQuantumSet_subset_iff.mpr hslice))

/-- **Paulsen–Todorov–Tomforde characterization of entanglement breaking mappings** (lines
4374–4378): under `t1_bipolar` on `K` and `minQuantization pairV eV cV` being a closed unital
quantization of `cV`, `φ` is entanglement breaking iff `φ : (V, min cV) → (W, K)` is matrix
positive. -/
theorem isEntanglementBreaking_iff_min_matrixPositive [StarModule ℂ V] [StarAddMonoid V']
    [StarAddMonoid W] [StarAddMonoid W'] [StarModule ℂ W']
    {pairV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ} {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} (hpV : IsDualStarPair pairV)
    (hpW : IsDualStarPair pairW) (hsepVR : pairV.SeparatingRight) {eV : V} {cV : Set V}
    {K : QuantumSet W} (hK : IsQuantumCone K)
    (hK_closed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairW)) (K n))
    (hK_ne : ∃ m, (K m).Nonempty)
    (hmin : IsClosedQuantization pairV eV cV (minQuantization pairV eV cV))
    (φ : V →ₗ[ℂ] W) (hstar : ∀ x : V, φ (star x) = star (φ x))
    (φ_adj : W' →ₗ[ℂ] V') (hadj : ∀ (x : V) (y : W'), pairW (φ x) y = pairV x (φ_adj y)) :
    IsEntanglementBreaking pairV pairW eV cV K φ_adj ↔
      IsMatrixPositive φ (minQuantization pairV eV cV) K := by
  constructor
  · intro hEB
    have hright := lDualM_right_paired φ hstar φ_adj hadj (hEB (minQuantization pairV eV cV) hmin)
    rw [t1_bipolar hpW hK hK_closed hK_ne] at hright
    rintro n _ ⟨x, hx, rfl⟩
    exact hright n ⟨x, subset_quantumBipolar pairV
      (isQuantumCone_minQuantization pairV eV cV).1 n hx, rfl⟩
  · intro hMP C hC
    refine lDualM_left_paired hpV hpW hsepVR φ hstar φ_adj hadj ?_
    rintro n _ ⟨x, hx, rfl⟩
    exact hMP n ⟨x, hC.2.2.2 n hx, rfl⟩

end EntanglementBreaking

/-! ### 3. Finite-Dimensional Von Neumann Algebras and Canonical Matrix Positivity -/

section StarLinearDual

/-- Algebraic dual `V →ₗ[ℂ] ℂ` equipped with the canonical dual involution
`(star f)(x) = star (f (star x))`. -/
@[ext] structure StarLinearDual (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Underlying `ℂ`-linear functional `V →ₗ[ℂ] ℂ`. -/
  toLinearMap : V →ₗ[ℂ] ℂ

section StarLinearDualInstances

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

instance instAddCommGroupStarLinearDual : AddCommGroup (StarLinearDual V) where
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  add_assoc _ _ _ := StarLinearDual.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := StarLinearDual.ext (zero_add _)
  add_zero _ := StarLinearDual.ext (add_zero _)
  nsmul n f := ⟨n • f.toLinearMap⟩
  nsmul_zero _ := StarLinearDual.ext (zero_nsmul _)
  nsmul_succ _ _ := StarLinearDual.ext (succ_nsmul _ _)
  neg f := ⟨-f.toLinearMap⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap⟩
  sub_eq_add_neg _ _ := StarLinearDual.ext (sub_eq_add_neg _ _)
  zsmul n f := ⟨n • f.toLinearMap⟩
  zsmul_zero' _ := StarLinearDual.ext (zero_zsmul _)
  zsmul_succ' _ _ := StarLinearDual.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := StarLinearDual.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := StarLinearDual.ext (neg_add_cancel _)
  add_comm _ _ := StarLinearDual.ext (add_comm _ _)

instance instModuleComplexStarLinearDual : Module ℂ (StarLinearDual V) where
  smul c f := ⟨c • f.toLinearMap⟩
  one_smul _ := StarLinearDual.ext (one_smul _ _)
  mul_smul _ _ _ := StarLinearDual.ext (mul_smul _ _ _)
  smul_zero _ := StarLinearDual.ext (smul_zero _)
  smul_add _ _ _ := StarLinearDual.ext (smul_add _ _ _)
  add_smul _ _ _ := StarLinearDual.ext (add_smul _ _ _)
  zero_smul _ := StarLinearDual.ext (zero_smul _ _)

@[simp] theorem toLinearMap_zero : (0 : StarLinearDual V).toLinearMap = 0 := rfl
@[simp] theorem toLinearMap_add (f g : StarLinearDual V) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl
@[simp] theorem toLinearMap_neg (f : StarLinearDual V) :
    (-f).toLinearMap = -f.toLinearMap := rfl
@[simp] theorem toLinearMap_smul (c : ℂ) (f : StarLinearDual V) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

section WithStar

variable [StarAddMonoid V] [StarModule ℂ V]

instance instStarAddMonoidStarLinearDual : StarAddMonoid (StarLinearDual V) where
  star f :=
    ⟨{ toFun := fun x ↦ star (f.toLinearMap (star x))
       map_add' := fun x y ↦ by rw [star_add, map_add, star_add]
       map_smul' := fun c x ↦ by
         rw [star_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply, smul_eq_mul,
           mul_comm] }⟩
  star_involutive f := StarLinearDual.ext <| LinearMap.ext fun x ↦ by
    change star (star (f.toLinearMap (star (star x)))) = f.toLinearMap x
    rw [star_star, star_star]
  star_add f g := StarLinearDual.ext <| LinearMap.ext fun x ↦ by
    change star ((f.toLinearMap + g.toLinearMap) (star x)) =
      star (f.toLinearMap (star x)) + star (g.toLinearMap (star x))
    rw [LinearMap.add_apply, star_add]

@[simp] theorem toLinearMap_star_apply (f : StarLinearDual V) (x : V) :
    (star f).toLinearMap x = star (f.toLinearMap (star x)) := rfl

instance instStarModuleComplexStarLinearDual : StarModule ℂ (StarLinearDual V) where
  star_smul c f := StarLinearDual.ext <| LinearMap.ext fun x ↦ by
    simp [toLinearMap_star_apply, smul_eq_mul]

end WithStar

/-- Canonical bilinear evaluation pairing `(x, f) ↦ f(x)` between `V` and `StarLinearDual V`. -/
def evalPairing : V →ₗ[ℂ] StarLinearDual V →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun f ↦ f.toLinearMap x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext f; exact map_add f.toLinearMap x y
  map_smul' c x := by ext f; exact map_smul f.toLinearMap c x

@[simp] theorem evalPairing_apply (x : V) (f : StarLinearDual V) :
    evalPairing x f = f.toLinearMap x := rfl

theorem isDualPair_evalPairing : IsDualPair (evalPairing (V := V)) := by
  refine ⟨fun x hx ↦ ?_, fun f hf ↦ StarLinearDual.ext (LinearMap.ext hf)⟩
  let b := Module.Basis.ofVectorSpace ℂ V
  apply b.repr.injective
  ext i
  simpa [Module.Basis.coord_apply] using hx ⟨b.coord i⟩

theorem isDualStarPair_evalPairing [StarAddMonoid V] [StarModule ℂ V] :
    IsDualStarPair (evalPairing (V := V)) := fun x f ↦ by
  simp [evalPairing_apply, toLinearMap_star_apply]

end StarLinearDualInstances

end StarLinearDual

section VonNeumannMatrixPositivity

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]

/-- Block operator on `PiLp 2 (fun _ : Fin n ↦ K)` associated to an `n × n` matrix `A` with entries
in a von Neumann algebra `M : VonNeumannAlgebra K`. -/
def vonNeumannBlockOp {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) :
    PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin n, (A i j : K →L[ℂ] K) (v.ofLp j)
      map_add' := fun v w ↦ by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [Finset.smul_sum] }

@[simp] theorem vonNeumannBlockOp_apply {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) (v : PiLp 2 (fun _ : Fin n ↦ K)) (i : Fin n) :
    (vonNeumannBlockOp A v).ofLp i = ∑ j : Fin n, (A i j : K →L[ℂ] K) (v.ofLp j) := rfl

theorem inner_vonNeumannBlockOp {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) (v w : PiLp 2 (fun _ : Fin n ↦ K)) :
    ⟪v, vonNeumannBlockOp A w⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, ⟪v.ofLp i, (A i j : K →L[ℂ] K) (w.ofLp j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [vonNeumannBlockOp_apply, inner_sum]

theorem vonNeumannBlockOp_conjTranspose_inner {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) (v w : PiLp 2 (fun _ : Fin n ↦ K)) :
    ⟪vonNeumannBlockOp A v, w⟫_ℂ = ⟪v, vonNeumannBlockOp Aᴴ w⟫_ℂ := by
  rw [PiLp.inner_apply, inner_vonNeumannBlockOp]
  simp_rw [vonNeumannBlockOp_apply, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : ((Aᴴ j i : M.toStarSubalgebra) : K →L[ℂ] K) =
      ContinuousLinearMap.adjoint (A i j : K →L[ℂ] K) := rfl
  rw [hadj]
  exact (ContinuousLinearMap.adjoint_inner_right (A i j : K →L[ℂ] K) (v.ofLp j) (w.ofLp i)).symm

theorem vonNeumannBlockOp_add {M : VonNeumannAlgebra K} {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) M.toStarSubalgebra) :
    vonNeumannBlockOp (A + B) = vonNeumannBlockOp A + vonNeumannBlockOp B := by
  ext v i; simp [vonNeumannBlockOp_apply, Finset.sum_add_distrib]

/-- Canonical matrix positive cone `M(M)_+` of a finite-dimensional von Neumann algebra
`M : VonNeumannAlgebra K`: `A ∈ M_n(M)` is positive iff its block operator on `K^{⊕ n}` is
positive. -/
def vonNeumannMatrixPosCone (M : VonNeumannAlgebra K) : QuantumSet M.toStarSubalgebra :=
  fun n ↦ {A : Matrix (Fin n) (Fin n) M.toStarSubalgebra | (vonNeumannBlockOp A).IsPositive}

@[simp] theorem mem_vonNeumannMatrixPosCone_iff {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) :
    A ∈ vonNeumannMatrixPosCone M n ↔ (vonNeumannBlockOp A).IsPositive := Iff.rfl

/-- Quadratic-form characterization of `vonNeumannMatrixPosCone M`: `A ∈ M_n(M)_+` iff
`0 ≤ ∑ i j, ⟪v i, A_{ij}(v j)⟫_ℂ` for all `v : Fin n → K`. -/
theorem mem_vonNeumannMatrixPosCone_iff_quadratic {M : VonNeumannAlgebra K} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra) :
    A ∈ vonNeumannMatrixPosCone M n ↔
      ∀ v : Fin n → K, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, (A i j : K →L[ℂ] K) (v j)⟫_ℂ := by
  rw [mem_vonNeumannMatrixPosCone_iff, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    LinearMap.isPositive_iff_complex]
  have hinner : ∀ u : PiLp 2 (fun _ : Fin n ↦ K),
      ⟪vonNeumannBlockOp A u, u⟫_ℂ =
        star (∑ i : Fin n, ∑ j : Fin n, ⟪u.ofLp i, (A i j : K →L[ℂ] K) (u.ofLp j)⟫_ℂ) := fun u ↦ by
    rw [← inner_vonNeumannBlockOp, RCLike.star_def, inner_conj_symm]
  constructor
  · intro h v
    let u : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 v
    obtain ⟨hre, hnonneg⟩ := h u
    have hconj : ⟪vonNeumannBlockOp A u, u⟫_ℂ =
        star (∑ i : Fin n, ∑ j : Fin n, ⟪v i, (A i j : K →L[ℂ] K) (v j)⟫_ℂ) := hinner u
    rw [Complex.nonneg_iff]
    have him : (∑ i : Fin n, ∑ j : Fin n, ⟪v i, (A i j : K →L[ℂ] K) (v j)⟫_ℂ).im = 0 := by
      have h1 : (⟪vonNeumannBlockOp A u, u⟫_ℂ).im = 0 := by
        simpa [RCLike.re_to_complex] using (congrArg Complex.im hre).symm
      have h2 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    have hre' : (∑ i : Fin n, ∑ j : Fin n, ⟪v i, (A i j : K →L[ℂ] K) (v j)⟫_ℂ).re =
        (⟪vonNeumannBlockOp A u, u⟫_ℂ).re := by
      have h2 := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re] at h2
      exact h2.symm
    exact ⟨hre' ▸ hnonneg, him.symm⟩
  · intro h u
    have hpos := Complex.nonneg_iff.mp (h u.ofLp)
    have hconj := hinner u
    have hre' : (⟪vonNeumannBlockOp A u, u⟫_ℂ).re =
        (∑ i : Fin n, ∑ j : Fin n, ⟪u.ofLp i, (A i j : K →L[ℂ] K) (u.ofLp j)⟫_ℂ).re := by
      have h2 := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re] at h2
      exact h2
    have him' : (⟪vonNeumannBlockOp A u, u⟫_ℂ).im = 0 := by
      have h2 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith [hpos.2]
    refine ⟨Complex.ext rfl (by simp [him']), ?_⟩
    change 0 ≤ (⟪vonNeumannBlockOp A u, u⟫_ℂ).re
    rw [hre']
    exact hpos.1

/-- Every matrix in `vonNeumannMatrixPosCone M` is Hermitian (`Aᴴ = A`). -/
theorem hermitian_of_mem_vonNeumannMatrixPosCone {M : VonNeumannAlgebra K} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) M.toStarSubalgebra} (hA : A ∈ vonNeumannMatrixPosCone M n) :
    Aᴴ = A := by
  ext i j x
  refine ext_inner_left ℂ fun y ↦ ?_
  let v : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 (Pi.single i y)
  let w : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 (Pi.single j x)
  have hsym : ⟪vonNeumannBlockOp A v, w⟫_ℂ = ⟪v, vonNeumannBlockOp A w⟫_ℂ := hA.isSymmetric v w
  rw [vonNeumannBlockOp_conjTranspose_inner] at hsym
  have hpick : ∀ B : Matrix (Fin n) (Fin n) M.toStarSubalgebra,
      ⟪v, vonNeumannBlockOp B w⟫_ℂ = ⟪y, (B i j : K →L[ℂ] K) x⟫_ℂ := fun B ↦ by
    rw [inner_vonNeumannBlockOp,
      Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [v, Pi.single_eq_of_ne ha]) (by simp),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [w, Pi.single_eq_of_ne hb]) (by simp)]
    simp [v, w]
  exact (hpick Aᴴ).symm.trans (hsym.trans (hpick A))

theorem isQuantumCone_vonNeumannMatrixPosCone (M : VonNeumannAlgebra K) :
    IsQuantumCone (vonNeumannMatrixPosCone M) := by
  refine ⟨fun _ _ hA ↦ hermitian_of_mem_vonNeumannMatrixPosCone hA,
    fun hA hB ↦ by rw [mem_vonNeumannMatrixPosCone_iff, vonNeumannBlockOp_add]; exact hA.add hB,
    fun {m n} a A hA ↦ ?_⟩
  rw [mem_vonNeumannMatrixPosCone_iff_quadratic] at hA ⊢
  intro v
  let w : Fin m → K := fun k ↦ ∑ i : Fin n, a k i • v i
  have heq : ∑ i : Fin n, ∑ j : Fin n,
      ⟪v i, ((Matrix.opBimodule aᴴ A a i j : M.toStarSubalgebra) : K →L[ℂ] K) (v j)⟫_ℂ =
      ∑ k : Fin m, ∑ l : Fin m, ⟪w k, (A k l : K →L[ℂ] K) (w l)⟫_ℂ := by
    have hterm : ∀ k l : Fin m, ⟪w k, (A k l : K →L[ℂ] K) (w l)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n,
          (star (a k i) * a l j) * ⟪v i, (A k l : K →L[ℂ] K) (v j)⟫_ℂ := fun k l ↦ by
      dsimp only [w]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, inner_smul_left, inner_smul_right, ← Complex.star_def]
      ring
    simp_rw [hterm]
    calc ∑ i : Fin n, ∑ j : Fin n,
          ⟪v i, ((Matrix.opBimodule aᴴ A a i j : M.toStarSubalgebra) : K →L[ℂ] K) (v j)⟫_ℂ
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin m,
            (star (a k i) * a l j) * ⟪v i, (A k l : K →L[ℂ] K) (v j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hcoe : ((Matrix.opBimodule aᴴ A a i j : M.toStarSubalgebra) : K →L[ℂ] K) =
              ∑ k : Fin m, ∑ l : Fin m, (star (a k i) * a l j) • (A k l : K →L[ℂ] K) := by
            simp [Matrix.opBimodule_apply, Matrix.conjTranspose_apply]
          rw [hcoe, sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_apply, inner_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [smul_apply, inner_smul_right]
      _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (star (a k i) * a l j) * ⟪v i, (A k l : K →L[ℂ] K) (v j)⟫_ℂ := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  exact heq ▸ hA w

theorem isUnitalQuantumCone_vonNeumannMatrixPosCone (M : VonNeumannAlgebra K) :
    IsUnitalQuantumCone (1 : M.toStarSubalgebra) (vonNeumannMatrixPosCone M) := by
  refine ⟨isQuantumCone_vonNeumannMatrixPosCone M, fun n A hA ↦ ?_⟩
  let r : ℝ := ‖vonNeumannBlockOp A‖ + 1
  refine ⟨r, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ?_⟩
  rw [mem_vonNeumannMatrixPosCone_iff_quadratic]
  intro v
  let u : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 v
  let E : Matrix (Fin n) (Fin n) M.toStarSubalgebra :=
    (r : ℂ) • Matrix.diagonal fun _ : Fin n ↦ (1 : M.toStarSubalgebra)
  have hdiag : ∑ i : Fin n, ∑ j : Fin n, ⟪v i, (E i j : K →L[ℂ] K) (v j)⟫_ℂ =
      ((r * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ i : Fin n, ∑ j : Fin n, ⟪v i, (E i j : K →L[ℂ] K) (v j)⟫_ℂ =
        (r : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        have h0 : E i j = 0 := by
          simp [E, Matrix.smul_apply, Matrix.one_apply_ne hj.symm]
        rw [h0]; simp) (by simp)]
      have h1 : (E i i : K →L[ℂ] K) = (r : ℂ) • (1 : K →L[ℂ] K) := by
        simp [E, Matrix.smul_apply]
      rw [h1, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    congr 2; rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      ⟪v i, ((A + E) i j : K →L[ℂ] K) (v j)⟫_ℂ =
      ⟪u, vonNeumannBlockOp A u⟫_ℂ + ((r * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hdiag, inner_vonNeumannBlockOp]
    change ∑ i : Fin n, ∑ j : Fin n,
      ⟪v i, ((A i j : K →L[ℂ] K) (v j) + (E i j : K →L[ℂ] K) (v j))⟫_ℂ = _
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    rfl
  change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, ((A + E) i j : K →L[ℂ] K) (v j)⟫_ℂ
  rw [hsum, Complex.nonneg_iff]
  have hsym : ⟪vonNeumannBlockOp A u, u⟫_ℂ = ⟪u, vonNeumannBlockOp A u⟫_ℂ := by
    rw [vonNeumannBlockOp_conjTranspose_inner, hA]
  have him : (⟪u, vonNeumannBlockOp A u⟫_ℂ).im = 0 := by
    have hconj : star ⟪u, vonNeumannBlockOp A u⟫_ℂ = ⟪u, vonNeumannBlockOp A u⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm, hsym]
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have hbound : |(⟪u, vonNeumannBlockOp A u⟫_ℂ).re| ≤ ‖vonNeumannBlockOp A‖ * ‖u‖ ^ 2 := by
    calc |(⟪u, vonNeumannBlockOp A u⟫_ℂ).re|
        ≤ ‖⟪u, vonNeumannBlockOp A u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖vonNeumannBlockOp A u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖vonNeumannBlockOp A‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((vonNeumannBlockOp A).le_opNorm u) (norm_nonneg u)
      _ = ‖vonNeumannBlockOp A‖ * ‖u‖ ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re]
    have hge := (abs_le.mp hbound).1
    nlinarith [sq_nonneg ‖u‖]
  · rw [Complex.add_im, Complex.ofReal_im, him, add_zero]

/-- Weak closedness of `vonNeumannMatrixPosCone M` in `Matrix (Fin n) (Fin n) (WeakBilin
evalPairing)`. -/
theorem isClosed_vonNeumannMatrixPosCone (M : VonNeumannAlgebra K) (n : ℕ) :
    _root_.IsClosed
      (X := Matrix (Fin n) (Fin n) (WeakBilin (evalPairing (V := M.toStarSubalgebra))))
      (vonNeumannMatrixPosCone M n) := by
  let coeM : WeakBilin (evalPairing (V := M.toStarSubalgebra)) → K →L[ℂ] K :=
    fun T ↦ (show M.toStarSubalgebra from T : K →L[ℂ] K)
  let S : Set (Matrix (Fin n) (Fin n) (WeakBilin (evalPairing (V := M.toStarSubalgebra)))) :=
    vonNeumannMatrixPosCone M n
  have heq : S =
      ⋂ (v : Fin n → K), {A : Matrix (Fin n) (Fin n)
        (WeakBilin (evalPairing (V := M.toStarSubalgebra))) |
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, coeM (A i j) (v j)⟫_ℂ} := by
    ext A
    rw [Set.mem_iInter]
    exact mem_vonNeumannMatrixPosCone_iff_quadratic (A : Matrix (Fin n) (Fin n) M.toStarSubalgebra)
  change _root_.IsClosed S
  rw [heq]
  refine isClosed_iInter fun v ↦ ?_
  have hcont : Continuous
      (fun A : Matrix (Fin n) (Fin n) (WeakBilin (evalPairing (V := M.toStarSubalgebra))) ↦
        ∑ i : Fin n, ∑ j : Fin n, ⟪v i, coeM (A i j) (v j)⟫_ℂ) := by
    have hentry : ∀ i j : Fin n, Continuous
        (fun A : Matrix (Fin n) (Fin n) (WeakBilin (evalPairing (V := M.toStarSubalgebra))) ↦
          ⟪v i, coeM (A i j) (v j)⟫_ℂ) := fun i j ↦ by
      let f : StarLinearDual M.toStarSubalgebra :=
        ⟨{ toFun := fun T ↦ ⟪v i, (T : K →L[ℂ] K) (v j)⟫_ℂ
           map_add' := fun T₁ T₂ ↦ inner_add_right _ _ _
           map_smul' := fun c T ↦ by
             change ⟪v i, c • (T : K →L[ℂ] K) (v j)⟫_ℂ = _
             rw [inner_smul_right, RingHom.id_apply, smul_eq_mul] }⟩
      change Continuous
        (fun A : Fin n → Fin n → WeakBilin (evalPairing (V := M.toStarSubalgebra)) ↦
          evalPairing (A i j : M.toStarSubalgebra) f)
      exact (WeakBilin.eval_continuous (evalPairing (V := M.toStarSubalgebra)) f).comp
        ((continuous_apply j).comp (continuous_apply i))
    fun_prop
  have hclosed_nonneg : _root_.IsClosed {z : ℂ | 0 ≤ z} := by
    have hset : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Complex.nonneg_iff, eq_comm]
    rw [hset]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  exact hclosed_nonneg.preimage hcont

/-- Bipolar theorem for a finite-dimensional von Neumann algebra: `M(M)_+^{⊞⊞} = M(M)_+`. -/
theorem vonNeumannMatrixPosCone_bipolar (M : VonNeumannAlgebra K) :
    quantumPolar (evalPairing (V := M.toStarSubalgebra)).flip
      (quantumPolar evalPairing (vonNeumannMatrixPosCone M)) = vonNeumannMatrixPosCone M :=
  t1_bipolar isDualStarPair_evalPairing (isQuantumCone_vonNeumannMatrixPosCone M)
    (isClosed_vonNeumannMatrixPosCone M)
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ (1 : M.toStarSubalgebra),
      (isUnitalQuantumCone_vonNeumannMatrixPosCone M).unit_mem_level 1⟩

end VonNeumannMatrixPositivity

/-! ### 4. Proposition (Section 4.9, Lines 4360–4405) -/

section PropositionEB

section HilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- Complete `min`/`max` polar duality for `(H, \overline{H})` (all four identities from
`cormincbar`, `tmax32`, and `t1_bipolar`). -/
theorem tmax32_all {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    quantumPolar hilbertPairing.flip
      (maxQuantization hilbertPairing.flip (hilbertCone (toConj e))) =
        minQuantization hilbertPairing e (hilbertCone e) ∧
    quantumPolar hilbertPairing.flip
      (minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e))) =
        maxQuantization hilbertPairing (hilbertCone e) ∧
    quantumPolar hilbertPairing
      (minQuantization hilbertPairing e (hilbertCone e)) =
        maxQuantization hilbertPairing.flip (hilbertCone (toConj e)) ∧
    quantumPolar hilbertPairing
      (maxQuantization hilbertPairing (hilbertCone e)) =
        minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e)) := by
  obtain ⟨h1, h2⟩ := tmax32 he_star he_norm
  obtain ⟨_, _, _, hmax_cbar⟩ := cormincbar he_star he_norm
  refine ⟨h1, h2, by rw [hmax_cbar, minQuantization_def], ?_⟩
  rw [← h2]
  have hcone := isQuantumCone_minQuantization hilbertPairing.flip (toConj e)
    (hilbertCone (toConj e))
  have hclosed := isClosed_minQuantization hilbertPairing.flip
    isDualStarPair_hilbertPairing.flip isDualPair_hilbertPairing.2 (toConj e)
    (hilbertCone (toConj e))
  have hu := (isUnitalQuantumCone_minQuantization hilbertPairing.flip
    (isUnitalCone_hilbertCone (e := toConj e) (by rw [← toConj_star, he_star])
      (by rw [norm_toConj, he_norm]))).unit_mem_level 1
  exact t1_bipolar isDualStarPair_hilbertPairing.flip hcone hclosed ⟨1, _, hu⟩

/-- `minQuantization hilbertPairing e (hilbertCone e)` is a closed unital quantization of
`hilbertCone e`. -/
theorem isClosedQuantization_minQuantization_hilbert [CompleteSpace H] {e : H}
    (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsClosedQuantization hilbertPairing e (hilbertCone e)
      (minQuantization hilbertPairing e (hilbertCone e)) := by
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hneg : -e ∉ hilbertCone e := fun h ↦ by
    have he0 : e = 0 := isSeparatedCone_hilbertCone.2 e hc.unit_mem h
    rw [he0, norm_zero] at he_norm; norm_num at he_norm
  have hstates : ∀ σ ∈ coneStateSpace e (hilbertCone e),
      ∃ y : ConjHilbert H, ∀ x : H, hilbertPairing x y = σ x := fun σ hσ ↦ by
    obtain ⟨w, ⟨_, hw⟩, _⟩ := hilbertCone_coneStateSpace_eq_paired he_star he_norm hσ
    exact ⟨w, hw⟩
  exact ⟨isUnitalQuantumCone_minQuantization hilbertPairing hc,
    isClosed_minQuantization hilbertPairing isDualStarPair_hilbertPairing
      isDualPair_hilbertPairing.1 e (hilbertCone e),
    levelOneSlice_minQuantization_eq hc (isArchimedeanCone_hilbertCone he_star he_norm) hneg
      hstates,
    QuantumSet.subset_refl _⟩

/-- `minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e))` is a closed unital
quantization of `hilbertCone (toConj e)`. -/
theorem isClosedQuantization_minQuantization_conjHilbert [CompleteSpace H] {e : H}
    (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsClosedQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e))
      (minQuantization hilbertPairing.flip (toConj e) (hilbertCone (toConj e))) := by
  have he_star' : star (toConj e) = toConj e := by rw [← toConj_star, he_star]
  have he_norm' : ‖toConj e‖ = 1 := by rw [norm_toConj, he_norm]
  have hc := isUnitalCone_hilbertCone he_star' he_norm'
  have hneg : -toConj e ∉ hilbertCone (toConj e) := fun h ↦ by
    have he0 : toConj e = 0 := isSeparatedCone_hilbertCone.2 (toConj e) hc.unit_mem h
    rw [he0, norm_zero] at he_norm'; norm_num at he_norm'
  have hstates : ∀ σ ∈ coneStateSpace (toConj e) (hilbertCone (toConj e)),
      ∃ x : H, ∀ w : ConjHilbert H, hilbertPairing.flip w x = σ w := fun σ hσ ↦ by
    obtain ⟨u, ⟨_, hu⟩, _⟩ := hilbertCone_coneStateSpace_eq_paired he_star' he_norm' hσ
    refine ⟨u.ofConj.ofConj, fun w ↦ ?_⟩
    simpa [hilbertPairing_apply, inner_conjHilbert] using hu w
  exact ⟨isUnitalQuantumCone_minQuantization hilbertPairing.flip hc,
    isClosed_minQuantization hilbertPairing.flip isDualStarPair_hilbertPairing.flip
      isDualPair_hilbertPairing.2 (toConj e) (hilbertCone (toConj e)),
    levelOneSlice_minQuantization_eq hc (isArchimedeanCone_hilbertCone he_star' he_norm') hneg
      hstates,
    QuantumSet.subset_refl _⟩

end HilbertHelpers

section AbstractCore

variable {H W W' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
  [AddCommGroup W'] [Module ℂ W'] [StarAddMonoid W'] [StarModule ℂ W']

/-- Abstract forward core of Proposition (lines 4360–4365): for any dual `*`-pair `(W, W', pairW)`
and closed nonempty quantum cone `K` on `W`, a paired `*`-linear map `φ : H → W` with adjoint
`φ_adj : W' → \overline{H}` is entanglement breaking iff `φ_adj : (W', K^⊞) → (\overline{H},
max \overline{H}_+)` is matrix positive. -/
theorem propEB_abstract_from_hilbert {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} (hpW : IsDualStarPair pairW)
    {K : QuantumSet W} (hK : IsQuantumCone K)
    (hK_closed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairW)) (K n))
    (hK_ne : ∃ m, (K m).Nonempty)
    (φ : H →ₗ[ℂ] W) (hstar : ∀ x : H, φ (star x) = star (φ x))
    (φ_adj : W' →ₗ[ℂ] ConjHilbert H)
    (hadj : ∀ (x : H) (y : W'), pairW (φ x) y = hilbertPairing x (φ_adj y)) :
    IsEntanglementBreaking hilbertPairing pairW e (hilbertCone e) K φ_adj ↔
      IsMatrixPositive φ_adj (quantumPolar pairW K)
        (maxQuantization hilbertPairing.flip (hilbertCone (toConj e))) := by
  rw [isEntanglementBreaking_iff_min_matrixPositive isDualStarPair_hilbertPairing hpW
    isDualPair_hilbertPairing.2 hK hK_closed hK_ne
    (isClosedQuantization_minQuantization_hilbert he_star he_norm) φ hstar φ_adj hadj]
  obtain ⟨hmax_pol, _, hmin_pol, _⟩ := tmax32_all he_star he_norm
  constructor
  · intro hMP
    have hleft := lDualM_left_paired isDualStarPair_hilbertPairing hpW isDualPair_hilbertPairing.2
      φ hstar φ_adj hadj hMP
    rwa [hmin_pol] at hleft
  · intro hMP_adj
    have hright := lDualM_right_paired φ hstar φ_adj hadj hMP_adj
    rwa [hmax_pol, t1_bipolar hpW hK hK_closed hK_ne] at hright

/-- Abstract dual core of Proposition (lines 4365–4369): for any dual `*`-pair `(W, W', pairW)`
with `pairW.SeparatingRight` and closed nonempty quantum cone `K` on `W`, for a paired `*`-linear
map `φ : W → H` with adjoint `φ_adj : \overline{H} → W'`, `φ_adj` is entanglement breaking into
`(W', K^⊞)` iff `φ : (W, K) → (H, max H_+)` is matrix positive. -/
theorem propEB_abstract_to_hilbert [StarModule ℂ W] {e : H} (he_star : star e = e)
    (he_norm : ‖e‖ = 1) {pairW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ} (hpW : IsDualStarPair pairW)
    (hsepWR : pairW.SeparatingRight) {K : QuantumSet W} (hK : IsQuantumCone K)
    (hK_closed : ∀ n : ℕ, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin pairW)) (K n))
    (hK_ne : ∃ m, (K m).Nonempty)
    (φ : W →ₗ[ℂ] H) (hstar : ∀ w : W, φ (star w) = star (φ w))
    (φ_adj : ConjHilbert H →ₗ[ℂ] W')
    (hadj : ∀ (w : W) (η : ConjHilbert H), hilbertPairing (φ w) η = pairW w (φ_adj η)) :
    IsEntanglementBreaking hilbertPairing.flip pairW.flip (toConj e) (hilbertCone (toConj e))
        (quantumPolar pairW K) φ ↔
      IsMatrixPositive φ K (maxQuantization hilbertPairing (hilbertCone e)) := by
  have hstar_adj : ∀ η : ConjHilbert H, φ_adj (star η) = star (φ_adj η) :=
    map_star_adjoint_eq hpW isDualStarPair_hilbertPairing hsepWR φ hstar φ_adj hadj
  have hadj_flip : ∀ (η : ConjHilbert H) (w : W),
      pairW.flip (φ_adj η) w = hilbertPairing.flip η (φ w) := fun η w ↦ (hadj w η).symm
  have hKdual_ne : ∃ m, (quantumPolar pairW K m).Nonempty :=
    ⟨0, 0, by
      rw [mem_quantumPolar_iff]
      exact ⟨Matrix.conjTranspose_zero, fun m x _ ↦ by
        have : matrixPairingProd pairW x (0 : Matrix (Fin 0) (Fin 0) W') = 0 := by
          ext ⟨_, a⟩ _; exact Fin.elim0 a
        rw [this]; exact Matrix.PosSemidef.zero⟩⟩
  rw [isEntanglementBreaking_iff_min_matrixPositive isDualStarPair_hilbertPairing.flip hpW.flip
    isDualPair_hilbertPairing.1 (isQuantumCone_quantumPolar pairW K)
    (isClosed_quantumPolar pairW hpW hsepWR K) hKdual_ne
    (isClosedQuantization_minQuantization_conjHilbert he_star he_norm) φ_adj hstar_adj φ hadj_flip]
  obtain ⟨_, hmin_cbar_pol, _, hmax_c_pol⟩ := tmax32_all he_star he_norm
  constructor
  · intro hMP_adj
    have hleft := lDualM_left_paired isDualStarPair_hilbertPairing.flip hpW.flip
      isDualPair_hilbertPairing.1 φ_adj hstar_adj φ hadj_flip hMP_adj
    rwa [t1_bipolar hpW hK hK_closed hK_ne, hmin_cbar_pol] at hleft
  · intro hMP
    have hleft := lDualM_left_paired hpW isDualStarPair_hilbertPairing hsepWR φ hstar φ_adj hadj
      hMP
    rwa [hmax_c_pol] at hleft

end AbstractCore

section CanonicalAdjoints

/-- Canonical weak adjoint `φ* : M* → \overline{H}` of a bounded linear map `φ : H →L[ℂ] M` into a
finite-dimensional von Neumann algebra `M`. -/
def hilbertVonNeumannAdjoint {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K] {M : VonNeumannAlgebra K} (φ : H →L[ℂ] M.toStarSubalgebra) :
    StarLinearDual M.toStarSubalgebra →ₗ[ℂ] ConjHilbert H :=
  have : FiniteDimensional ℂ M.toStarSubalgebra :=
    Submodule.finiteDimensional_of_le (le_top : M.toStarSubalgebra.toSubmodule ≤ ⊤)
  { toFun := fun f ↦ conjHilbertToStrongDual.symm (f.toLinearMap.toContinuousLinearMap.comp φ)
    map_add' := fun _ _ ↦ by apply conjHilbertToStrongDual.injective; ext x; simp
    map_smul' := fun _ _ ↦ by apply conjHilbertToStrongDual.injective; ext x; simp }

theorem hilbertVonNeumannAdjoint_pair_apply {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {M : VonNeumannAlgebra K}
    (φ : H →L[ℂ] M.toStarSubalgebra) (x : H) (f : StarLinearDual M.toStarSubalgebra) :
    evalPairing (φ x) f = hilbertPairing x (hilbertVonNeumannAdjoint φ f) := by
  have : FiniteDimensional ℂ M.toStarSubalgebra :=
    Submodule.finiteDimensional_of_le (le_top : M.toStarSubalgebra.toSubmodule ≤ ⊤)
  change f.toLinearMap (φ x) = (conjHilbertToStrongDual (hilbertVonNeumannAdjoint φ f)) x
  simp [hilbertVonNeumannAdjoint]

/-- Canonical algebraic dual `φ* : \overline{H} → M*` of any linear map `φ : M →ₗ[ℂ] H`. -/
def vonNeumannHilbertAdjoint {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup V] [Module ℂ V] (φ : V →ₗ[ℂ] H) : ConjHilbert H →ₗ[ℂ] StarLinearDual V where
  toFun η := ⟨(hilbertPairing.flip η).comp φ⟩
  map_add' η₁ η₂ := StarLinearDual.ext <| LinearMap.ext fun v ↦ by
    change hilbertPairing (φ v) (η₁ + η₂) = hilbertPairing (φ v) η₁ + hilbertPairing (φ v) η₂
    rw [map_add]
  map_smul' c η := StarLinearDual.ext <| LinearMap.ext fun v ↦ by
    change hilbertPairing (φ v) (c • η) = c • hilbertPairing (φ v) η
    rw [map_smul]

theorem vonNeumannHilbertAdjoint_pair_apply {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [AddCommGroup V] [Module ℂ V] (φ : V →ₗ[ℂ] H) (v : V)
    (η : ConjHilbert H) :
    hilbertPairing (φ v) η = evalPairing v (vonNeumannHilbertAdjoint φ η) := rfl

/-- Canonical dual map `φ* : \overline{H₂} → \overline{H₁}` of a bounded linear map
`φ : H₁ →L[ℂ] H₂` between Hilbert spaces, defined by `φ*(\overline{η}) = \overline{φ†(η)}`. -/
def hilbertMapAdjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (φ : H₁ →L[ℂ] H₂) : ConjHilbert H₂ →ₗ[ℂ] ConjHilbert H₁ where
  toFun η := toConj (ContinuousLinearMap.adjoint φ η.ofConj)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [map_smul]

theorem hilbertMapAdjoint_pair_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (φ : H₁ →L[ℂ] H₂) (x : H₁) (η : ConjHilbert H₂) :
    hilbertPairing (φ x) η = hilbertPairing x (hilbertMapAdjoint φ η) := by
  simp only [hilbertPairing_apply, hilbertMapAdjoint, LinearMap.coe_mk, AddHom.coe_mk,
    ofConj_toConj]
  exact (ContinuousLinearMap.adjoint_inner_left φ x η.ofConj).symm

end CanonicalAdjoints

section VonNeumannCase

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]

/-- **Proposition (Section 4.9, lines 4360–4365), Case 1 (finite-dimensional von Neumann algebra,
bounded map)**: `φ : H →L[ℂ] M` is entanglement breaking iff `φ* : M* → (\overline{H},
max \overline{H}_+)` is matrix positive. -/
theorem propEB_vonNeumann_from_hilbert {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (M : VonNeumannAlgebra K) (φ : H →L[ℂ] M.toStarSubalgebra)
    (hstar : ∀ x : H, φ (star x) = star (φ x)) :
    IsEntanglementBreaking hilbertPairing (evalPairing (V := M.toStarSubalgebra)) e
        (hilbertCone e) (vonNeumannMatrixPosCone M) (hilbertVonNeumannAdjoint φ) ↔
      IsMatrixPositive (hilbertVonNeumannAdjoint φ)
        (quantumPolar evalPairing (vonNeumannMatrixPosCone M))
        (maxQuantization hilbertPairing.flip (hilbertCone (toConj e))) :=
  propEB_abstract_from_hilbert he_star he_norm isDualStarPair_evalPairing
    (isQuantumCone_vonNeumannMatrixPosCone M) (isClosed_vonNeumannMatrixPosCone M)
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ (1 : M.toStarSubalgebra),
      (isUnitalQuantumCone_vonNeumannMatrixPosCone M).unit_mem_level 1⟩
    φ.toLinearMap hstar (hilbertVonNeumannAdjoint φ) (hilbertVonNeumannAdjoint_pair_apply φ)

/-- Paired-adjoint form of `propEB_vonNeumann_from_hilbert` for an arbitrary linear map
`φ : H →ₗ[ℂ] M` with weak adjoint `φ_adj : M* →ₗ[ℂ] \overline{H}`. -/
theorem propEB_vonNeumann_from_hilbert_paired {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (M : VonNeumannAlgebra K) (φ : H →ₗ[ℂ] M.toStarSubalgebra)
    (hstar : ∀ x : H, φ (star x) = star (φ x))
    (φ_adj : StarLinearDual M.toStarSubalgebra →ₗ[ℂ] ConjHilbert H)
    (hadj : ∀ (x : H) (f : StarLinearDual M.toStarSubalgebra),
      evalPairing (φ x) f = hilbertPairing x (φ_adj f)) :
    IsEntanglementBreaking hilbertPairing (evalPairing (V := M.toStarSubalgebra)) e
        (hilbertCone e) (vonNeumannMatrixPosCone M) φ_adj ↔
      IsMatrixPositive φ_adj (quantumPolar evalPairing (vonNeumannMatrixPosCone M))
        (maxQuantization hilbertPairing.flip (hilbertCone (toConj e))) :=
  propEB_abstract_from_hilbert he_star he_norm isDualStarPair_evalPairing
    (isQuantumCone_vonNeumannMatrixPosCone M) (isClosed_vonNeumannMatrixPosCone M)
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ (1 : M.toStarSubalgebra),
      (isUnitalQuantumCone_vonNeumannMatrixPosCone M).unit_mem_level 1⟩
    φ hstar φ_adj hadj

/-- **Proposition (Section 4.9, lines 4365–4369), Case 1 (finite-dimensional von Neumann algebra,
dual direction)**: for any `*`-linear map `φ : M →ₗ[ℂ] H`, `φ* : \overline{H} → M*` is
entanglement breaking iff `φ : (M, M(M)_+) → (H, max H_+)` is matrix positive. -/
theorem propEB_vonNeumann_to_hilbert {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    (M : VonNeumannAlgebra K) (φ : M.toStarSubalgebra →ₗ[ℂ] H)
    (hstar : ∀ a : M.toStarSubalgebra, φ (star a) = star (φ a)) :
    IsEntanglementBreaking hilbertPairing.flip (evalPairing (V := M.toStarSubalgebra)).flip
        (toConj e) (hilbertCone (toConj e))
        (quantumPolar evalPairing (vonNeumannMatrixPosCone M)) φ ↔
      IsMatrixPositive φ (vonNeumannMatrixPosCone M)
        (maxQuantization hilbertPairing (hilbertCone e)) :=
  propEB_abstract_to_hilbert he_star he_norm isDualStarPair_evalPairing
    isDualPair_evalPairing.2 (isQuantumCone_vonNeumannMatrixPosCone M)
    (isClosed_vonNeumannMatrixPosCone M)
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ (1 : M.toStarSubalgebra),
      (isUnitalQuantumCone_vonNeumannMatrixPosCone M).unit_mem_level 1⟩
    φ hstar (vonNeumannHilbertAdjoint φ) (vonNeumannHilbertAdjoint_pair_apply φ)

end VonNeumannCase

section OperatorHilbertSystemCase

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [StarAddMonoid H₁] [StarModule ℂ H₁] [IsHilbertStarSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [StarAddMonoid H₂] [StarModule ℂ H₂] [IsHilbertStarSpace H₂]

/-- **Proposition (Section 4.9, lines 4360–4365), Case 2 (operator Hilbert system target, bounded
map)**: for an operator Hilbert system `(H₂, e₂)` with closed unital quantization `K` of
`hilbertCone e₂`, `φ : H₁ →L[ℂ] H₂` is entanglement breaking into `(H₂, K)` iff
`φ* : (\overline{H₂}, K^⊞) → (\overline{H₁}, max \overline{H₁}_+)` is matrix positive. -/
theorem propEB_hilbert_from_hilbert [CompleteSpace H₂] {e₁ : H₁} (he₁_star : star e₁ = e₁)
    (he₁_norm : ‖e₁‖ = 1) {e₂ : H₂} {K : QuantumSet H₂}
    (hK : IsClosedQuantization hilbertPairing e₂ (hilbertCone e₂) K)
    (φ : H₁ →L[ℂ] H₂) (hstar : ∀ x : H₁, φ (star x) = star (φ x)) :
    IsEntanglementBreaking hilbertPairing hilbertPairing e₁ (hilbertCone e₁) K
        (hilbertMapAdjoint φ) ↔
      IsMatrixPositive (hilbertMapAdjoint φ) (quantumPolar hilbertPairing K)
        (maxQuantization hilbertPairing.flip (hilbertCone (toConj e₁))) :=
  propEB_abstract_from_hilbert he₁_star he₁_norm isDualStarPair_hilbertPairing hK.1.1 hK.2.1
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ e₂, hK.1.unit_mem_level 1⟩
    φ.toLinearMap hstar (hilbertMapAdjoint φ) (hilbertMapAdjoint_pair_apply φ)

/-- Paired-adjoint form of `propEB_hilbert_from_hilbert`. -/
theorem propEB_hilbert_from_hilbert_paired {e₁ : H₁} (he₁_star : star e₁ = e₁)
    (he₁_norm : ‖e₁‖ = 1) {e₂ : H₂} {K : QuantumSet H₂}
    (hK : IsClosedQuantization hilbertPairing e₂ (hilbertCone e₂) K)
    (φ : H₁ →ₗ[ℂ] H₂) (hstar : ∀ x : H₁, φ (star x) = star (φ x))
    (φ_adj : ConjHilbert H₂ →ₗ[ℂ] ConjHilbert H₁)
    (hadj : ∀ (x : H₁) (η : ConjHilbert H₂),
      hilbertPairing (φ x) η = hilbertPairing x (φ_adj η)) :
    IsEntanglementBreaking hilbertPairing hilbertPairing e₁ (hilbertCone e₁) K φ_adj ↔
      IsMatrixPositive φ_adj (quantumPolar hilbertPairing K)
        (maxQuantization hilbertPairing.flip (hilbertCone (toConj e₁))) :=
  propEB_abstract_from_hilbert he₁_star he₁_norm isDualStarPair_hilbertPairing hK.1.1 hK.2.1
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ e₂, hK.1.unit_mem_level 1⟩ φ hstar φ_adj hadj

/-- **Proposition (Section 4.9, lines 4365–4369), Case 2 (operator Hilbert system, dual
direction)**: for an operator Hilbert system `(H₂, e₂)` with closed unital quantization `K` of
`hilbertCone e₂` and a bounded `*`-linear map `φ : H₂ →L[ℂ] H₁`, `φ* : \overline{H₁} →
(\overline{H₂}, K^⊞)` is entanglement breaking iff `φ : (H₂, K) → (H₁, max H₁_+)` is matrix
positive. -/
theorem propEB_hilbert_to_hilbert [CompleteSpace H₂] {e₁ : H₁} (he₁_star : star e₁ = e₁)
    (he₁_norm : ‖e₁‖ = 1) {e₂ : H₂} {K : QuantumSet H₂}
    (hK : IsClosedQuantization hilbertPairing e₂ (hilbertCone e₂) K)
    (φ : H₂ →L[ℂ] H₁) (hstar : ∀ x : H₂, φ (star x) = star (φ x)) :
    IsEntanglementBreaking hilbertPairing.flip hilbertPairing.flip (toConj e₁)
        (hilbertCone (toConj e₁)) (quantumPolar hilbertPairing K) φ.toLinearMap ↔
      IsMatrixPositive φ.toLinearMap K (maxQuantization hilbertPairing (hilbertCone e₁)) :=
  propEB_abstract_to_hilbert he₁_star he₁_norm isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.2 hK.1.1 hK.2.1
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ e₂, hK.1.unit_mem_level 1⟩
    φ.toLinearMap hstar (hilbertMapAdjoint φ) (hilbertMapAdjoint_pair_apply φ)

/-- Paired-adjoint form of `propEB_hilbert_to_hilbert`. -/
theorem propEB_hilbert_to_hilbert_paired {e₁ : H₁} (he₁_star : star e₁ = e₁)
    (he₁_norm : ‖e₁‖ = 1) {e₂ : H₂} {K : QuantumSet H₂}
    (hK : IsClosedQuantization hilbertPairing e₂ (hilbertCone e₂) K)
    (φ : H₂ →ₗ[ℂ] H₁) (hstar : ∀ x : H₂, φ (star x) = star (φ x))
    (φ_adj : ConjHilbert H₁ →ₗ[ℂ] ConjHilbert H₂)
    (hadj : ∀ (x : H₂) (η : ConjHilbert H₁),
      hilbertPairing (φ x) η = hilbertPairing x (φ_adj η)) :
    IsEntanglementBreaking hilbertPairing.flip hilbertPairing.flip (toConj e₁)
        (hilbertCone (toConj e₁)) (quantumPolar hilbertPairing K) φ ↔
      IsMatrixPositive φ K (maxQuantization hilbertPairing (hilbertCone e₁)) :=
  propEB_abstract_to_hilbert he₁_star he₁_norm isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.2 hK.1.1 hK.2.1
    ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ e₂, hK.1.unit_mem_level 1⟩ φ hstar φ_adj hadj

end OperatorHilbertSystemCase

end PropositionEB

end

end Papers.arxiv_1811_01170
