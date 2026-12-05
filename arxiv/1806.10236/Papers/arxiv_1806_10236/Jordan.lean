module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongwan Haah, "Product Decomposition of
   Periodic Functions in Quantum Signal Processing", arXiv:1806.10236,
   https://arxiv.org/abs/1806.10236, DOI: https://doi.org/10.22331/q-2019-10-07-190. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jordan's Lemma and Block Encoding (Appendix A of `arXiv:1806.10236`)

This module formalizes Appendix A (, `main.tex:1340–1405`) of Jeongwan Haah,
*Product Decomposition of Periodic Functions in Quantum Signal Processing* (`arXiv:1806.10236`):

- `IsOrthoProj`: self-adjoint idempotent linear operators ($P^\dagger = P$, $P^2 = P$);
- `IsReflection`: Hermitian unitary reflections ($U^\dagger = U$, $U^2 = I$);
- `jordans_lemma`: Lemma 7 (`main.tex:1344–1375`), decomposing any finite-dimensional complex
  inner product space into pairwise orthogonal $(P, Q)$-invariant subspaces of dimension $1$ or $2$;
- `jordans_lemma_reflections`: the reflection version for two Hermitian unitaries $U_1, U_2$
  (`main.tex:1377–1381`);
- `irreducible_two_dim_reflection_block`: canonical $2 \times 2$ form of two non-scalar
  reflections on a 2D block and the exact eigenbasis of $W = -i U_1 U_2$ with eigenvalues
  $\pm e^{\mp i \theta}$ where $\sin \theta = \lambda$ (`main.tex:1382–1398`);
- `block_encoding_eigenvalue_relation`: connecting the block-encoded Hamiltonian
  $H = P_1 U_2 P_1$ on each 2D Jordan block to the walk operator $W = -i U_1 U_2$
  (`main.tex:1399–1405`).
-/

public section

namespace Papers.arxiv_1806_10236

open scoped InnerProductSpace ComplexConjugate

/-- A self-adjoint orthogonal projector on a complex inner product space (`main.tex:1345`). -/
structure IsOrthoProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : V →ₗ[ℂ] V) : Prop where
  /-- $P$ is self-adjoint (Hermitian). -/
  isSymmetric : P.IsSymmetric
  /-- $P$ is idempotent: $P^2 = P$. -/
  idempotent : P ∘ₗ P = P

/-- A Hermitian unitary reflection on a complex inner product space (`main.tex:1377`). -/
structure IsReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V →ₗ[ℂ] V) : Prop where
  /-- $U$ is self-adjoint (Hermitian). -/
  isSymmetric : U.IsSymmetric
  /-- $U$ is involutive: $U^2 = I$. -/
  involutive : U ∘ₗ U = LinearMap.id

/-- Complementary orthogonal projector $I - P$. -/
theorem IsOrthoProj.compl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {P : V →ₗ[ℂ] V} (hP : IsOrthoProj P) : IsOrthoProj (LinearMap.id - P) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [hP.isSymmetric x y]
  · ext v
    have hid : P (P v) = P v := LinearMap.congr_fun hP.idempotent v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hid]
    abel

/-- Helper: $R S R$ is symmetric when $R, S$ are symmetric. -/
private theorem isSymmetric_sandwich {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {R S : V →ₗ[ℂ] V} (hR : R.IsSymmetric) (hS : S.IsSymmetric) :
    (R ∘ₗ S ∘ₗ R).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [hR, hS, ← hR]

/-- Helper: constructing a 1D or 2D $(R, S)$-invariant subspace from a nonzero eigenvector of
$R S R$ with nonzero eigenvalue (`main.tex:1369–1374`). -/
private theorem invariant_subspace_of_sandwich_eigenvector
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {R S : V →ₗ[ℂ] V} (hR : IsOrthoProj R) (hS : IsOrthoProj S)
    {ψ : V} (hψ : ψ ≠ 0) {a : ℂ} (ha : a ≠ 0) (heig : R (S (R ψ)) = a • ψ) :
    let W : Submodule ℂ V := Submodule.span ℂ ({ψ, S ψ} : Set V)
    1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2 ∧
    (∀ v ∈ W, R v ∈ W) ∧ (∀ v ∈ W, S v ∈ W) := by
  have hRψ : R ψ = ψ := by
    have h1 : a • R ψ = a • ψ := by
      calc
        a • R ψ = R (a • ψ) := (map_smul R a ψ).symm
        _ = R (R (S (R ψ))) := by rw [heig]
        _ = R (S (R ψ)) := LinearMap.congr_fun hR.idempotent (S (R ψ))
        _ = a • ψ := heig
    exact smul_right_injective V ha h1
  have hRSψ : R (S ψ) = a • ψ := by
    conv_lhs => rw [← hRψ]
    exact heig
  set W : Submodule ℂ V := Submodule.span ℂ ({ψ, S ψ} : Set V)
  have hψW : ψ ∈ W := Submodule.subset_span (Set.mem_insert ψ {S ψ})
  have hSψW : S ψ ∈ W := Submodule.subset_span (Set.mem_insert_of_mem ψ (Set.mem_singleton (S ψ)))
  have hge1 : 1 ≤ Module.finrank ℂ W := by
    have : Nontrivial W := ⟨⟨⟨ψ, hψW⟩, 0, fun h ↦ hψ (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hle2 : Module.finrank ℂ W ≤ 2 := by
    classical
    have hW_eq : W = Submodule.span ℂ (({ψ, S ψ} : Finset V) : Set V) := by simp [W]
    have hcard : Module.finrank ℂ W ≤ ({ψ, S ψ} : Finset V).card := by
      rw [hW_eq]
      exact (finrank_span_le_card (R := ℂ) (({ψ, S ψ} : Finset V) : Set V)).trans (by simp)
    exact le_trans hcard Finset.card_le_two
  have hRinv : ∀ v ∈ W, R v ∈ W := by
    intro v hv
    refine Submodule.span_induction (p := fun x _ ↦ R x ∈ W) ?_ ?_ ?_ ?_ hv
    · rintro x (rfl | rfl)
      · rwa [hRψ]
      · rw [hRSψ]; exact W.smul_mem a hψW
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  have hSinv : ∀ v ∈ W, S v ∈ W := by
    intro v hv
    refine Submodule.span_induction (p := fun x _ ↦ S x ∈ W) ?_ ?_ ?_ ?_ hv
    · rintro x (rfl | rfl)
      · exact hSψW
      · have hS2 : S (S ψ) = S ψ := LinearMap.congr_fun hS.idempotent ψ
        rw [hS2]; exact hSψW
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  exact ⟨hge1, hle2, hRinv, hSinv⟩

/-- Helper: every nonzero symmetric operator on a finite-dimensional complex inner product space
has an eigenvector with a nonzero real eigenvalue. -/
private theorem exists_nonzero_eigenvector_of_isSymmetric_ne_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hne : A ≠ 0) :
    ∃ (ψ : V) (a : ℝ), ψ ≠ 0 ∧ a ≠ 0 ∧ A ψ = (a : ℂ) • ψ := by
  let b := hA.eigenvectorBasis (n := Module.finrank ℂ V) rfl
  let μ := hA.eigenvalues (n := Module.finrank ℂ V) rfl
  by_contra hall
  push Not at hall
  apply hne
  apply b.toBasis.ext
  intro i
  have hbi : b i ≠ 0 := by
    intro h0
    have hnorm := b.orthonormal.1 i
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hμ0 : μ i = 0 := by
    by_contra hμne
    exact hall (b i) (μ i) hbi hμne (hA.apply_eigenvectorBasis rfl i)
  rw [OrthonormalBasis.coe_toBasis, hA.apply_eigenvectorBasis rfl i]
  change (μ i : ℂ) • b i = _
  rw [hμ0, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]

/-- Helper: existence of a 1D or 2D $(P, Q)$-invariant subspace in any nontrivial finite-dimensional
complex inner product space (`main.tex:1356–1375`). -/
private theorem exists_invariant_subspace_le_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hpos : 0 < Module.finrank ℂ V)
    {P Q : V →ₗ[ℂ] V} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ∃ W : Submodule ℂ V,
      1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2 ∧
      (∀ v ∈ W, P v ∈ W) ∧ (∀ v ∈ W, Q v ∈ W) := by
  set P' : V →ₗ[ℂ] V := LinearMap.id - P
  set Q' : V →ₗ[ℂ] V := LinearMap.id - Q
  have hP' : IsOrthoProj P' := hP.compl
  have hQ' : IsOrthoProj Q' := hQ.compl
  have hsum : P ∘ₗ Q ∘ₗ P + P ∘ₗ Q' ∘ₗ P + P' ∘ₗ Q ∘ₗ P' + P' ∘ₗ Q' ∘ₗ P' = LinearMap.id := by
    ext v
    have hPp : P (P v) = P v := LinearMap.congr_fun hP.idempotent v
    have hP'p : P' (P' v) = P' v := LinearMap.congr_fun hP'.idempotent v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Q', map_sub]
    have h1 : P (Q (P v)) + (P (P v) - P (Q (P v))) = P v := by rw [hPp]; abel
    have h2 : P' (Q (P' v)) + (P' (P' v) - P' (Q (P' v))) = P' v := by rw [hP'p]; abel
    calc
      P (Q (P v)) + (P (P v) - P (Q (P v))) + P' (Q (P' v)) + (P' (P' v) - P' (Q (P' v)))
          = (P (Q (P v)) + (P (P v) - P (Q (P v)))) +
            (P' (Q (P' v)) + (P' (P' v) - P' (Q (P' v)))) := by abel
      _ = P v + P' v := by rw [h1, h2]
      _ = v := by simp only [P', LinearMap.sub_apply, LinearMap.id_apply]; abel
  have hid_ne : (LinearMap.id : V →ₗ[ℂ] V) ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    intro h0
    have hx := LinearMap.congr_fun h0 x
    have hy := LinearMap.congr_fun h0 y
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at hx hy
    exact hxy (hx.trans hy.symm)
  have hcompl_inv : ∀ {R : V →ₗ[ℂ] V} {W : Submodule ℂ V},
      (∀ v ∈ W, ((LinearMap.id : V →ₗ[ℂ] V) - R) v ∈ W) → (∀ v ∈ W, R v ∈ W) := by
    intro R W hW v hv
    have hsub : v - (v - R v) = R v := by abel
    rw [← hsub]
    exact W.sub_mem hv (hW v hv)
  have hcase : ∀ {R S : V →ₗ[ℂ] V}, IsOrthoProj R → IsOrthoProj S →
      (R ∘ₗ S ∘ₗ R) ≠ 0 →
      ∃ W : Submodule ℂ V, 1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2 ∧
        (∀ v ∈ W, R v ∈ W) ∧ (∀ v ∈ W, S v ∈ W) := by
    intro R S hR hS hne
    obtain ⟨ψ, a, hψ, ha, heig⟩ :=
      exists_nonzero_eigenvector_of_isSymmetric_ne_zero
        (isSymmetric_sandwich hR.isSymmetric hS.isSymmetric) hne
    exact ⟨_, invariant_subspace_of_sandwich_eigenvector hR hS hψ (Complex.ofReal_ne_zero.mpr ha)
      heig⟩
  by_cases h1 : P ∘ₗ Q ∘ₗ P ≠ 0
  · exact hcase hP hQ h1
  · push Not at h1
    by_cases h2 : P ∘ₗ Q' ∘ₗ P ≠ 0
    · obtain ⟨W, hge, hle, hW1, hW2⟩ := hcase hP hQ' h2
      exact ⟨W, hge, hle, hW1, hcompl_inv hW2⟩
    · push Not at h2
      by_cases h3 : P' ∘ₗ Q ∘ₗ P' ≠ 0
      · obtain ⟨W, hge, hle, hW1, hW2⟩ := hcase hP' hQ h3
        exact ⟨W, hge, hle, hcompl_inv hW1, hW2⟩
      · push Not at h3
        have h4 : P' ∘ₗ Q' ∘ₗ P' ≠ 0 := by
          intro h4'
          rw [h1, h2, h3, h4'] at hsum
          simp only [add_zero] at hsum
          exact hid_ne hsum.symm
        obtain ⟨W, hge, hle, hW1, hW2⟩ := hcase hP' hQ' h4
        exact ⟨W, hge, hle, hcompl_inv hW1, hcompl_inv hW2⟩

/-- Helper: `List.foldr (· ⊔ ·) ⊥` commutes with `Submodule.map`. -/
private theorem foldr_sup_map {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (L : List (Submodule ℂ V)) :
    (L.map (Submodule.map f)).foldr (· ⊔ ·) ⊥ = (L.foldr (· ⊔ ·) ⊥).map f := by
  induction L with
  | nil => simp
  | cons U L ih =>
    simp only [List.map_cons, List.foldr_cons, ih, Submodule.map_sup]

/-- **Appendix A, Lemma 7 (Jordan's Lemma)** (`main.tex:1344–1375`):
Let $P$ and $Q$ be self-adjoint projectors on a finite-dimensional complex inner product space $V$.
Then $V$ decomposes into pairwise orthogonal $(P, Q)$-invariant subspaces $V_j$ spanning $V$,
each of dimension $1$ or $2$. -/
theorem jordans_lemma {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {P Q : V →ₗ[ℂ] V} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ∃ L : List (Submodule ℂ V),
      (∀ W ∈ L, 1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2) ∧
      (∀ W ∈ L, (∀ v ∈ W, P v ∈ W) ∧ (∀ v ∈ W, Q v ∈ W)) ∧
      L.Pairwise (fun W₁ W₂ ↦ ∀ u ∈ W₁, ∀ v ∈ W₂, ⟪u, v⟫_ℂ = 0) ∧
      L.foldr (· ⊔ ·) ⊥ = ⊤ := by
  suffices hstrong : ∀ (n : ℕ) (U : Type _) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
      [FiniteDimensional ℂ U], Module.finrank ℂ U = n →
      ∀ {P₀ Q₀ : U →ₗ[ℂ] U}, IsOrthoProj P₀ → IsOrthoProj Q₀ →
      ∃ L : List (Submodule ℂ U),
        (∀ W ∈ L, 1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2) ∧
        (∀ W ∈ L, (∀ v ∈ W, P₀ v ∈ W) ∧ (∀ v ∈ W, Q₀ v ∈ W)) ∧
        L.Pairwise (fun W₁ W₂ ↦ ∀ u ∈ W₁, ∀ v ∈ W₂, ⟪u, v⟫_ℂ = 0) ∧
        L.foldr (· ⊔ ·) ⊥ = ⊤ by
    exact hstrong (Module.finrank ℂ V) V rfl hP hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ hdim P₀ Q₀ hP₀ hQ₀
    by_cases hn0 : n = 0
    · refine ⟨[], by simp, by simp, List.Pairwise.nil, ?_⟩
      simp only [List.foldr_nil]
      have : Subsingleton U := Module.finrank_zero_iff.mp (hdim.trans hn0)
      exact Subsingleton.elim ⊥ ⊤
    · have hpos : 0 < Module.finrank ℂ U := by omega
      obtain ⟨W, hW_ge, hW_le, hWP, hWQ⟩ := exists_invariant_subspace_le_two hpos hP₀ hQ₀
      have hW_orth_P : ∀ v ∈ Wᗮ, P₀ v ∈ Wᗮ := by
        intro v hv w hw
        rw [← hP₀.isSymmetric w v]
        exact hv (P₀ w) (hWP w hw)
      have hW_orth_Q : ∀ v ∈ Wᗮ, Q₀ v ∈ Wᗮ := by
        intro v hv w hw
        rw [← hQ₀.isSymmetric w v]
        exact hv (Q₀ w) (hWQ w hw)
      let P₁ : Wᗮ →ₗ[ℂ] Wᗮ := P₀.restrict hW_orth_P
      let Q₁ : Wᗮ →ₗ[ℂ] Wᗮ := Q₀.restrict hW_orth_Q
      have hP₁ : IsOrthoProj P₁ := by
        refine ⟨fun x y ↦ hP₀.isSymmetric x.1 y.1, ?_⟩
        ext x
        exact LinearMap.congr_fun hP₀.idempotent x.1
      have hQ₁ : IsOrthoProj Q₁ := by
        refine ⟨fun x y ↦ hQ₀.isSymmetric x.1 y.1, ?_⟩
        ext x
        exact LinearMap.congr_fun hQ₀.idempotent x.1
      have hsum_dim : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = n := by
        rw [Submodule.finrank_add_finrank_orthogonal, hdim]
      have hlt : Module.finrank ℂ Wᗮ < n := by omega
      obtain ⟨L', hL'_dim, hL'_inv, hL'_orth, hL'_span⟩ :=
        ih (Module.finrank ℂ Wᗮ) hlt Wᗮ rfl hP₁ hQ₁
      refine ⟨W :: L'.map (Submodule.map Wᗮ.subtype), ?_, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact ⟨hW_ge, hW_le⟩
        · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          rw [Submodule.finrank_map_subtype_eq]
          exact hL'_dim Y hY
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact ⟨hWP, hWQ⟩
        · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX'
          obtain ⟨hYP, hYQ⟩ := hL'_inv Y hY
          constructor
          · rintro _ ⟨y, hy, rfl⟩
            exact ⟨P₁ y, hYP y hy, rfl⟩
          · rintro _ ⟨y, hy, rfl⟩
            exact ⟨Q₁ y, hYQ y hy, rfl⟩
      · rw [List.pairwise_cons]
        constructor
        · intro X hX u hu v hv
          obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hX
          obtain ⟨y, _, rfl⟩ := hv
          exact y.2 u hu
        · rw [List.pairwise_map]
          exact hL'_orth.imp fun h u hu v hv ↦ by
            obtain ⟨x, hx, rfl⟩ := hu
            obtain ⟨y, hy, rfl⟩ := hv
            exact h x hx y hy
      · simp only [List.foldr_cons, foldr_sup_map, hL'_span, Submodule.map_subtype_top]
        apply Submodule.eq_top_of_finrank_eq
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W Wᗮ
        have hinf : W ⊓ Wᗮ = ⊥ := Submodule.inf_orthogonal_eq_bot W
        rw [hinf, finrank_bot, add_zero] at hadd
        linarith [Submodule.finrank_add_finrank_orthogonal W]

/-- Associated orthogonal projector $P = \frac{1}{2}(I + U)$ of a reflection $U$. -/
noncomputable def projOfReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (2⁻¹ : ℂ) • (LinearMap.id + U)

/-- `projOfReflection U` is a self-adjoint orthogonal projector when `U` is a reflection. -/
theorem isOrthoProj_projOfReflection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {U : V →ₗ[ℂ] V} (hU : IsReflection U) : IsOrthoProj (projOfReflection U) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [projOfReflection, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hU.isSymmetric x y]
    have hconj : (starRingEnd ℂ) (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by rw [map_inv₀, map_ofNat]
    rw [hconj]
  · ext v
    have hU2 : U (U v) = v := LinearMap.congr_fun hU.involutive v
    simp only [projOfReflection, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hU2]
    module

/-- Recovering a reflection from its associated projector: $U = 2 P - I$ (`main.tex:1378`). -/
theorem reflection_eq_two_smul_proj_sub_id {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U : V →ₗ[ℂ] V) :
    U = (2 : ℂ) • projOfReflection U - LinearMap.id := by
  ext v
  simp only [projOfReflection, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply]
  module

/-- **Jordan's Lemma for Reflections** (`main.tex:1377–1381`):
Any two Hermitian unitary reflections $U_1, U_2$ on a finite-dimensional complex inner product
space $V$ simultaneously decompose $V$ into pairwise orthogonal $(U_1, U_2)$-invariant subspaces
of dimension $1$ or $2$. -/
theorem jordans_lemma_reflections {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {U₁ U₂ : V →ₗ[ℂ] V}
    (hU₁ : IsReflection U₁) (hU₂ : IsReflection U₂) :
    ∃ L : List (Submodule ℂ V),
      (∀ W ∈ L, 1 ≤ Module.finrank ℂ W ∧ Module.finrank ℂ W ≤ 2) ∧
      (∀ W ∈ L, (∀ v ∈ W, U₁ v ∈ W) ∧ (∀ v ∈ W, U₂ v ∈ W)) ∧
      L.Pairwise (fun W₁ W₂ ↦ ∀ u ∈ W₁, ∀ v ∈ W₂, ⟪u, v⟫_ℂ = 0) ∧
      L.foldr (· ⊔ ·) ⊥ = ⊤ := by
  obtain ⟨L, hdim, hinv, horth, hspan⟩ :=
    jordans_lemma (isOrthoProj_projOfReflection hU₁) (isOrthoProj_projOfReflection hU₂)
  refine ⟨L, hdim, ?_, horth, hspan⟩
  intro W hW
  obtain ⟨hP1, hP2⟩ := hinv W hW
  constructor <;> intro v hv
  · rw [reflection_eq_two_smul_proj_sub_id U₁, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact W.sub_mem (W.smul_mem 2 (hP1 v hv)) hv
  · rw [reflection_eq_two_smul_proj_sub_id U₂, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact W.sub_mem (W.smul_mem 2 (hP2 v hv)) hv

/-- **Canonical 2D Reflection Block & Walk Eigenvalues** (`main.tex:1382–1398`):
On a 2-dimensional complex inner product space with two non-scalar Hermitian unitary reflections
$U_1, U_2$ ($U_i \neq \pm I$), there exist an orthonormal basis $e : \mathrm{Fin}\;2 \to V$,
a real parameter $\lambda \in [-1, 1]$, and real angles $\phi, \theta \in \mathbb{R}$ with
$\sin \theta = \lambda$ such that:
1. $U_1 e_0 = e_0$ and $U_1 e_1 = -e_1$ (so $U_1 = \mathrm{diag}(1, -1)$);
2. $U_2$ has matrix entries
   $\langle e_0, U_2 e_0 \rangle = \lambda$,
   $\langle e_1, U_2 e_1 \rangle = -\lambda$,
   $\langle e_0, U_2 e_1 \rangle = e^{i\phi}\sqrt{1 - \lambda^2}$,
   $\langle e_1, U_2 e_0 \rangle = e^{-i\phi}\sqrt{1 - \lambda^2}$;
3. $W = -i U_1 U_2$ has nonzero orthogonal eigenvectors $v_1, v_2$ with eigenvalues
   $e^{-i\theta}$ and $-e^{i\theta}$ respectively. -/
theorem irreducible_two_dim_reflection_block {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V = 2)
    {U₁ U₂ : V →ₗ[ℂ] V} (hU₁ : IsReflection U₁) (hU₂ : IsReflection U₂)
    (hU₁_ne : U₁ ≠ LinearMap.id ∧ U₁ ≠ -LinearMap.id)
    (hU₂_ne : U₂ ≠ LinearMap.id ∧ U₂ ≠ -LinearMap.id) :
    ∃ (e : OrthonormalBasis (Fin 2) ℂ V) (lam φ θ : ℝ) (v₁ v₂ : V),
      -1 ≤ lam ∧ lam ≤ 1 ∧ Real.sin θ = lam ∧
      U₁ (e 0) = e 0 ∧ U₁ (e 1) = -e 1 ∧
      ⟪e 0, U₂ (e 0)⟫_ℂ = (lam : ℂ) ∧
      ⟪e 1, U₂ (e 1)⟫_ℂ = -(lam : ℂ) ∧
      ⟪e 0, U₂ (e 1)⟫_ℂ = Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt (1 - lam ^ 2) : ℂ) ∧
      ⟪e 1, U₂ (e 0)⟫_ℂ = Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sqrt (1 - lam ^ 2) : ℂ) ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ⟪v₁, v₂⟫_ℂ = 0 ∧
      e 0 = ((2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) • (v₁ + v₂) ∧
      ((-Complex.I) • (U₁ ∘ₗ U₂)) v₁ = Complex.exp (-(θ : ℂ) * Complex.I) • v₁ ∧
      ((-Complex.I) • (U₁ ∘ₗ U₂)) v₂ = (-Complex.exp ((θ : ℂ) * Complex.I)) • v₂ := by
  let e : OrthonormalBasis (Fin 2) ℂ V := hU₁.isSymmetric.eigenvectorBasis hdim
  let μ : Fin 2 → ℝ := hU₁.isSymmetric.eigenvalues hdim
  have hU1_eig : ∀ i : Fin 2, U₁ (e i) = (μ i : ℂ) • e i :=
    fun i ↦ hU₁.isSymmetric.apply_eigenvectorBasis hdim i
  have hμ_sq : ∀ i : Fin 2, μ i = 1 ∨ μ i = -1 := by
    intro i
    have h1 : U₁ (U₁ (e i)) = e i := LinearMap.congr_fun hU₁.involutive (e i)
    rw [hU1_eig i, map_smul, hU1_eig i, smul_smul] at h1
    have hei_ne : e i ≠ 0 := by
      intro h0
      have hnorm := e.orthonormal.1 i
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hsq : ((μ i : ℂ) * (μ i : ℂ)) = 1 := by
      have hsub : ((μ i : ℂ) * (μ i : ℂ) - 1) • e i = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hei_ne)
    have hsqR : μ i * μ i = 1 := by
      have := congr_arg Complex.re hsq
      simpa using this
    exact sq_eq_one_iff.mp (by simpa [sq] using hsqR)
  have hanti : μ 1 ≤ μ 0 := hU₁.isSymmetric.eigenvalues_antitone hdim (by decide : (0 : Fin 2) ≤ 1)
  have hμ0 : μ 0 = 1 := by
    rcases hμ_sq 0 with h | h
    · exact h
    · exfalso
      have hμ1 : μ 1 = -1 := by
        rcases hμ_sq 1 with h1 | h1
        · linarith
        · exact h1
      apply hU₁_ne.2
      apply e.toBasis.ext
      intro i
      fin_cases i
      · rw [OrthonormalBasis.coe_toBasis]
        change U₁ (e 0) = (-LinearMap.id) (e 0)
        rw [hU1_eig 0, h]; simp
      · rw [OrthonormalBasis.coe_toBasis]
        change U₁ (e 1) = (-LinearMap.id) (e 1)
        rw [hU1_eig 1, hμ1]; simp
  have hμ1 : μ 1 = -1 := by
    rcases hμ_sq 1 with h | h
    · exfalso
      apply hU₁_ne.1
      apply e.toBasis.ext
      intro i
      fin_cases i
      · rw [OrthonormalBasis.coe_toBasis]
        change U₁ (e 0) = LinearMap.id (e 0)
        rw [hU1_eig 0, hμ0]; simp
      · rw [OrthonormalBasis.coe_toBasis]
        change U₁ (e 1) = LinearMap.id (e 1)
        rw [hU1_eig 1, h]; simp
    · exact h
  have hU1_e0 : U₁ (e 0) = e 0 := by rw [hU1_eig 0, hμ0]; simp
  have hU1_e1 : U₁ (e 1) = -e 1 := by rw [hU1_eig 1, hμ1]; simp
  -- Matrix entries of `U₂` in orthonormal basis `e`
  let m : Fin 2 → Fin 2 → ℂ := fun i j ↦ ⟪e i, U₂ (e j)⟫_ℂ
  have hU2_expand : ∀ j : Fin 2, U₂ (e j) = m 0 j • e 0 + m 1 j • e 1 := by
    intro j
    have hsum := (e.sum_repr' (U₂ (e j))).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [m] using hsum
  have hm_herm : ∀ i j : Fin 2, m i j = star (m j i) := by
    intro i j
    dsimp only [m]
    rw [← inner_conj_symm, hU₂.isSymmetric (e j) (e i)]
    rfl
  have hm_00_im : (m 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hm_herm 0 0).symm
  have hm_11_im : (m 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hm_herm 1 1).symm
  set a : ℝ := (m 0 0).re
  set d : ℝ := (m 1 1).re
  set b : ℂ := m 0 1
  have hm00 : m 0 0 = (a : ℂ) := by apply Complex.ext <;> simp [a, hm_00_im]
  have hm11 : m 1 1 = (d : ℂ) := by apply Complex.ext <;> simp [d, hm_11_im]
  have hm10 : m 1 0 = star b := hm_herm 1 0
  -- Involutive relations `U₂² = I` on entries of `m`
  have hmul : ∀ i j : Fin 2, m i 0 * m 0 j + m i 1 * m 1 j = if i = j then 1 else 0 := by
    intro i j
    have hU2_id : U₂ (U₂ (e j)) = e j := LinearMap.congr_fun hU₂.involutive (e j)
    have h1 : ⟪e i, U₂ (U₂ (e j))⟫_ℂ = ⟪e i, e j⟫_ℂ := by rw [hU2_id]
    rw [hU2_expand j, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
      inner_smul_right] at h1
    have horth : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_norm_sq_to_K,
          e.orthonormal.1 i]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; exact e.orthonormal.2 hij
    rw [horth] at h1
    simpa only [m, mul_comm] using h1
  have h00_sq : a ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := hmul 0 0
    simp only [↓reduceIte, hm00, hm10] at h
    have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (a : ℂ) * (a : ℂ) + b * star b = 1 at h
    rw [hb] at h
    have hre := congr_arg Complex.re h
    simpa [sq] using hre
  have h11_sq : ‖b‖ ^ 2 + d ^ 2 = 1 := by
    have h := hmul 1 1
    simp only [↓reduceIte, hm11, hm10] at h
    have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change star b * b + (d : ℂ) * (d : ℂ) = 1 at h
    rw [hb] at h
    have hre := congr_arg Complex.re h
    simpa [sq] using hre
  have h01_eq : ((a + d : ℝ) : ℂ) * b = 0 := by
    have h := hmul 0 1
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hm00, hm11] at h
    change (a : ℂ) * b + b * (d : ℂ) = 0 at h
    rw [Complex.ofReal_add]
    linear_combination h
  have hd_eq : d = -a := by
    by_cases hb0 : b = 0
    · have ha_sq : a ^ 2 = 1 := by
        rw [hb0, norm_zero, zero_pow two_ne_zero, add_zero] at h00_sq; exact h00_sq
      have hd_sq : d ^ 2 = 1 := by
        rw [hb0, norm_zero, zero_pow two_ne_zero, zero_add] at h11_sq; exact h11_sq
      rcases sq_eq_one_iff.mp ha_sq with ha1 | ha1 <;>
      rcases sq_eq_one_iff.mp hd_sq with hd1 | hd1
      · exfalso; apply hU₂_ne.1; apply e.toBasis.ext; intro i
        fin_cases i
        · rw [OrthonormalBasis.coe_toBasis]; change U₂ (e 0) = LinearMap.id (e 0)
          rw [hU2_expand 0, hm00, hm10, ha1, hb0]; simp
        · rw [OrthonormalBasis.coe_toBasis]; change U₂ (e 1) = LinearMap.id (e 1)
          rw [hU2_expand 1, hm11, hd1]; simp [b, hb0]
      · linarith
      · linarith
      · exfalso; apply hU₂_ne.2; apply e.toBasis.ext; intro i
        fin_cases i
        · rw [OrthonormalBasis.coe_toBasis]; change U₂ (e 0) = (-LinearMap.id) (e 0)
          rw [hU2_expand 0, hm00, hm10, ha1, hb0]; simp
        · rw [OrthonormalBasis.coe_toBasis]; change U₂ (e 1) = (-LinearMap.id) (e 1)
          rw [hU2_expand 1, hm11, hd1]; simp [b, hb0]
    · have had : ((a + d : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h01_eq).resolve_right hb0
      linarith [Complex.ofReal_eq_zero.mp had]
  have ha_le1 : a ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have ha_ge_neg1 : -1 ≤ a := by nlinarith [sq_nonneg ‖b‖]
  have hbnorm : ‖b‖ = Real.sqrt (1 - a ^ 2) := by
    have h1 : 1 - a ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (norm_nonneg b)]
  set φ : ℝ := Complex.arg b
  set θ : ℝ := Real.arcsin a
  have hsinθ : Real.sin θ = a := Real.sin_arcsin ha_ge_neg1 ha_le1
  have hcosθ : Real.cos θ = Real.sqrt (1 - a ^ 2) := Real.cos_arcsin a
  have hb_polar : b = Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I b
    rw [hbnorm] at h
    rw [← h, mul_comm]
  have hstar_b_polar : star b =
      Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
    rw [hb_polar, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring_nf
  -- Construct orthogonal nonzero eigenvectors `v₁, v₂` of `W = -i U₁ U₂`
  set v₁ : V := Complex.exp ((φ : ℂ) * Complex.I) • e 0 + Complex.I • e 1
  set v₂ : V := Complex.exp ((φ : ℂ) * Complex.I) • e 0 - Complex.I • e 1
  have he0_orth : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have he1_orth : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide)
  have he0_self : ⟪e 0, e 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]; simp
  have he1_self : ⟪e 1, e 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 1]; simp
  have hexp_norm : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I φ
  have hexp_star_mul : star (Complex.exp ((φ : ℂ) * Complex.I)) *
      Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hexp_norm]
    simp
  have hv1_ne : v₁ ≠ 0 := by
    intro h0
    have h := congr_arg (fun v ↦ ⟪e 1, v⟫_ℂ) h0
    simp only [v₁, inner_add_right, inner_smul_right, he1_orth, he1_self, inner_zero_right,
      mul_zero, zero_add, mul_one] at h
    exact Complex.I_ne_zero h
  have hv2_ne : v₂ ≠ 0 := by
    intro h0
    have h := congr_arg (fun v ↦ ⟪e 1, v⟫_ℂ) h0
    simp only [v₂, inner_sub_right, inner_smul_right, he1_orth, he1_self, inner_zero_right,
      mul_zero, zero_sub, mul_one, neg_eq_zero] at h
    exact Complex.I_ne_zero h
  have hv_orth : ⟪v₁, v₂⟫_ℂ = 0 := by
    simp only [v₁, v₂, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      he0_self, he1_self, he0_orth, he1_orth, mul_zero, mul_one, add_zero]
    have h1 : (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) *
        Complex.exp ((φ : ℂ) * Complex.I) = 1 := hexp_star_mul
    have h2 : (starRingEnd ℂ) Complex.I * Complex.I = 1 := by
      simp [Complex.conj_I, Complex.I_mul_I]
    linear_combination h1 - h2
  -- Compute `(-I) • (U₁ (U₂ v))` on basis vectors `e 0, e 1`
  have hW_e0 : ((-Complex.I) • (U₁ ∘ₗ U₂)) (e 0) =
      (-Complex.I * (a : ℂ)) • e 0 + (Complex.I * star b) • e 1 := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hU2_expand 0, hm00, hm10,
      map_add, map_smul, hU1_e0, hU1_e1, smul_neg, smul_add, smul_smul, neg_mul]
    module
  have hW_e1 : ((-Complex.I) • (U₁ ∘ₗ U₂)) (e 1) =
      (-Complex.I * b) • e 0 + (-Complex.I * (a : ℂ)) • e 1 := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hU2_expand 1, hm11, hd_eq,
      Complex.ofReal_neg, map_add, map_smul, hU1_e0, hU1_e1, smul_neg, smul_add, smul_smul]
    simp only [b, mul_neg, neg_smul, neg_neg]
  have hexp_neg_mul : Complex.exp (-(φ : ℂ) * Complex.I) *
      Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : -(φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  have hexp_neg_θ : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.sqrt (1 - a ^ 2) : ℂ) - Complex.I * (a : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcosθ, hsinθ, Complex.ofReal_neg]
    ring
  have hexp_pos_θ : -Complex.exp ((θ : ℂ) * Complex.I) =
      -(Real.sqrt (1 - a ^ 2) : ℂ) - Complex.I * (a : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcosθ, hsinθ]
    ring
  have hWv1 : ((-Complex.I) • (U₁ ∘ₗ U₂)) v₁ = Complex.exp (-(θ : ℂ) * Complex.I) • v₁ := by
    simp only [v₁, map_add, map_smul, hW_e0, hW_e1, smul_add, smul_smul, hexp_neg_θ]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 1
    · congr 1
      rw [hb_polar]
      linear_combination -(Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ)) *
        Complex.I_sq
    · congr 1
      rw [hstar_b_polar]
      calc
        Complex.exp ((φ : ℂ) * Complex.I) *
            (Complex.I * (Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ))) +
            Complex.I * (-Complex.I * (a : ℂ))
            = Complex.I * (Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) *
              (Real.sqrt (1 - a ^ 2) : ℂ) - (a : ℂ) * Complex.I ^ 2 := by ring
        _ = ((Real.sqrt (1 - a ^ 2) : ℂ) - Complex.I * (a : ℂ)) * Complex.I := by
              rw [hexp_neg_mul]; ring
  have hWv2 : ((-Complex.I) • (U₁ ∘ₗ U₂)) v₂ = (-Complex.exp ((θ : ℂ) * Complex.I)) • v₂ := by
    simp only [v₂, map_sub, map_smul, hW_e0, hW_e1, smul_add, smul_sub, smul_smul, hexp_pos_θ]
    have hrearr : ∀ (c₁ c₂ c₃ c₄ : ℂ),
        (c₁ • e 0 + c₂ • e 1) - (c₃ • e 0 + c₄ • e 1) = (c₁ - c₃) • e 0 - (c₄ - c₂) • e 1 := by
      intro c₁ c₂ c₃ c₄; module
    rw [hrearr]
    congr 1
    · congr 1
      rw [hb_polar]
      linear_combination (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ)) *
        Complex.I_sq
    · congr 1
      rw [hstar_b_polar]
      calc
        Complex.I * (-Complex.I * (a : ℂ)) -
            Complex.exp ((φ : ℂ) * Complex.I) *
              (Complex.I * (Complex.exp (-(φ : ℂ) * Complex.I) * (Real.sqrt (1 - a ^ 2) : ℂ)))
            = -(a : ℂ) * Complex.I ^ 2 -
              Complex.I * (Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) *
                (Real.sqrt (1 - a ^ 2) : ℂ) := by ring
        _ = (-(Real.sqrt (1 - a ^ 2) : ℂ) - Complex.I * (a : ℂ)) * Complex.I := by
              rw [hexp_neg_mul]; ring
  have he0_superpos :
      e 0 = ((2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) • (v₁ + v₂) := by
    simp only [v₁, v₂]
    have hsum : (Complex.exp ((φ : ℂ) * Complex.I) • e 0 + Complex.I • e 1) +
        (Complex.exp ((φ : ℂ) * Complex.I) • e 0 - Complex.I • e 1) =
        ((2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) • e 0 := by module
    rw [hsum, smul_smul]
    have h1 : (2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) *
        (2 * Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
      calc
        (2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) *
            (2 * Complex.exp ((φ : ℂ) * Complex.I))
            = ((2⁻¹ : ℂ) * 2) *
              (Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I)) := by ring
        _ = 1 := by rw [hexp_neg_mul]; norm_num
    rw [h1, one_smul]
  refine ⟨e, a, φ, θ, v₁, v₂, ha_ge_neg1, ha_le1, hsinθ, hU1_e0, hU1_e1,
    hm00, by change m 1 1 = -(a : ℂ); rw [hm11, hd_eq, Complex.ofReal_neg],
    hb_polar, by change m 1 0 = _; rw [hm10, hstar_b_polar],
    hv1_ne, hv2_ne, hv_orth, he0_superpos, hWv1, hWv2⟩

/-- **Block-Encoding Eigenvalue Relation** (`main.tex:1399–1405`):
In a 2-dimensional irreducible Jordan block of reflections $U_1, U_2$, let
$P_1 = \frac{1}{2}(I + U_1)$ be the signal-subspace projector and let $H = P_1 U_2 P_1$ be the
block-encoded Hamiltonian. Then the unit signal state $e_0$ is an eigenvector of $H$ with
eigenvalue $\lambda = \sin \theta \in [-1, 1]$, and $e_0$ is an equal-magnitude linear combination
of the two orthogonal eigenvectors $v_1, v_2$ of $W = -i U_1 U_2$ with eigenvalues $e^{-i\theta}$
and $-e^{i\theta}$. -/
theorem block_encoding_eigenvalue_relation {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V = 2)
    {U₁ U₂ : V →ₗ[ℂ] V} (hU₁ : IsReflection U₁) (hU₂ : IsReflection U₂)
    (hU₁_ne : U₁ ≠ LinearMap.id ∧ U₁ ≠ -LinearMap.id)
    (hU₂_ne : U₂ ≠ LinearMap.id ∧ U₂ ≠ -LinearMap.id) :
    let P₁ := projOfReflection U₁
    let H := P₁ ∘ₗ U₂ ∘ₗ P₁
    let W := (-Complex.I) • (U₁ ∘ₗ U₂)
    ∃ (e₀ v₁ v₂ : V) (lam θ : ℝ) (c : ℂ),
      ‖e₀‖ = 1 ∧ P₁ e₀ = e₀ ∧ -1 ≤ lam ∧ lam ≤ 1 ∧ Real.sin θ = lam ∧
      H e₀ = (lam : ℂ) • e₀ ∧
      ‖c‖ = (2⁻¹ : ℝ) ∧ e₀ = c • (v₁ + v₂) ∧
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ ⟪v₁, v₂⟫_ℂ = 0 ∧
      W v₁ = Complex.exp (-(θ : ℂ) * Complex.I) • v₁ ∧
      W v₂ = (-Complex.exp ((θ : ℂ) * Complex.I)) • v₂ := by
  obtain ⟨e, lam, φ, θ, v₁, v₂, hge, hle, hsin, hU1_0, hU1_1, hm00, _, _, _,
    hv1_ne, hv2_ne, hv_orth, he0_superpos, hWv1, hWv2⟩ :=
    irreducible_two_dim_reflection_block hdim hU₁ hU₂ hU₁_ne hU₂_ne
  have hP1_e0 : projOfReflection U₁ (e 0) = e 0 := by
    simp only [projOfReflection, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      hU1_0]
    module
  have hP1_e1 : projOfReflection U₁ (e 1) = 0 := by
    simp only [projOfReflection, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      hU1_1, add_neg_cancel, smul_zero]
  have hH_e0 : (projOfReflection U₁ ∘ₗ U₂ ∘ₗ projOfReflection U₁) (e 0) = (lam : ℂ) • e 0 := by
    simp only [LinearMap.comp_apply, hP1_e0]
    have hsum := (e.sum_repr' (U₂ (e 0))).symm
    rw [Fin.sum_univ_two] at hsum
    rw [hsum, map_add, map_smul, map_smul, hP1_e0, hP1_e1, smul_zero, add_zero]
    simpa [OrthonormalBasis.repr_apply_apply] using congr_arg (· • e 0) hm00
  have hc_norm : ‖(2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)‖ = (2⁻¹ : ℝ) := by
    rw [norm_mul, show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  exact ⟨e 0, v₁, v₂, lam, θ, (2⁻¹ : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I),
    e.orthonormal.1 0, hP1_e0, hge, hle, hsin, hH_e0, hc_norm, he0_superpos,
    hv1_ne, hv2_ne, hv_orth, hWv1, hWv2⟩

end Papers.arxiv_1806_10236
