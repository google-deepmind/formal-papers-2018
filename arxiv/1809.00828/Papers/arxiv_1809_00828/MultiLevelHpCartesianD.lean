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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_1809_00828.MultiLevelHpBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level $hp$ Cartesian Tensor-Product Basis Properties in $d$ Dimensions

Extends the 1D linear independence and local polynomial-span theorems to arbitrary-dimensional
Cartesian tensor-product multi-level $hp$ discretizations `MlhpMesh d N₀`: tensor products of
linearly independent function families, global linear independence of active basis functions on
`[0, N₀]^d`, cut-box and full-leaf linear independence of `(p + 1)^d` truncated Additive-Schwarz
blocks, exact representation of `Q_p` polynomials on every leaf box, and dyadic-cell / unit-box
tensor-product basis independence used by hierarchical overlay meshes.

## Main declarations

- **Tensor-product linear independence**: `linearIndependent_prod_fin`.
- **Active basis & global independence**: `isActiveBasis`, `isActiveBasis_iff`,
  `linearIndependent_activeBasis`, `linearIndependent_activeBasis_finset`.
- **Leaf boxes & truncated-block span**: `leafBox`, `leafBox_def`, `mem_leafBox_iff`,
  `linearIndependent_truncatedBlock_on_cut`, `linearIndependent_truncatedBlock_on_leaf`,
  `qpPolynomial_span_truncatedBlock_on_leaf`.
- **Dyadic 1D & unit-box tensor bases**: `bubble1D`, `continuous_bubble1D`,
  `bubble1D_eq_zero_of_not_mem_Ioo`, `hat_bubble_1d_linearIndependent`,
  `hatBasis1D_on_dyadicCell`, `f1dUnit`, `f1dUnit_linearIndependent`,
  `prod_f1dUnit_linearIndependent`.

## Source correspondence

- `problemformulation/problemformulation.tex` (`arXiv:1809.00828v1`):
  Section 2.2 (compatibility and linear independence).
- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v1`):
  Section 3.2 (lines 82–85, `(p + 1)^d` tensor-product
  truncated blocks spanning the local `Q_p` space).
-/

public section

namespace Papers.arxiv_1809_00828

/-! ### 1. Tensor Products of Linearly Independent Function Families -/

private theorem linearIndependent_comp_equiv {α β Y Z : Type*} (eι : α ≃ β) (eX : Y ≃ Z)
    {f : β → (Z → ℝ)} (hf : LinearIndependent ℝ f) :
    LinearIndependent ℝ (fun a : α ↦ fun y : Y ↦ f (eι a) (eX y)) := by
  have hX : LinearIndependent ℝ (fun b : β ↦ fun y : Y ↦ f b (eX y)) := by
    rw [linearIndependent_iff'] at hf ⊢
    intro s g hg b hb
    have hg' : ∑ a ∈ s, g a • f a = 0 := by
      ext z; have hz := congr_fun hg (eX.symm z)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz
    exact hf s g hg' b hb
  exact hX.comp eι eι.injective

private theorem linearIndependent_prod_pair {α β Y Z : Type*}
    {f₁ : α → (Y → ℝ)} {f₂ : β → (Z → ℝ)}
    (hf₁ : LinearIndependent ℝ f₁) (hf₂ : LinearIndependent ℝ f₂) :
    LinearIndependent ℝ (fun p : α × β ↦ fun yz : Y × Z ↦ f₁ p.1 yz.1 * f₂ p.2 yz.2) := by
  classical
  rw [linearIndependent_iff'] at hf₁ hf₂ ⊢
  intro s g hg p hp
  set s₁ : Finset α := s.image Prod.fst
  set s₂ : Finset β := s.image Prod.snd
  let gExt : α → β → ℝ := fun a b ↦ if (a, b) ∈ s then g (a, b) else 0
  have hsum_eq : ∀ y z,
      (∑ q ∈ s, g q * (f₁ q.1 y * f₂ q.2 z)) =
        ∑ b ∈ s₂, (∑ a ∈ s₁, gExt a b * f₁ a y) * f₂ b z := fun y z ↦ by
    have hsub : s ⊆ s₁ ×ˢ s₂ := fun q hq ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    calc ∑ q ∈ s, g q * (f₁ q.1 y * f₂ q.2 z)
        = ∑ q ∈ s, gExt q.1 q.2 * (f₁ q.1 y * f₂ q.2 z) :=
          Finset.sum_congr rfl fun q hq ↦ by simp [gExt, hq]
      _ = ∑ q ∈ s₁ ×ˢ s₂, gExt q.1 q.2 * (f₁ q.1 y * f₂ q.2 z) :=
          Finset.sum_subset hsub fun q _ hq ↦ by simp [gExt, hq]
      _ = ∑ a ∈ s₁, ∑ b ∈ s₂, gExt a b * (f₁ a y * f₂ b z) := Finset.sum_product ..
      _ = ∑ b ∈ s₂, ∑ a ∈ s₁, gExt a b * (f₁ a y * f₂ b z) := Finset.sum_comm
      _ = ∑ b ∈ s₂, (∑ a ∈ s₁, gExt a b * f₁ a y) * f₂ b z := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hinner : ∀ b ∈ s₂, ∀ y : Y, ∑ a ∈ s₁, gExt a b * f₁ a y = 0 := fun b hb y ↦ by
    have hz : ∑ b' ∈ s₂, (∑ a ∈ s₁, gExt a b' * f₁ a y) • f₂ b' = 0 := by
      ext z
      have h0 := congr_fun hg (y, z)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      exact (hsum_eq y z).symm.trans h0
    exact hf₂ s₂ (fun b' ↦ ∑ a ∈ s₁, gExt a b' * f₁ a y) hz b hb
  have hcoeff : ∀ b ∈ s₂, ∀ a ∈ s₁, gExt a b = 0 := fun b hb a ha ↦ by
    have hy : ∑ a' ∈ s₁, gExt a' b • f₁ a' = 0 := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hinner b hb y
    exact hf₁ s₁ (fun a' ↦ gExt a' b) hy a ha
  have h1 : p.1 ∈ s₁ := Finset.mem_image_of_mem _ hp
  have h2 : p.2 ∈ s₂ := Finset.mem_image_of_mem _ hp
  simpa [gExt, hp] using hcoeff p.2 h2 p.1 h1

/-- Tensor product over `Fin d` of `ℝ`-linearly independent function families is linearly
independent. -/
theorem linearIndependent_prod_fin :
    ∀ {d : ℕ} {ι : Fin d → Type*} {X : Fin d → Type*}
      (f : ∀ k : Fin d, ι k → (X k → ℝ)),
      (∀ k : Fin d, LinearIndependent ℝ (f k)) →
      LinearIndependent ℝ
        (fun Φ : (∀ k : Fin d, ι k) ↦ fun x : (∀ k : Fin d, X k) ↦
          ∏ k : Fin d, f k (Φ k) (x k))
  | 0, ι, X, f, _ => by
    rw [linearIndependent_iff']
    intro s g hg Φ hΦ
    have h1 : ∑ Ψ ∈ s, g Ψ = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hg (fun k ↦ k.elim0)
    have huniq : ∀ Ψ ∈ s, Ψ = Φ := fun Ψ _ ↦ funext fun k ↦ k.elim0
    rw [Finset.sum_eq_single Φ (fun Ψ hΨ hne ↦ absurd (huniq Ψ hΨ) hne) (fun h ↦ absurd hΦ h)]
      at h1
    exact h1
  | d + 1, ι, X, f, hf => by
    let eι : (∀ k : Fin (d + 1), ι k) ≃ (∀ k : Fin d, ι k.castSucc) × ι (Fin.last d) :=
      { toFun := fun Φ ↦ (fun k ↦ Φ k.castSucc, Φ (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun Φ ↦ by
          ext k; cases k using Fin.lastCases <;> simp
        right_inv := fun p ↦ by
          ext k <;> simp }
    let eX : (∀ k : Fin (d + 1), X k) ≃ (∀ k : Fin d, X k.castSucc) × X (Fin.last d) :=
      { toFun := fun x ↦ (fun k ↦ x k.castSucc, x (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun x ↦ by
          ext k; cases k using Fin.lastCases <;> simp
        right_inv := fun p ↦ by
          ext k <;> simp }
    have ih := linearIndependent_prod_fin (fun k : Fin d ↦ f k.castSucc) fun k ↦ hf k.castSucc
    have hpair := linearIndependent_prod_pair ih (hf (Fin.last d))
    have hcomp := linearIndependent_comp_equiv eι eX hpair
    convert hcomp using 1
    ext Φ x
    rw [Fin.prod_univ_castSucc]
    rfl

/-! ### 2. Global Linear Independence of Active $d$-Dimensional Tensor Basis Functions -/

/-- Active $d$-dimensional tensor-product multi-level `hp` basis function predicate. -/
def isActiveBasis {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (Φ : BasisId d N₀ p) : Prop :=
  ∀ k : Fin d, isActiveBasis1D (mesh k) p (Φ k)

/-- Characterization of `isActiveBasis`. -/
@[simp, grind =]
theorem isActiveBasis_iff {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (Φ : BasisId d N₀ p) :
    isActiveBasis mesh p Φ ↔ ∀ k : Fin d, isActiveBasis1D (mesh k) p (Φ k) := by
  rw [isActiveBasis]

/-- Global linear independence of all active $d$-dimensional multi-level `hp` basis functions on
`[0, N₀]^d`. -/
theorem linearIndependent_activeBasis {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) :
    LinearIndependent ℝ (fun Φ : {Φ : BasisId d N₀ p // isActiveBasis mesh p Φ} ↦
      Set.domRestrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (N₀ : ℝ)) (basis Φ.1)) := by
  let eι : {Φ : BasisId d N₀ p // isActiveBasis mesh p Φ} ≃
      ∀ k : Fin d, {φ : BasisId1D N₀ p // isActiveBasis1D (mesh k) p φ} :=
    { toFun := fun Φ k ↦ ⟨Φ.1 k, (isActiveBasis_iff mesh p Φ.1).mp Φ.2 k⟩
      invFun := fun Ψ ↦ ⟨fun k ↦ (Ψ k).1, (isActiveBasis_iff mesh p _).mpr fun k ↦ (Ψ k).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eX : ↥(Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (N₀ : ℝ)) ≃
      (∀ _ : Fin d, ↥(Set.Icc (0 : ℝ) (N₀ : ℝ))) :=
    { toFun := fun x k ↦ ⟨x.1 k, x.2 k (Set.mem_univ k)⟩
      invFun := fun y ↦ ⟨fun k ↦ (y k).1, fun k _ ↦ (y k).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod := linearIndependent_prod_fin
    (fun k : Fin d ↦ fun φ : {φ : BasisId1D N₀ p // isActiveBasis1D (mesh k) p φ} ↦
      Set.domRestrict (Set.Icc (0 : ℝ) (N₀ : ℝ)) (basis1D φ.1))
    fun k ↦ linearIndependent_activeBasis1D (mesh k) p
  have hcomp := linearIndependent_comp_equiv eι eX hprod
  convert hcomp using 1
  ext Φ x
  simp only [Set.domRestrict_apply, basis_def, eι, eX]; rfl

/-- Every finite subset of active $d$-dimensional multi-level `hp` basis functions is linearly
independent on `[0, N₀]^d`. -/
theorem linearIndependent_activeBasis_finset {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ)
    (S : Finset (BasisId d N₀ p)) (hS : ∀ Φ ∈ S, isActiveBasis mesh p Φ) :
    LinearIndependent ℝ (fun Φ : S ↦
      Set.domRestrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (N₀ : ℝ)) (basis Φ.1)) :=
  (linearIndependent_activeBasis mesh p).comp
    (fun Φ : S ↦ ⟨Φ.1, hS Φ.1 Φ.2⟩) (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; cases h; rfl)

/-! ### 3. Leaf Boxes, Cut-Box Linear Independence, and $Q_p$ Polynomial Span -/

/-- Closed $d$-dimensional Cartesian box occupied by leaf cell `T : LeafCell d N₀`. -/
noncomputable def leafBox {d N₀ : ℕ} (T : LeafCell d N₀) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦
    Set.Icc (leftCoord (T k).level (T k).idx) (rightCoord (T k).level (T k).idx)

/-- Definitional expansion of `leafBox`. -/
theorem leafBox_def {d N₀ : ℕ} (T : LeafCell d N₀) :
    leafBox T = Set.univ.pi fun k ↦
      Set.Icc (leftCoord (T k).level (T k).idx) (rightCoord (T k).level (T k).idx) := by
  rw [leafBox]

/-- Membership characterization for `leafBox`. -/
@[simp, grind =]
theorem mem_leafBox_iff {d N₀ : ℕ} (T : LeafCell d N₀) (x : Fin d → ℝ) :
    x ∈ leafBox T ↔
      ∀ k : Fin d, x k ∈ Set.Icc (leftCoord (T k).level (T k).idx)
        (rightCoord (T k).level (T k).idx) := by
  rw [leafBox_def, Set.mem_univ_pi]

private def truncatedBlockEquiv {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell d N₀) :
    ↥(truncatedBlock mesh p hp T) ≃
      ∀ k : Fin d, ↥(truncatedBlock1D (mesh k) p hp (T k)) where
  toFun φ k := ⟨φ.1 k, by
    have hmem : ∀ ψ : BasisId d N₀ p, ψ ∈ truncatedBlock mesh p hp T ↔
        ∀ j : Fin d, ψ j ∈ truncatedBlock1D (mesh j) p hp (T j) := fun ψ ↦ by
      rw [truncatedBlock_def, Fintype.mem_piFinset]
    exact (hmem φ.1).mp φ.2 k⟩
  invFun ψ := ⟨fun k ↦ (ψ k).1, by
    rw [truncatedBlock_def, Fintype.mem_piFinset]; exact fun k ↦ (ψ k).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On any non-degenerate box `∏_k [c k, d_r k] ⊆ leafBox T`, the `(p + 1)^d` basis functions in
`truncatedBlock mesh p hp T` are linearly independent over `ℝ`. -/
theorem linearIndependent_truncatedBlock_on_cut {d N₀ : ℕ} (mesh : MlhpMesh d N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell d N₀} (hT : T ∈ leaves mesh)
    {c d_r : Fin d → ℝ}
    (hsub : Set.univ.pi (fun k ↦ Set.Icc (c k) (d_r k)) ⊆ leafBox T)
    (hcd : ∀ k : Fin d, c k < d_r k) :
    LinearIndependent ℝ (fun φ : truncatedBlock mesh p hp T ↦
      Set.domRestrict (Set.univ.pi fun k ↦ Set.Icc (c k) (d_r k)) (basis φ.1)) := by
  rw [leaves_def, Fintype.mem_piFinset] at hT
  have hc_mem : c ∈ Set.univ.pi fun k ↦ Set.Icc (c k) (d_r k) := fun k _ ↦ ⟨le_rfl, (hcd k).le⟩
  have hd_mem : d_r ∈ Set.univ.pi fun k ↦ Set.Icc (c k) (d_r k) := fun k _ ↦ ⟨(hcd k).le, le_rfl⟩
  have hc_le : ∀ k : Fin d, leftCoord (T k).level (T k).idx ≤ c k :=
    fun k ↦ ((mem_leafBox_iff T c).mp (hsub hc_mem) k).1
  have hd_le : ∀ k : Fin d, d_r k ≤ rightCoord (T k).level (T k).idx :=
    fun k ↦ ((mem_leafBox_iff T d_r).mp (hsub hd_mem) k).2
  let eX : ↥(Set.univ.pi fun k : Fin d ↦ Set.Icc (c k) (d_r k)) ≃
      (∀ k : Fin d, ↥(Set.Icc (c k) (d_r k))) :=
    { toFun := fun x k ↦ ⟨x.1 k, x.2 k (Set.mem_univ k)⟩
      invFun := fun y ↦ ⟨fun k ↦ (y k).1, fun k _ ↦ (y k).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod := linearIndependent_prod_fin
    (fun k : Fin d ↦ fun φ : ↥(truncatedBlock1D (mesh k) p hp (T k)) ↦
      Set.domRestrict (Set.Icc (c k) (d_r k)) (basis1D φ.1))
    fun k ↦ linearIndependent_truncatedBlock1D_on_cut (mesh k) hp (hT k) (hc_le k) (hcd k) (hd_le k)
  have hcomp := linearIndependent_comp_equiv (truncatedBlockEquiv mesh p hp T) eX hprod
  convert hcomp using 1
  ext φ x
  simp only [Set.domRestrict_apply, basis_def, truncatedBlockEquiv, eX]; rfl

/-- On the full leaf box `leafBox T`, the `(p + 1)^d` basis functions in
`truncatedBlock mesh p hp T` are linearly independent over `ℝ`. -/
theorem linearIndependent_truncatedBlock_on_leaf {d N₀ : ℕ} (mesh : MlhpMesh d N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell d N₀} (hT : T ∈ leaves mesh) :
    LinearIndependent ℝ (fun φ : truncatedBlock mesh p hp T ↦
      Set.domRestrict (leafBox T) (basis φ.1)) := by
  have h := linearIndependent_truncatedBlock_on_cut mesh hp hT
    (c := fun k ↦ leftCoord (T k).level (T k).idx)
    (d_r := fun k ↦ rightCoord (T k).level (T k).idx)
    (by rw [leafBox_def]) (fun k ↦ leftCoord_lt_rightCoord (T k).level (T k).idx)
  rwa [leafBox_def]

private theorem monomial_span_truncatedBlock_on_leaf {d N₀ : ℕ} (mesh : MlhpMesh d N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell d N₀} (hT : T ∈ leaves mesh)
    (s : Fin d → ℕ) (hs : ∀ k : Fin d, s k ≤ p) :
    ∃ coeff : truncatedBlock mesh p hp T → ℝ, ∀ x ∈ leafBox T,
      (∑ φ : truncatedBlock mesh p hp T, coeff φ * basis φ.1 x) = ∏ k : Fin d, x k ^ s k := by
  rw [leaves_def, Fintype.mem_piFinset] at hT
  have h1d : ∀ k : Fin d, ∃ c : truncatedBlock1D (mesh k) p hp (T k) → ℝ,
      ∀ t ∈ Set.Icc (leftCoord (T k).level (T k).idx) (rightCoord (T k).level (T k).idx),
        (∑ ψ : truncatedBlock1D (mesh k) p hp (T k), c ψ * basis1D ψ.1 t) = t ^ s k := by
    intro k
    obtain ⟨c, hc, _⟩ := polynomial_span_truncatedBlock1D_on_leaf (mesh k) hp (hT k)
      (Polynomial.X ^ s k) (by simpa using hs k)
    exact ⟨c, fun t ht ↦ by simpa using hc t ht⟩
  choose c hc using h1d
  let e := (truncatedBlockEquiv mesh p hp T).symm
  let coeff : truncatedBlock mesh p hp T → ℝ := fun φ ↦ ∏ k : Fin d, c k (e.symm φ k)
  refine ⟨coeff, fun x hx ↦ ?_⟩
  rw [mem_leafBox_iff] at hx
  have hprod : ∏ k : Fin d, x k ^ s k =
      ∏ k : Fin d, ∑ ψ : truncatedBlock1D (mesh k) p hp (T k),
        c k ψ * basis1D ψ.1 (x k) :=
    Finset.prod_congr rfl fun k _ ↦ (hc k (x k) (hx k)).symm
  rw [hprod, Fintype.prod_sum fun k ψ ↦ c k ψ * basis1D ψ.1 (x k), ← e.sum_comp]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have heq : (∏ k : Fin d, c k (ψ k) * basis1D (ψ k).1 (x k)) =
      (∏ k : Fin d, c k (ψ k)) * ∏ k : Fin d, basis1D (ψ k).1 (x k) :=
    Finset.prod_mul_distrib
  rw [heq]; dsimp only [coeff]; rw [basis_def]
  simp [e, truncatedBlockEquiv]

/-- Every multivariate polynomial `P ∈ Q_p` (`∀ k, P.degreeOf k ≤ p`, `1 ≤ p`) agrees on `leafBox T`
with a unique `ℝ`-linear combination of the `(p + 1)^d` basis functions in
`truncatedBlock mesh p hp T`. -/
theorem qpPolynomial_span_truncatedBlock_on_leaf {d N₀ : ℕ} (mesh : MlhpMesh d N₀)
    {p : ℕ} (hp : 1 ≤ p) {T : LeafCell d N₀} (hT : T ∈ leaves mesh)
    (P : MvPolynomial (Fin d) ℝ) (hdeg : ∀ k : Fin d, P.degreeOf k ≤ p) :
    ∃! coeff : truncatedBlock mesh p hp T → ℝ, ∀ x ∈ leafBox T,
      (∑ φ : truncatedBlock mesh p hp T, coeff φ * basis φ.1 x) = MvPolynomial.eval x P := by
  classical
  have hmon : ∀ s ∈ P.support, ∃ coeff : truncatedBlock mesh p hp T → ℝ, ∀ x ∈ leafBox T,
      (∑ φ : truncatedBlock mesh p hp T, coeff φ * basis φ.1 x) =
        ∏ k : Fin d, x k ^ s k := fun s hs ↦
    monomial_span_truncatedBlock_on_leaf mesh hp hT s
      fun k ↦ (MvPolynomial.monomial_le_degreeOf k hs).trans (hdeg k)
  choose cs hcs using fun s : P.support ↦ hmon s.1 s.2
  let coeff : truncatedBlock mesh p hp T → ℝ :=
    fun φ ↦ ∑ s : P.support, P.coeff s.1 * cs s φ
  have hex : ∀ x ∈ leafBox T,
      (∑ φ : truncatedBlock mesh p hp T, coeff φ * basis φ.1 x) = MvPolynomial.eval x P := by
    intro x hx
    calc ∑ φ : truncatedBlock mesh p hp T, coeff φ * basis φ.1 x
        = ∑ φ : truncatedBlock mesh p hp T, ∑ s : P.support,
            P.coeff s.1 * (cs s φ * basis φ.1 x) :=
          Finset.sum_congr rfl fun φ _ ↦ by
            simp only [coeff, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : P.support, ∑ φ : truncatedBlock mesh p hp T,
            P.coeff s.1 * (cs s φ * basis φ.1 x) := Finset.sum_comm
      _ = ∑ s : P.support, P.coeff s.1 * ∏ k : Fin d, x k ^ s.1 k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum, hcs s x hx]
      _ = ∑ s ∈ P.support, P.coeff s * ∏ k : Fin d, x k ^ s k := by
          rw [Finset.univ_eq_attach,
            Finset.sum_attach P.support (fun s ↦ P.coeff s * ∏ k : Fin d, x k ^ s k)]
      _ = MvPolynomial.eval x P := by
          conv_rhs => rw [MvPolynomial.as_sum P]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [MvPolynomial.eval_monomial,
            Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  refine ⟨coeff, hex, fun coeff' hcoeff' ↦ ?_⟩
  have hli := (Fintype.linearIndependent_iff).mp
    (linearIndependent_truncatedBlock_on_leaf mesh hp hT)
  have hdiff := hli (fun φ ↦ coeff' φ - coeff φ) (by
    ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, hcoeff' x hx, hex x hx, sub_self])
  ext φ; exact sub_eq_zero.mp (hdiff φ)

/-! ### 4. Dyadic 1D Bubbles, Polynomial Independence, and Unit-Box Tensor Basis -/

/-- Inverse of `dyadicPath ℓ j` under base-2 folding. -/
theorem foldl_dyadicPath_cancel (ℓ j : ℕ) :
    (dyadicPath ℓ j).foldl (fun acc (b : Bool) ↦ 2 * acc + if b then 1 else 0) (j / 2 ^ ℓ) =
      j := by
  induction ℓ generalizing j with
  | zero => simp
  | succ ℓ ih =>
    rw [dyadicPath_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      pow_succ', ← Nat.div_div_eq_div_mul, ih]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

/-- Length of `dyadicPath ℓ j` equals `ℓ`. -/
theorem dyadicPath_length (ℓ j : ℕ) : (dyadicPath ℓ j).length = ℓ := by
  induction ℓ generalizing j <;> simp [dyadicPath_succ, *]

/-- 1D integrated-Legendre bubble mode of degree `deg + 2` on dyadic interval `(ℓ, j)`. -/
noncomputable def bubble1D (ℓ j deg : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (leftCoord ℓ j) (rightCoord ℓ j) then
    (Quadrature.integratedLegendre (deg + 1)).eval
      ((2 * x - (leftCoord ℓ j + rightCoord ℓ j)) / (rightCoord ℓ j - leftCoord ℓ j))
  else 0

private def mkCell1D (ℓ j : ℕ) : LeafCell1D (j + 1) :=
  ⟨⟨j / 2 ^ ℓ, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩, dyadicPath ℓ j⟩

private theorem mkCell1D_level (ℓ j : ℕ) : (mkCell1D ℓ j).level = ℓ := by
  simp [mkCell1D, LeafCell1D.level_def, dyadicPath_length]

private theorem mkCell1D_idx (ℓ j : ℕ) : (mkCell1D ℓ j).idx = j := by
  simp only [mkCell1D, LeafCell1D.idx_def]; exact foldl_dyadicPath_cancel ℓ j

private theorem bubble1D_eq_bubbleBasis1D (ℓ j deg : ℕ) :
    bubble1D ℓ j deg = bubbleBasis1D (mkCell1D ℓ j) deg := by
  ext x; simp [bubble1D, bubbleBasis1D_def, cellAffineMap_def, mkCell1D_level, mkCell1D_idx]

/-- `bubble1D ℓ j deg` vanishes outside `(leftCoord ℓ j, rightCoord ℓ j)`. -/
theorem bubble1D_eq_zero_of_not_mem_Ioo {ℓ j deg : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo (leftCoord ℓ j) (rightCoord ℓ j)) : bubble1D ℓ j deg x = 0 := by
  rw [bubble1D_eq_bubbleBasis1D]; apply bubbleBasis1D_eq_zero_of_not_mem_Ioo
  simpa [mkCell1D_level, mkCell1D_idx] using hx

/-- `bubble1D ℓ j deg` is globally continuous on `ℝ`. -/
theorem continuous_bubble1D (ℓ j deg : ℕ) : Continuous (bubble1D ℓ j deg) := by
  rw [bubble1D_eq_bubbleBasis1D]; exact continuous_bubbleBasis1D _ _

section Poly1D
open Polynomial

private noncomputable def bubblePoly (ℓ j deg : ℕ) : ℝ[X] :=
  (Quadrature.integratedLegendre (deg + 1)).comp
    (C (2 / (rightCoord ℓ j - leftCoord ℓ j)) * X -
      C ((leftCoord ℓ j + rightCoord ℓ j) / (rightCoord ℓ j - leftCoord ℓ j)))

private theorem bubblePoly_natDegree (ℓ j deg : ℕ) : (bubblePoly ℓ j deg).natDegree = deg + 2 := by
  have hne : 2 / (rightCoord ℓ j - leftCoord ℓ j) ≠ 0 :=
    div_ne_zero two_ne_zero (sub_ne_zero.mpr (leftCoord_lt_rightCoord ℓ j).ne')
  rw [bubblePoly, natDegree_comp, Quadrature.natDegree_integratedLegendre,
    natDegree_sub_C, natDegree_C_mul_X _ hne, mul_one]

/-- Affine functions `{1, x}` together with `bubble1D ℓ coord 0 .. (n - 1)` are linearly
independent on any non-degenerate open sub-interval `(a, b) ⊆ [leftCoord ℓ coord, rightCoord]`. -/
theorem hat_bubble_1d_linearIndependent (ℓ coord n : ℕ) {a b : ℝ}
    (ha : leftCoord ℓ coord ≤ a) (hab : a < b) (hb : b ≤ rightCoord ℓ coord) :
    LinearIndependent ℝ (fun i : Fin (n + 2) ↦ fun x : Set.Ioo a b ↦
      if i.val = 0 then (1 : ℝ) else if i.val = 1 then x.1
      else bubble1D ℓ coord (i.val - 2) x.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  set L : ℝ[X] := C (g 0) + C (g 1) * X
  set R : ℝ[X] := L + ∑ i : Fin n, C (g ⟨i.val + 2, by omega⟩) * bubblePoly ℓ coord i.val
  have heval_bp : ∀ deg, ∀ x ∈ Set.Icc (leftCoord ℓ coord) (rightCoord ℓ coord),
      (bubblePoly ℓ coord deg).eval x = bubble1D ℓ coord deg x := fun deg x hx ↦ by
    rw [bubblePoly, eval_comp, bubble1D, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    simp only [eval_sub, eval_mul, eval_C, eval_X]; ring_nf
  have hReval : ∀ x ∈ Set.Ioo a b, R.eval x = 0 := fun x hx ↦ by
    have hxI : x ∈ Set.Icc (leftCoord ℓ coord) (rightCoord ℓ coord) :=
      ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    have hx0 := congr_fun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
    simp only [R, L, eval_add, eval_finsetSum, eval_mul, eval_C, eval_X, heval_bp _ x hxI]
    have hsplit : ∑ i : Fin (n + 2), g i * (if i.val = 0 then (1 : ℝ) else
        if i.val = 1 then x else bubble1D ℓ coord (i.val - 2) x) =
        g 0 + g 1 * x + ∑ i : Fin n, g ⟨i.val + 2, by omega⟩ * bubble1D ℓ coord i.val x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Fin.succ]; ring
    rwa [hsplit] at hx0
  have hR0 : R = 0 := by
    by_contra hne
    obtain ⟨Z, hZsub, hZcard⟩ := (Set.Ioo_infinite hab).exists_subset_card_eq (R.natDegree + 1)
    have hle := card_le_degree_of_subset_roots (p := R) (Z := Z)
      fun x hx ↦ (mem_roots hne).mpr (hReval x (hZsub (Finset.mem_def.mpr hx)))
    omega
  have hLdeg : L.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans
    zero_le_one) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have haux : ∀ (m : ℕ) (d : Fin m → ℝ), L + ∑ i : Fin m, C (d i) * bubblePoly ℓ coord i.val = 0 →
      ∀ i : Fin m, d i = 0 := fun m ↦ by
    induction m with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ m ih =>
      intro d hsum i; rw [Fin.sum_univ_castSucc] at hsum
      set S : ℝ[X] := L + ∑ j : Fin m, C (d j.castSucc) * bubblePoly ℓ coord j.val
      have hsum' : S + C (d (Fin.last m)) * bubblePoly ℓ coord m = 0 := by
        simpa [S, add_assoc] using hsum
      have hSdeg : S.natDegree ≤ m + 1 := (natDegree_add_le _ _).trans (max_le (hLdeg.trans
        (by omega)) ((natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
          (natDegree_C_mul_le _ _).trans (by rw [bubblePoly_natDegree]; omega))))
      have htop := congr_arg (fun P : ℝ[X] ↦ P.coeff (m + 2)) hsum'
      simp only [coeff_add, coeff_C_mul, coeff_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < m + 2), zero_add] at htop
      have hb_ne : (bubblePoly ℓ coord m).coeff (m + 2) ≠ 0 := by
        have hnd := bubblePoly_natDegree ℓ coord m; rw [← hnd, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr fun h ↦ by rw [h, natDegree_zero] at hnd; omega
      have hlast : d (Fin.last m) = 0 := (mul_eq_zero.mp htop).resolve_right hb_ne
      have hprev := ih (fun j ↦ d j.castSucc) (by simpa [hlast] using hsum')
      cases i using Fin.lastCases with | last => exact hlast | cast j => exact hprev j
  have hbub0 := haux n (fun i ↦ g ⟨i.val + 2, by omega⟩) hR0
  have hL0 : L = 0 := by
    have hsum0 : ∑ i : Fin n, C (g ⟨i.val + 2, by omega⟩) * bubblePoly ℓ coord i.val = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hbub0 i, map_zero, zero_mul]
    simpa [R, hsum0] using hR0
  have hc0 : g 0 = 0 := by simpa [L] using congrArg (fun P : ℝ[X] ↦ P.coeff 0) hL0
  have hc1 : g 1 = 0 := by simpa [L] using congrArg (fun P : ℝ[X] ↦ P.coeff 1) hL0
  intro i; rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h1 | h2
  · exact (show i = 0 from Fin.ext (by simpa using h0)) ▸ hc0
  · exact (show i = 1 from Fin.ext (by simpa using h1)) ▸ hc1
  · exact (show i = ⟨(i.val - 2) + 2, by omega⟩ from Fin.ext (by simp; omega)) ▸
      hbub0 ⟨i.val - 2, by omega⟩

end Poly1D

/-- On a dyadic interval `[leftCoord r coord, rightCoord r coord]`, every 1D hat function
`hatBasis1D r v` agrees with an affine function `c₀ + c₁ * y`. -/
theorem hatBasis1D_on_dyadicCell (r v coord : ℕ) :
    ∃ c₀ c₁ : ℝ, ∀ y ∈ Set.Icc (leftCoord r coord) (rightCoord r coord),
      hatBasis1D r v y = c₀ + c₁ * y := by
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hbound : ∀ {y : ℝ}, y ∈ Set.Icc (leftCoord r coord) (rightCoord r coord) →
      (coord : ℝ) ≤ (2 : ℝ) ^ r * y ∧ (2 : ℝ) ^ r * y ≤ (coord : ℝ) + 1 := fun hy ↦
    ⟨by have := (div_le_iff₀ h2r).mp (leftCoord_def r coord ▸ hy.1); linarith,
     by have := (le_div_iff₀ h2r).mp (rightCoord_def r coord ▸ hy.2); push_cast at this; linarith⟩
  by_cases hv0 : v = coord
  · refine ⟨1 + v, -(2 : ℝ) ^ r, fun y hy ↦ ?_⟩; obtain ⟨h1, h2⟩ := hbound hy; rw [hv0]
    rw [hatBasis1D_def, hat1D_eq_one_sub_abs_of_abs_le_one
      (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]; ring
  · by_cases hv1 : v = coord + 1
    · refine ⟨1 - v, (2 : ℝ) ^ r, fun y hy ↦ ?_⟩; obtain ⟨h1, h2⟩ := hbound hy; rw [hv1]
      rw [hatBasis1D_def, Nat.cast_add, Nat.cast_one, ← hat1D_neg, neg_sub,
        hat1D_eq_one_sub_abs_of_abs_le_one
          (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]; ring
    · refine ⟨0, 0, fun y hy ↦ ?_⟩; obtain ⟨h1, h2⟩ := hbound hy
      rw [zero_add, zero_mul, hatBasis1D_def]
      apply hat1D_eq_zero_of_one_le_abs
      rcases (by omega : v + 1 ≤ coord ∨ coord + 2 ≤ v) with h | h
      · have : (v : ℝ) + 1 ≤ coord := by exact_mod_cast h
        exact (le_abs_self _).trans' (by linarith)
      · have : (coord : ℝ) + 2 ≤ v := by exact_mod_cast h
        exact (neg_le_abs _).trans' (by linarith)

/-- 1D canonical hierarchical basis on `[0, 1]`: two linear hats plus `p - 1` bubbles. -/
noncomputable def f1dUnit (i : ℕ) (y : ℝ) : ℝ :=
  if i = 0 then hatBasis1D 0 0 y else if i = 1 then hatBasis1D 0 1 y else bubble1D 0 0 (i - 2) y

/-- Definitional expansion of `f1dUnit`. -/
theorem f1dUnit_def (i : ℕ) (y : ℝ) :
    f1dUnit i y =
      if i = 0 then hatBasis1D 0 0 y else if i = 1 then hatBasis1D 0 1 y
      else bubble1D 0 0 (i - 2) y := by rfl

/-- Evaluation of `f1dUnit 0` as the left linear hat on `[0, 1]`. -/
@[simp] theorem f1dUnit_zero (y : ℝ) : f1dUnit 0 y = hatBasis1D 0 0 y := by
  simp [f1dUnit]

/-- Evaluation of `f1dUnit 1` as the right linear hat on `[0, 1]`. -/
@[simp] theorem f1dUnit_one (y : ℝ) : f1dUnit 1 y = hatBasis1D 0 1 y := by
  simp [f1dUnit]

/-- Evaluation of `f1dUnit i` for `2 ≤ i` as a 1D bubble on `[0, 1]`. -/
theorem f1dUnit_of_two_le {i : ℕ} (hi : 2 ≤ i) (y : ℝ) :
    f1dUnit i y = bubble1D 0 0 (i - 2) y := by
  simp [f1dUnit, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- Closed-form values of `hatBasis1D 0 0` and `hatBasis1D 0 1` on `[0, 1]`. -/
theorem hatBasis1D_zero_unit {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    hatBasis1D 0 0 y = 1 - y ∧ hatBasis1D 0 1 y = y := by
  rw [hatBasis1D_def, hatBasis1D_def, pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one,
    hat1D_eq_one_sub_abs_of_abs_le_one
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩), abs_of_nonneg hy.1,
    ← hat1D_neg, neg_sub, hat1D_eq_one_sub_abs_of_abs_le_one
      (abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩), abs_of_nonneg (by linarith [hy.2])]
  exact ⟨rfl, by ring⟩

/-- Linear independence of `{f1dUnit 0, ..., f1dUnit p}` on any `(a, b) ⊆ [0, 1]` (`1 ≤ p`). -/
theorem f1dUnit_linearIndependent (p : ℕ) (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    LinearIndependent ℝ (fun i : Fin (p + 1) ↦ fun y : Set.Ioo a b ↦ f1dUnit i.val y.1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hli := (Fintype.linearIndependent_iff).mp (hat_bubble_1d_linearIndependent 0 0 q
    (by simpa [leftCoord_def] using ha) hab (by simpa [rightCoord_def] using hb))
  let c' : Fin (q + 2) → ℝ := fun j ↦
    if j.val = 0 then c 0 else if j.val = 1 then c 1 - c 0 else c j
  have hc' : ∑ j : Fin (q + 2), c' j • (fun y : Set.Ioo a b ↦
      if j.val = 0 then (1 : ℝ) else if j.val = 1 then y.1
      else bubble1D 0 0 (j.val - 2) y.1) = 0 := by
    ext ⟨y, hy⟩
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hy.1.le, hy.2.le.trans hb⟩
    have hxy := hatBasis1D_zero_unit hy01
    have hc0 := congr_fun hc ⟨y, hy⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 ⊢
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc0 ⊢
    have h01 : (0 : Fin (q + 1)).succ = (1 : Fin (q + 2)) := Fin.ext (by simp)
    have ht1 : ∑ x : Fin q, c' x.succ.succ * (if x.succ.succ.val = 0 then (1 : ℝ) else
        if x.succ.succ.val = 1 then y else bubble1D 0 0 (x.succ.succ.val - 2) y) =
        ∑ x : Fin q, c x.succ.succ * bubble1D 0 0 x.val y :=
      Finset.sum_congr rfl fun x _ ↦ by simp [c']
    have ht2 : ∑ x : Fin q, c x.succ.succ * f1dUnit x.succ.succ.val y =
        ∑ x : Fin q, c x.succ.succ * bubble1D 0 0 x.val y :=
      Finset.sum_congr rfl fun x _ ↦ by simp [f1dUnit]
    rw [h01, ht1]; rw [h01, ht2] at hc0
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, c', f1dUnit, hxy.1, hxy.2]
      at hc0 ⊢
    linarith
  have hz := hli c' hc'
  intro i; rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h1 | h2
  · have hz0 : c 0 = 0 := by simpa [c'] using hz 0
    exact (show i = 0 from Fin.ext (by simpa using h0)) ▸ hz0
  · have h0' := hz 0; have h1' := hz 1; simp only [c', Fin.val_zero, ↓reduceIte, Fin.val_one,
      Nat.one_ne_zero] at h0' h1'
    exact (show i = 1 from Fin.ext (by simpa using h1)) ▸ (by linarith)
  · have hne0 : i ≠ 0 := fun h ↦ by simp [h] at h2
    simpa [c', hne0, show i.val ≠ 1 by omega] using hz i

/-- Tensor-product linear independence of `∏ k, f1dUnit (idx k) (y k)` on `∏ k, (a k, b k)`. -/
theorem prod_f1dUnit_linearIndependent {d : ℕ} (p : ℕ) (hp : 1 ≤ p) {a b : Fin d → ℝ}
    (ha : ∀ k : Fin d, 0 ≤ a k) (hab : ∀ k : Fin d, a k < b k) (hb : ∀ k : Fin d, b k ≤ 1) :
    LinearIndependent ℝ (fun idx : Fin d → Fin (p + 1) ↦
      fun y : (∀ k : Fin d, Set.Ioo (a k) (b k)) ↦ ∏ k : Fin d, f1dUnit (idx k).val (y k).1) :=
  linearIndependent_prod_fin
    (fun k (i : Fin (p + 1)) (y : Set.Ioo (a k) (b k)) ↦ f1dUnit i.val y.1)
    fun k ↦ f1dUnit_linearIndependent p hp (ha k) (hab k) (hb k)

end Papers.arxiv_1809_00828
end
