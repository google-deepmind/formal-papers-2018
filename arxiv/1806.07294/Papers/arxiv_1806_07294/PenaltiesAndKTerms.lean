module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v2),
   https://arxiv.org/abs/1806.07294v2 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.Algorithm

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Appendix D Penalties and Extension to `k` Proximal Terms

Formalizes Appendix D, Section 2.2, and Appendix E of
Pedregosa–Fatras–Casotto (`arXiv:1806.07294v2`).

## Main declarations

* `l1Penalty`, `scaledProx_l1Penalty_eq`: `ℓ₁` penalty and closed-form diagonal scaled prox.
* `fusedLassoPenalty`, `fusedEvenPenalty`, `fusedOddPenalty`, `fusedLassoPenalty_eq_add`,
  `isBlockSeparableEReal_fusedEvenPenalty`, `isBlockSeparableEReal_fusedOddPenalty`,
  `exists_counterexample_fusedLasso_bounds`: 1D Fused Lasso 2-block splitting and bounds check.
* `fusedPair`, `scaledProx_fusedPair_eq`, `scaledProx_diag_fusedPair_eq`,
  `exists_counterexample_fusedPair_thresh`: repaired 2D Fused Lasso scaled prox and `Fin 2`
  counterexample.
* `prodSlice`, `prodAvg`, `prodConst`, `consensusIndicator`, `prodSumPenalty`,
  `mem_primalSolSet_optK_iff`, `optK_minimizer_eq_prodConst`: `(OPT-k)` product reformulation.
* `scaledProx_consensusIndicator_eq`, `hasLipschitzGrad_prodSmoothComp`,
  `optKSparseStep_consensus_eq`, `exists_counterexample_consensus_weights`: Lemma 15,
  Algorithm 3, and consensus-loop counterexample.

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Appendix D (`index.tex:2016–2064`), Section 2.2 (`index.tex:414–443`), and Appendix E
(`index.tex:2079–2161`).

## Formalization notes

* **2D Fused Lasso (`index.tex:2044–2064`)**: Lines 2047–2050 mix `γ / q_0`,
  `(q_0 x_0 + q_1 x_1) / (q_0 + q_1)` (`prox^D`) with `γ * q_1` in branch guards instead of
  `γ * q_i` and `(q_1 x_0 + q_0 x_1) / (q_0 + q_1)` (`prox^{D⁻¹}`).
* **Fused Lasso limits (`index.tex:2039`)**: Swaps `r, s`; true bounds are `⌊p/2⌋`, `⌊(p-1)/2⌋`.
* **Consensus loop (`index.tex:431, 2151`)**: Sums over `n` with `D^{(l)}_{b,b}` instead of `k`
  with `(D^{(l)}_{b,b})⁻¹`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

section Helpers
private lemma diagonal_pos_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ c, 0 < d c) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun c ↦ (d c)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun c ↦ mul_inv_cancel₀ (hd c).ne')

private lemma diagonal_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (c : ι) :
    (Matrix.diagonal d).toEuclideanLin x c = d c * x c := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp]

private lemma sum_euclidean_apply {α ι : Type*} (s : Finset α)
    (u : α → EuclideanSpace ℝ ι) (c : ι) : (∑ a ∈ s, u a) c = ∑ a ∈ s, u a c := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma isProperConvexLSC_of_real_convex {ι : Type*} {φ : EuclideanSpace ℝ ι → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) :
    IsProperConvexLSC (fun x ↦ (φ x : EReal)) :=
  ⟨TauCeti.isProper_coe φ, by simpa only [mem_univ, ↓reduceIte] using
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv,
    (EReal.continuous_coe_iff.2 hcont).lowerSemicontinuous⟩

private lemma isProperConvexLSC_const_zero {ι : Type*} :
    IsProperConvexLSC (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) :=
  isProperConvexLSC_of_real_convex (convexOn_const (0 : ℝ) convex_univ) continuous_const

private lemma coe_sum_ereal {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_map_univ_eq {α β : Type*} [Fintype α] [Fintype β]
    (emb : α ↪ β) (f : β → EReal) (h0 : ∀ b, b ∉ Finset.univ.map emb → f b = 0) :
    ∑ b : β, f b = ∑ a : α, f (emb a) := by
  classical rw [← Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ h0 b hb, Finset.sum_map]
end Helpers

/-! ### Appendix D.1: `ℓ₁` Penalty and Scaled Proximal Operator -/

section L1Penalty
/-- The `ℓ₁` penalty `‖x‖₁ = ∑ c, |x c|` lifted to `EReal`. -/
def l1Penalty {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : EReal :=
  ((∑ c : ι, |x c| : ℝ) : EReal)
/-- Defining formula for `l1Penalty`. -/
theorem l1Penalty_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Penalty x = ((∑ c : ι, |x c| : ℝ) : EReal) := rfl
/-- `l1Penalty` is proper, convex, and lower semicontinuous. -/
theorem isProperConvexLSC_l1Penalty {ι : Type*} [Fintype ι] :
    IsProperConvexLSC (l1Penalty (ι := ι)) := by
  refine isProperConvexLSC_of_real_convex ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩ (by fun_prop)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ ↦ (abs_add_le _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma abs_sub_add_sub_mul_le {α β ξ ζ : ℝ} (hα : 0 < α)
    (hζ : ζ = if ξ = 0 then 0 else max 0 (1 - α / |ξ|) * ξ) :
    |ζ| + (β - ζ) * ((ξ - ζ) / α) ≤ |β| := by
  by_cases hle : |ξ| ≤ α
  · have hζ0 : ζ = 0 := by
      rw [hζ]; split_ifs with h0
      · rfl
      · rw [max_eq_left (sub_nonpos.2 ((one_le_div (abs_pos.2 h0)).2 hle)), zero_mul]
    rw [hζ0, abs_zero, zero_add, sub_zero, sub_zero]; refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hα, mul_comm]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hα).2 hle) (abs_nonneg β)).trans_eq (one_mul _)
  · have hpos : 0 < |ξ| := hα.trans (lt_of_not_ge hle)
    have h0 : ξ ≠ 0 := abs_pos.1 hpos
    have hpos1 : 0 < 1 - α / |ξ| := sub_pos.2 ((div_lt_one hpos).2 (lt_of_not_ge hle))
    have hζ1 : ζ = (1 - α / |ξ|) * ξ := by
      rw [hζ]; simp only [h0, ↓reduceIte, max_eq_right hpos1.le]
    have hslope : (ξ - ζ) / α = ξ / |ξ| := by rw [hζ1]; field_simp [hα.ne', hpos.ne']; ring
    have hprod : ζ * (ξ / |ξ|) = |ζ| := by
      rw [hζ1, abs_mul, abs_of_nonneg hpos1.le, mul_assoc, show ξ * (ξ / |ξ|) = |ξ| by
        rw [← mul_div_assoc, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ hpos.ne']]
    have hleβ : β * (ξ / |ξ|) ≤ |β| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_div, abs_abs, div_self hpos.ne', mul_one])
    rw [hslope]; linarith

/-- **Scaled proximal operator of `l1Penalty` (`index.tex:2027`).**
For diagonal `D = Matrix.diagonal d` with `∀ c, 0 < d c` and `γ > 0`,
`scaledProx D⁻¹ γ l1Penalty x c = if x c = 0 then 0 else max 0 (1 - d c * γ / |x c|) * x c`. -/
theorem scaledProx_l1Penalty_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ c, 0 < d c) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ ι) (c : ι) :
    scaledProx (Matrix.diagonal d)⁻¹ γ l1Penalty x c =
      if x c = 0 then 0 else max (0 : ℝ) (1 - d c * γ / |x c|) * x c := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
    if x i = 0 then 0 else max (0 : ℝ) (1 - d i * γ / |x i|) * x i
  suffices h : z = scaledProx (Matrix.diagonal d)⁻¹ γ l1Penalty x by rw [← h]
  have hreg := isProperConvexLSC_l1Penalty (ι := ι)
  rw [diagonal_pos_inv hd, eq_scaledProx_iff_mem_subdifferential
    (Matrix.PosDef.diagonal fun i ↦ inv_pos.2 (hd i)) hγ hreg.1 hreg.2.1 hreg.2.2,
    show l1Penalty = fun y : EuclideanSpace ℝ ι ↦ ((∑ i : ι, |y i| : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff]
  intro x'; rw [innerₗ_apply_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
    diagonal_toEuclideanLin_apply, PiLp.sub_apply]
  rw [show γ⁻¹ * ((d i)⁻¹ * (x i - z i)) = (x i - z i) / (d i * γ) by
      field_simp [hγ.ne', (hd i).ne'], mul_comm ((x i - z i) / (d i * γ))]
  exact abs_sub_add_sub_mul_le (mul_pos (hd i) hγ) rfl
end L1Penalty

/-! ### Appendix D.2: Fused Lasso Splitting and 2D Scaled Proximal Operator -/

section FusedLasso
/-- 1D total-variation (Fused Lasso) penalty `∑ i : Fin (p - 1), |x_i - x_{i+1}|`. -/
def fusedLassoPenalty {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin (p - 1), |x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩|
/-- Defining formula for `fusedLassoPenalty`. -/
theorem fusedLassoPenalty_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    fusedLassoPenalty x = ∑ i : Fin (p - 1), |x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩| := rfl
/-- Even-pair component `g(x) = ∑ k : Fin (p / 2), |x_{2k} - x_{2k+1}|` of Fused Lasso. -/
def fusedEvenPenalty {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ k : Fin (p / 2), |x ⟨2 * k.1, by omega⟩ - x ⟨2 * k.1 + 1, by omega⟩|
/-- Defining formula for `fusedEvenPenalty`. -/
theorem fusedEvenPenalty_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : fusedEvenPenalty x =
    ∑ k : Fin (p / 2), |x ⟨2 * k.1, by omega⟩ - x ⟨2 * k.1 + 1, by omega⟩| := rfl
/-- Odd-pair component `h(x) = ∑ k : Fin ((p - 1) / 2), |x_{2k+1} - x_{2k+2}|` of Fused Lasso. -/
def fusedOddPenalty {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ k : Fin ((p - 1) / 2), |x ⟨2 * k.1 + 1, by omega⟩ - x ⟨2 * k.1 + 2, by omega⟩|
/-- Defining formula for `fusedOddPenalty`. -/
theorem fusedOddPenalty_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : fusedOddPenalty x =
    ∑ k : Fin ((p - 1) / 2), |x ⟨2 * k.1 + 1, by omega⟩ - x ⟨2 * k.1 + 2, by omega⟩| := rfl

/-- Exact 2-term decomposition `fusedLassoPenalty x = fusedEvenPenalty x + fusedOddPenalty x`
(`index.tex:2037–2039`, correcting the swapped `r, s` limits). -/
theorem fusedLassoPenalty_eq_add {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    fusedLassoPenalty x = fusedEvenPenalty x + fusedOddPenalty x := by
  let e : Fin (p / 2) ⊕ Fin ((p - 1) / 2) ≃ Fin (p - 1) :=
    ⟨Sum.elim (fun k ↦ ⟨2 * k.1, by omega⟩) (fun k ↦ ⟨2 * k.1 + 1, by omega⟩),
     fun i ↦ if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩,
     by rintro (k | k) <;> dsimp <;> split_ifs <;>
       first | exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
             | exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) | omega,
     fun i ↦ by dsimp; split_ifs <;> exact Fin.ext (by dsimp; omega)⟩
  rw [fusedLassoPenalty_def, fusedEvenPenalty_def, fusedOddPenalty_def,
    ← Fintype.sum_equiv e _ (fun i ↦ |x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩|)
      (fun _ ↦ rfl), Fintype.sum_sum_type]; congr 1

/-- Block assignment `c ↦ c / 2` partitioning `Fin p` into even pairs `(2k, 2k+1)`. -/
def evenBlockOf {p : ℕ} (c : Fin p) : Fin ((p + 1) / 2) := ⟨c.1 / 2, by omega⟩
/-- Defining formula for `evenBlockOf`. -/
theorem evenBlockOf_def {p : ℕ} (c : Fin p) : evenBlockOf c = ⟨c.1 / 2, by omega⟩ := rfl
/-- Block assignment `c ↦ (c + 1) / 2` partitioning `Fin p` into `{0}` and odd pairs. -/
def oddBlockOf {p : ℕ} (c : Fin p) : Fin (p / 2 + 1) := ⟨(c.1 + 1) / 2, by omega⟩
/-- Defining formula for `oddBlockOf`. -/
theorem oddBlockOf_def {p : ℕ} (c : Fin p) : oddBlockOf c = ⟨(c.1 + 1) / 2, by omega⟩ := rfl

/-- Every block of `evenBlockOf` has cardinality `≤ 2`. -/
theorem card_evenBlockOf_le_two {p : ℕ} (b : Fin ((p + 1) / 2)) :
    (Finset.univ.filter fun c : Fin p ↦ evenBlockOf c = b).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun c : Fin p ↦ (⟨c.1 % 2, by omega⟩ : Fin 2))
    (fun _ _ ↦ Finset.mem_univ _) fun c₁ hc₁ c₂ hc₂ heq ↦ Fin.ext ?_).trans_eq (by simp)
  have h₁ := congrArg Fin.val (Finset.mem_filter.1 hc₁).2
  have h₂ := congrArg Fin.val (Finset.mem_filter.1 hc₂).2
  have hm := congrArg Fin.val heq; dsimp [evenBlockOf_def] at h₁ h₂ hm; omega

/-- Every block of `oddBlockOf` has cardinality `≤ 2`. -/
theorem card_oddBlockOf_le_two {p : ℕ} (b : Fin (p / 2 + 1)) :
    (Finset.univ.filter fun c : Fin p ↦ oddBlockOf c = b).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun c : Fin p ↦ (⟨(c.1 + 1) % 2, by omega⟩ : Fin 2))
    (fun _ _ ↦ Finset.mem_univ _) fun c₁ hc₁ c₂ hc₂ heq ↦ Fin.ext ?_).trans_eq (by simp)
  have h₁ := congrArg Fin.val (Finset.mem_filter.1 hc₁).2
  have h₂ := congrArg Fin.val (Finset.mem_filter.1 hc₂).2
  have hm := congrArg Fin.val heq; dsimp [oddBlockOf_def] at h₁ h₂ hm; omega

private lemma isProperConvexLSC_abs_sub {ι : Type*} (i j : ι) :
    IsProperConvexLSC (fun x : EuclideanSpace ℝ ι ↦ ((|x i - x j| : ℝ) : EReal)) := by
  refine isProperConvexLSC_of_real_convex (φ := fun x : EuclideanSpace ℝ ι ↦ |x i - x j|)
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩ (by fun_prop)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show a * x i + b * y i - (a * x j + b * y j) = a * (x i - x j) + b * (y i - y j) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- `fusedEvenPenalty` is block-separable along `evenBlockOf` (`index.tex:2040`). -/
theorem isBlockSeparableEReal_fusedEvenPenalty {p : ℕ} :
    IsBlockSeparableEReal (evenBlockOf (p := p))
      (fun x : EuclideanSpace ℝ (Fin p) ↦ (fusedEvenPenalty x : EReal)) := by
  let gB : Fin ((p + 1) / 2) → EuclideanSpace ℝ (Fin p) → EReal := fun b x ↦
    if h : b.1 < p / 2 then ((|x ⟨2 * b.1, by omega⟩ - x ⟨2 * b.1 + 1, by omega⟩| : ℝ) : EReal)
    else 0
  refine ⟨gB, fun b ↦ by dsimp only [gB]; split_ifs <;>
    [exact isProperConvexLSC_abs_sub _ _; exact isProperConvexLSC_const_zero], ?_, ?_⟩
  · intro b x; dsimp only [gB]; split_ifs with hb
    · simp [blockProj_toEuclideanLin_apply, show evenBlockOf (⟨2 * b.1, by omega⟩ : Fin p) = b
          by ext; simp [evenBlockOf_def],
        show evenBlockOf (⟨2 * b.1 + 1, by omega⟩ : Fin p) = b by
          ext; simp [evenBlockOf_def]; omega]
    · rfl
  · intro x; dsimp only; rw [fusedEvenPenalty_def, coe_sum_ereal]
    let emb : Fin (p / 2) ↪ Fin ((p + 1) / 2) :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    rw [sum_map_univ_eq emb (fun b ↦ gB b x) fun b hb ↦ dite_eq_right fun hlt ↦
      (hb (Finset.mem_map.2 ⟨⟨b.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)).elim]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [gB]; split_ifs with hk <;> [rfl; exact absurd k.2 hk]

/-- `fusedOddPenalty` is block-separable along `oddBlockOf` (`index.tex:2040`). -/
theorem isBlockSeparableEReal_fusedOddPenalty {p : ℕ} :
    IsBlockSeparableEReal (oddBlockOf (p := p))
      (fun x : EuclideanSpace ℝ (Fin p) ↦ (fusedOddPenalty x : EReal)) := by
  let gB : Fin (p / 2 + 1) → EuclideanSpace ℝ (Fin p) → EReal := fun b x ↦
    if h : 0 < b.1 ∧ b.1 - 1 < (p - 1) / 2 then
      ((|x ⟨2 * (b.1 - 1) + 1, by omega⟩ - x ⟨2 * (b.1 - 1) + 2, by omega⟩| : ℝ) : EReal)
    else 0
  refine ⟨gB, fun b ↦ by dsimp only [gB]; split_ifs <;>
    [exact isProperConvexLSC_abs_sub _ _; exact isProperConvexLSC_const_zero], ?_, ?_⟩
  · intro b x; dsimp only [gB]; split_ifs with hb
    · simp [blockProj_toEuclideanLin_apply, show oddBlockOf (⟨2 * (b.1 - 1) + 1, by omega⟩ : Fin p)
          = b by ext; simp [oddBlockOf_def]; omega,
        show oddBlockOf (⟨2 * (b.1 - 1) + 2, by omega⟩ : Fin p) = b by
          ext; simp [oddBlockOf_def]; omega]
    · rfl
  · intro x; dsimp only; rw [fusedOddPenalty_def, coe_sum_ereal]
    let embFn : Fin ((p - 1) / 2) → Fin (p / 2 + 1) := fun k ↦ ⟨k.1 + 1, by omega⟩
    let emb : Fin ((p - 1) / 2) ↪ Fin (p / 2 + 1) :=
      ⟨embFn, fun _ _ h ↦ Fin.ext (Nat.succ.inj (by simpa [embFn] using congrArg Fin.val h))⟩
    have hemb (k : Fin ((p - 1) / 2)) : emb k = embFn k := rfl
    rw [sum_map_univ_eq emb (fun b ↦ gB b x) fun b hb ↦ dite_eq_right fun ⟨_, hlt⟩ ↦
      (hb (Finset.mem_map.2 ⟨⟨b.1 - 1, hlt⟩, Finset.mem_univ _,
        by rw [hemb]; exact Fin.ext (by dsimp [embFn]; omega)⟩)).elim]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hemb]; dsimp only [gB, embFn]
      split_ifs with hk <;> [rfl; exact absurd ⟨Nat.succ_pos k.1, by simp⟩ hk]

/-- Elementary 2D Fused Lasso block function `(x 0, x 1) ↦ |x 0 - x 1|`. -/
def fusedPair (x : EuclideanSpace ℝ (Fin 2)) : EReal := ((|x 0 - x 1| : ℝ) : EReal)
/-- Defining formula for `fusedPair`. -/
theorem fusedPair_def (x : EuclideanSpace ℝ (Fin 2)) :
    fusedPair x = ((|x 0 - x 1| : ℝ) : EReal) := rfl
/-- `fusedPair` is proper, convex, and lower semicontinuous. -/
theorem isProperConvexLSC_fusedPair : IsProperConvexLSC fusedPair := isProperConvexLSC_abs_sub 0 1

private lemma mem_subdifferential_fusedPair_iff (z u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) fusedPair z ↔
      u 0 + u 1 = 0 ∧ |u 0| ≤ 1 ∧ (z 0 > z 1 → u 0 = 1) ∧ (z 0 < z 1 → u 0 = -1) := by
  rw [show fusedPair = fun y : EuclideanSpace ℝ (Fin 2) ↦ ((|y 0 - y 1| : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply]
  constructor
  · intro h
    have hconst (t : ℝ) : t * (u 0 + u 1) ≤ 0 := by
      have ht := h (z + WithLp.toLp 2 ![t, t])
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left] at ht
      rw [show z 0 + t - (z 1 + t) = z 0 - z 1 by ring] at ht; linarith
    have hvar (t : ℝ) : |z 0 - z 1| + t * u 0 ≤ |z 0 - z 1 + t| := by
      have ht := h (WithLp.toLp 2 ![z 0 + t, z 1])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_sub_cancel_left, sub_self, mul_zero, add_zero] at ht
      rw [show z 0 + t - z 1 = z 0 - z 1 + t by ring] at ht; linarith
    have habs : |u 0| ≤ 1 := abs_le.2
      ⟨by linarith [hvar (-1), abs_add_le (z 0 - z 1) (-1), show |(-1 : ℝ)| = 1 by norm_num],
       by linarith [hvar 1, abs_add_le (z 0 - z 1) 1, show |(1 : ℝ)| = 1 by norm_num]⟩
    refine ⟨le_antisymm (by by_contra; linarith [hconst 1])
        (by by_contra; linarith [hconst (-1)]), habs, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · have ht := hvar (-(z 0 - z 1)); rw [abs_of_pos (sub_pos.2 hgt), add_neg_cancel, abs_zero]
        at ht; linarith [(abs_le.1 habs).2, show (1 : ℝ) ≤ u 0 by nlinarith [sub_pos.2 hgt]]
    · have ht := hvar (z 1 - z 0)
      rw [abs_of_neg (sub_neg.2 hlt), show z 0 - z 1 + (z 1 - z 0) = 0 by ring, abs_zero] at ht
      linarith [(abs_le.1 habs).1, show u 0 ≤ (-1 : ℝ) by nlinarith [sub_pos.2 hlt]]
  · rintro ⟨hsum0, habs, hgt, hlt⟩ x'
    rw [eq_neg_of_add_eq_zero_right hsum0,
      show u 0 * (x' 0 - z 0) + -u 0 * (x' 1 - z 1) = ((x' 0 - x' 1) - (z 0 - z 1)) * u 0 by ring]
    rcases lt_trichotomy (z 0) (z 1) with hz | hz | hz
    · rw [hlt hz, abs_of_neg (sub_neg.2 hz)]; linarith [neg_le_abs (x' 0 - x' 1)]
    · rw [hz, sub_self, abs_zero, sub_zero, zero_add]; exact (le_abs_self _).trans <| by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans_eq (mul_one _)
    · rw [hgt hz, abs_of_pos (sub_pos.2 hz)]; linarith [le_abs_self (x' 0 - x' 1)]

private lemma scaledProx_diagonal_two_fusedPair_eq {a : Fin 2 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    scaledProx (Matrix.diagonal a) γ fusedPair x =
      if x 0 - γ / a 0 ≥ x 1 + γ / a 1 then WithLp.toLp 2 ![x 0 - γ / a 0, x 1 + γ / a 1]
      else if x 0 + γ / a 0 ≤ x 1 - γ / a 1 then WithLp.toLp 2 ![x 0 + γ / a 0, x 1 - γ / a 1]
      else WithLp.toLp 2 ![(a 0 * x 0 + a 1 * x 1) / (a 0 + a 1),
        (a 0 * x 0 + a 1 * x 1) / (a 0 + a 1)] := by
  have hreg := isProperConvexLSC_fusedPair
  symm; rw [eq_scaledProx_iff_mem_subdifferential (Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> assumption) hγ hreg.1 hreg.2.1 hreg.2.2, mem_subdifferential_fusedPair_iff]
  have hcoord (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      (γ⁻¹ • (Matrix.diagonal a).toEuclideanLin (x - z)) i = γ⁻¹ * a i * (x i - z i) := by
    simp only [PiLp.smul_apply, smul_eq_mul, diagonal_toEuclideanLin_apply, PiLp.sub_apply]; ring
  split_ifs with h1 h2 <;>
    simp only [hcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [show γ⁻¹ * a 0 * (x 0 - (x 0 - γ / a 0)) = 1 by field_simp [hγ.ne', ha0.ne']; ring,
      show γ⁻¹ * a 1 * (x 1 - (x 1 + γ / a 1)) = -1 by field_simp [hγ.ne', ha1.ne']; ring]
    exact ⟨by ring, by norm_num, fun _ ↦ rfl, fun hlt ↦ absurd hlt (not_lt.2 h1)⟩
  · rw [show γ⁻¹ * a 0 * (x 0 - (x 0 + γ / a 0)) = -1 by field_simp [hγ.ne', ha0.ne']; ring,
      show γ⁻¹ * a 1 * (x 1 - (x 1 - γ / a 1)) = 1 by field_simp [hγ.ne', ha1.ne']; ring]
    exact ⟨by ring, by norm_num, fun hgt ↦ absurd hgt (not_lt.2 h2), fun _ ↦ rfl⟩
  · have hq01 : 0 < a 0 + a 1 := add_pos ha0 ha1; have ha01 : 0 < a 0 * a 1 := mul_pos ha0 ha1
    have heq : a 0 * a 1 * (γ / a 0 + γ / a 1) = γ * (a 0 + a 1) := by
      field_simp [ha0.ne', ha1.ne']; ring
    rw [show γ⁻¹ * a 0 * (x 0 - (a 0 * x 0 + a 1 * x 1) / (a 0 + a 1)) =
        (a 0 * a 1 * (x 0 - x 1)) / (γ * (a 0 + a 1)) by field_simp [hγ.ne', hq01.ne']; ring,
      show γ⁻¹ * a 1 * (x 1 - (a 0 * x 0 + a 1 * x 1) / (a 0 + a 1)) =
        -(a 0 * a 1 * (x 0 - x 1)) / (γ * (a 0 + a 1)) by field_simp [hγ.ne', hq01.ne']; ring]
    refine ⟨by ring, ?_, fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    rw [abs_div, abs_of_pos (mul_pos hγ hq01)]
    exact (div_le_one (mul_pos hγ hq01)).2 <| abs_le.2
      ⟨by nlinarith [mul_lt_mul_of_pos_left (by linarith [not_le.1 h2] :
            -(γ / a 0 + γ / a 1) < x 0 - x 1) ha01],
       by nlinarith [mul_lt_mul_of_pos_left (by linarith [not_le.1 h1] :
            x 0 - x 1 < γ / a 0 + γ / a 1) ha01]⟩

/-- **Repaired 2D Fused Lasso scaled proximal operator under `D⁻¹` (`index.tex:2045–2051`).**
For `D = Matrix.diagonal q` with `0 < q 0`, `0 < q 1`, and `0 < γ`, threshold offsets are `γ * q i`
and the consensus value is `(q 1 * x 0 + q 0 * x 1) / (q 0 + q 1)`. -/
theorem scaledProx_fusedPair_eq {q : Fin 2 → ℝ} (hq0 : 0 < q 0) (hq1 : 0 < q 1) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    scaledProx (Matrix.diagonal q)⁻¹ γ fusedPair x =
      if x 0 - γ * q 0 ≥ x 1 + γ * q 1 then WithLp.toLp 2 ![x 0 - γ * q 0, x 1 + γ * q 1]
      else if x 0 + γ * q 0 ≤ x 1 - γ * q 1 then WithLp.toLp 2 ![x 0 + γ * q 0, x 1 - γ * q 1]
      else WithLp.toLp 2 ![(q 1 * x 0 + q 0 * x 1) / (q 0 + q 1),
        (q 1 * x 0 + q 0 * x 1) / (q 0 + q 1)] := by
  rw [diagonal_pos_inv (fun i : Fin 2 ↦ by fin_cases i <;> assumption),
    scaledProx_diagonal_two_fusedPair_eq (inv_pos.2 hq0) (inv_pos.2 hq1) hγ x]
  simp only [div_inv_eq_mul]
  split_ifs <;> [rfl; rfl; (ext i; fin_cases i <;> (dsimp; field_simp [hq0.ne', hq1.ne']; ring))]

/-- **2D Fused Lasso scaled proximal operator under `D = Matrix.diagonal q` (`prox^D_{γ g}`).**
Matches the `γ / q_i` outputs and `(q 0 * x 0 + q 1 * x 1) / (q 0 + q 1)` consensus value of
`index.tex:2046–2050` with the symmetric `γ / q_i` branch guards. -/
theorem scaledProx_diag_fusedPair_eq {q : Fin 2 → ℝ} (hq0 : 0 < q 0) (hq1 : 0 < q 1) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    scaledProx (Matrix.diagonal q) γ fusedPair x =
      if x 0 - γ / q 0 ≥ x 1 + γ / q 1 then WithLp.toLp 2 ![x 0 - γ / q 0, x 1 + γ / q 1]
      else if x 0 + γ / q 0 ≤ x 1 - γ / q 1 then WithLp.toLp 2 ![x 0 + γ / q 0, x 1 - γ / q 1]
      else WithLp.toLp 2 ![(q 0 * x 0 + q 1 * x 1) / (q 0 + q 1),
        (q 0 * x 0 + q 1 * x 1) / (q 0 + q 1)] :=
  scaledProx_diagonal_two_fusedPair_eq hq0 hq1 hγ x

/-- **Counterexample to the printed 2D Fused Lasso formula in `index.tex:2047–2050`.**
With `q = ![1, 2]`, `D = Matrix.diagonal q`, `γ = 1`, and `x = ![3, 1]`, the printed formula
returns `(5/3, 5/3)`, differing from both `scaledProx D⁻¹ 1 fusedPair x = (7/3, 7/3)` and
`scaledProx D 1 fusedPair x = (2, 3/2)`. -/
theorem exists_counterexample_fusedPair_thresh :
    let q : Fin 2 → ℝ := ![1, 2]
    let γ : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    let printedProx : EuclideanSpace ℝ (Fin 2) :=
      if x 0 - γ / q 0 ≥ x 1 + γ * q 1 then WithLp.toLp 2 ![x 0 - γ / q 0, x 1 + γ * q 1]
      else if x 0 + γ / q 0 ≤ x 1 - γ * q 1 then WithLp.toLp 2 ![x 0 + γ / q 0, x 1 - γ * q 1]
      else WithLp.toLp 2
        ![(q 0 * x 0 + q 1 * x 1) / (q 0 + q 1), (q 0 * x 0 + q 1 * x 1) / (q 0 + q 1)]
    0 < q 0 ∧ 0 < q 1 ∧ 0 < γ ∧
      printedProx ≠ scaledProx (Matrix.diagonal q)⁻¹ γ fusedPair x ∧
      printedProx ≠ scaledProx (Matrix.diagonal q) γ fusedPair x := by
  intro q γ x printedProx
  have ⟨hq0, hq1, hγ⟩ : 0 < q 0 ∧ 0 < q 1 ∧ 0 < γ := by norm_num [q, γ]
  have hprinted : printedProx = WithLp.toLp 2 ![5 / 3, 5 / 3] := by
    simp only [printedProx, q, γ, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    split_ifs with h1 h2 <;> [norm_num at h1; norm_num at h2; (ext i; fin_cases i <;> norm_num)]
  have hprox_inv :
      scaledProx (Matrix.diagonal q)⁻¹ γ fusedPair x = WithLp.toLp 2 ![7 / 3, 7 / 3] := by
    rw [scaledProx_fusedPair_eq hq0 hq1 hγ x]; simp only [q, γ, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    split_ifs with h1 h2 <;> [norm_num at h1; norm_num at h2; (ext i; fin_cases i <;> norm_num)]
  have hprox_D : scaledProx (Matrix.diagonal q) γ fusedPair x = WithLp.toLp 2 ![2, 3 / 2] := by
    rw [scaledProx_diag_fusedPair_eq hq0 hq1 hγ x]; simp only [q, γ, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    split_ifs with h1 h2 <;> [(ext i; fin_cases i <;> norm_num); norm_num at h1; norm_num at h1]
  refine ⟨hq0, hq1, hγ, fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
    [rw [hprinted, hprox_inv] at heq; rw [hprinted, hprox_D] at heq] <;>
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq <;> norm_num at h0

/-- **Counterexample to the swapped Fused Lasso bounds in `index.tex:2039`.**
At `p = 2` and `x = (1, 0)`, `fusedLassoPenalty x = 1`, whereas the printed even-pair limit
`r' = (p - 1) / 2 = 0` sums `0` terms (gives `0`), and the odd-pair limit `s' = p / 2 = 1`
requires an out-of-bounds second index `2 * 0 + 2 = 2 ≥ 2`. The true limits `p / 2 = 1` and
`(p - 1) / 2 = 0` make `fusedLassoPenalty_eq_add x` hold. -/
theorem exists_counterexample_fusedLasso_bounds :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let printedEvenSum : ℝ :=
      ∑ k : Fin ((2 - 1) / 2), |x ⟨2 * k.1, by omega⟩ - x ⟨2 * k.1 + 1, by omega⟩|
    ¬ (2 * 0 + 2 < 2) ∧ printedEvenSum ≠ fusedLassoPenalty x ∧
      fusedLassoPenalty x = fusedEvenPenalty x + fusedOddPenalty x := by
  intro x printedEvenSum
  have h1 : ¬ (2 * 0 + 2 < 2) := by decide
  have hfl : fusedLassoPenalty x = 1 := by
    rw [fusedLassoPenalty_def]; dsimp only [x]; simp
  have hne : printedEvenSum ≠ fusedLassoPenalty x := by
    have hpe : printedEvenSum = 0 := by simp [printedEvenSum]
    rw [hpe, hfl]; norm_num
  exact ⟨h1, hne, fusedLassoPenalty_eq_add x⟩
end FusedLasso

/-! ### Section 2.2 & Appendix E: Product-Space `(OPT-k)` Reformulation -/

section ProductSpace
/-- `j`-th slice `X_j ∈ ℝ^ι` of a product-space vector `X ∈ ℝ^(Fin k × ι)`. -/
def prodSlice {k : ℕ} {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) (j : Fin k) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 (fun c ↦ X (j, c))
/-- Defining formula for `prodSlice`. -/
theorem prodSlice_def {k : ℕ} {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) (j : Fin k) :
    prodSlice X j = WithLp.toLp 2 (fun c ↦ X (j, c)) := rfl
/-- Coordinatewise evaluation of `prodSlice`. -/
@[simp, grind =] theorem prodSlice_apply {k : ℕ} {ι : Type*}
    (X : EuclideanSpace ℝ (Fin k × ι)) (j : Fin k) (c : ι) : prodSlice X j c = X (j, c) := rfl
private lemma prodSlice_add {k : ℕ} {ι : Type*} (X Y : EuclideanSpace ℝ (Fin k × ι))
    (j : Fin k) : prodSlice (X + Y) j = prodSlice X j + prodSlice Y j := by ext c; rfl
private lemma prodSlice_sub {k : ℕ} {ι : Type*} (X Y : EuclideanSpace ℝ (Fin k × ι))
    (j : Fin k) : prodSlice (X - Y) j = prodSlice X j - prodSlice Y j := by ext c; rfl
private lemma prodSlice_smul {k : ℕ} {ι : Type*} (a : ℝ) (X : EuclideanSpace ℝ (Fin k × ι))
    (j : Fin k) : prodSlice (a • X) j = a • prodSlice X j := by ext c; rfl
/-- Arithmetic average `X̄ = k⁻¹ • ∑ j, X_j` across the `k` copies in `Fin k × ι`. -/
def prodAvg (k : ℕ) {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) : EuclideanSpace ℝ ι :=
  (k : ℝ)⁻¹ • ∑ j : Fin k, prodSlice X j
/-- Defining formula for `prodAvg`. -/
theorem prodAvg_def (k : ℕ) {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) :
    prodAvg k X = (k : ℝ)⁻¹ • ∑ j : Fin k, prodSlice X j := rfl
/-- Constant replication `x ↦ (x, …, x)` embedding `ℝ^ι` into `ℝ^(Fin k × ι)`. -/
def prodConst {k : ℕ} {ι : Type*} (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin k × ι) :=
  WithLp.toLp 2 (fun p ↦ x p.2)
/-- Defining formula for `prodConst`. -/
theorem prodConst_def {k : ℕ} {ι : Type*} (x : EuclideanSpace ℝ ι) :
    prodConst (k := k) x = WithLp.toLp 2 (fun p ↦ x p.2) := rfl
/-- Coordinatewise evaluation of `prodConst`. -/
@[simp, grind =] theorem prodConst_apply {k : ℕ} {ι : Type*} (x : EuclideanSpace ℝ ι)
    (p : Fin k × ι) : prodConst (k := k) x p = x p.2 := rfl
/-- Every slice of `prodConst x` equals `x`. -/
@[simp, grind =] theorem prodSlice_prodConst {k : ℕ} {ι : Type*} (x : EuclideanSpace ℝ ι)
    (j : Fin k) : prodSlice (prodConst (k := k) x) j = x := by ext c; rfl
/-- For `0 < k`, `prodAvg k (prodConst x) = x`. -/
theorem prodAvg_prodConst {k : ℕ} (hk : 0 < k) {ι : Type*} (x : EuclideanSpace ℝ ι) :
    prodAvg k (prodConst (k := k) x) = x := by
  rw [prodAvg_def]; simp only [prodSlice_prodConst, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne' : (k : ℝ) ≠ 0), one_smul]

/-- Extended-real indicator `ι{X_1 = ⋯ = X_k}` of the consensus subspace. -/
def consensusIndicator {k : ℕ} {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) : EReal :=
  @ite EReal (∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂) (Classical.propDecidable _)
    (0 : EReal) ⊤
/-- Defining formula for `consensusIndicator`. -/
theorem consensusIndicator_def {k : ℕ} {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) :
    consensusIndicator X = @ite EReal (∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂)
      (Classical.propDecidable _) (0 : EReal) ⊤ := rfl
/-- `consensusIndicator X = 0` iff all slices of `X` coincide. -/
@[simp, grind =] theorem consensusIndicator_eq_zero_iff {k : ℕ} {ι : Type*}
    {X : EuclideanSpace ℝ (Fin k × ι)} :
    consensusIndicator X = 0 ↔ ∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂ := by
  rw [consensusIndicator_def]
  split_ifs with h <;> [exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩; exact iff_of_false (by simp) h]
/-- `consensusIndicator X = ⊤` iff two slices of `X` differ. -/
@[simp, grind =] theorem consensusIndicator_eq_top_iff {k : ℕ} {ι : Type*}
    {X : EuclideanSpace ℝ (Fin k × ι)} :
    consensusIndicator X = ⊤ ↔ ¬ ∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂ := by
  rw [consensusIndicator_def]
  split_ifs with h <;> [exact iff_of_false (by simp) (not_not.2 h); exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩]
/-- `consensusIndicator` never takes the value `⊥`. -/
theorem consensusIndicator_ne_bot {k : ℕ} {ι : Type*} (X : EuclideanSpace ℝ (Fin k × ι)) :
    consensusIndicator X ≠ ⊥ := by rw [consensusIndicator_def]; split_ifs <;> simp
/-- `consensusIndicator` vanishes on `prodConst x`. -/
@[simp, grind =] theorem consensusIndicator_prodConst {k : ℕ} {ι : Type*}
    (x : EuclideanSpace ℝ ι) : consensusIndicator (prodConst (k := k) x) = 0 := by simp
/-- For `0 < k`, `consensusIndicator X = 0` iff `X = prodConst (prodAvg k X)`. -/
theorem consensusIndicator_eq_zero_iff_eq_prodConst {k : ℕ} (hk : 0 < k) {ι : Type*}
    {X : EuclideanSpace ℝ (Fin k × ι)} :
    consensusIndicator X = 0 ↔ X = prodConst (prodAvg k X) := by
  rw [consensusIndicator_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h j₁ j₂ ↦ by rw [h]; simp⟩
  rw [show X = prodConst (k := k) (prodSlice X ⟨0, hk⟩) by
    ext ⟨j, c⟩; exact congrArg (· c) (h j ⟨0, hk⟩), prodAvg_prodConst hk]

private lemma consensusIndicator_eq_ite {k : ℕ} {ι : Type*} [DecidablePred
    (fun X : EuclideanSpace ℝ (Fin k × ι) ↦ ∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂)] :
    (consensusIndicator (k := k) (ι := ι)) = fun X ↦
      if X ∈ {X : EuclideanSpace ℝ (Fin k × ι) | ∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂}
      then ((0 : ℝ) : EReal) else ⊤ := by
  ext X; simp only [consensusIndicator_def, mem_ofPred_eq]; split_ifs <;> rfl

/-- `consensusIndicator` is proper, convex, and lower semicontinuous. -/
theorem isProperConvexLSC_consensusIndicator {k : ℕ} {ι : Type*} :
    IsProperConvexLSC (consensusIndicator (k := k) (ι := ι)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin k × ι)) :=
    {X | ∀ j₁ j₂ : Fin k, prodSlice X j₁ = prodSlice X j₂}
  have hS_conv : Convex ℝ S := fun X hX Y hY a b _ _ _ j₁ j₂ ↦ by
    rw [prodSlice_add, prodSlice_smul, prodSlice_smul, hX j₁ j₂, hY j₁ j₂,
      ← prodSlice_smul, ← prodSlice_smul, ← prodSlice_add]
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ j₁, ⋂ j₂, ⋂ c, {X : EuclideanSpace ℝ (Fin k × ι) | X (j₁, c) = X (j₂, c)} by
      ext X; simp only [S, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j₁ j₂ c ↦ congrArg (· c) (h j₁ j₂), fun h j₁ j₂ ↦ by ext c; exact h j₁ j₂ c⟩]
    exact isClosed_iInter fun j₁ ↦ isClosed_iInter fun j₂ ↦ isClosed_iInter fun c ↦
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin k × ι ↦ ℝ) (j₁, c))
        (PiLp.continuous_apply 2 (fun _ : Fin k × ι ↦ ℝ) (j₂, c))
  rw [consensusIndicator_eq_ite]
  refine ⟨TauCeti.isProper_ite ⟨0, fun _ _ ↦ rfl⟩ (fun _ ↦ 0),
    by simpa [S] using TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_const (0 : ℝ) hS_conv),
    lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_⟩
  by_cases ha : a = ⊤
  · subst ha; rw [show (fun X ↦ if X ∈ S then ((0 : ℝ) : EReal) else ⊤) ⁻¹' Iic ⊤ = univ by
      ext _; simp]; exact isClosed_univ
  · by_cases ha0 : (0 : EReal) ≤ a
    · rw [show (fun X ↦ if X ∈ S then ((0 : ℝ) : EReal) else ⊤) ⁻¹' Iic a = S by
        ext w; by_cases hw : w ∈ S <;> simp [hw, ha0, ha]]; exact hS_closed
    · rw [show (fun X ↦ if X ∈ S then ((0 : ℝ) : EReal) else ⊤) ⁻¹' Iic a = ∅ by
        ext w; by_cases hw : w ∈ S <;> simp [hw, ha0, ha]]; exact isClosed_empty

/-- Decoupled product-space regularizer `g(X) = ∑ j : Fin k, g j (prodSlice X j)`. -/
def prodSumPenalty {k : ℕ} {ι : Type*} (g : Fin k → EuclideanSpace ℝ ι → EReal)
    (X : EuclideanSpace ℝ (Fin k × ι)) : EReal := ∑ j : Fin k, g j (prodSlice X j)
/-- Defining formula for `prodSumPenalty`. -/
theorem prodSumPenalty_def {k : ℕ} {ι : Type*} (g : Fin k → EuclideanSpace ℝ ι → EReal)
    (X : EuclideanSpace ℝ (Fin k × ι)) :
    prodSumPenalty g X = ∑ j : Fin k, g j (prodSlice X j) := rfl

private lemma isProperConvexLSC_comp_prodSlice {k : ℕ} {ι : Type*}
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProperConvexLSC φ) (j : Fin k) :
    IsProperConvexLSC (fun X : EuclideanSpace ℝ (Fin k × ι) ↦ φ (prodSlice X j)) := by
  obtain ⟨x₀, hx₀⟩ := hφ.1.exists_ne_top
  exact ⟨TauCeti.isProper_iff.2 ⟨fun X ↦ hφ.1.ne_bot _, ⟨prodConst x₀, by simpa⟩⟩,
    hφ.2.1.linear_preimage
      ({ toFun := fun p ↦ (prodSlice p.1 j, p.2)
         map_add' := fun p q ↦ Prod.ext (prodSlice_add p.1 q.1 j) rfl
         map_smul' := fun a p ↦ Prod.ext (prodSlice_smul a p.1 j) rfl } :
        EuclideanSpace ℝ (Fin k × ι) × ℝ →ₗ[ℝ] EuclideanSpace ℝ ι × ℝ),
    hφ.2.2.comp ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_pi fun c ↦ PiLp.continuous_apply 2 (fun _ : Fin k × ι ↦ ℝ) (j, c)))⟩

private lemma isProperConvexLSC_add_of_exists {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] {f₁ f₂ : E → EReal} (hbot₁ : ∀ x, f₁ x ≠ ⊥)
    (hbot₂ : ∀ x, f₂ x ≠ ⊥) (hc₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ p.2})
    (hc₂ : Convex ℝ {p : E × ℝ | f₂ p.1 ≤ p.2}) (hl₁ : LowerSemicontinuous f₁)
    (hl₂ : LowerSemicontinuous f₂) (hex : ∃ x, f₁ x ≠ ⊤ ∧ f₂ x ≠ ⊤) :
    TauCeti.IsProper (fun x ↦ f₁ x + f₂ x) ∧ Convex ℝ {p : E × ℝ | f₁ p.1 + f₂ p.1 ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ f₁ x + f₂ x) := by
  refine ⟨TauCeti.isProper_iff.2 ⟨fun x h ↦ (EReal.add_eq_bot_iff.1 h).elim (hbot₁ x) (hbot₂ x),
      let ⟨x, h₁, h₂⟩ := hex; ⟨x, EReal.add_ne_top h₁ h₂⟩⟩, fun p hp q hq a b ha hb hab ↦ ?_,
    hl₁.add' hl₂ fun x ↦ EReal.continuousAt_add (.inr (hbot₂ x)) (.inl (hbot₁ x))⟩
  have htop {u : E} {r : ℝ} (h : f₁ u + f₂ u ≤ (r : EReal)) : f₁ u ≠ ⊤ ∧ f₂ u ≠ ⊤ :=
    ⟨fun h1 ↦ by simp [h1, EReal.top_add_of_ne_bot (hbot₂ u)] at h,
     fun h2 ↦ by simp [h2, EReal.add_top_of_ne_bot (hbot₁ u)] at h⟩
  have hr {v : E} {r : ℝ} (hv₁ : f₁ v ≠ ⊤) (hv₂ : f₂ v ≠ ⊤) (hv : f₁ v + f₂ v ≤ (r : EReal)) :
      (f₁ v).toReal + (f₂ v).toReal ≤ r := by
    simpa only [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hv₁ (hbot₁ v),
      EReal.coe_toReal hv₂ (hbot₂ v)] using hv
  obtain ⟨hp₁, hp₂⟩ := htop hp; obtain ⟨hq₁, hq₂⟩ := htop hq
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul]
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hc₁ hp₁ hq₁ ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hc₂ hp₂ hq₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith [hr hp₁ hp₂ hp, hr hq₁ hq₂ hq]

/-- `prodSumPenalty g` is block-separable along `Prod.fst` (`index.tex:429`). -/
theorem isBlockSeparableEReal_prodSumPenalty {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Fin k → EuclideanSpace ℝ ι → EReal} (hg : ∀ j, IsProperConvexLSC (g j)) :
    IsBlockSeparableEReal (Prod.fst : Fin k × ι → Fin k) (prodSumPenalty g) :=
  ⟨fun j X ↦ g j (prodSlice X j), fun j ↦ isProperConvexLSC_comp_prodSlice (hg j) j,
    fun j X ↦ by dsimp only; congr 1; ext c; simp [blockProj_toEuclideanLin_apply],
    fun X ↦ prodSumPenalty_def g X⟩

/-- `prodSumPenalty g` is proper, convex, and lower semicontinuous when each `g j` is. -/
theorem isProperConvexLSC_prodSumPenalty {k : ℕ} {ι : Type*}
    {g : Fin k → EuclideanSpace ℝ ι → EReal} (hg : ∀ j, IsProperConvexLSC (g j)) :
    IsProperConvexLSC (prodSumPenalty g) := by
  choose x₀ hx₀ using fun j ↦ (hg j).1.exists_ne_top
  let X₀ : EuclideanSpace ℝ (Fin k × ι) := WithLp.toLp 2 (fun p ↦ x₀ p.1 p.2)
  have hX₀ (j : Fin k) : g j (prodSlice X₀ j) ≠ ⊤ := by convert hx₀ j; ext c; rfl
  have hind (s : Finset (Fin k)) :
      IsProperConvexLSC (fun X : EuclideanSpace ℝ (Fin k × ι) ↦ ∑ j ∈ s, g j (prodSlice X j)) ∧
        (∑ j ∈ s, g j (prodSlice X₀ j) ≠ ⊤) := by
    classical induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using isProperConvexLSC_const_zero (ι := Fin k × ι), by simp⟩
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have hgj := isProperConvexLSC_comp_prodSlice (hg j) j
      exact ⟨isProperConvexLSC_add_of_exists hgj.1.ne_bot ih.1.1.ne_bot hgj.2.1 ih.1.2.1
        hgj.2.2 ih.1.2.2 ⟨X₀, hX₀ j, ih.2⟩, EReal.add_ne_top (hX₀ j) ih.2⟩
  exact (hind Finset.univ).1
end ProductSpace

section OPTK
private lemma prodObj_ne_bot {k : ℕ} {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (g : Fin k → EuclideanSpace ℝ ι → EReal) (hbot : ∀ j w, g j w ≠ ⊥)
    (X : EuclideanSpace ℝ (Fin k × ι)) : ((f (prodAvg k X) : EReal) + prodSumPenalty g X) ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, Finset.sum_induction _ (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) EReal.zero_ne_bot fun j _ ↦ hbot j _⟩

/-- **`(OPT-k)` equivalence (`index.tex:417–428, 2085–2091`).** For `0 < k` and `g_j ≠ ⊥`,
`x` minimizes `f(x) + ∑ j, g_j(x)` iff `prodConst x` minimizes `primalObj` on `ℝ^(Fin k × ι)`. -/
theorem mem_primalSolSet_optK_iff {k : ℕ} (hk : 0 < k) {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (g : Fin k → EuclideanSpace ℝ ι → EReal) (hbot : ∀ j w, g j w ≠ ⊥)
    (x : EuclideanSpace ℝ ι) :
    x ∈ {w | IsMinOn (fun y ↦ (f y : EReal) + ∑ j : Fin k, g j y) Set.univ w} ↔
      prodConst (k := k) x ∈ primalSolSet (fun X ↦ f (prodAvg k X))
        (prodSumPenalty g) consensusIndicator := by
  have hval (w : EuclideanSpace ℝ ι) :
      primalObj (fun X ↦ f (prodAvg k X)) (prodSumPenalty g) consensusIndicator
        (prodConst (k := k) w) = (f w : EReal) + ∑ j : Fin k, g j w := by
    simp [primalObj_def, prodAvg_prodConst hk, prodSumPenalty_def]
  rw [mem_primalSolSet_iff, mem_ofPred_eq, isMinOn_univ_iff, isMinOn_univ_iff, hval]
  refine ⟨fun hx X ↦ ?_, fun hX w ↦ by simpa only [hval] using hX (prodConst (k := k) w)⟩
  by_cases hc : consensusIndicator X = ⊤
  · rw [primalObj_def, hc, EReal.add_top_of_ne_bot (prodObj_ne_bot f g hbot X)]; exact le_top
  · rw [consensusIndicator_eq_top_iff, not_not] at hc
    rw [(consensusIndicator_eq_zero_iff_eq_prodConst hk).1
      (consensusIndicator_eq_zero_iff.2 hc), hval]; exact hx (prodAvg k X)

/-- **Inverse `(OPT-k)` equivalence:** under feasibility `∃ w, ∀ j, g j w ≠ ⊤`, any minimizer `X`
of the product objective satisfies `X = prodConst (prodAvg k X)` and `prodAvg k X` minimizes
`(OPT-k)`. -/
theorem optK_minimizer_eq_prodConst {k : ℕ} (hk : 0 < k) {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (g : Fin k → EuclideanSpace ℝ ι → EReal) (hbot : ∀ j w, g j w ≠ ⊥)
    (hfeas : ∃ w, ∀ j, g j w ≠ ⊤) {X : EuclideanSpace ℝ (Fin k × ι)}
    (hX : X ∈ primalSolSet (fun X ↦ f (prodAvg k X)) (prodSumPenalty g) consensusIndicator) :
    X = prodConst (prodAvg k X) ∧
      prodAvg k X ∈ {w | IsMinOn (fun y ↦ (f y : EReal) + ∑ j : Fin k, g j y) Set.univ w} := by
  obtain ⟨w₀, hw₀⟩ := hfeas
  have hw₀_top : primalObj (fun X ↦ f (prodAvg k X)) (prodSumPenalty g) consensusIndicator
      (prodConst (k := k) w₀) ≠ ⊤ := by
    simp only [primalObj_def, prodAvg_prodConst hk, prodSumPenalty_def, prodSlice_prodConst,
      consensusIndicator_prodConst, add_zero]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (Finset.sum_induction _ (· ≠ ⊤)
      (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top fun j _ ↦ hw₀ j)
  have hc_ne_top : consensusIndicator X ≠ ⊤ := fun htop ↦ hw₀_top <| top_le_iff.1 <|
    (show primalObj (fun X ↦ f (prodAvg k X)) (prodSumPenalty g) consensusIndicator X = ⊤ by
      rw [primalObj_def, htop, EReal.add_top_of_ne_bot (prodObj_ne_bot f g hbot X)]) ▸
      isMinOn_univ_iff.1 (mem_primalSolSet_iff.1 hX) (prodConst (k := k) w₀)
  have hXc : X = prodConst (prodAvg k X) := (consensusIndicator_eq_zero_iff_eq_prodConst hk).1
    (consensusIndicator_eq_zero_iff.2 (not_not.1 (consensusIndicator_eq_top_iff.not.1 hc_ne_top)))
  exact ⟨hXc, (mem_primalSolSet_optK_iff hk f g hbot (prodAvg k X)).2 (hXc ▸ hX)⟩
end OPTK

section ProjectionKTerms
/-- **Lemma 15 (`index.tex:431, 2093–2115`).**
For `0 < k`, diagonal `D = Matrix.diagonal d` (`∀ p, 0 < d p`), `a p = (d p)⁻¹`, and `γ > 0`,
`scaledProx D⁻¹ γ consensusIndicator X = prodConst z` where
`z c = (∑ j, a (j, c) * X (j, c)) / (∑ j, a (j, c))`. -/
theorem scaledProx_consensusIndicator_eq {k : ℕ} (hk : 0 < k) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : Fin k × ι → ℝ} (hd : ∀ p, 0 < d p) {γ : ℝ} (hγ : 0 < γ)
    (X : EuclideanSpace ℝ (Fin k × ι)) :
    let a : Fin k × ι → ℝ := fun p ↦ (d p)⁻¹
    scaledProx (Matrix.diagonal d)⁻¹ γ consensusIndicator X =
      prodConst (k := k) (WithLp.toLp 2 (fun c ↦
        (∑ j : Fin k, a (j, c) * X (j, c)) / (∑ j : Fin k, a (j, c)))) := by
  classical
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun c ↦
    (∑ j : Fin k, (d (j, c))⁻¹ * X (j, c)) / (∑ j : Fin k, (d (j, c))⁻¹))
  change scaledProx (Matrix.diagonal d)⁻¹ γ consensusIndicator X = prodConst (k := k) z
  have hreg := isProperConvexLSC_consensusIndicator (k := k) (ι := ι)
  symm; rw [diagonal_pos_inv hd, eq_scaledProx_iff_mem_subdifferential
    (Matrix.PosDef.diagonal fun p ↦ inv_pos.2 (hd p)) hγ hreg.1 hreg.2.1 hreg.2.2,
    consensusIndicator_eq_ite, TauCeti.mem_subdifferential_ite_iff (innerₗ _)
      (fun j₁ j₂ ↦ by simp : prodConst (k := k) z ∈ _)]
  intro W hW
  rw [zero_add, innerₗ_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type_right,
    Finset.sum_congr rfl fun c _ ↦ ?_, Finset.sum_const_zero]
  have hWc (j : Fin k) : W (j, c) = W (⟨0, hk⟩, c) :=
    congrArg (fun v : EuclideanSpace ℝ ι ↦ v c) (hW j ⟨0, hk⟩)
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, prodConst_apply, PiLp.smul_apply,
    smul_eq_mul, diagonal_toEuclideanLin_apply]
  have hz_sum : ∑ j : Fin k, (d (j, c))⁻¹ * (X (j, c) - z c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show z c = (∑ j : Fin k, (d (j, c))⁻¹ * X (j, c)) / ∑ j : Fin k, (d (j, c))⁻¹ from rfl,
      mul_div_cancel₀ _ (Finset.sum_pos (fun j _ ↦ inv_pos.2 (hd (j, c)))
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne', sub_self]
  rw [show ∑ j : Fin k, (γ⁻¹ * ((d (j, c))⁻¹ * (X (j, c) - z c))) * (W (j, c) - z c) =
      γ⁻¹ * (W (⟨0, hk⟩, c) - z c) * ∑ j : Fin k, (d (j, c))⁻¹ * (X (j, c) - z c) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hWc j]; ring,
    hz_sum, mul_zero]
end ProjectionKTerms

/-! ### Appendix E: Algorithm 3 Product-Space Sparse VR-TOS Correspondence -/

section Alg3Correspondence
/-- Lifted block map `(j, c) ↦ ⟨j, blockOf j c⟩` on `Fin k × ι`. -/
def prodBlockOf {k : ℕ} {ι : Type*} {β : Fin k → Type*} (blockOf : (j : Fin k) → ι → β j)
    (p : Fin k × ι) : Σ j : Fin k, β j := ⟨p.1, blockOf p.1 p.2⟩
/-- Defining formula for `prodBlockOf`. -/
theorem prodBlockOf_def {k : ℕ} {ι : Type*} {β : Fin k → Type*}
    (blockOf : (j : Fin k) → ι → β j) (p : Fin k × ι) :
    prodBlockOf blockOf p = ⟨p.1, blockOf p.1 p.2⟩ := rfl
/-- Lifted extended support `T_i = Σ j, T_{j, i}` on `Fin k × ι`. -/
def prodBlockCover {k n : ℕ} {β : Fin k → Type*}
    (T : (j : Fin k) → Fin n → Finset (β j)) (i : Fin n) : Finset (Σ j : Fin k, β j) :=
  Finset.univ.sigma (fun j ↦ T j i)
/-- Defining formula for `prodBlockCover`. -/
theorem prodBlockCover_def {k n : ℕ} {β : Fin k → Type*}
    (T : (j : Fin k) → Fin n → Finset (β j)) (i : Fin n) :
    prodBlockCover T i = Finset.univ.sigma (fun j ↦ T j i) := rfl
/-- Lifted smooth component `X ↦ φ (prodAvg k X)`. -/
def prodSmoothComp (k : ℕ) {ι : Type*} (φ : EuclideanSpace ℝ ι → ℝ)
    (X : EuclideanSpace ℝ (Fin k × ι)) : ℝ := φ (prodAvg k X)
/-- Defining formula for `prodSmoothComp`. -/
theorem prodSmoothComp_def (k : ℕ) {ι : Type*} (φ : EuclideanSpace ℝ ι → ℝ)
    (X : EuclideanSpace ℝ (Fin k × ι)) : prodSmoothComp k φ X = φ (prodAvg k X) := rfl
/-- Lifted smooth gradient `X ↦ k⁻¹ • prodConst (dφ (prodAvg k X))`. -/
def prodSmoothGrad (k : ℕ) {ι : Type*} (dφ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (X : EuclideanSpace ℝ (Fin k × ι)) : EuclideanSpace ℝ (Fin k × ι) :=
  (k : ℝ)⁻¹ • prodConst (dφ (prodAvg k X))
/-- Defining formula for `prodSmoothGrad`. -/
theorem prodSmoothGrad_def (k : ℕ) {ι : Type*}
    (dφ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ (Fin k × ι)) :
    prodSmoothGrad k dφ X = (k : ℝ)⁻¹ • prodConst (dφ (prodAvg k X)) := rfl

private noncomputable def prodAvgLM (k : ℕ) (ι : Type*) :
    EuclideanSpace ℝ (Fin k × ι) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun := prodAvg k
  map_add' X Y := by simp only [prodAvg_def, prodSlice_add, Finset.sum_add_distrib, smul_add]
  map_smul' a X := by
    simp only [prodAvg_def, prodSlice_smul, ← Finset.smul_sum, RingHom.id_apply]; rw [smul_comm]

private lemma inner_prodAvg_eq {k : ℕ} {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) (V : EuclideanSpace ℝ (Fin k × ι)) :
    ⟪w, prodAvg k V⟫_ℝ = ⟪(k : ℝ)⁻¹ • prodConst w, V⟫_ℝ := by
  simp only [prodAvg_def, real_inner_smul_right, real_inner_smul_left, inner_sum]
  congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, prodSlice_apply,
    prodConst_apply, Fintype.sum_prod_type]

/-- Fréchet differentiability of `prodSmoothComp k φ` with gradient `prodSmoothGrad k dφ`. -/
theorem hasFDerivAt_prodSmoothComp {k : ℕ} {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {dφ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {X : EuclideanSpace ℝ (Fin k × ι)}
    (hφ : HasFDerivAt φ (innerSL ℝ (dφ (prodAvg k X))) (prodAvg k X)) :
    HasFDerivAt (prodSmoothComp k φ) (innerSL ℝ (prodSmoothGrad k dφ X)) X := by
  refine (hφ.comp X (prodAvgLM k ι).toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_; ext V
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, prodSmoothGrad_def,
    LinearMap.coe_toContinuousLinearMap', prodAvgLM, LinearMap.coe_mk]
  exact inner_prodAvg_eq (dφ (prodAvg k X)) V

/-- For `0 < k`, `(L / k)`-smoothness of `prodSmoothComp k φ` when `φ` is `L`-smooth. -/
theorem hasLipschitzGrad_prodSmoothComp {k : ℕ} (hk : 0 < k) {ι : Type*} [Fintype ι] {L : ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ} {dφ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hφ : TauCeti.HasLipschitzGrad L φ dφ) :
    TauCeti.HasLipschitzGrad (L / (k : ℝ)) (prodSmoothComp k φ) (prodSmoothGrad k dφ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨div_nonneg hφ.nonneg hk_pos.le,
    fun X ↦ hasFDerivAt_prodSmoothComp (hφ.hasFDerivAt (prodAvg k X)), fun X Y ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg hφ.nonneg hk_pos.le) (norm_nonneg _))
  have hnorm_const (w : EuclideanSpace ℝ ι) :
      ‖(k : ℝ)⁻¹ • prodConst (k := k) w‖ ^ 2 = (k : ℝ)⁻¹ * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le), mul_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    simp only [prodConst_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← EuclideanSpace.norm_sq_eq]; field_simp [hk_pos.ne']
  have hnorm_avg (V : EuclideanSpace ℝ (Fin k × ι)) : ‖prodAvg k V‖ ^ 2 ≤ (k : ℝ)⁻¹ * ‖V‖ ^ 2 := by
    have hcs (c : ι) : (∑ j : Fin k, V (j, c)) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, V (j, c) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
        (WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))) (WithLp.toLp 2 (fun j : Fin k ↦ V (j, c)))) 2
      rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        PiLp.inner_apply] at hsq; simpa using hsq
    rw [prodAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    simp only [sum_euclidean_apply, prodSlice_apply, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hcs c) (sq_nonneg _)).trans_eq
      (by rw [← Finset.mul_sum]; field_simp [hk_pos.ne'])
  rw [show prodSmoothGrad k dφ X - prodSmoothGrad k dφ Y =
      (k : ℝ)⁻¹ • prodConst (dφ (prodAvg k X) - dφ (prodAvg k Y)) by
    ext ⟨j, c⟩; simp [prodSmoothGrad_def, prodConst_apply]; ring, hnorm_const, mul_pow, div_pow]
  calc (k : ℝ)⁻¹ * ‖dφ (prodAvg k X) - dφ (prodAvg k Y)‖ ^ 2
      ≤ (k : ℝ)⁻¹ * (L * ‖prodAvg k (X - Y)‖) ^ 2 := by
        rw [show prodAvg k (X - Y) = prodAvg k X - prodAvg k Y by
          ext c; simp [prodAvg_def, sum_euclidean_apply, prodSlice_sub, Finset.sum_sub_distrib,
            smul_sub]]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hφ.lipschitz _ _) 2)
          (inv_nonneg.2 hk_pos.le)
    _ = (k : ℝ)⁻¹ * L ^ 2 * ‖prodAvg k (X - Y)‖ ^ 2 := by ring
    _ ≤ (k : ℝ)⁻¹ * L ^ 2 * ((k : ℝ)⁻¹ * ‖X - Y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm_avg (X - Y))
          (mul_nonneg (inv_nonneg.2 hk_pos.le) (sq_nonneg L))
    _ = L ^ 2 / (k : ℝ) ^ 2 * ‖X - Y‖ ^ 2 := by field_simp [hk_pos.ne']

private lemma blockInvFreq_prodBlockCover_eq {k n : ℕ} {β : Fin k → Type*}
    [∀ j, DecidableEq (β j)] (T : (j : Fin k) → Fin n → Finset (β j)) (j : Fin k) (b : β j) :
    blockInvFreq (prodBlockCover T) ⟨j, b⟩ = blockInvFreq (T j) b := by
  simp only [blockInvFreq_def, prodBlockCover_def, Finset.mem_sigma, Finset.mem_univ, true_and]

private lemma sum_ereal_le_sum_ereal {k : ℕ} {a b : Fin k → EReal} {r : Fin k → ℝ}
    (hle : ∀ j, a j + (r j : EReal) ≤ b j) :
    (∑ j : Fin k, a j) + ((∑ j : Fin k, r j : ℝ) : EReal) ≤ ∑ j : Fin k, b j := by
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add]
    exact (add_le_add (hle j) ih).trans_eq' (by ac_rfl)

private lemma prodSlice_scaledProx_prodSumPenalty {k n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : Fin k → Type*} [∀ j, DecidableEq (β j)]
    (blockOf : (j : Fin k) → ι → β j) {T : (j : Fin k) → Fin n → Finset (β j)}
    (hcov : ∀ j b, ∃ i, b ∈ T j i) {g : Fin k → EuclideanSpace ℝ ι → EReal}
    (hg : ∀ j, IsProperConvexLSC (g j)) {γ : ℝ} (hγ : 0 < γ)
    (W : EuclideanSpace ℝ (Fin k × ι)) (j : Fin k) :
    prodSlice (scaledProx (reweightMatrix (prodBlockOf blockOf) (prodBlockCover T))⁻¹ γ
      (prodSumPenalty g) W) j =
      scaledProx (reweightMatrix (blockOf j) (T j))⁻¹ γ (g j) (prodSlice W j) := by
  have hcovProd : ∀ p : Σ j : Fin k, β j, ∃ i : Fin n, p ∈ prodBlockCover T i := fun ⟨j, b⟩ ↦
    let ⟨i, hi⟩ := hcov j b; ⟨i, Finset.mem_sigma.2 ⟨Finset.mem_univ j, hi⟩⟩
  let D := reweightMatrix (prodBlockOf blockOf) (prodBlockCover T)
  let Dj (j' : Fin k) := reweightMatrix (blockOf j') (T j')
  let xSlice (j' : Fin k) := scaledProx (Dj j')⁻¹ γ (g j') (prodSlice W j')
  let X : EuclideanSpace ℝ (Fin k × ι) := WithLp.toLp 2 (fun p ↦ xSlice p.1 p.2)
  have hX_slice (j' : Fin k) : prodSlice X j' = xSlice j' := by ext c; rfl
  have hX : X = scaledProx D⁻¹ γ (prodSumPenalty g) W := by
    have hreg := isProperConvexLSC_prodSumPenalty hg
    have hsub (j' : Fin k) := smul_toEuclideanLin_sub_scaledProx_mem_subdifferential
      (posDef_reweightMatrix_inv (blockOf j') (hcov j')) hγ (hg j').1 (hg j').2.1 (hg j').2.2
      (prodSlice W j')
    rw [eq_scaledProx_iff_mem_subdifferential (posDef_reweightMatrix_inv _ hcovProd) hγ hreg.1
      hreg.2.1 hreg.2.2, TauCeti.mem_subdifferential_iff]
    refine ⟨hreg.1.ne_bot X, ?_, fun Z ↦ ?_⟩
    · rw [prodSumPenalty_def]; exact Finset.sum_induction _ (fun y : EReal ↦ y ≠ ⊤)
        (fun _ _ ↦ EReal.add_ne_top) EReal.zero_ne_top
        fun j' _ ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ _) (hsub j')
    · rw [prodSumPenalty_def, prodSumPenalty_def, innerₗ_apply_apply, PiLp.inner_apply,
        Fintype.sum_prod_type]
      have hin (j' : Fin k) : ∑ c : ι, inner ℝ ((Z - X) (j', c))
          ((γ⁻¹ • D⁻¹.toEuclideanLin (W - X)) (j', c)) = innerₗ (EuclideanSpace ℝ ι)
          (prodSlice Z j' - xSlice j')
          (γ⁻¹ • (Dj j')⁻¹.toEuclideanLin (prodSlice W j' - xSlice j')) := by
        rw [innerₗ_apply_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [D, Dj, reweightMatrix_inv _ hcovProd, reweightMatrix_inv _ (hcov j'),
          PiLp.smul_apply, smul_eq_mul, diagonal_toEuclideanLin_apply, PiLp.sub_apply,
          prodSlice_apply, prodBlockOf_def, blockInvFreq_prodBlockCover_eq]; rfl
      rw [Finset.sum_congr rfl fun j' _ ↦ hin j']
      exact sum_ereal_le_sum_ereal fun j' ↦ by
        rw [hX_slice j']; exact TauCeti.add_le_of_mem_subdifferential (innerₗ _) (hsub j') _
  rw [← hX, hX_slice]

/-- **Algorithm 3 / product-space Sparse VR-TOS correspondence (`index.tex:440–442, 2127–2161`).**
Running `vrtosSparseStep` on `EuclideanSpace ℝ (Fin k × ι)` (`0 < k`) with block cover
`prodBlockCover T`, lifted gradients `prodSmoothGrad k`, `prodSumPenalty g`, `consensusIndicator`,
and compressed memory `α i' = k⁻¹ • prodConst (α₀ i')` evaluates `dψ, dω` at `zBar`
(Lemma 15), matches slicewise gradient/proximal updates, preserves the compressed
memory form, and fixes coordinates outside `⋃ j, {c | blockOf j c ∈ T j draw.1}` in `z_{t+1}`. -/
theorem optKSparseStep_consensus_eq {k n : ℕ} (hk : 0 < k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : Fin k → Type*} [∀ j, DecidableEq (β j)]
    (blockOf : (j : Fin k) → ι → β j) {T : (j : Fin k) → Fin n → Finset (β j)}
    (hcov : ∀ j b, ∃ i, b ∈ T j i) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {g : Fin k → EuclideanSpace ℝ ι → EReal}
    (hg : ∀ j, IsProperConvexLSC (g j)) {γ : ℝ} (hγ : 0 < γ)
    (Y : EuclideanSpace ℝ (Fin k × ι)) (α₀ : Fin n → EuclideanSpace ℝ ι)
    (draw : Fin n × Finset (Fin n)) :
    let D := reweightMatrix (prodBlockOf blockOf) (prodBlockCover T)
    let Dj (j : Fin k) := reweightMatrix (blockOf j) (T j)
    let α : Fin n → EuclideanSpace ℝ (Fin k × ι) := fun i' ↦ (k : ℝ)⁻¹ • prodConst (α₀ i')
    let z := scaledProx D⁻¹ γ consensusIndicator Y
    let zBar : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun c ↦
      (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹ * Y (j, c)) /
        (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹))
    let v := vrtosGradEst (prodBlockOf blockOf) (prodBlockCover T)
      (fun i' ↦ prodSmoothGrad k (dψ i')) (prodSmoothGrad k dω) z α draw.1
    let step := vrtosSparseStep (prodBlockOf blockOf) (prodBlockCover T)
      (fun i' ↦ prodSmoothGrad k (dψ i')) (prodSmoothGrad k dω)
      (prodSumPenalty g) consensusIndicator γ (Y, α) draw
    (z = prodConst (k := k) zBar ∧ prodAvg k z = zBar) ∧
      (∀ j, prodSlice v j = (k : ℝ)⁻¹ • vrtosGradEst (blockOf j) (T j) dψ dω zBar α₀ draw.1) ∧
      (∀ j, prodSlice step.1 j = prodSlice Y j +
        (blockProj (blockOf j) (T j draw.1)).toEuclideanLin (scaledProx (Dj j)⁻¹ γ (g j)
          ((2 : ℝ) • zBar - prodSlice Y j - γ • prodSlice v j) - zBar)) ∧
      step.2 = (fun i' ↦ (k : ℝ)⁻¹ • prodConst (memUpdate dψ zBar draw.2 α₀ i')) ∧
      (scaledProx D⁻¹ γ consensusIndicator step.1 = prodConst (k := k) (WithLp.toLp 2 (fun c ↦
        (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹ * step.1 (j, c)) /
          (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹))) ∧
       ∀ (j₀ : Fin k) (c : ι), (∀ j : Fin k, blockOf j c ∉ T j draw.1) →
         scaledProx D⁻¹ γ consensusIndicator step.1 (j₀, c) = zBar c) := by
  intro D Dj α z zBar v step
  have hcovProd : ∀ p : Σ j : Fin k, β j, ∃ i : Fin n, p ∈ prodBlockCover T i := fun ⟨j, b⟩ ↦
    let ⟨i, hi⟩ := hcov j b; ⟨i, Finset.mem_sigma.2 ⟨Finset.mem_univ j, hi⟩⟩
  have hproj_cons (U : EuclideanSpace ℝ (Fin k × ι)) :
      scaledProx D⁻¹ γ consensusIndicator U = prodConst (k := k) (WithLp.toLp 2 (fun c ↦
        (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹ * U (j, c)) /
          (∑ j : Fin k, (blockInvFreq (T j) (blockOf j c))⁻¹))) := by
    rw [show D = Matrix.diagonal (fun p ↦ blockInvFreq (prodBlockCover T) (prodBlockOf blockOf p))
      from reweightMatrix_def _ _,
      scaledProx_consensusIndicator_eq hk (fun _ ↦ blockInvFreq_pos hcovProd _) hγ U]
    congr 2; ext c; simp only [prodBlockOf_def, blockInvFreq_prodBlockCover_eq]
  have hz_eq : z = prodConst (k := k) zBar := hproj_cons Y
  have hz_avg : prodAvg k z = zBar := by rw [hz_eq, prodAvg_prodConst hk]
  have hv_slice (j : Fin k) :
      prodSlice v j = (k : ℝ)⁻¹ • vrtosGradEst (blockOf j) (T j) dψ dω zBar α₀ draw.1 := by
    ext c
    simp only [v, vrtosGradEst_def, prodSlice_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, prodSmoothGrad_def, hz_avg, prodConst_apply, memAvg_def, α]
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply]
    simp only [blockProj_toEuclideanLin_apply, reweightMatrix_def, diagonal_toEuclideanLin_apply,
      prodBlockOf_def, prodBlockCover_def, Finset.mem_sigma, Finset.mem_univ, true_and,
      blockInvFreq_prodBlockCover_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sum_euclidean_apply, prodConst_apply, ← Finset.mul_sum]; split_ifs <;> ring
  have hstep1 (j : Fin k) : prodSlice step.1 j = prodSlice Y j +
      (blockProj (blockOf j) (T j draw.1)).toEuclideanLin (scaledProx (Dj j)⁻¹ γ (g j)
        ((2 : ℝ) • zBar - prodSlice Y j - γ • prodSlice v j) - zBar) := by
    have hproj_slice (U : EuclideanSpace ℝ (Fin k × ι)) :
        prodSlice ((blockProj (prodBlockOf blockOf) (prodBlockCover T draw.1)).toEuclideanLin U)
          j = (blockProj (blockOf j) (T j draw.1)).toEuclideanLin (prodSlice U j) := by
      ext c; simp [blockProj_toEuclideanLin_apply, prodBlockOf_def, prodBlockCover_def]
    dsimp only [step]; rw [vrtosSparseStep_def]; dsimp only
    rw [prodSlice_add, hproj_slice, prodSlice_sub,
      prodSlice_scaledProx_prodSumPenalty blockOf hcov hg hγ, prodSlice_sub, prodSlice_sub,
      prodSlice_smul, prodSlice_smul, show scaledProx D⁻¹ γ consensusIndicator Y = z from rfl,
      show vrtosGradEst (prodBlockOf blockOf) (prodBlockCover T)
        (fun i' ↦ prodSmoothGrad k (dψ i')) (prodSmoothGrad k dω) z α draw.1 = v from rfl,
      hz_eq, prodSlice_prodConst]
  have hstep2 : step.2 = fun i' ↦ (k : ℝ)⁻¹ • prodConst (memUpdate dψ zBar draw.2 α₀ i') := by
    have hz_avg' : prodAvg k (scaledProx (reweightMatrix (prodBlockOf blockOf)
        (prodBlockCover T))⁻¹ γ consensusIndicator Y) = zBar := hz_avg
    ext i' ⟨j, c⟩; dsimp only [step]; rw [vrtosSparseStep_def]; dsimp only
    simp only [memUpdate_def, prodSmoothGrad_def, α, hz_avg']; split_ifs <;> rfl
  refine ⟨⟨hz_eq, hz_avg⟩, hv_slice, hstep1, hstep2, hproj_cons step.1, fun j₀ c hnot ↦ ?_⟩
  rw [hproj_cons step.1, prodConst_apply, WithLp.ofLp_toLp, Finset.sum_congr rfl fun j _ ↦ by
    have hs := congrArg (fun u : EuclideanSpace ℝ ι ↦ u c) (hstep1 j)
    simp only [prodSlice_apply, PiLp.add_apply, blockProj_toEuclideanLin_apply, hnot j,
      ↓reduceIte, add_zero] at hs; rw [hs]]

/-- **Counterexample to the consensus-loop weights and limit in `index.tex:431, 2151`.**
With `k = 2` proximal terms, `n = 2` samples, `ι = Unit`, and `Y = (0, 3)`, taking
`T 0 0 = {()}, T 0 1 = ∅` (`d_0 = 2`) and `T 1 0 = T 1 1 = {()}` (`d_1 = 1`), the true consensus
projection `scaledProx D⁻¹ 1 consensusIndicator Y` equals `2`, whereas the `D`-weighted formula
`(∑ j, d_j * Y_j) / (∑ j, d_j)` equals `1`. Additionally, at `k = 2, n = 1` with `d = 1` and
`Y = (0, 3)`, summing only up to `n = 1` gives `0` instead of `3 / 2`. -/
theorem exists_counterexample_consensus_weights :
    let T : (j : Fin 2) → Fin 2 → Finset Unit :=
      ![fun i ↦ if i = 0 then {()} else ∅, fun _ ↦ {()}]
    let blockOf : (j : Fin 2) → Unit → Unit := fun _ _ ↦ ()
    let D := reweightMatrix (prodBlockOf blockOf) (prodBlockCover T)
    let Y : EuclideanSpace ℝ (Fin 2 × Unit) := WithLp.toLp 2 (fun p ↦ if p.1 = 0 then 0 else 3)
    let dDiag : Fin 2 → ℝ := fun j ↦ blockInvFreq (T j) ()
    let printedDWeighted : ℝ := (∑ j : Fin 2, dDiag j * Y (j, ())) / (∑ j : Fin 2, dDiag j)
    let printedNLimit : ℝ := (∑ i : Fin 1, (1 : ℝ) * Y (⟨i.1, by omega⟩, ())) /
      (∑ _ : Fin 1, (1 : ℝ))
    (∀ j b, ∃ i, b ∈ T j i) ∧
      printedDWeighted ≠ scaledProx D⁻¹ 1 consensusIndicator Y (0, ()) ∧
      printedNLimit ≠ scaledProx (Matrix.diagonal (fun _ : Fin 2 × Unit ↦ (1 : ℝ)))⁻¹ 1
        consensusIndicator Y (0, ()) := by
  intro T blockOf D Y dDiag printedDWeighted printedNLimit
  have hcov : ∀ j b, ∃ i, b ∈ T j i := fun j _ ↦ ⟨0, by fin_cases j <;> simp [T]⟩
  have hcard0 : (Finset.univ.filter fun i : Fin 2 ↦ () ∈ T 0 i).card = 1 := by
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ () ∈ T 0 i) = {0} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hcard1 : (Finset.univ.filter fun i : Fin 2 ↦ () ∈ T 1 i).card = 2 := by
    rw [show (Finset.univ.filter fun i : Fin 2 ↦ () ∈ T 1 i) = Finset.univ by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hd0 : dDiag 0 = 2 := by
    simp only [dDiag, blockInvFreq_def]; rw [hcard0]; norm_num
  have hd1 : dDiag 1 = 1 := by
    simp only [dDiag, blockInvFreq_def]; rw [hcard1]; norm_num
  have hD : D = Matrix.diagonal (fun p : Fin 2 × Unit ↦ blockInvFreq (T p.1) ()) := by
    ext p q
    simp only [D, reweightMatrix_def, Matrix.diagonal_apply, prodBlockOf_def,
      blockInvFreq_prodBlockCover_eq]
  have htrue : scaledProx D⁻¹ 1 consensusIndicator Y (0, ()) = 2 := by
    rw [hD, scaledProx_consensusIndicator_eq (k := 2) (by decide)
      (fun p ↦ blockInvFreq_pos (hcov p.1) ()) zero_lt_one Y]
    simp only [prodConst_apply, Fin.sum_univ_two, Fin.isValue]
    change ((dDiag 0)⁻¹ * Y (0, ()) + (dDiag 1)⁻¹ * Y (1, ())) / ((dDiag 0)⁻¹ + (dDiag 1)⁻¹) = 2
    rw [hd0, hd1]; simp [Y]; norm_num
  have hpr : printedDWeighted = 1 := by
    simp only [printedDWeighted, Fin.sum_univ_two, Fin.isValue, hd0, hd1, Y]
    norm_num
  have htrue1 : scaledProx (Matrix.diagonal (fun _ : Fin 2 × Unit ↦ (1 : ℝ)))⁻¹ 1
      consensusIndicator Y (0, ()) = 3 / 2 := by
    rw [scaledProx_consensusIndicator_eq (k := 2) (by decide) (fun _ ↦ zero_lt_one) zero_lt_one Y]
    simp only [prodConst_apply, Fin.sum_univ_two, Fin.isValue, Y]
    norm_num
  have hpr1 : printedNLimit = 0 := by simp [printedNLimit, Y]
  exact ⟨hcov, by rw [hpr, htrue]; norm_num, by rw [hpr1, htrue1]; norm_num⟩
end Alg3Correspondence

end Papers.arxiv_1806_07294
end
end
