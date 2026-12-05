module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.QRF
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conic Carathéodory Theorem, Lemma `lem-kappa`, and Compensating Cones

Formalizes Euclidean norms, Carathéodory's theorem for finitely generated cones, Lemma `lem-kappa`
(`main.tex:2310-2319`), and the unnumbered compensating-cone lemma (`main.tex:2357-2389`) from
`arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.euclidNorm`: Euclidean norm `‖v‖ = √(∑ v(i)²)` (`main.tex:505`).

## Main results

* `Papers.arxiv_1804_10985.caratheodory_cone`: conic Carathéodory theorem (`≤ d` linearly
  independent positive generators).
* `Papers.arxiv_1804_10985.exists_kappa_cone_bound_homog`,
  `Papers.arxiv_1804_10985.exists_kappa_cone_bound`: Lemma `lem-kappa` (generalized without
  the redundant half-space hypothesis, with `k ≤ d`).
* `Papers.arxiv_1804_10985.exists_compensating_cone_vec`: compensating-cone lemma
  (`main.tex:2357-2389`).
-/

public section

namespace Papers.arxiv_1804_10985

open Finset VASS

variable {d : ℕ} {Q : Type*}

/-! ### Euclidean Norm, Carathéodory's Conic Theorem, and Lemma `lem-kappa` -/

/-- Euclidean norm `‖v‖ = √(v(1)² + ⋯ + v(d)²)` on `ℝ^d` (`main.tex:505`). -/
@[expose] noncomputable def euclidNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (v i) ^ 2)

theorem abs_le_euclidNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ euclidNorm v := by
  have h1 : (v i) ^ 2 ≤ ∑ j : Fin d, (v j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs] at h2

/-- Conic Carathéodory theorem: every vector `w ∈ cone(U)` in `ℝ^d` is a strictly positive
linear combination of a linearly independent finite subset `s ⊆ U` (hence `s.card ≤ d`). -/
theorem caratheodory_cone {d : ℕ} {U : Set (Fin d → ℝ)} {w : Fin d → ℝ} (hw : w ∈ cone U) :
    ∃ (s : Finset (Fin d → ℝ)) (a : (Fin d → ℝ) → ℝ),
      (∀ v ∈ s, v ∈ U) ∧ (∀ v ∈ s, 0 < a v) ∧
      LinearIndependent ℝ (fun v : s => v.1) ∧
      s.card ≤ d ∧
      w = ∑ v ∈ s, a v • v := by
  classical
  suffices h : ∀ n (s : Finset (Fin d → ℝ)) (a : (Fin d → ℝ) → ℝ),
      s.card ≤ n → (∀ v ∈ s, v ∈ U) → (∀ v ∈ s, 0 ≤ a v) →
      w = ∑ v ∈ s, a v • v →
      ∃ (s' : Finset (Fin d → ℝ)) (a' : (Fin d → ℝ) → ℝ),
        (∀ v ∈ s', v ∈ U) ∧ (∀ v ∈ s', 0 < a' v) ∧
        LinearIndependent ℝ (fun v : s' => v.1) ∧
        w = ∑ v ∈ s', a' v • v by
    rcases hw with ⟨s, a, hs, ha, hwEq⟩
    obtain ⟨s', a', hs', ha', hli, hw'⟩ := h s.card s a le_rfl hs ha hwEq
    have hcard : s'.card ≤ d := by
      have h1 := LinearIndependent.fintype_card_le_finrank hli
      simpa [Fintype.card_coe] using h1
    exact ⟨s', a', hs', ha', hli, hcard, hw'⟩
  intro n
  induction n with
  | zero =>
    intro s a hcard _ _ hwEq
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs0
    refine ⟨∅, fun _ => 0, by simp, by simp, ?_, by simpa using hwEq⟩
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact (Finset.notMem_empty i.1 i.2).elim
  | succ n ih =>
    intro s a hcard hs ha hwEq
    let s₁ : Finset (Fin d → ℝ) := s.filter fun v => 0 < a v
    have hs₁Sub : s₁ ⊆ s := Finset.filter_subset _ _
    have hw₁ : w = ∑ v ∈ s₁, a v • v := by
      rw [hwEq]
      refine (Finset.sum_subset hs₁Sub fun v hv hnot => ?_).symm
      have ha0 : a v = 0 := by
        simp only [s₁, Finset.mem_filter, not_and, not_lt] at hnot
        exact le_antisymm (hnot hv) (ha v hv)
      simp [ha0]
    by_cases hli : LinearIndependent ℝ (fun v : s₁ => v.1)
    · exact ⟨s₁, a, fun v hv => hs v (hs₁Sub hv),
        fun v hv => (Finset.mem_filter.mp hv).2, hli, hw₁⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨g₀, hg₀Sum, v₀, hg₀Ne⟩ := hli
      have hexPos : ∃ g : s₁ → ℝ, (∑ v : s₁, g v • v.1 = 0) ∧ ∃ v : s₁, 0 < g v := by
        rcases lt_or_gt_of_ne hg₀Ne with hlt | hgt
        · refine ⟨fun v => -g₀ v, ?_, v₀, by linarith⟩
          simp_rw [neg_smul, Finset.sum_neg_distrib, hg₀Sum, neg_zero]
        · exact ⟨g₀, hg₀Sum, v₀, hgt⟩
      obtain ⟨g, hgSum, vpos, hvpos⟩ := hexPos
      let P : Finset s₁ := Finset.univ.filter fun v => 0 < g v
      have hPne : P.Nonempty := ⟨vpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvpos⟩⟩
      set t : ℝ := P.inf' hPne fun v => a v.1 / g v
      obtain ⟨vstar, hvstarP, htEq⟩ := Finset.exists_mem_eq_inf' hPne fun v => a v.1 / g v
      have hvstarPos : 0 < g vstar := (Finset.mem_filter.mp hvstarP).2
      have havstarPos : 0 < a vstar.1 := (Finset.mem_filter.mp vstar.2).2
      have htPos : 0 < t := by
        rw [show t = a vstar.1 / g vstar from htEq]
        exact div_pos havstarPos hvstarPos
      let a' : (Fin d → ℝ) → ℝ := fun v =>
        if hv : v ∈ s₁ then a v - t * g ⟨v, hv⟩ else 0
      have ha'NN : ∀ v ∈ s₁, 0 ≤ a' v := by
        intro v hv
        simp only [a', hv, ↓reduceDIte]
        by_cases hgv : 0 < g ⟨v, hv⟩
        · have hvP : (⟨v, hv⟩ : s₁) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩
          have htle : t ≤ a v / g ⟨v, hv⟩ :=
            Finset.inf'_le (f := fun x : s₁ => a x.1 / g x) hvP
          have hmul : t * g ⟨v, hv⟩ ≤ a v := (le_div_iff₀ hgv).mp htle
          linarith
        · have hav := (Finset.mem_filter.mp hv).2
          have hgvLe : g ⟨v, hv⟩ ≤ 0 := le_of_not_gt hgv
          have : t * g ⟨v, hv⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htPos.le hgvLe
          linarith
      have ha'Star : a' vstar.1 = 0 := by
        simp only [a', vstar.2, ↓reduceDIte]
        rw [show t = a vstar.1 / g vstar from htEq, div_mul_cancel₀ _ hvstarPos.ne', sub_self]
      let s₂ : Finset (Fin d → ℝ) := s₁.erase vstar.1
      have hs₂Card : s₂.card ≤ n := by
        have h1 : s₁.card ≤ s.card := Finset.card_le_card hs₁Sub
        have h2 : s₂.card = s₁.card - 1 := Finset.card_erase_of_mem vstar.2
        have h3 : 0 < s₁.card := Finset.card_pos.mpr ⟨vstar.1, vstar.2⟩
        omega
      have hw₂ : w = ∑ v ∈ s₂, a' v • v := by
        have hsum1 : ∑ v ∈ s₁, a' v • v = w := by
          have hsub : ∑ v ∈ s₁, a' v • v =
              (∑ v ∈ s₁, a v • v) - t • ∑ v : s₁, g v • v.1 := by
            rw [Finset.smul_sum, ← Finset.sum_coe_sort s₁ (fun v => a' v • v),
              ← Finset.sum_coe_sort s₁ (fun v => a v • v), ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [a', v.2, ↓reduceDIte, sub_smul, smul_smul]
          rw [hsub, hgSum, smul_zero, sub_zero, ← hw₁]
        rw [← hsum1]
        have hsplit := Finset.add_sum_erase s₁ (fun v => a' v • v) vstar.2
        rw [ha'Star, zero_smul, zero_add] at hsplit
        exact hsplit.symm
      exact ih s₂ a' hs₂Card (fun v hv => hs v (hs₁Sub (Finset.mem_of_mem_erase hv)))
        (fun v hv => ha'NN v (Finset.mem_of_mem_erase hv)) hw₂

/-- Every linearly independent finite set `s ⊆ ℝ^d` admits an explicit uniform coefficient bound
`∀ v ∈ s, |a v| ≤ C * M` whenever `∀ i, |(∑ u ∈ s, a u • u) i| ≤ M` (proved purely via
`LinearMap.exists_leftInverse_of_injective`). -/
private theorem linearIndependent_coeff_bound {d : ℕ} (s : Finset (Fin d → ℝ))
    (hli : LinearIndependent ℝ (fun v : s => v.1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : s → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i : Fin d, |(∑ u : s, a u • u.1) i| ≤ M) →
      ∀ v : s, |a v| ≤ C * M := by
  let T : (s → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun a => ∑ u : s, a u • u.1
      map_add' := fun a b => by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_; rw [smul_smul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    funext u
    exact (Fintype.linearIndependent_iff.mp hli a ha) u
  obtain ⟨L, hLT⟩ := LinearMap.exists_leftInverse_of_injective T hker
  let C : ℝ := 1 + ∑ v : s, ∑ i : Fin d, |L (Pi.single i (1 : ℝ)) v|
  have hCpos : 0 < C := by
    have hnn : 0 ≤ ∑ v : s, ∑ i : Fin d, |L (Pi.single i (1 : ℝ)) v| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨C, hCpos, fun a M hM hbound v => ?_⟩
  have hrep : T a = ∑ i : Fin d, (T a i) • Pi.single i (1 : ℝ) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hav : a v = ∑ i : Fin d, (T a i) * L (Pi.single i (1 : ℝ)) v := by
    have h1 : L (T a) = a := LinearMap.congr_fun hLT a
    have h2 : L (T a) v = a v := congrFun h1 v
    calc a v = L (T a) v := h2.symm
      _ = L (∑ i : Fin d, (T a i) • Pi.single i (1 : ℝ)) v := congrArg (fun x => L x v) hrep
      _ = ∑ i : Fin d, (T a i) * L (Pi.single i (1 : ℝ)) v := by
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [map_smul, smul_eq_mul]
  rw [hav]
  calc |∑ i : Fin d, T a i * L (Pi.single i (1 : ℝ)) v|
      ≤ ∑ i : Fin d, |T a i * L (Pi.single i (1 : ℝ)) v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |T a i| * |L (Pi.single i (1 : ℝ)) v| :=
        Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin d, M * |L (Pi.single i (1 : ℝ)) v| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg _)
    _ = (∑ i : Fin d, |L (Pi.single i (1 : ℝ)) v|) * M := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        have hsingle : (∑ i : Fin d, |L (Pi.single i (1 : ℝ)) v|) ≤
            ∑ u : s, ∑ i : Fin d, |L (Pi.single i (1 : ℝ)) u| :=
          Finset.single_le_sum
            (f := fun u : s => ∑ i : Fin d, |L (Pi.single i (1 : ℝ)) u|)
            (fun u _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ v)
        have hCdef : C = 1 + ∑ u : s, ∑ i : Fin d, |L (Pi.single i (1 : ℝ)) u| := rfl
        linarith

/-- Uniform homogeneous version of **Lemma `lem-kappa`** (`main.tex:2310-2319`):
for any finite set `X ⊆ ℤ^d`, there is a constant `κ > 0` such that every `w ∈ cone(X)` with
`∀ i, |w i| ≤ M` (`M ≥ 0`) admits a positive combination `w = ∑_{j=1}^k a_j v_j` (`k ≤ d`,
`v_j ∈ X`, `a_j > 0`) with `a_j ≤ κ * M` and `|∑_{j ∈ S} a_j v_j(i)| ≤ κ * M` for every
`S ⊆ Fin k` and every coordinate `i`. -/
theorem exists_kappa_cone_bound_homog {d : ℕ} (X : Finset (Fin d → ℤ)) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (w : Fin d → ℝ) (M : ℝ), 0 ≤ M → (∀ i : Fin d, |w i| ≤ M) →
        w ∈ cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (X : Set (Fin d → ℤ))) →
        ∃ (k : ℕ) (a : Fin k → ℝ) (vs : Fin k → Fin d → ℤ),
          k ≤ d ∧ (∀ j, 0 < a j) ∧ (∀ j, vs j ∈ X) ∧
          (w = ∑ j : Fin k, a j • (fun i => (vs j i : ℝ))) ∧
          (∀ j, a j ≤ κ * M) ∧
          ∀ (S : Finset (Fin k)) (i : Fin d),
            |∑ j ∈ S, a j * (vs j i : ℝ)| ≤ κ * M := by
  classical
  let XR : Finset (Fin d → ℝ) := X.image fun v i => (v i : ℝ)
  have hXRcoe : (XR : Set (Fin d → ℝ)) =
      (fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (X : Set (Fin d → ℤ)) := by
    ext x; simp [XR]
  let Vmax : ℝ := 1 + ∑ v ∈ X, ∑ i : Fin d, |(v i : ℝ)|
  have hVmaxPos : 0 < Vmax := by
    have : 0 ≤ ∑ v ∈ X, ∑ i : Fin d, |(v i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hEx : ∀ s : XR.powerset, ∃ C : ℝ, 0 < C ∧
      (LinearIndependent ℝ (fun v : s.1 => v.1) →
        ∀ (a : s.1 → ℝ) (M : ℝ), 0 ≤ M →
          (∀ i : Fin d, |(∑ u : s.1, a u • u.1) i| ≤ M) →
          ∀ v : s.1, |a v| ≤ C * M) := fun s => by
    by_cases hli : LinearIndependent ℝ (fun v : s.1 => v.1)
    · obtain ⟨C, hCpos, hC⟩ := linearIndependent_coeff_bound s.1 hli
      exact ⟨C, hCpos, fun _ => hC⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hli⟩
  choose Cs hCsPos hCs using hEx
  let Cmax : ℝ := 1 + ∑ s : XR.powerset, Cs s
  have hCmaxPos : 0 < Cmax := by
    have : 0 ≤ ∑ s : XR.powerset, Cs s := Finset.sum_nonneg fun s _ => (hCsPos s).le
    linarith
  let κ : ℝ := Cmax * ((d : ℝ) + 1) * Vmax
  have hκPos : 0 < κ := by positivity
  refine ⟨κ, hκPos, fun w M hM hbound hw => ?_⟩
  rw [← hXRcoe] at hw
  obtain ⟨s, a, hsSub, haPos, hli, hcard, hwEq⟩ := caratheodory_cone hw
  have hsPow : s ∈ XR.powerset := Finset.mem_powerset.mpr fun v hv => hsSub v hv
  have hCsLe : Cs ⟨s, hsPow⟩ ≤ Cmax := by
    have hsingle : Cs ⟨s, hsPow⟩ ≤ ∑ x : XR.powerset, Cs x :=
      Finset.single_le_sum (f := Cs) (fun x _ => (hCsPos x).le)
        (Finset.mem_univ (⟨s, hsPow⟩ : XR.powerset))
    have hCmaxDef : Cmax = 1 + ∑ x : XR.powerset, Cs x := rfl
    linarith
  have haBound : ∀ v : s, a v.1 ≤ Cmax * M := by
    intro v
    have h1 := hCs ⟨s, hsPow⟩ hli (fun u : s => a u.1) M hM (fun i => by
      have hEq : ∑ u : s, a u.1 • u.1 = w := by
        rw [hwEq]; exact Finset.sum_coe_sort s (fun u => a u • u)
      rw [hEq]; exact hbound i) v
    calc a v.1 ≤ |a v.1| := le_abs_self _
      _ ≤ Cs ⟨s, hsPow⟩ * M := h1
      _ ≤ Cmax * M := mul_le_mul_of_nonneg_right hCsLe hM
  have hLift : ∀ v : s, ∃ z ∈ X, (fun i => (z i : ℝ)) = v.1 := fun v => by
    have hv := Finset.mem_image.mp (hsSub v.1 v.2)
    rcases hv with ⟨z, hzX, hzeq⟩
    exact ⟨z, hzX, hzeq⟩
  choose liftZ hliftMem hliftEq using hLift
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  refine ⟨s.card, fun j => a (e.symm j).1, fun j => liftZ (e.symm j), hcard,
    fun j => haPos _ (e.symm j).2, fun j => hliftMem (e.symm j), ?_, ?_, ?_⟩
  · rw [hwEq, ← Finset.sum_coe_sort s (fun v => a v • v)]
    refine (Fintype.sum_equiv e.symm _ _ fun j => ?_).symm
    rw [hliftEq (e.symm j)]
  · intro j
    have h1 := haBound (e.symm j)
    have h2 : 1 ≤ ((d : ℝ) + 1) * Vmax := by
      have hV1 : 1 ≤ Vmax := by
        dsimp [Vmax]
        have : 0 ≤ ∑ v ∈ X, ∑ i : Fin d, |(v i : ℝ)| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith
    have h3 : Cmax * M ≤ Cmax * (((d : ℝ) + 1) * Vmax) * M := by
      have : Cmax ≤ Cmax * (((d : ℝ) + 1) * Vmax) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hM
    dsimp [κ]; nlinarith
  · intro S i
    calc |∑ j ∈ S, a (e.symm j).1 * (liftZ (e.symm j) i : ℝ)|
        ≤ ∑ j ∈ S, |a (e.symm j).1 * (liftZ (e.symm j) i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, (Cmax * M) * Vmax := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_pos (haPos _ (e.symm j).2)]
          have hvLe : |(liftZ (e.symm j) i : ℝ)| ≤ Vmax := by
            have h1 := Finset.single_le_sum (f := fun j' : Fin d => |(liftZ (e.symm j) j' : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            have h2 := Finset.single_le_sum (f := fun v => ∑ j' : Fin d, |(v j' : ℝ)|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (hliftMem (e.symm j))
            dsimp [Vmax]; linarith
          exact mul_le_mul (haBound (e.symm j)) hvLe (abs_nonneg _) (mul_nonneg hCmaxPos.le hM)
      _ = (S.card : ℝ) * ((Cmax * M) * Vmax) := by simp
      _ ≤ ((d : ℝ) + 1) * ((Cmax * M) * Vmax) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hS : S.card ≤ d := le_trans (by simpa using Finset.card_le_univ S) hcard
          have hSR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS
          linarith
      _ = κ * M := by dsimp [κ]; ring

/-- **Lemma `lem-kappa`** (`main.tex:2310-2319`):
unit-norm form on Euclidean norm `euclidNorm w = 1` (generalized without the redundant half-space
hypothesis `X ⊆ closedHalfSpace n`). -/
theorem exists_kappa_cone_bound {d : ℕ} (X : Finset (Fin d → ℤ)) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ w ∈ cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (X : Set (Fin d → ℤ))),
        euclidNorm w = 1 →
        ∃ (k : ℕ) (a : Fin k → ℝ) (vs : Fin k → Fin d → ℤ),
          k ≤ d ∧ (∀ j, 0 < a j) ∧ (∀ j, vs j ∈ X) ∧
          (w = ∑ j : Fin k, a j • (fun i => (vs j i : ℝ))) ∧
          ∀ (S : Finset (Fin k)) (i : Fin d), |∑ j ∈ S, a j * (vs j i : ℝ)| ≤ κ := by
  obtain ⟨κ, hκPos, hκ⟩ := exists_kappa_cone_bound_homog X
  refine ⟨κ, hκPos, fun w hw hnorm => ?_⟩
  obtain ⟨k, a, vs, hk, ha, hvs, hwEq, _, hS⟩ :=
    hκ w 1 zero_le_one (fun i => hnorm ▸ abs_le_euclidNorm w i) hw
  exact ⟨k, a, vs, hk, ha, hvs, hwEq, fun S i => by simpa using hS S i⟩

/-! ### Augmented VASS and Unnumbered Compensating-Cone Lemma (`main.tex:2357-2389`) -/

private def negUnitVec (i : Fin d) : Fin d → ℤ :=
  fun j => if j = i then -1 else 0

/-- Augmented VASS `A'` obtained by adding self-loops `(q, -e_i, q)` for every `q ∈ Q` and
`i ∈ Fin d` (`main.tex:2367-2369`). -/
private def augVASS [DecidableEq Q] (A : VASS d Q) : VASS d Q where
  states := A.states
  states_nonempty := A.states_nonempty
  transitions := A.transitions ∪
    (A.states.product (Finset.univ : Finset (Fin d))).image fun qi =>
      ⟨qi.1, negUnitVec qi.2, qi.1⟩
  src_mem := fun t ht => by
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact A.src_mem t h1
    · rcases Finset.mem_image.mp h2 with ⟨⟨q, i⟩, hqi, rfl⟩
      exact (Finset.mem_product.mp hqi).1
  dst_mem := fun t ht => by
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact A.dst_mem t h1
    · rcases Finset.mem_image.mp h2 with ⟨⟨q, i⟩, hqi, rfl⟩
      exact (Finset.mem_product.mp hqi).1
  out_exists := fun q hq => by
    obtain ⟨t, ht, hsrc⟩ := A.out_exists q hq
    exact ⟨t, Finset.mem_union_left _ ht, hsrc⟩

private theorem isSubVASS_augVASS [DecidableEq Q] (A : VASS d Q) : A.IsSubVASS (augVASS A) :=
  ⟨Subset.rfl, Finset.subset_union_left⟩

private theorem negUnitVec_mem_augVASS_incSet [DecidableEq Q] (A : VASS d Q) (i : Fin d) :
    negUnitVec i ∈ (augVASS A).incSet := by
  obtain ⟨q, hq⟩ := A.states_nonempty
  let t : Transition d Q := ⟨q, negUnitVec i, q⟩
  have ht : t ∈ (augVASS A).transitions := Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨(q, i), Finset.mem_product.mpr ⟨hq, Finset.mem_univ i⟩, rfl⟩
  refine ⟨VPath.single (augVASS A) t ht, ⟨⟨le_rfl, rfl⟩, by simp [VPath.single_edges]⟩, by simp [t]⟩

private theorem augVASS_incSet_dichotomy [DecidableEq Q] (A : VASS d Q) {v : Fin d → ℤ}
    (hv : v ∈ (augVASS A).incSet) :
    v ∈ A.incSet ∨ ∃ i : Fin d, v = negUnitVec i := by
  obtain ⟨γ, hsimp, rfl⟩ := hv
  by_cases hall : ∀ e ∈ γ.edges, e ∈ A.transitions
  · left
    let γA : VPath A := ⟨γ.start, γ.start_mem, γ.edges, hall, γ.chain⟩
    exact ⟨γA, hsimp, rfl⟩
  · right
    push Not at hall
    obtain ⟨e, heγ, heNotA⟩ := hall
    have heNew : e ∈ (A.states.product (Finset.univ : Finset (Fin d))).image fun qi =>
        (⟨qi.1, negUnitVec qi.2, qi.1⟩ : Transition d Q) := by
      rcases Finset.mem_union.mp (γ.edges_mem e heγ) with hA | hN
      · exact absurd hA heNotA
      · exact hN
    rcases Finset.mem_image.mp heNew with ⟨⟨q, i⟩, _, rfl⟩
    have hlen1 : γ.edges = [⟨q, negUnitVec i, q⟩] := by
      cases hed : γ.edges with
      | nil => simp [hed] at heγ
      | cons e₁ rest =>
        cases rest with
        | nil =>
          rw [hed, List.mem_singleton] at heγ
          rw [heγ]
        | cons e₂ rest₂ =>
          exfalso
          have hnd : (γ.edges.map Transition.src).Nodup := hsimp.2
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem heγ
          have hlenGe2 : 2 ≤ γ.edges.length := by simp [hed]
          by_cases hkLast : k + 1 < γ.edges.length
          · have hsrcNext : (γ.edges[k + 1]'hkLast).src = q := by
              have hsp := (List.take_append_drop k γ.edges).symm
              have hdrop : γ.edges.drop (k + 1) =
                  γ.edges[k + 1]'hkLast :: γ.edges.drop (k + 2) :=
                List.drop_eq_getElem_cons hkLast
              have hcons : γ.edges.drop k = γ.edges[k]'hk :: γ.edges.drop (k + 1) :=
                List.drop_eq_getElem_cons hk
              have hc' := γ.chain
              rw [hsp, isChainFrom_append, hcons] at hc'
              have hc'' := hc'.2.2
              rw [hdrop] at hc''
              have hdst : (γ.edges[k]'hk).dst = q := by rw [hget]
              exact hc''.1.trans hdst
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have heqIdx : (⟨k, by simpa using hk⟩ : Fin (γ.edges.map Transition.src).length) =
                ⟨k + 1, by simpa using hkLast⟩ :=
              hinj (by simp [hget, hsrcNext])
            have : k = k + 1 := congrArg Fin.val heqIdx
            omega
          · have hkEq : k = γ.edges.length - 1 := by omega
            have hsrc0 : (γ.edges[0]'(by omega)).src = q := by
              have h1 : γ.start = (γ.edges[0]'(by omega)).src := by
                have hc := γ.chain
                have hget0 : γ.edges[0]'(by omega) = e₁ := by simp [hed]
                rw [hget0]
                rw [hed] at hc
                exact hc.1.symm
              have h2 : γ.endState = q := by
                have hsp : γ.edges = γ.edges.take k ++ [γ.edges[k]'hk] := by
                  have := List.take_succ_eq_append_getElem hk
                  rw [show k + 1 = γ.edges.length by omega, List.take_length] at this
                  exact this
                change chainEnd γ.start γ.edges = q
                rw [hsp, chainEnd_append, chainEnd_cons, chainEnd_nil, hget]
              rw [← h1, ← hsimp.1.2, h2]
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have heqIdx : (⟨0, by simp; omega⟩ : Fin (γ.edges.map Transition.src).length) =
                ⟨k, by simpa using hk⟩ :=
              hinj (by simp [hget, hsrc0])
            have : 0 = k := congrArg Fin.val heqIdx
            omega
    refine ⟨i, funext fun j => ?_⟩
    simp [VPath.effect_eq_sum, hlen1]

/-- **Unnumbered Compensating-Cone Lemma** (`main.tex:2357-2389`):
For a max-ranked QRF `f` of `A`, there is `c > 0` such that every cycle `π` with
`c_f · eff(π) = 0` and `eff(π) ≥ -m · 1` can be compensated by `u = ∑_{j=1}^k a_j v_j`
(`k ≤ d`, `a_j > 0`, `v_j ∈ Inc(A)`) satisfying `eff(π) + u ≥ 0` and
`∀ S ⊆ Fin k, ∀ i, -(c * m) ≤ ∑_{j ∈ S} a_j v_j(i)`. -/
theorem exists_compensating_cone_vec {A : VASS d Q} {f : LinearMapVASS d Q}
    (hf : f.IsMaxRankedQRF A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (π : VPath A),
        π.IsCycle →
        (∑ i : Fin d, f.normal i * (π.effect i : ℚ) = 0) →
        (∀ i : Fin d, -(m : ℤ) ≤ π.effect i) →
        ∃ (k : ℕ) (a : Fin k → ℝ) (vs : Fin k → Fin d → ℤ),
          k ≤ d ∧ (∀ j, 0 < a j) ∧ (∀ j, vs j ∈ A.incSet) ∧
          (∀ i : Fin d, 0 ≤ (π.effect i : ℝ) + ∑ j : Fin k, a j * (vs j i : ℝ)) ∧
          ∀ (S : Finset (Fin k)) (i : Fin d),
            -(c * (m : ℝ)) ≤ ∑ j ∈ S, a j * (vs j i : ℝ) := by
  classical
  let A' := augVASS A
  obtain ⟨g, hgMax⟩ := exists_maxRankedQRF A'
  have hgQRF : g.IsQRF A' := ((isMaxRankedQRF_iff_ranked_eq A' g).mp hgMax).1
  have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hf).1
  have hfgAgree : ∀ t ∈ A.transitions, f.IsRanked t ↔ g.IsRanked t := by
    intro t htA
    constructor
    · intro hfr
      let posI : Finset (Fin d) := Finset.univ.filter fun i => 0 < f.normal i
      let K : ℚ := 1 + ∑ i ∈ posI, (f.normal i)⁻¹
      have hKge1 : 1 ≤ K := by
        have hnn : 0 ≤ ∑ i ∈ posI, (f.normal i)⁻¹ :=
          Finset.sum_nonneg fun i hi => inv_nonneg.mpr (Finset.mem_filter.mp hi).2.le
        dsimp [K]; linarith
      have hf'QRF : (f.smul K).IsQRF A' := by
        refine ⟨fun i => mul_nonneg (by linarith) (hfQRF.1 i), fun s hs => ?_⟩
        rcases Finset.mem_union.mp hs with hsA | hsNew
        · rcases hfQRF.2 s hsA with hr | hn
          · left; rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
            rw [LinearMapVASS.isRanked_iff] at hr; nlinarith
          · right; rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul, hn, mul_zero]
        · rcases Finset.mem_image.mp hsNew with ⟨⟨q, i⟩, _, rfl⟩
          have hdelta : f.delta ⟨q, negUnitVec i, q⟩ = -f.normal i := by
            simp only [LinearMapVASS.delta_eq, negUnitVec, add_sub_cancel_right]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          rcases lt_or_eq_of_le (hfQRF.1 i) with hiPos | hi0
          · left
            rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul, hdelta]
            have hiMem : i ∈ posI := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiPos⟩
            have hinvLe : (f.normal i)⁻¹ ≤ K := by
              have h1 := Finset.single_le_sum (f := fun j => (f.normal j)⁻¹)
                (fun j hj => inv_nonneg.mpr (Finset.mem_filter.mp hj).2.le) hiMem
              dsimp [K]; linarith
            have hmul : (f.normal i)⁻¹ * f.normal i = 1 := inv_mul_cancel₀ hiPos.ne'
            have hmul2 : 1 ≤ K * f.normal i := hmul ▸ mul_le_mul_of_nonneg_right hinvLe hiPos.le
            linarith
          · right
            rw [LinearMapVASS.isNeutral_iff, LinearMapVASS.delta_smul, hdelta, ← hi0]
            ring
      have hRank' : (f.smul K).IsRanked t := by
        rw [LinearMapVASS.isRanked_iff, LinearMapVASS.delta_smul]
        rw [LinearMapVASS.isRanked_iff] at hfr; nlinarith
      have htrA' : t ∈ rankableTransitions A' :=
        mem_rankableTransitions.mpr ⟨Finset.mem_union_left _ htA, f.smul K, hf'QRF, hRank'⟩
      exact ((isMaxRankedQRF_iff_ranked_eq A' g).mp hgMax).2 t
        (Finset.mem_union_left _ htA) |>.mpr htrA'
    · intro hgr
      have hgA : g.IsQRF A := hgQRF.of_subVASS (isSubVASS_augVASS A)
      exact ((isMaxRankedQRF_iff_ranked_eq A f).mp hf).2 t htA |>.mpr
        (mem_rankableTransitions.mpr ⟨htA, g, hgA, hgr⟩)
  let posG : Finset (Fin d) := Finset.univ.filter fun i => 0 < g.normal i
  let gSum : ℝ := ∑ i : Fin d, (g.normal i : ℝ)
  let Bg : ℝ := 1 + ∑ i ∈ posG, gSum / (g.normal i : ℝ)
  have hBgGe1 : 1 ≤ Bg := by
    have hnn : 0 ≤ ∑ i ∈ posG, gSum / (g.normal i : ℝ) :=
      Finset.sum_nonneg fun i hi => div_nonneg
        (Finset.sum_nonneg fun j _ => by exact_mod_cast hgQRF.1 j)
        (by exact_mod_cast (Finset.mem_filter.mp hi).2.le)
    dsimp [Bg]; linarith
  let X₀ : Finset (Fin d → ℤ) :=
    A'.incFinset.filter fun v => ∑ i : Fin d, g.normal i * (v i : ℚ) = 0
  obtain ⟨κ₀, hκ₀Pos, hκ₀⟩ := exists_kappa_cone_bound_homog X₀
  have hCompEx : ∀ z : X₀, ∃ w ∈ cone A'.incRealSet, ∀ i : Fin d, 0 ≤ (z.1 i : ℝ) + w i :=
    fun z => goodQRF_compensate hgMax (A'.mem_incFinset.mp (Finset.mem_filter.mp z.2).1)
      (Finset.mem_filter.mp z.2).2
  choose wComp hwCompMem hwCompGe using hCompEx
  let Wmax : ℝ := 1 + ∑ z : X₀, ∑ i : Fin d, |wComp z i|
  have hWmaxPos : 0 < Wmax := by
    have : 0 ≤ ∑ z : X₀, ∑ i : Fin d, |wComp z i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨κ₁, hκ₁Pos, hκ₁⟩ := exists_kappa_cone_bound_homog A'.incFinset
  let C₂ : ℝ := (d : ℝ) * (κ₀ * Bg) * Wmax + 1
  have hC₂Pos : 0 < C₂ := by positivity
  let c : ℝ := κ₁ * C₂
  have hcPos : 0 < c := by positivity
  refine ⟨c, hcPos, fun m π hcyc hfZero hgeM => ?_⟩
  have hπEdgeNeutG : ∀ e ∈ π.edges, g.IsNeutral e := by
    intro e heπ
    have hsum0 : (π.edges.map f.delta).sum = 0 := by
      rw [LinearMapVASS.sum_delta_cycle f hcyc, hfZero]
    obtain ⟨l₁, l₂, hlSplit⟩ := List.append_of_mem heπ
    rw [hlSplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum0
    have hfold : ∀ l : List (Transition d Q), (∀ x ∈ l, x ∈ A.transitions) →
        (l.map f.delta).sum ≤ 0 := fun l hl => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hfQRF.delta_nonpos (hl x List.mem_cons_self),
          ih fun y hy => hl y (List.mem_cons_of_mem x hy)]
    have h1 := hfold l₁ fun x hx => π.edges_mem x (hlSplit ▸ List.mem_append_left _ hx)
    have h2 := hfold l₂ fun x hx => π.edges_mem x
      (hlSplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have heA := π.edges_mem e heπ
    have hfDelta0 : f.delta e = 0 := by linarith [hfQRF.delta_nonpos heA]
    have hnotRankF : ¬ f.IsRanked e := by rw [LinearMapVASS.isRanked_iff]; linarith
    have hnotRankG : ¬ g.IsRanked e := fun hr => hnotRankF ((hfgAgree e heA).mpr hr)
    rcases hgQRF.2 e (Finset.mem_union_left _ heA) with hr | hn
    · exact absurd hr hnotRankG
    · exact hn
  have hgZero : ∑ i : Fin d, g.normal i * (π.effect i : ℚ) = 0 := by
    rw [← LinearMapVASS.sum_delta_cycle g hcyc]
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨e, heπ, rfl⟩
    exact hπEdgeNeutG e heπ
  let v' : Fin d → ℝ := fun i =>
    if g.normal i = 0 ∧ 0 < π.effect i then 0 else (π.effect i : ℝ)
  have hv'Le : ∀ i : Fin d, v' i ≤ (π.effect i : ℝ) := fun i => by
    dsimp [v']; split_ifs with h
    · exact_mod_cast h.2.le
    · exact le_rfl
  have hv'Bound : ∀ i : Fin d, |v' i| ≤ Bg * (m : ℝ) := fun i => by
    rw [abs_le]
    have hlow : -(Bg * (m : ℝ)) ≤ v' i := by
      have hm1 : -(m : ℝ) ≤ (π.effect i : ℝ) := by exact_mod_cast hgeM i
      have hbm : (m : ℝ) ≤ Bg * (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp [v']; split_ifs <;> linarith
    refine ⟨hlow, ?_⟩
    dsimp [v']
    split_ifs with h
    · positivity
    · rcases eq_or_lt_of_le (hgQRF.1 i) with hi0 | hiPos
      · have hle0 : π.effect i ≤ 0 := by
          by_contra hgt; push Not at hgt; exact h ⟨hi0.symm, hgt⟩
        have hle0R : (π.effect i : ℝ) ≤ 0 := by exact_mod_cast hle0
        linarith [mul_nonneg (show 0 ≤ Bg by linarith) (Nat.cast_nonneg (α := ℝ) m)]
      · have hgZeroR : ∑ j : Fin d, (g.normal j : ℝ) * (π.effect j : ℝ) = 0 := by
          have := congrArg (Rat.cast : ℚ → ℝ) hgZero
          simpa [Rat.cast_sum] using this
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin d => (g.normal j : ℝ) * (π.effect j : ℝ)) (Finset.mem_univ i)
        have hrest : -((∑ j ∈ Finset.univ.erase i, (g.normal j : ℝ)) * (m : ℝ)) ≤
            ∑ j ∈ Finset.univ.erase i, (g.normal j : ℝ) * (π.effect j : ℝ) := by
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have hgj : (0 : ℝ) ≤ (g.normal j : ℝ) := by exact_mod_cast hgQRF.1 j
          have hmj : -(m : ℝ) ≤ (π.effect j : ℝ) := by exact_mod_cast hgeM j
          nlinarith
        have hsumEraseLe : ∑ j ∈ Finset.univ.erase i, (g.normal j : ℝ) ≤ gSum := by
          dsimp [gSum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
            fun j _ _ => by exact_mod_cast hgQRF.1 j
        have hiPosR : (0 : ℝ) < (g.normal i : ℝ) := by exact_mod_cast hiPos
        have hgiEff : (g.normal i : ℝ) * (π.effect i : ℝ) ≤ gSum * (m : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have heffDiv : (π.effect i : ℝ) ≤ (gSum / (g.normal i : ℝ)) * (m : ℝ) := by
          have h1 := (le_div_iff₀' hiPosR).mpr hgiEff
          simpa [mul_div_assoc, div_mul_eq_mul_div] using h1
        have hiMem : i ∈ posG := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiPos⟩
        have hfracLe : gSum / (g.normal i : ℝ) ≤ Bg := by
          have h1 := Finset.single_le_sum (f := fun j => gSum / (g.normal j : ℝ))
            (fun j hj => div_nonneg (Finset.sum_nonneg fun r _ => by exact_mod_cast hgQRF.1 r)
              (by exact_mod_cast (Finset.mem_filter.mp hj).2.le)) hiMem
          dsimp [Bg]; linarith
        exact heffDiv.trans (mul_le_mul_of_nonneg_right hfracLe (Nat.cast_nonneg m))
  have hv'MemCone : v' ∈ cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) ''
      (X₀ : Set (Fin d → ℤ))) := by
    obtain ⟨M, _, hMeff, hMcnt⟩ := exists_multicycle_of_cycle hcyc
    have hMcone : (fun i => (π.effect i : ℝ)) ∈
        cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (X₀ : Set (Fin d → ℤ))) := by
      rw [← hMeff]
      have hfold : ∀ M' : MultiCycle A,
          (∀ γ ∈ M', ∀ e ∈ γ.1.edges, g.IsNeutral e) →
          (fun i => (multiCycleEffect M' i : ℝ)) ∈
            cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' (X₀ : Set (Fin d → ℤ))) := by
        intro M' hM'
        induction M' using Multiset.induction_on with
        | empty =>
          have h0 : (fun i : Fin d => (multiCycleEffect (0 : MultiCycle A) i : ℝ)) = 0 := by
            funext i; simp
          rw [h0]; exact zero_mem_cone _
        | cons γ rest ih =>
          have hγMemX₀ : γ.1.effect ∈ X₀ := by
            refine Finset.mem_filter.mpr ⟨A'.mem_incFinset.mpr
              ((isSubVASS_augVASS A).incSet_subset ⟨γ.1, γ.2, rfl⟩), ?_⟩
            rw [← LinearMapVASS.sum_delta_cycle g γ.2.1]
            refine List.sum_eq_zero fun x hx => ?_
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            exact hM' γ (Multiset.mem_cons_self γ rest) e he
          have hsplit : (fun i => (multiCycleEffect (γ ::ₘ rest) i : ℝ)) =
              (fun i => (γ.1.effect i : ℝ)) + (fun i => (multiCycleEffect rest i : ℝ)) := by
            funext i; simp [multiCycleEffect_cons]
          rw [hsplit]
          exact add_mem_cone (subset_cone _ ⟨γ.1.effect, hγMemX₀, rfl⟩)
            (ih fun γ' hγ' => hM' γ' (Multiset.mem_cons_of_mem hγ'))
      refine hfold M fun γ hγM e heγ => ?_
      have heπ : e ∈ π.edges := by
        have heA := γ.1.edges_mem e heγ
        have hcγ : 0 < γ.1.countTrans ⟨e, heA⟩ := List.count_pos_iff.mpr heγ
        have hcM : 0 < multiCycleCountTrans M ⟨e, heA⟩ := by
          obtain ⟨Mrest, rfl⟩ := Multiset.exists_cons_of_mem hγM
          rw [multiCycleCountTrans_cons]; omega
        have hcπ : 0 < π.countTrans ⟨e, heA⟩ := by rw [← hMcnt ⟨e, heA⟩]; exact hcM
        exact List.count_pos_iff.mp hcπ
      exact hπEdgeNeutG e heπ
    have hdiff : v' = (fun i => (π.effect i : ℝ)) +
        ∑ i : Fin d, (if g.normal i = 0 ∧ 0 < π.effect i then (π.effect i : ℝ) else 0) •
          (fun j => (negUnitVec i j : ℝ)) := by
      funext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, negUnitVec]
      rw [Finset.sum_eq_single j]
      · by_cases hj : g.normal j = 0 ∧ 0 < π.effect j <;> simp [v', hj]
      · intro i _ hij; simp [Ne.symm hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdiff]
    refine add_mem_cone hMcone (sum_mem_cone Finset.univ fun i _ => ?_)
    by_cases hi : g.normal i = 0 ∧ 0 < π.effect i
    · simp only [hi, and_self, ↓reduceIte]
      have hmem : negUnitVec i ∈ X₀ := by
        refine Finset.mem_filter.mpr
          ⟨A'.mem_incFinset.mpr (negUnitVec_mem_augVASS_incSet A i), ?_⟩
        rw [Finset.sum_eq_single i]
        · simp [negUnitVec, hi.1]
        · intro j _ hj; simp [negUnitVec, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact smul_mem_cone (by exact_mod_cast hi.2.le) (subset_cone _ ⟨negUnitVec i, hmem, rfl⟩)
    · simp only [hi, ↓reduceIte, zero_smul]
      exact zero_mem_cone _
  obtain ⟨k₀, lam, zs, hk₀, hlamPos, hzsMem, hv'Eq, hlamBound, _⟩ :=
    hκ₀ v' (Bg * (m : ℝ)) (by positivity) hv'Bound hv'MemCone
  let u : Fin d → ℝ := ∑ r : Fin k₀, lam r • wComp ⟨zs r, hzsMem r⟩
  have huMem : u ∈ cone ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) ''
      (A'.incFinset : Set (Fin d → ℤ))) := by
    have hsetEq : ((fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) ''
        (A'.incFinset : Set (Fin d → ℤ))) = A'.incRealSet := by
      ext x; simp [VASS.mem_incRealSet]
    rw [hsetEq]
    exact sum_mem_cone Finset.univ fun r _ =>
      smul_mem_cone (hlamPos r).le (hwCompMem ⟨zs r, hzsMem r⟩)
  have huComp : ∀ i : Fin d, 0 ≤ (π.effect i : ℝ) + u i := by
    intro i
    have h1 : 0 ≤ v' i + u i := by
      have hv'i : v' i = ∑ r : Fin k₀, lam r * (zs r i : ℝ) := by
        have := congrFun hv'Eq i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hui : u i = ∑ r : Fin k₀, lam r * wComp ⟨zs r, hzsMem r⟩ i := by
        simp [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hv'i, hui, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [← mul_add]
      exact mul_nonneg (hlamPos r).le (hwCompGe ⟨zs r, hzsMem r⟩ i)
    linarith [hv'Le i]
  have huBound : ∀ i : Fin d, |u i| ≤ C₂ * (m : ℝ) := by
    intro i
    have hui : u i = ∑ r : Fin k₀, lam r * wComp ⟨zs r, hzsMem r⟩ i := by
      simp [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hui]
    calc |∑ r : Fin k₀, lam r * wComp ⟨zs r, hzsMem r⟩ i|
        ≤ ∑ r : Fin k₀, |lam r * wComp ⟨zs r, hzsMem r⟩ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k₀, (κ₀ * (Bg * (m : ℝ))) * Wmax := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_of_pos (hlamPos r)]
          have hwLe : |wComp ⟨zs r, hzsMem r⟩ i| ≤ Wmax := by
            have h1 : |wComp ⟨zs r, hzsMem r⟩ i| ≤ ∑ j : Fin d, |wComp ⟨zs r, hzsMem r⟩ j| :=
              Finset.single_le_sum (f := fun j : Fin d => |wComp ⟨zs r, hzsMem r⟩ j|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            have h2 : (∑ j : Fin d, |wComp ⟨zs r, hzsMem r⟩ j|) ≤
                ∑ z : X₀, ∑ j : Fin d, |wComp z j| :=
              Finset.single_le_sum (f := fun z : X₀ => ∑ j : Fin d, |wComp z j|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ (⟨zs r, hzsMem r⟩ : X₀))
            have hWmaxDef : Wmax = 1 + ∑ z : X₀, ∑ j : Fin d, |wComp z j| := rfl
            linarith
          exact mul_le_mul (hlamBound r) hwLe (abs_nonneg _) (by positivity)
      _ = (k₀ : ℝ) * ((κ₀ * (Bg * (m : ℝ))) * Wmax) := by simp
      _ ≤ (d : ℝ) * ((κ₀ * (Bg * (m : ℝ))) * Wmax) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀) (by positivity)
      _ ≤ C₂ * (m : ℝ) := by
          dsimp [C₂]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨k₁, a₁, vs₁, hk₁, ha₁Pos, hvs₁Mem, huEq, _, hS₁⟩ :=
    hκ₁ u (C₂ * (m : ℝ)) (by positivity) huBound huMem
  let keep : Finset (Fin k₁) := Finset.univ.filter fun j => vs₁ j ∈ A.incSet
  let eKeep : keep ≃ Fin keep.card := Fintype.equivFinOfCardEq (Fintype.card_coe keep)
  have hkeepLe : keep.card ≤ d :=
    le_trans (by simpa using Finset.card_le_univ keep) hk₁
  refine ⟨keep.card, fun j => a₁ (eKeep.symm j).1, fun j => vs₁ (eKeep.symm j).1,
    hkeepLe, fun j => ha₁Pos _, fun j => (Finset.mem_filter.mp (eKeep.symm j).2).2, ?_, ?_⟩
  · intro i
    have hui : u i = ∑ j : Fin k₁, a₁ j * (vs₁ j i : ℝ) := by
      have := congrFun huEq i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hdropLe : u i ≤ ∑ j ∈ keep, a₁ j * (vs₁ j i : ℝ) := by
      rw [hui, ← Finset.sum_add_sum_compl keep (fun j => a₁ j * (vs₁ j i : ℝ))]
      have hcomplNonpos : ∑ j ∈ keepᶜ, a₁ j * (vs₁ j i : ℝ) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hnotA : vs₁ j ∉ A.incSet := by
          simp only [keep, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
        rcases augVASS_incSet_dichotomy A (A'.mem_incFinset.mp (hvs₁Mem j)) with hInA | ⟨r, hr⟩
        · exact absurd hInA hnotA
        · have hle0 : (vs₁ j i : ℝ) ≤ 0 := by
            rw [hr]; dsimp [negUnitVec]; split_ifs <;> norm_num
          exact mul_nonpos_of_nonneg_of_nonpos (ha₁Pos j).le hle0
      linarith
    have hreindex : ∑ j : Fin keep.card, a₁ (eKeep.symm j).1 * (vs₁ (eKeep.symm j).1 i : ℝ) =
        ∑ j ∈ keep, a₁ j * (vs₁ j i : ℝ) := by
      rw [← Finset.sum_coe_sort keep (fun j => a₁ j * (vs₁ j i : ℝ))]
      exact Fintype.sum_equiv eKeep.symm _ _ fun _ => rfl
    rw [hreindex]
    linarith [huComp i]
  · intro S i
    let S' : Finset (Fin k₁) := S.image fun j => (eKeep.symm j).1
    have hsumEq : ∑ j ∈ S, a₁ (eKeep.symm j).1 * (vs₁ (eKeep.symm j).1 i : ℝ) =
        ∑ j ∈ S', a₁ j * (vs₁ j i : ℝ) := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact eKeep.symm.injective (Subtype.ext hxy)
    rw [hsumEq]
    have habs := hS₁ S' i
    have hneg := neg_abs_le (∑ j ∈ S', a₁ j * (vs₁ j i : ℝ))
    dsimp [c]
    linarith

end Papers.arxiv_1804_10985
