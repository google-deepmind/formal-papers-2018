module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Valyuzhenich, Konstantin Vorob'ev,
   "Minimum supports of functions on the Hamming graphs with spectral constraints",
   arXiv:1807.09139v3, https://arxiv.org/abs/1807.09139, DOI:
   https://doi.org/10.1016/j.disc.2019.01.015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_09139.Constructions

/-!
# Discussion Examples and Sharpness Counterexamples

Formalizes Section 7 (`Discussion`, Remarks 1–3) of *Minimum supports of functions on the Hamming
graphs with spectral constraints* (`arXiv:1807.09139v3`), constructing the three explicit
functions $g$, $h$, and $v$ that witness the boundaries of the support bounds and
characterizations:

1. **Remark 1 (`exampleG`)**: a function $g : \Sigma_q^2 \to \mathbb{R}$ (for $q \ge 2$) in
   $U_{[1, 2]}(2, q)$ with $|g| = 2 = 2^1 (q - 1)^{2 - 2}$ such that
   $g_\sigma \notin F_2(2, q, 1, 2)$ for every $\sigma \in S_2$.
2. **Remark 2 (`exampleH1`, `exampleH2`, `exampleH`)**: a function $h : \Sigma_4^3 \to \mathbb{R}$
   in $U_2(3, 4)$ with $|h| = 12 = 2^2 (4 - 1)^{3 - 2}$ such that $h_\sigma \notin F_2(3, 4, 2, 2)$
   for every $\sigma \in S_3$.
3. **Remark 3 (`exampleV1`, `exampleV`)**: a function $v : \Sigma_3^3 \to \mathbb{R}$ in
   $U_2(3, 3)$ with $|v| = 6 < 8 = 2^2 (3 - 1)^{3 - 2}$, showing Theorem 3 fails at $q = 3$.

## Main declarations

- `Papers.arxiv_1807_09139.exampleG`, `Papers.arxiv_1807_09139.exampleG_eq`,
  `Papers.arxiv_1807_09139.exampleG_mem_eigenspaceSum`,
  `Papers.arxiv_1807_09139.ncard_support_exampleG`,
  `Papers.arxiv_1807_09139.exampleG_perm_not_mem_funcClassF2`.
- `Papers.arxiv_1807_09139.exampleH1`, `Papers.arxiv_1807_09139.exampleH2`,
  `Papers.arxiv_1807_09139.exampleH`, `Papers.arxiv_1807_09139.exampleH_mem_eigenspace`,
  `Papers.arxiv_1807_09139.ncard_support_exampleH`,
  `Papers.arxiv_1807_09139.exampleH_perm_not_mem_funcClassF2`.
- `Papers.arxiv_1807_09139.exampleV1`, `Papers.arxiv_1807_09139.exampleV`,
  `Papers.arxiv_1807_09139.exampleV_mem_eigenspace`,
  `Papers.arxiv_1807_09139.ncard_support_exampleV`,
  `Papers.arxiv_1807_09139.exampleV_lt_bound`.
- `Papers.arxiv_1807_09139.constructions_literal_c_zero_counterexample`.

## Source correspondence

- Section 7 (`MSV2.tex`, lines 448–529):
  - Remark 1 (`g`, lines 457–470): `exampleG`, `exampleG_eq`, `exampleG_mem_eigenspaceSum`,
    `ncard_support_exampleG`, `exampleG_perm_not_mem_funcClassF2`.
  - Remark 2 (`h_1`, `h_2`, `h`, lines 473–503): `exampleH1`, `exampleH2`, `exampleH`,
    `exampleH_mem_eigenspace`, `ncard_support_exampleH`, `exampleH_perm_not_mem_funcClassF2`.
  - Remark 3 (`v_1`, `v`, lines 506–528): `exampleV1`, `exampleV`, `exampleV_mem_eigenspace`,
    `ncard_support_exampleV`, `exampleV_lt_bound`.
- Section 3 (`MSV2.tex`, lines 171, 173):
  - Literal `c = 0` witness for `F₁`, `F₂`: `constructions_literal_c_zero_counterexample`.
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Remark 1: Non-uniqueness in $U_{[1, 2]}(2, q)$ -/

section Remark1

/-- Function `g` on `Fin 2 → Fin q`: for `2 ≤ q`, takes `1` at `(0, 0)`, `-1` at
`(q - 1, q - 1)`, and `0` elsewhere; totalized to `0` when `q ≤ 1`. -/
@[expose, nolint defsWithUnderscore] def exampleG (q : ℕ) : (Fin 2 → Fin q) → ℝ :=
  fun x ↦
    if h : 2 ≤ q then
      if x 0 = ⟨0, by omega⟩ ∧ x 1 = ⟨0, by omega⟩ then 1
      else if x 0 = ⟨q - 1, by omega⟩ ∧ x 1 = ⟨q - 1, by omega⟩ then -1
      else 0
    else 0

/-- Definitional expansion of `exampleG`. -/
theorem exampleG_def (q : ℕ) :
    exampleG q = fun x ↦
      if h : 2 ≤ q then
        if x 0 = ⟨0, by omega⟩ ∧ x 1 = ⟨0, by omega⟩ then 1
        else if x 0 = ⟨q - 1, by omega⟩ ∧ x 1 = ⟨q - 1, by omega⟩ then -1
        else 0
      else 0 := rfl

@[simp, grind =]
theorem exampleG_apply (q : ℕ) (x : Fin 2 → Fin q) :
    exampleG q x =
      if h : 2 ≤ q then
        if x 0 = ⟨0, by omega⟩ ∧ x 1 = ⟨0, by omega⟩ then 1
        else if x 0 = ⟨q - 1, by omega⟩ ∧ x 1 = ⟨q - 1, by omega⟩ then -1
        else 0
      else 0 := rfl

/-- Evaluation of `exampleG` when `2 ≤ q`. -/
theorem exampleG_apply_of_le {q : ℕ} (hq : 2 ≤ q) (x : Fin 2 → Fin q) :
    exampleG q x =
      if x 0 = ⟨0, by omega⟩ ∧ x 1 = ⟨0, by omega⟩ then 1
      else if x 0 = ⟨q - 1, by omega⟩ ∧ x 1 = ⟨q - 1, by omega⟩ then -1
      else 0 := by
  simp [exampleG_apply, hq]

private lemma zero_ne_pred_fin {q : ℕ} (hq : 2 ≤ q) :
    (⟨0, by omega⟩ : Fin q) ≠ ⟨q - 1, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h
  simp at this
  omega

/-- For `2 ≤ q`, `exampleG q` decomposes as
`a₂(0, q - 1) · a₄(0) + a₄(q - 1) · a₂(0, q - 1)`. -/
theorem exampleG_eq {q : ℕ} (hq : 2 ≤ q) :
    exampleG q =
      SimpleGraph.uniformHammingTensorFun (elemA2 q ⟨0, by omega⟩ ⟨q - 1, by omega⟩)
          (elemA4 q ⟨0, by omega⟩) +
        SimpleGraph.uniformHammingTensorFun (elemA4 q ⟨q - 1, by omega⟩)
          (elemA2 q ⟨0, by omega⟩ ⟨q - 1, by omega⟩) := by
  ext x
  rw [exampleG_apply_of_le hq]
  simp only [Pi.add_apply, SimpleGraph.uniformHammingTensorFun_apply, elemA2_apply, elemA4_apply]
  have hz_cast : x (Fin.castAdd 1 (0 : Fin 1)) = x 0 := congrArg x (Fin.ext rfl)
  have hz_nat : x (Fin.natAdd 1 (0 : Fin 1)) = x 1 := congrArg x (Fin.ext (by simp))
  rw [hz_cast, hz_nat]
  have hpoint : ∀ {z m : Fin q} (_ : z ≠ m) (a b : Fin q),
      (if a = z ∧ b = z then (1 : ℝ) else if a = m ∧ b = m then -1 else 0) =
        (if a = z then (1 : ℝ) else if a = m then -1 else 0) * (if b = z then 1 else 0) +
          (if a = m then 1 else 0) * (if b = z then 1 else if b = m then -1 else 0) := by
    intro z m hzm a b
    by_cases haz : a = z
    · by_cases hbz : b = z
      · simp [haz, hbz, hzm]
      · by_cases hbm : b = m <;> simp [haz, hzm, hbm]
    · by_cases ham : a = m
      · by_cases hbz : b = z
        · simp [ham, hbz, hzm, hzm.symm]
        · by_cases hbm : b = m <;> simp [ham, hzm.symm, hbz, hbm]
      · simp [haz, ham]
  exact hpoint (zero_ne_pred_fin hq) (x 0) (x 1)

/-- For every `q`, `exampleG q` belongs to `U_{[1, 2]}(2, q)`. -/
theorem exampleG_mem_eigenspaceSum (q : ℕ) :
    exampleG q ∈ SimpleGraph.uniformHammingEigenspaceSum 2 q 1 2 := by
  by_cases hq : 2 ≤ q
  · rw [exampleG_eq hq]
    let z : Fin q := ⟨0, by omega⟩
    let m : Fin q := ⟨q - 1, by omega⟩
    have ha2 : elemA2 q z m ∈ SimpleGraph.uniformHammingEigenspaceSum 1 q 1 1 := by
      rw [SimpleGraph.uniformHammingEigenspaceSum_self]
      exact elemA2_mem_eigenspace q (zero_ne_pred_fin hq)
    have ha4z : elemA4 q z ∈ SimpleGraph.uniformHammingEigenspaceSum 1 q 0 1 :=
      elemA4_mem_eigenspaceSum q z
    have ha4m : elemA4 q m ∈ SimpleGraph.uniformHammingEigenspaceSum 1 q 0 1 :=
      elemA4_mem_eigenspaceSum q m
    have ht1 : SimpleGraph.uniformHammingTensorFun (elemA2 q z m) (elemA4 q z) ∈
        SimpleGraph.uniformHammingEigenspaceSum 2 q 1 2 := by
      simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum ha2 ha4z
    have ht2 : SimpleGraph.uniformHammingTensorFun (elemA4 q m) (elemA2 q z m) ∈
        SimpleGraph.uniformHammingEigenspaceSum 2 q 1 2 := by
      simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum ha4m ha2
    exact Submodule.add_mem _ ht1 ht2
  · have hzero : exampleG q = 0 := by ext x; simp [exampleG_apply, hq]
    rw [hzero]
    exact Submodule.zero_mem _

/-- For `2 ≤ q`, `exampleG q` is nonzero. -/
theorem exampleG_ne_zero {q : ℕ} (hq : 2 ≤ q) : exampleG q ≠ 0 := by
  intro h
  have hv := congrFun h (fun _ ↦ ⟨0, by omega⟩)
  rw [exampleG_apply_of_le hq] at hv
  simp at hv

/-- For `2 ≤ q`, `exampleG q` has support cardinality `2`. -/
theorem ncard_support_exampleG {q : ℕ} (hq : 2 ≤ q) :
    (Function.support (exampleG q)).ncard = 2 := by
  classical
  let z : Fin q := ⟨0, by omega⟩
  let m : Fin q := ⟨q - 1, by omega⟩
  let p1 : Fin 2 → Fin q := ![z, z]
  let p2 : Fin 2 → Fin q := ![m, m]
  have hp12 : p1 ≠ p2 := fun h ↦ zero_ne_pred_fin hq (congrFun h 0)
  have hsupp : Function.support (exampleG q) = (({p1, p2} : Finset (Fin 2 → Fin q)) : Set _) := by
    ext x
    simp only [Function.mem_support, exampleG_apply_of_le hq, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxz : x 0 = z ∧ x 1 = z
      · left; ext i; fin_cases i <;> simp [p1, hxz.1, hxz.2, z]
      · by_cases hxm : x 0 = m ∧ x 1 = m
        · right; ext i; fin_cases i <;> simp [p2, hxm.1, hxm.2, m]
        · exfalso
          dsimp only [z, m] at hxz hxm
          simp [hxz, hxm] at hx
    · rintro (rfl | rfl)
      · simp [p1, z]
      · simp [p2, m, (zero_ne_pred_fin hq).symm]
  rw [hsupp, Set.ncard_coe_finset, Finset.card_pair hp12]

/-- For `2 ≤ q`, `exampleG q` attains the support bound `2 ^ 1 * (q - 1) ^ (2 - 2)`. -/
theorem ncard_support_exampleG_eq_bound {q : ℕ} (hq : 2 ≤ q) :
    (Function.support (exampleG q)).ncard = 2 ^ 1 * (q - 1) ^ (2 - 2) := by
  rw [ncard_support_exampleG hq]
  simp

/-- For `2 ≤ q`, no coordinate permutation of `exampleG q` lies in `F₂(2, q, 1, 2)`. -/
theorem exampleG_perm_not_mem_funcClassF2 {q : ℕ} (hq : 2 ≤ q) (σ : Equiv.Perm (Fin 2)) :
    SimpleGraph.uniformHammingPerm (exampleG q) σ ∉ funcClassF2 2 q 1 2 := by
  intro hf
  rcases hf with ⟨_, _, _, c, g, h, v, _, _, _, hv, heq⟩
  obtain ⟨s, hs⟩ := (mem_setA4_iff q (v 0)).mp (hv 0)
  have hvan_const : ∀ a : Fin q, a ≠ s →
      SimpleGraph.uniformHammingPerm (exampleG q) σ (fun _ ↦ a) = 0 := fun a has ↦ by
    rw [heq]
    simp only [recastFun_apply, Pi.smul_apply, smul_eq_mul,
      SimpleGraph.uniformHammingTensorFun_apply, tensorProdTwo_apply, tensorProdOne_apply]
    have hv0 : v ⟨0, by decide⟩ (fun _ ↦ a) = 0 := by
      have h0 : (⟨0, by decide⟩ : Fin (2 - 1)) = 0 := rfl
      rw [h0, hs, elemA4_apply]
      simp [has]
    have hprod : (∏ t : Fin (2 - 1), v t fun _ ↦ a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, by decide⟩ : Fin (2 - 1))) hv0
    rw [hprod, mul_zero, mul_zero]
  let z : Fin q := ⟨0, by omega⟩
  let m : Fin q := ⟨q - 1, by omega⟩
  have hqm : q - 1 ≠ 0 := by omega
  have hzs : z = s := by
    by_contra hne
    have h0 := hvan_const z hne
    rw [SimpleGraph.uniformHammingPerm_apply, exampleG_apply_of_le hq] at h0
    simp [z] at h0
  have hms : m = s := by
    by_contra hne
    have h0 := hvan_const m hne
    rw [SimpleGraph.uniformHammingPerm_apply, exampleG_apply_of_le hq] at h0
    simp [m, hqm] at h0
  exact zero_ne_pred_fin hq (hzs.trans hms.symm)

end Remark1

/-! ### 2. Neighbor-Sum and Vector-Indexing Helpers on $H(3, q)$ -/

private lemma vec2_eval {α : Type*} (a b : α) :
    (![a, b] 0 = a) ∧ (![a, b] 1 = b) := ⟨rfl, rfl⟩

private lemma vec3_eval {α : Type*} (a b c : α) :
    (![a, b, c] 0 = a) ∧ (![a, b, c] 1 = b) ∧ (![a, b, c] 2 = c) := ⟨rfl, rfl, rfl⟩

private lemma insertNth_two_eval {α : Type*} (k : α) (y : Fin 2 → α) :
    (Fin.insertNth (α := fun _ ↦ α) 2 k y 0 = y 0) ∧
      (Fin.insertNth (α := fun _ ↦ α) 2 k y 1 = y 1) ∧
      (Fin.insertNth (α := fun _ ↦ α) 2 k y 2 = k) := by
  refine ⟨?_, ?_, Fin.insertNth_apply_same (α := fun _ ↦ α) 2 k y⟩
  · change Fin.insertNth (α := fun _ ↦ α) 2 k y ((2 : Fin 3).succAbove 0) = y 0
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) 2 k y 0
  · change Fin.insertNth (α := fun _ ↦ α) 2 k y ((2 : Fin 3).succAbove 1) = y 1
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) 2 k y 1

private lemma sum_neighborFinset_fin3 {q : ℕ} (f : (Fin 3 → Fin q) → ℝ) (x : Fin 3 → Fin q) :
    ∑ y ∈ (SimpleGraph.uniformHammingGraph 3 q).neighborFinset x, f y =
      (∑ a : Fin q, f ![a, x 1, x 2]) + (∑ b : Fin q, f ![x 0, b, x 2]) +
        (∑ c : Fin q, f ![x 0, x 1, c]) - 3 * f x := by
  classical
  have hpart : (SimpleGraph.uniformHammingGraph 3 q).neighborFinset x =
      Finset.univ.biUnion fun i : Fin 3 ↦
        (Finset.univ.erase (x i)).image (Function.update x i) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    change (SimpleGraph.piHammingGraph fun _ : Fin 3 ↦ Fin q).Adj x y ↔ _
    rw [SimpleGraph.piHammingGraph_adj_iff_exists_update]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      and_true]
    exact ⟨fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩, fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩⟩
  have hdisj : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun i ↦ (Finset.univ.erase (x i)).image (Function.update x i)) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      obtain ⟨a₁, ha₁_mem, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨a₂, -, h₂⟩ := Finset.mem_image.mp hy₂
      have hval := congrFun h₂ i₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact (Finset.mem_erase.mp ha₁_mem).1 hval.symm
  rw [hpart, Finset.sum_biUnion hdisj]
  have himg : ∀ i : Fin 3,
      ∑ y ∈ (Finset.univ.erase (x i)).image (Function.update x i), f y =
        ∑ a ∈ Finset.univ.erase (x i), f (Function.update x i a) := fun i ↦
    Finset.sum_image fun _ _ _ _ h ↦ Function.update_injective x i h
  simp_rw [himg]
  have hfiber : ∀ i : Fin 3,
      ∑ a ∈ Finset.univ.erase (x i), f (Function.update x i a) =
        (∑ a : Fin q, f (Function.update x i a)) - f x := fun i ↦ by
    have hadd := Finset.add_sum_erase Finset.univ (fun a ↦ f (Function.update x i a))
      (Finset.mem_univ (x i))
    rw [Function.update_eq_self] at hadd
    linarith
  simp_rw [hfiber, Fin.sum_univ_three]
  have h0 : ∀ a : Fin q, Function.update x 0 a = ![a, x 1, x 2] := fun a ↦
    funext fun i ↦ by fin_cases i <;> simp
  have h1 : ∀ b : Fin q, Function.update x 1 b = ![x 0, b, x 2] := fun b ↦
    funext fun i ↦ by fin_cases i <;> simp
  have h2 : ∀ c : Fin q, Function.update x 2 c = ![x 0, x 1, c] := fun c ↦
    funext fun i ↦ by fin_cases i <;> simp
  simp_rw [h0, h1, h2]
  ring

/-! ### 3. Remark 2: Non-uniqueness in $U_2(3, 4)$ -/

section Remark2

/-- Auxiliary function `h₁` on `Fin 2 → Fin 4`: `-1` at `(0, 0)`, `1` at `(2, 2)`, `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] def exampleH1 : (Fin 2 → Fin 4) → ℝ :=
  fun x ↦
    if x 0 = 0 ∧ x 1 = 0 then -1
    else if x 0 = 2 ∧ x 1 = 2 then 1
    else 0

/-- Definitional expansion of `exampleH1`. -/
theorem exampleH1_def :
    exampleH1 = fun x ↦
      if x 0 = 0 ∧ x 1 = 0 then -1
      else if x 0 = 2 ∧ x 1 = 2 then 1
      else 0 := rfl

@[simp, grind =]
theorem exampleH1_apply (x : Fin 2 → Fin 4) :
    exampleH1 x =
      if x 0 = 0 ∧ x 1 = 0 then -1
      else if x 0 = 2 ∧ x 1 = 2 then 1
      else 0 := rfl

/-- Support cardinality of `exampleH1` equals `2`. -/
@[simp]
theorem ncard_support_exampleH1 : (Function.support exampleH1).ncard = 2 := by
  have hsupp : Function.support exampleH1 =
      (({![0, 0], ![2, 2]} : Finset (Fin 2 → Fin 4)) : Set _) := by
    ext x
    simp only [Function.mem_support, exampleH1_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    have hveq : ∀ a b c d : Fin 4, (![a, b] = ![c, d]) ↔ (a = c ∧ b = d) := fun a b c d ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
    simp only [hveq]
    have hfin : ∀ a b : Fin 4,
        (¬ (if a = 0 ∧ b = 0 then (-1 : ℝ) else if a = 2 ∧ b = 2 then 1 else 0) = 0) ↔
          (a = 0 ∧ b = 0 ∨ a = 2 ∧ b = 2) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    exact hfin (x 0) (x 1)
  rw [hsupp, Set.ncard_coe_finset, Finset.card_pair (by decide)]

/-- Auxiliary function `h₂` on `Fin 2 → Fin 4`: `1` when `x 0 = 0` and `x 1 ∈ {1, 3}`, `-1` when
`x 1 = 2` and `x 0 ∈ {1, 3}`, and `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] def exampleH2 : (Fin 2 → Fin 4) → ℝ :=
  fun x ↦
    if x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = 3) then 1
    else if x 1 = 2 ∧ (x 0 = 1 ∨ x 0 = 3) then -1
    else 0

/-- Definitional expansion of `exampleH2`. -/
theorem exampleH2_def :
    exampleH2 = fun x ↦
      if x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = 3) then 1
      else if x 1 = 2 ∧ (x 0 = 1 ∨ x 0 = 3) then -1
      else 0 := rfl

@[simp, grind =]
theorem exampleH2_apply (x : Fin 2 → Fin 4) :
    exampleH2 x =
      if x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = 3) then 1
      else if x 1 = 2 ∧ (x 0 = 1 ∨ x 0 = 3) then -1
      else 0 := rfl

/-- Support cardinality of `exampleH2` equals `4`. -/
@[simp]
theorem ncard_support_exampleH2 : (Function.support exampleH2).ncard = 4 := by
  have hsupp : Function.support exampleH2 =
      (({![0, 1], ![0, 3], ![1, 2], ![3, 2]} : Finset (Fin 2 → Fin 4)) : Set _) := by
    ext x
    simp only [Function.mem_support, exampleH2_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    have hveq : ∀ a b c d : Fin 4, (![a, b] = ![c, d]) ↔ (a = c ∧ b = d) := fun a b c d ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
    simp only [hveq]
    have hfin : ∀ a b : Fin 4,
        (¬ (if a = 0 ∧ (b = 1 ∨ b = 3) then (1 : ℝ)
            else if b = 2 ∧ (a = 1 ∨ a = 3) then -1 else 0) = 0) ↔
          (a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 2 ∨ a = 3 ∧ b = 2) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    exact hfin (x 0) (x 1)
  rw [hsupp, Set.ncard_coe_finset]
  decide

/-- Counterexample function `h` on `Fin 3 → Fin 4`: slices along coordinate `2` are `exampleH1`
at `0, 1`, `exampleH2` at `2`, and swapped `exampleH2` at `3`. -/
@[expose, nolint defsWithUnderscore] def exampleH : (Fin 3 → Fin 4) → ℝ :=
  fun x ↦
    if x 2 = 0 ∨ x 2 = 1 then exampleH1 ![x 0, x 1]
    else if x 2 = 2 then exampleH2 ![x 0, x 1]
    else exampleH2 ![x 1, x 0]

/-- Definitional expansion of `exampleH`. -/
theorem exampleH_def :
    exampleH = fun x ↦
      if x 2 = 0 ∨ x 2 = 1 then exampleH1 ![x 0, x 1]
      else if x 2 = 2 then exampleH2 ![x 0, x 1]
      else exampleH2 ![x 1, x 0] := rfl

@[simp, grind =]
theorem exampleH_apply (x : Fin 3 → Fin 4) :
    exampleH x =
      if x 2 = 0 ∨ x 2 = 1 then exampleH1 ![x 0, x 1]
      else if x 2 = 2 then exampleH2 ![x 0, x 1]
      else exampleH2 ![x 1, x 0] := rfl

private def exampleH1Int (a b : Fin 4) : ℤ :=
  if a = 0 ∧ b = 0 then -1 else if a = 2 ∧ b = 2 then 1 else 0

private def exampleH2Int (a b : Fin 4) : ℤ :=
  if a = 0 ∧ (b = 1 ∨ b = 3) then 1 else if b = 2 ∧ (a = 1 ∨ a = 3) then -1 else 0

private def exampleHInt (a b c : Fin 4) : ℤ :=
  if c = 0 ∨ c = 1 then exampleH1Int a b
  else if c = 2 then exampleH2Int a b
  else exampleH2Int b a

private lemma exampleH_eq_intCast (a b c : Fin 4) :
    exampleH ![a, b, c] = (exampleHInt a b c : ℝ) := by
  simp only [exampleH_apply, exampleH1_apply, exampleH2_apply, exampleHInt, exampleH1Int,
    exampleH2Int, vec3_eval, vec2_eval]
  split_ifs <;> norm_num

/-- `exampleH` is a `λ₂(3, 4)`-eigenfunction, i.e., `exampleH ∈ U_2(3, 4)`. -/
theorem exampleH_mem_eigenspace :
    exampleH ∈ SimpleGraph.uniformHammingEigenspace 3 4 2 := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have heig : SimpleGraph.uniformHammingEigenvalue 3 4 2 = 1 := by
    simp [SimpleGraph.uniformHammingEigenvalue_def]; norm_num
  rw [heig, one_mul, sum_neighborFinset_fin3]
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  conv_rhs => rw [hx]
  conv_lhs => arg 2; arg 2; rw [hx]
  simp_rw [exampleH_eq_intCast]
  have hint : ∀ a b c : Fin 4,
      (∑ a' : Fin 4, exampleHInt a' b c) + (∑ b' : Fin 4, exampleHInt a b' c) +
          (∑ c' : Fin 4, exampleHInt a b c') - 3 * exampleHInt a b c =
        exampleHInt a b c := by
    decide
  exact_mod_cast hint (x 0) (x 1) (x 2)

/-- `exampleH` belongs to `U_{[2, 2]}(3, 4)`. -/
theorem exampleH_mem_eigenspaceSum :
    exampleH ∈ SimpleGraph.uniformHammingEigenspaceSum 3 4 2 2 := by
  rw [SimpleGraph.uniformHammingEigenspaceSum_self]
  exact exampleH_mem_eigenspace

/-- `exampleH` is nonzero. -/
theorem exampleH_ne_zero : exampleH ≠ 0 := by
  intro h
  have hv := congrFun h ![0, 0, 0]
  rw [exampleH_eq_intCast] at hv
  simp [exampleHInt, exampleH1Int] at hv

/-- `exampleH` has support cardinality `12`. -/
@[simp]
theorem ncard_support_exampleH : (Function.support exampleH).ncard = 12 := by
  rw [SimpleGraph.sum_ncard_support_uniformHammingSlice exampleH 2, Fin.sum_univ_four]
  have hs0 : SimpleGraph.uniformHammingSlice exampleH 2 0 = exampleH1 := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleH_apply, insertNth_two_eval]
  have hs1 : SimpleGraph.uniformHammingSlice exampleH 2 1 = exampleH1 := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleH_apply, insertNth_two_eval]
  have hs2 : SimpleGraph.uniformHammingSlice exampleH 2 2 = exampleH2 := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleH_apply, insertNth_two_eval]
  have hs3 : SimpleGraph.uniformHammingSlice exampleH 2 3 =
      SimpleGraph.uniformHammingPerm exampleH2 (Equiv.swap 0 1) := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleH_apply, insertNth_two_eval,
      SimpleGraph.uniformHammingPerm_apply]
  rw [hs0, hs1, hs2, hs3, SimpleGraph.ncard_support_uniformHammingPerm, ncard_support_exampleH1,
    ncard_support_exampleH2]

/-- `exampleH` attains the support bound `2 ^ 2 * (4 - 1) ^ (3 - 2)`. -/
theorem ncard_support_exampleH_eq_bound :
    (Function.support exampleH).ncard = 2 ^ 2 * (4 - 1) ^ (3 - 2) := by
  rw [ncard_support_exampleH]
  norm_num

/-- Every coordinate slice of `exampleH` is nonzero. -/
theorem exampleH_slice_ne_zero (r : Fin 3) (a : Fin 4) :
    SimpleGraph.uniformHammingSlice exampleH r a ≠ 0 := by
  have hex : ∃ u v w : Fin 4, ![u, v, w] r = a ∧ exampleH ![u, v, w] ≠ 0 := by
    simp_rw [exampleH_eq_intCast, ne_eq, Int.cast_eq_zero]
    fin_cases r <;> fin_cases a
    · exact ⟨0, 0, 0, by decide⟩
    · exact ⟨1, 2, 2, by decide⟩
    · exact ⟨2, 2, 0, by decide⟩
    · exact ⟨3, 2, 2, by decide⟩
    · exact ⟨0, 0, 0, by decide⟩
    · exact ⟨0, 1, 2, by decide⟩
    · exact ⟨2, 2, 0, by decide⟩
    · exact ⟨0, 3, 2, by decide⟩
    · exact ⟨0, 0, 0, by decide⟩
    · exact ⟨0, 0, 1, by decide⟩
    · exact ⟨0, 1, 2, by decide⟩
    · exact ⟨1, 0, 3, by decide⟩
  obtain ⟨u, v, w, hza, hnz⟩ := hex
  let z : Fin 3 → Fin 4 := ![u, v, w]
  intro h
  have h0 := congrFun h (Fin.removeNth r z)
  rw [SimpleGraph.uniformHammingSlice_apply] at h0
  have hza' : z r = a := hza
  rw [← hza', Fin.insertNth_self_removeNth] at h0
  exact hnz h0

/-- No coordinate permutation of `exampleH` lies in `F₂(3, 4, 2, 2)`. -/
theorem exampleH_perm_not_mem_funcClassF2 (σ : Equiv.Perm (Fin 3)) :
    SimpleGraph.uniformHammingPerm exampleH σ ∉ funcClassF2 3 4 2 2 := by
  intro hf
  rcases hf with ⟨_, _, _, c, g, h, v, _, _, hh, _, heq⟩
  obtain ⟨k, m, _, hkm⟩ := (mem_setA2_iff 4 (h 0)).mp (hh 0)
  have hex : ∃ a : Fin 4, a ≠ k ∧ a ≠ m := by
    fin_cases k <;> fin_cases m
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨a, hak, ham⟩ := hex
  have hvan : ∀ x : Fin 3 → Fin 4, x 2 = a →
      SimpleGraph.uniformHammingPerm exampleH σ x = 0 := fun x hx2 ↦ by
    have hh0 : (h 0 fun j : Fin 1 ↦ x (Fin.natAdd 2 j)) = 0 := by
      have harg : (fun j : Fin 1 ↦ x (Fin.natAdd 2 j)) = fun _ ↦ a := by
        ext j
        rw [Fin.fin_one_eq_zero j]
        have h2 : Fin.natAdd 2 (0 : Fin 1) = (2 : Fin 3) := Fin.ext (by simp)
        rw [h2]
        exact congrArg Fin.val hx2
      rw [harg, hkm, elemA2_apply]
      simp [hak, ham]
    rw [heq]
    simp [hh0]
  have hslice : SimpleGraph.uniformHammingSlice exampleH (σ.symm 2) a = 0 := by
    ext y
    rw [SimpleGraph.uniformHammingSlice_apply]
    let x : Fin 3 → Fin 4 :=
      fun i ↦ Fin.insertNth (α := fun _ ↦ Fin 4) (σ.symm 2) a y (σ.symm i)
    have hx2 : x 2 = a := by simp [x]
    have h0 := hvan x hx2
    rw [SimpleGraph.uniformHammingPerm_apply] at h0
    have harg : (fun i ↦ x (σ i)) = Fin.insertNth (α := fun _ ↦ Fin 4) (σ.symm 2) a y := by
      ext i; simp [x]
    rwa [harg] at h0
  exact exampleH_slice_ne_zero (σ.symm 2) a hslice

end Remark2

/-! ### 4. Remark 3: Failure of the Support Lower Bound for $q = 3$ -/

section Remark3

/-- Auxiliary function `v₁` on `Fin 2 → Fin 3`: `1` at `(0, 0)`, `-1` at `(1, 2)`, `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] def exampleV1 : (Fin 2 → Fin 3) → ℝ :=
  fun x ↦
    if x 0 = 0 ∧ x 1 = 0 then 1
    else if x 0 = 1 ∧ x 1 = 2 then -1
    else 0

/-- Definitional expansion of `exampleV1`. -/
theorem exampleV1_def :
    exampleV1 = fun x ↦
      if x 0 = 0 ∧ x 1 = 0 then 1
      else if x 0 = 1 ∧ x 1 = 2 then -1
      else 0 := rfl

@[simp, grind =]
theorem exampleV1_apply (x : Fin 2 → Fin 3) :
    exampleV1 x =
      if x 0 = 0 ∧ x 1 = 0 then 1
      else if x 0 = 1 ∧ x 1 = 2 then -1
      else 0 := rfl

/-- Support cardinality of `exampleV1` equals `2`. -/
@[simp]
theorem ncard_support_exampleV1 : (Function.support exampleV1).ncard = 2 := by
  have hsupp : Function.support exampleV1 =
      (({![0, 0], ![1, 2]} : Finset (Fin 2 → Fin 3)) : Set _) := by
    ext x
    simp only [Function.mem_support, exampleV1_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    have hveq : ∀ a b c d : Fin 3, (![a, b] = ![c, d]) ↔ (a = c ∧ b = d) := fun a b c d ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
    simp only [hveq]
    have hfin : ∀ a b : Fin 3,
        (¬ (if a = 0 ∧ b = 0 then (1 : ℝ) else if a = 1 ∧ b = 2 then -1 else 0) = 0) ↔
          (a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 2) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    exact hfin (x 0) (x 1)
  rw [hsupp, Set.ncard_coe_finset, Finset.card_pair (by decide)]

/-- Counterexample function `v` on `Fin 3 → Fin 3`: shifts `exampleV1` cyclically along
coordinate `2` (`v₁(x + z, y + z)`). -/
@[expose, nolint defsWithUnderscore] def exampleV : (Fin 3 → Fin 3) → ℝ :=
  fun x ↦
    if x 2 = 0 then exampleV1 ![x 0, x 1]
    else if x 2 = 1 then exampleV1 ![x 0 + 1, x 1 + 1]
    else exampleV1 ![x 0 + 2, x 1 + 2]

/-- Definitional expansion of `exampleV`. -/
theorem exampleV_def :
    exampleV = fun x ↦
      if x 2 = 0 then exampleV1 ![x 0, x 1]
      else if x 2 = 1 then exampleV1 ![x 0 + 1, x 1 + 1]
      else exampleV1 ![x 0 + 2, x 1 + 2] := rfl

@[simp, grind =]
theorem exampleV_apply (x : Fin 3 → Fin 3) :
    exampleV x =
      if x 2 = 0 then exampleV1 ![x 0, x 1]
      else if x 2 = 1 then exampleV1 ![x 0 + 1, x 1 + 1]
      else exampleV1 ![x 0 + 2, x 1 + 2] := rfl

private def exampleV1Int (a b : Fin 3) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 2 then -1 else 0

private def exampleVInt (a b c : Fin 3) : ℤ :=
  if c = 0 then exampleV1Int a b
  else if c = 1 then exampleV1Int (a + 1) (b + 1)
  else exampleV1Int (a + 2) (b + 2)

private lemma exampleV_eq_intCast (a b c : Fin 3) :
    exampleV ![a, b, c] = (exampleVInt a b c : ℝ) := by
  simp only [exampleV_apply, exampleV1_apply, exampleVInt, exampleV1Int, vec3_eval, vec2_eval]
  split_ifs <;> norm_num

/-- `exampleV` is a `λ₂(3, 3)`-eigenfunction, i.e., `exampleV ∈ U_2(3, 3)`. -/
theorem exampleV_mem_eigenspace :
    exampleV ∈ SimpleGraph.uniformHammingEigenspace 3 3 2 := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have heig : SimpleGraph.uniformHammingEigenvalue 3 3 2 = 0 := by
    simp [SimpleGraph.uniformHammingEigenvalue_def]; norm_num
  rw [heig, zero_mul, sum_neighborFinset_fin3]
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  conv_lhs => arg 2; arg 2; rw [hx]
  simp_rw [exampleV_eq_intCast]
  have hint : ∀ a b c : Fin 3,
      (∑ a' : Fin 3, exampleVInt a' b c) + (∑ b' : Fin 3, exampleVInt a b' c) +
          (∑ c' : Fin 3, exampleVInt a b c') - 3 * exampleVInt a b c = 0 := by
    decide
  exact_mod_cast hint (x 0) (x 1) (x 2)

/-- `exampleV` belongs to `U_{[2, 2]}(3, 3)`. -/
theorem exampleV_mem_eigenspaceSum :
    exampleV ∈ SimpleGraph.uniformHammingEigenspaceSum 3 3 2 2 := by
  rw [SimpleGraph.uniformHammingEigenspaceSum_self]
  exact exampleV_mem_eigenspace

/-- `exampleV` is nonzero. -/
theorem exampleV_ne_zero : exampleV ≠ 0 := by
  intro h
  have hv := congrFun h ![0, 0, 0]
  rw [exampleV_eq_intCast] at hv
  simp [exampleVInt, exampleV1Int] at hv

private lemma ncard_support_comp_shift (d : Fin 3) :
    (Function.support (fun y : Fin 2 → Fin 3 ↦ exampleV1 ![y 0 + d, y 1 + d])).ncard = 2 := by
  let e : (Fin 2 → Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun y ↦ ![y 0 + d, y 1 + d]
      invFun := fun y ↦ ![y 0 - d, y 1 - d]
      left_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> simp
      right_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> simp }
  have hpre : Function.support (fun y : Fin 2 → Fin 3 ↦ exampleV1 ![y 0 + d, y 1 + d]) =
      e ⁻¹' Function.support exampleV1 := by
    ext y; simp [Function.mem_support, e]
  rw [hpre]
  have hcongr : (e ⁻¹' Function.support exampleV1).ncard = (Function.support exampleV1).ncard :=
    Set.ncard_congr (fun x _ ↦ e x) (fun _ hx ↦ hx) (fun _ _ _ _ h ↦ e.injective h)
      fun y hy ↦ ⟨e.symm y, by rw [Set.mem_preimage, e.apply_symm_apply]; exact hy, by simp⟩
  rw [hcongr, ncard_support_exampleV1]

/-- `exampleV` has support cardinality `6`. -/
@[simp]
theorem ncard_support_exampleV : (Function.support exampleV).ncard = 6 := by
  rw [SimpleGraph.sum_ncard_support_uniformHammingSlice exampleV 2, Fin.sum_univ_three]
  have hs0 : SimpleGraph.uniformHammingSlice exampleV 2 0 = exampleV1 := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleV_apply, insertNth_two_eval]
  have hs1 : SimpleGraph.uniformHammingSlice exampleV 2 1 =
      fun y : Fin 2 → Fin 3 ↦ exampleV1 ![y 0 + 1, y 1 + 1] := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleV_apply, insertNth_two_eval]
  have hs2 : SimpleGraph.uniformHammingSlice exampleV 2 2 =
      fun y : Fin 2 → Fin 3 ↦ exampleV1 ![y 0 + 2, y 1 + 2] := by
    ext y
    simp [SimpleGraph.uniformHammingSlice_apply, exampleV_apply, insertNth_two_eval]
  rw [hs0, hs1, hs2, ncard_support_exampleV1, ncard_support_comp_shift 1,
    ncard_support_comp_shift 2]

/-- `exampleV` has support strictly smaller than `2 ^ 2 * (3 - 1) ^ (3 - 2) = 8`, showing the
lower bound fails for `q = 3`. -/
theorem exampleV_lt_bound : (Function.support exampleV).ncard < 2 ^ 2 * (3 - 1) ^ (3 - 2) := by
  rw [ncard_support_exampleV]
  norm_num

end Remark3

section LiteralWitness

/-- Witness showing that `c ≠ 0` is required in the definitions of `F₁(n, q, i, j)` and
`F₂(n, q, i, j)` (`MSV2.tex`, lines 171 and 173): taking `c = 0` produces the zero function, whose
support cardinality `0` contradicts both formulas in Lemma 2 whenever `q ≥ 2`. -/
theorem constructions_literal_c_zero_counterexample {n q i j : ℕ} (hq : 2 ≤ q) (hij : i ≤ j) :
    ((hn : i + j ≤ n) →
      ∃ (g : Fin i → (Fin 2 → Fin q) → ℝ)
        (h : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ)
        (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
        (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA3 q) ∧ (∀ s, v s ∈ setA4 q) ∧
          let f₀ : (Fin n → Fin q) → ℝ :=
            recastFun (by omega : (2 * i + (n - i - j)) + (j - i) = n)
              ((0 : ℝ) • SimpleGraph.uniformHammingTensorFun
                (SimpleGraph.uniformHammingTensorFun
                  (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
                (tensorProdOne (j - i) v))
          f₀ = 0 ∧ f₀ ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
            (Function.support f₀).ncard ≠ 2 ^ i * (q - 1) ^ i * q ^ (n - i - j)) ∧
    ((hjn : j ≤ n) → (hn : n < i + j) →
      ∃ (g : Fin (n - j) → (Fin 2 → Fin q) → ℝ)
        (h : Fin (i + j - n) → (Fin 1 → Fin q) → ℝ)
        (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
        (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA2 q) ∧ (∀ s, v s ∈ setA4 q) ∧
          let f₀ : (Fin n → Fin q) → ℝ :=
            recastFun (by omega : (2 * (n - j) + (i + j - n)) + (j - i) = n)
              ((0 : ℝ) • SimpleGraph.uniformHammingTensorFun
                (SimpleGraph.uniformHammingTensorFun
                  (tensorProdTwo (n - j) g) (tensorProdOne (i + j - n) h))
                (tensorProdOne (j - i) v))
          f₀ = 0 ∧ f₀ ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
            (Function.support f₀).ncard ≠ 2 ^ i * (q - 1) ^ (n - j)) := by
  have hq0 : (0 : ℕ) < q := by omega
  have hq1 : 0 < q - 1 := by omega
  let a0 : Fin q := ⟨0, hq0⟩
  let a1 : Fin q := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := fun h ↦ by
    have := congrArg Fin.val h
    simp [a0, a1] at this
  refine ⟨fun hn ↦ ?_, fun hjn hn ↦ ?_⟩
  · refine ⟨fun _ ↦ elemA1 q a0 a0, fun _ ↦ elemA3 q, fun _ ↦ elemA4 q a0,
      fun _ ↦ (mem_setA1_iff q _).mpr ⟨a0, a0, rfl⟩,
      fun _ ↦ (mem_setA3_iff q _).mpr rfl,
      fun _ ↦ (mem_setA4_iff q _).mpr ⟨a0, rfl⟩, ?_⟩
    have hf0 : recastFun (by omega : (2 * i + (n - i - j)) + (j - i) = n)
        ((0 : ℝ) • SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingTensorFun
            (tensorProdTwo i (fun _ ↦ elemA1 q a0 a0))
            (tensorProdOne (n - i - j) (fun _ ↦ elemA3 q)))
          (tensorProdOne (j - i) (fun _ ↦ elemA4 q a0))) = 0 := by
      rw [recastFun_smul, zero_smul]
    refine ⟨hf0, hf0 ▸ Submodule.zero_mem _, ?_⟩
    rw [hf0, Function.support_zero, Set.ncard_empty]
    exact ne_of_lt (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hq1 _))
      (pow_pos hq0 _))
  · refine ⟨fun _ ↦ elemA1 q a0 a0, fun _ ↦ elemA2 q a0 a1, fun _ ↦ elemA4 q a0,
      fun _ ↦ (mem_setA1_iff q _).mpr ⟨a0, a0, rfl⟩,
      fun _ ↦ (mem_setA2_iff q _).mpr ⟨a0, a1, ha01, rfl⟩,
      fun _ ↦ (mem_setA4_iff q _).mpr ⟨a0, rfl⟩, ?_⟩
    have hf0 : recastFun (by omega : (2 * (n - j) + (i + j - n)) + (j - i) = n)
        ((0 : ℝ) • SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingTensorFun
            (tensorProdTwo (n - j) (fun _ ↦ elemA1 q a0 a0))
            (tensorProdOne (i + j - n) (fun _ ↦ elemA2 q a0 a1)))
          (tensorProdOne (j - i) (fun _ ↦ elemA4 q a0))) = 0 := by
      rw [recastFun_smul, zero_smul]
    refine ⟨hf0, hf0 ▸ Submodule.zero_mem _, ?_⟩
    rw [hf0, Function.support_zero, Set.ncard_empty]
    exact ne_of_lt (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hq1 _))

end LiteralWitness

end Papers.arxiv_1807_09139
