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
public import Papers.arxiv_1807_09139.Reduction

/-!
# Small-Range Base Cases and Normalization Helpers

Provides coordinate-slice normalization lemmas, the base case $n = 2, i = j = 1, q \ge 3$,
and the characterization at $i = 0$ (Lemma 7, `lemma_1_1`) for Section 5 (Case $i + j \le n$) of
*Minimum supports of functions on the Hamming graphs with spectral constraints*
(`arXiv:1807.09139v3`).

## Main declarations

- `Papers.arxiv_1807_09139.liftLastPerm`: lifts a permutation of `Fin n` to `Fin (n + 1)`
  fixing `Fin.last n`.
- `Papers.arxiv_1807_09139.base_case_two_one_one`: elementary support bound and $F_1(2, q, 1, 1)$
  characterization for $q \ge 3$.
- `Papers.arxiv_1807_09139.lemma_1_1`: Lemma 7, sharp support bound and $F_1(n, q, 0, j)$
  characterization at $i = 0$.

## Source correspondence

- Section 5, Case $i + j \le n$ (`MSV2.tex`, lines 248–288):
  - Lemma 7 (lines 262–285): `lemma_1_1`.
  - Base case $n = 2, i = j = 1$ (line 287, citing Valyuzhenich 2017, Theorem 3):
    `base_case_two_one_one`.
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Auxiliary Spectral, Constant, Slice, and Normalization Lemmas -/

section Helpers

private lemma uniformHammingEigenspaceSum_neg_one_left (n q : ℕ) (j : ℤ) :
    SimpleGraph.uniformHammingEigenspaceSum n q (-1) j =
      SimpleGraph.uniformHammingEigenspaceSum n q 0 j := by
  by_cases hj : 0 ≤ j
  · have hIcc : Finset.Icc (-1 : ℤ) j = insert (-1 : ℤ) (Finset.Icc 0 j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [SimpleGraph.uniformHammingEigenspaceSum_def,
      SimpleGraph.uniformHammingEigenspaceSum_def, hIcc, Finset.iSup_insert,
      SimpleGraph.uniformHammingEigenspace_of_neg (by omega), bot_sup_eq]
  · by_cases hj1 : j = -1
    · subst hj1
      rw [SimpleGraph.uniformHammingEigenspaceSum_self,
        SimpleGraph.uniformHammingEigenspace_of_neg (by omega),
        SimpleGraph.uniformHammingEigenspaceSum_of_lt n q (by omega)]
    · rw [SimpleGraph.uniformHammingEigenspaceSum_of_lt n q (by omega),
        SimpleGraph.uniformHammingEigenspaceSum_of_lt n q (by omega)]

private lemma const_mem_uniformHammingEigenspace_zero (n q : ℕ) (c : ℝ) :
    (fun _ : Fin n → Fin q ↦ c) ∈ SimpleGraph.uniformHammingEigenspace n q 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [SimpleGraph.uniformHammingEigenspace_of_mem le_rfl le_rfl,
        SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
      intro x
      have hbot : (SimpleGraph.uniformHammingGraph 0 0).neighborFinset x = ∅ := by
        ext y; simp
      rw [hbot, Finset.sum_empty]
      simp
    · have hempty : IsEmpty (Fin n → Fin 0) := ⟨fun x ↦ Fin.elim0 (x ⟨0, hn⟩)⟩
      have h0 : (fun _ : Fin n → Fin 0 ↦ c) = 0 := Subsingleton.elim _ _
      rw [h0]
      exact Submodule.zero_mem _
  · rw [SimpleGraph.uniformHammingEigenspace_of_mem le_rfl (Int.natCast_nonneg n),
      SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
    intro x
    have hdeg : ((SimpleGraph.uniformHammingGraph n q).neighborFinset x).card = n * (q - 1) := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_uniformHammingGraph,
        mul_comm]
    rw [Finset.sum_const, hdeg, nsmul_eq_mul, SimpleGraph.uniformHammingEigenvalue_def,
      Int.cast_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]

/-- A function on `Fin (n + 1) → Fin q` whose slices agree in every coordinate is constant. -/
theorem eq_const_of_all_slices_eq {n q : ℕ} {f : (Fin (n + 1) → Fin q) → ℝ}
    (h : ∀ (r : Fin (n + 1)) (k m : Fin q),
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let z : Fin q := ⟨0, hq⟩
    have hstep : ∀ (t : ℕ), t ≤ n + 1 → ∀ x : Fin (n + 1) → Fin q,
        f x = f (fun i ↦ if i.1 < t then z else x i) := by
      intro t ht
      induction t with
      | zero =>
        intro x
        simp
      | succ t ih =>
        intro x
        rw [ih (by omega) x]
        let r : Fin (n + 1) := ⟨t, ht⟩
        let x1 : Fin (n + 1) → Fin q := fun i ↦ if i.1 < t then z else x i
        let x2 : Fin (n + 1) → Fin q := fun i ↦ if i.1 < t + 1 then z else x i
        have hrem : Fin.removeNth r x1 = Fin.removeNth r x2 := by
          ext s
          simp only [Fin.removeNth, x1, x2]
          have hne : r.succAbove s ≠ r := Fin.succAbove_ne r s
          have hne_val : (r.succAbove s).1 ≠ t := fun heq ↦ hne (Fin.ext heq)
          have hiff : (r.succAbove s).1 < t ↔ (r.succAbove s).1 < t + 1 := by omega
          simp [hiff]
        have hx1 : x1 = Fin.insertNth r (x1 r) (Fin.removeNth r x1) :=
          (Fin.insertNth_self_removeNth r x1).symm
        have hx2 : x2 = Fin.insertNth r (x2 r) (Fin.removeNth r x2) :=
          (Fin.insertNth_self_removeNth r x2).symm
        calc
          f x1 = f (Fin.insertNth r (x1 r) (Fin.removeNth r x1)) := congrArg f hx1
          _ = SimpleGraph.uniformHammingSlice f r (x1 r) (Fin.removeNth r x1) := rfl
          _ = SimpleGraph.uniformHammingSlice f r (x2 r) (Fin.removeNth r x1) :=
            congrFun (h r (x1 r) (x2 r)) _
          _ = SimpleGraph.uniformHammingSlice f r (x2 r) (Fin.removeNth r x2) := by rw [hrem]
          _ = f x2 := congrArg f hx2.symm
    refine ⟨f (fun _ ↦ z), funext fun x ↦ ?_⟩
    rw [hstep (n + 1) le_rfl x]
    refine congrArg f (funext fun i ↦ ?_)
    simp [i.2]

private lemma eq_const_of_mem_eigenspace_zero {n q : ℕ} (_hq : 1 ≤ q)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ SimpleGraph.uniformHammingEigenspace n q 0) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  cases n with
  | zero =>
    refine ⟨f Fin.elim0, funext fun x ↦ congrArg f (Subsingleton.elim x Fin.elim0)⟩
  | succ m =>
    refine eq_const_of_all_slices_eq fun r k m' ↦ ?_
    have hdiff := (lemma_reduction_1 hf r).1 k m'
    rw [zero_sub, SimpleGraph.uniformHammingEigenspace_of_neg (by omega), Submodule.mem_bot]
      at hdiff
    exact sub_eq_zero.mp hdiff

/-- Any constant function lying in `U_{[i, j]}(n, q)` with `1 ≤ i` vanishes identically. -/
theorem eq_zero_of_const_mem_eigenspaceSum {n q i j : ℕ} (hi : 1 ≤ i)
    {c : ℝ} (hc : (fun _ : Fin n → Fin q ↦ c) ∈
      SimpleGraph.uniformHammingEigenspaceSum n q i j) :
    (fun _ : Fin n → Fin q ↦ c) = 0 := by
  have h0 : (fun _ : Fin n → Fin q ↦ c) ∈ SimpleGraph.uniformHammingEigenspaceSum n q 0 0 := by
    rw [SimpleGraph.uniformHammingEigenspaceSum_self]
    exact const_mem_uniformHammingEigenspace_zero n q c
  have hinf : (fun _ : Fin n → Fin q ↦ c) ∈
      SimpleGraph.uniformHammingEigenspaceSum n q 0 0 ⊓
        SimpleGraph.uniformHammingEigenspaceSum n q i j :=
    Submodule.mem_inf.mpr ⟨h0, hc⟩
  rw [SimpleGraph.uniformHammingEigenspaceSum_inf,
    SimpleGraph.uniformHammingEigenspaceSum_of_lt n q (by omega), Submodule.mem_bot] at hinf
  exact hinf

private lemma ncard_support_const_ne_zero {n q : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (Function.support (fun _ : Fin n → Fin q ↦ c)).ncard = q ^ n := by
  have hsupp : Function.support (fun _ : Fin n → Fin q ↦ c) =
      ((Finset.univ : Finset (Fin n → Fin q)) : Set _) := by
    ext x; simp [hc]
  rw [hsupp, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Swapping coordinate `r` with `Fin.last n` preserves slice inequality between `k` and `m`. -/
theorem uniformHammingSlice_swap_last_eq_iff {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k m : Fin q) :
    SimpleGraph.uniformHammingSlice
        (SimpleGraph.uniformHammingPerm f (Equiv.swap r (Fin.last n))) (Fin.last n) k =
      SimpleGraph.uniformHammingSlice
        (SimpleGraph.uniformHammingPerm f (Equiv.swap r (Fin.last n))) (Fin.last n) m ↔
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap r (Fin.last n)
  have hmap : ∀ y : Fin n → Fin q, ∃ y' : Fin n → Fin q, ∀ a : Fin q,
      SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingPerm f τ) (Fin.last n) a y' =
        SimpleGraph.uniformHammingSlice f r a y := by
    intro y
    refine ⟨fun s ↦ (Fin.insertNth (α := fun _ ↦ Fin q) r k y) (τ s.castSucc), fun a ↦ ?_⟩
    rw [SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingPerm_apply,
      SimpleGraph.uniformHammingSlice_apply]
    refine congrArg f (funext fun i ↦ ?_)
    rcases Fin.eq_self_or_eq_succAbove r i with hri | ⟨t, rfl⟩
    · have hτ : τ r = Fin.last n := Equiv.swap_apply_left r (Fin.last n)
      rw [hri, hτ, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hne : τ (r.succAbove t) ≠ Fin.last n := by
        intro heq
        have := congrArg τ heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact Fin.succAbove_ne r t this
      have hlt : (τ (r.succAbove t)).1 < n := by
        have := (τ (r.succAbove t)).2
        have hne_val : (τ (r.succAbove t)).1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      let s : Fin n := ⟨(τ (r.succAbove t)).1, hlt⟩
      have hs : τ (r.succAbove t) = s.castSucc := Fin.ext rfl
      have hcast : s.castSucc = (Fin.last n).succAbove s :=
        (congrFun Fin.succAbove_last s).symm
      rw [hs, hcast, Fin.insertNth_apply_succAbove, ← hs, Equiv.swap_apply_self,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hmap' : ∀ y' : Fin n → Fin q, ∃ y : Fin n → Fin q, ∀ a : Fin q,
      SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingPerm f τ) (Fin.last n) a y' =
        SimpleGraph.uniformHammingSlice f r a y := by
    intro y'
    refine ⟨fun t ↦ (Fin.insertNth (α := fun _ ↦ Fin q) (Fin.last n) k y') (τ (r.succAbove t)),
      fun a ↦ ?_⟩
    rw [SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingPerm_apply,
      SimpleGraph.uniformHammingSlice_apply]
    refine congrArg f (funext fun i ↦ ?_)
    rcases Fin.eq_self_or_eq_succAbove r i with hri | ⟨t, rfl⟩
    · have hτ : τ r = Fin.last n := Equiv.swap_apply_left r (Fin.last n)
      rw [hri, hτ, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      have hne : τ (r.succAbove t) ≠ Fin.last n := by
        intro heq
        have := congrArg τ heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact Fin.succAbove_ne r t this
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) (τ (r.succAbove t)) with hlast | ⟨s, hs⟩
      · exact (hne hlast).elim
      · rw [hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  constructor
  · intro heq
    ext y
    obtain ⟨y', hy'⟩ := hmap y
    rw [← hy' k, ← hy' m, heq]
  · intro heq
    ext y'
    obtain ⟨y, hy⟩ := hmap' y'
    rw [hy k, hy m, heq]

/-- Lifts a permutation `π` of `Fin n` to a permutation of `Fin (n + 1)` fixing `Fin.last n`. -/
@[expose, nolint defsWithUnderscore]
def liftLastPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun t := if ht : t.1 < n then (π ⟨t.1, ht⟩).castSucc else Fin.last n
  invFun t := if ht : t.1 < n then (π⁻¹ ⟨t.1, ht⟩).castSucc else Fin.last n
  left_inv t := by
    ext; dsimp
    split_ifs with h1 h2 h3
    · have heq : (⟨(π ⟨t.1, h1⟩).castSucc.1, h2⟩ : Fin n) = π ⟨t.1, h1⟩ := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply, Fin.val_castSucc]
    · exact False.elim (h2 (π ⟨t.1, h1⟩).2)
    · simp only [Fin.val_last, lt_self_iff_false] at h3
    · simp only [Fin.val_last]; omega
  right_inv t := by
    ext; dsimp
    split_ifs with h1 h2 h3
    · have heq : ∀ h',
          (⟨((Equiv.symm π) ⟨t.1, h1⟩).castSucc.1, h'⟩ : Fin n) = (Equiv.symm π) ⟨t.1, h1⟩ :=
        fun _ ↦ Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply, Fin.val_castSucc]
    · exact False.elim (h2 (π⁻¹ ⟨t.1, h1⟩).2)
    · simp only [Fin.val_last, lt_self_iff_false] at h3
    · simp only [Fin.val_last]; omega

/-- Definitional evaluation of `liftLastPerm`. -/
theorem liftLastPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    liftLastPerm π t = if ht : t.1 < n then (π ⟨t.1, ht⟩).castSucc else Fin.last n := rfl

/-- Evaluation of `liftLastPerm` at any index `t : Fin (n + 1)`. -/
@[simp, grind =]
theorem liftLastPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    liftLastPerm π t = if ht : t.1 < n then (π ⟨t.1, ht⟩).castSucc else Fin.last n := rfl

/-- `liftLastPerm π` maps `s.castSucc` to `(π s).castSucc`. -/
theorem liftLastPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) :
    liftLastPerm π s.castSucc = (π s).castSucc := by
  dsimp [liftLastPerm]
  simp

/-- `liftLastPerm π` maps `Fin.castAdd 1 s` to `Fin.castAdd 1 (π s)`. -/
theorem liftLastPerm_castAdd {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n) :
    liftLastPerm π (Fin.castAdd 1 s) = Fin.castAdd 1 (π s) := by
  ext
  change (liftLastPerm π s.castSucc).1 = (π s).1
  rw [liftLastPerm_castSucc, Fin.val_castSucc]

/-- `liftLastPerm π` fixes `Fin.last n`. -/
theorem liftLastPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    liftLastPerm π (Fin.last n) = Fin.last n := by
  dsimp [liftLastPerm]
  simp

/-- Slicing after `liftLastPerm π` commutes with `uniformHammingPerm · π`. -/
theorem uniformHammingSlice_liftLastPerm {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (π : Equiv.Perm (Fin n)) (k : Fin q) :
    SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingPerm f (liftLastPerm π))
        (Fin.last n) k =
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingSlice f (Fin.last n) k) π := by
  ext y
  rw [SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingPerm_apply,
    SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingSlice_apply]
  refine congrArg f (funext fun i ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) i with rfl | ⟨s, rfl⟩
  · rw [liftLastPerm_last, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [Fin.succAbove_last, liftLastPerm_castSucc, ← congrFun Fin.succAbove_last (π s),
      ← congrFun Fin.succAbove_last s, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

/-- Permuting by `liftLastPerm π` preserves the last tensor factor. -/
theorem uniformHammingPerm_tensorFun_liftLastPerm {n q : ℕ}
    (g : (Fin n → Fin q) → ℝ) (h : (Fin 1 → Fin q) → ℝ) (π : Equiv.Perm (Fin n)) :
    SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingTensorFun g h) (liftLastPerm π) =
      SimpleGraph.uniformHammingTensorFun (SimpleGraph.uniformHammingPerm g π) h := by
  ext x
  rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
    SimpleGraph.uniformHammingTensorFun_apply, SimpleGraph.uniformHammingPerm_apply]
  congr 1
  · refine congrArg g (funext fun s ↦ ?_)
    rw [liftLastPerm_castAdd]
  · refine congrArg h (funext fun t ↦ ?_)
    rw [Fin.fin_one_eq_zero t]
    have hnat : (Fin.natAdd n (0 : Fin 1)) = Fin.last n := Fin.ext rfl
    rw [hnat, liftLastPerm_last]

/-- `coordSwap r a b` is an involution. -/
theorem coordSwap_involutive {n q : ℕ} (r : Fin (n + 1)) (a b : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    coordSwap r a b (coordSwap r a b f) = f := by
  ext x
  rw [coordSwap_apply, coordSwap_apply]
  refine congrArg f (funext fun i ↦ ?_)
  by_cases hi : i = r <;> simp [hi]

private lemma uniformHammingPerm_coordSwap {n q : ℕ} (r : Fin (n + 1)) (a b : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    SimpleGraph.uniformHammingPerm (coordSwap r a b f) σ =
      coordSwap (σ r) a b (SimpleGraph.uniformHammingPerm f σ) := by
  ext x
  rw [SimpleGraph.uniformHammingPerm_apply, coordSwap_apply, coordSwap_apply,
    SimpleGraph.uniformHammingPerm_apply]
  refine congrArg f (funext fun i ↦ ?_)
  by_cases hi : i = r
  · subst hi; simp
  · have hne : σ i ≠ σ r := σ.injective.ne hi
    simp [hi, hne]

private lemma funcClassF1_eval {n q i j : ℕ}
    {hdim : (2 * i + (n - i - j)) + (j - i) = n} {c : ℝ}
    {g : Fin i → (Fin 2 → Fin q) → ℝ}
    {h : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ}
    {v : Fin (j - i) → (Fin 1 → Fin q) → ℝ} (x : Fin n → Fin q) :
    recastFun hdim
        (c • SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
          (tensorProdOne (j - i) v)) x =
      c * ((∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩]) *
          (∏ s : Fin (n - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩)) *
          (∏ s : Fin (j - i), v s (fun _ ↦ x ⟨2 * i + (n - i - j) + s.1, by omega⟩))) := by
  simp only [recastFun_apply, Pi.smul_apply, smul_eq_mul, SimpleGraph.uniformHammingTensorFun_apply,
    tensorProdTwo_apply, tensorProdOne_apply]
  rfl

private lemma swap_apply_eq_iff {q : ℕ} (a b u v : Fin q) :
    Equiv.swap a b u = v ↔ u = Equiv.swap a b v := by
  rw [← Equiv.eq_symm_apply, Equiv.symm_swap, eq_comm]

private lemma coordSwap_elemA1_zero {q : ℕ} (a b k m : Fin q) :
    coordSwap (n := 1) 0 a b (elemA1 q k m) = elemA1 q (Equiv.swap a b k) m := by
  ext y
  simp only [coordSwap_apply, elemA1_apply, Fin.isValue, ↓reduceIte, one_ne_zero, ne_eq,
    swap_apply_eq_iff]

private lemma coordSwap_elemA1_one {q : ℕ} (a b k m : Fin q) :
    coordSwap (n := 1) 1 a b (elemA1 q k m) = elemA1 q k (Equiv.swap a b m) := by
  ext y
  simp only [coordSwap_apply, elemA1_apply, Fin.isValue, zero_ne_one, ↓reduceIte, ne_eq,
    swap_apply_eq_iff]

private lemma coordSwap_elemA4 {q : ℕ} (a b m : Fin q) :
    coordSwap (n := 0) 0 a b (elemA4 q m) = elemA4 q (Equiv.swap a b m) := by
  ext y
  simp only [coordSwap_apply, elemA4_apply, Fin.isValue, ↓reduceIte, swap_apply_eq_iff]

private lemma coordSwap_mem_funcClassF1 {n q i j : ℕ} (r : Fin (n + 1)) (a b : Fin q)
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ funcClassF1 (n + 1) q i j) :
    coordSwap r a b f ∈ funcClassF1 (n + 1) q i j := by
  rcases hf with ⟨hij, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  by_cases hr1 : r.1 < 2 * i
  · let s₀ : Fin i := ⟨r.1 / 2, by omega⟩
    let g' : Fin i → (Fin 2 → Fin q) → ℝ := fun s ↦
      if s = s₀ then
        (if r.1 % 2 = 0 then coordSwap (n := 1) 0 a b (g s)
        else coordSwap (n := 1) 1 a b (g s))
      else g s
    refine ⟨hij, hn, c, g', h, v, hc, fun s ↦ ?_, hh, hv, ?_⟩
    · dsimp [g']
      split_ifs with hs hmod
      · obtain ⟨k, m, hm⟩ := (mem_setA1_iff q _).mp (hg s)
        rw [hm, coordSwap_elemA1_zero]; exact (mem_setA1_iff q _).mpr ⟨_, _, rfl⟩
      · obtain ⟨k, m, hm⟩ := (mem_setA1_iff q _).mp (hg s)
        rw [hm, coordSwap_elemA1_one]; exact (mem_setA1_iff q _).mpr ⟨_, _, rfl⟩
      · exact hg s
    · ext x
      rw [coordSwap_apply, funcClassF1_eval, funcClassF1_eval]
      congr 1
      have hp_g :
          (∏ s : Fin i, g s ![if (⟨2 * s.1, by omega⟩ : Fin (n + 1)) = r then
              Equiv.swap a b (x r) else x ⟨2 * s.1, by omega⟩,
              if (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) = r then
              Equiv.swap a b (x r) else x ⟨2 * s.1 + 1, by omega⟩]) =
            ∏ s : Fin i, g' s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        by_cases hs : s = s₀
        · subst hs
          dsimp only [g']
          simp only [↓reduceIte]
          by_cases hmod : r.1 % 2 = 0
          · have hr_eq : (⟨2 * s₀.1, by omega⟩ : Fin (n + 1)) = r :=
              Fin.ext (by dsimp [s₀]; omega)
            have hr_ne : (⟨2 * s₀.1 + 1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
              have hval := congrArg Fin.val h'; dsimp [s₀] at hval; omega
            simp only [hmod, ↓reduceIte, hr_eq, hr_ne, coordSwap_apply]
            refine congrArg (g s₀) (funext fun t ↦ ?_)
            fin_cases t <;> rfl
          · have hr_ne : (⟨2 * s₀.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
              have hval := congrArg Fin.val h'; dsimp [s₀] at hval; omega
            have hr_eq : (⟨2 * s₀.1 + 1, by omega⟩ : Fin (n + 1)) = r :=
              Fin.ext (by dsimp [s₀]; omega)
            simp only [hmod, ↓reduceIte, hr_ne, hr_eq, coordSwap_apply]
            refine congrArg (g s₀) (funext fun t ↦ ?_)
            fin_cases t <;> rfl
        · have hs_ne : s.1 ≠ r.1 / 2 := fun heq ↦ hs (Fin.ext heq)
          have hne0 : (⟨2 * s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
            have hval := congrArg Fin.val h'; dsimp at hval; omega
          have hne1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
            have hval := congrArg Fin.val h'; dsimp at hval; omega
          simp [g', hs, hne0, hne1]
      have hp_h :
          (∏ s : Fin (n + 1 - i - j), h s fun _ ↦
              if (⟨2 * i + s.1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * i + s.1, by omega⟩) =
            ∏ s : Fin (n + 1 - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hne : (⟨2 * i + s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
          have hval := congrArg Fin.val h'; dsimp at hval; omega
        simp [hne]
      have hp_v :
          (∏ s : Fin (j - i), v s fun _ ↦
              if (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) =
            ∏ s : Fin (j - i), v s (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hne : (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
          have hval := congrArg Fin.val h'; dsimp at hval; omega
        simp [hne]
      rw [hp_g, hp_h, hp_v]
  · by_cases hr2 : r.1 < 2 * i + (n + 1 - i - j)
    · refine ⟨hij, hn, c, g, h, v, hc, hg, hh, hv, ?_⟩
      ext x
      rw [coordSwap_apply, funcClassF1_eval, funcClassF1_eval]
      congr 1
      have hp_g :
          (∏ s : Fin i, g s ![if (⟨2 * s.1, by omega⟩ : Fin (n + 1)) = r then
              Equiv.swap a b (x r) else x ⟨2 * s.1, by omega⟩,
              if (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) = r then
              Equiv.swap a b (x r) else x ⟨2 * s.1 + 1, by omega⟩]) =
            ∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hsi := s.2
        have hs0 : (⟨2 * s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
          have hval := congrArg Fin.val h'; dsimp at hval; omega
        have hs1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
          have hval := congrArg Fin.val h'; dsimp at hval; omega
        simp [hs0, hs1]
      have hp_h :
          (∏ s : Fin (n + 1 - i - j), h s fun _ ↦
              if (⟨2 * i + s.1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * i + s.1, by omega⟩) =
            ∏ s : Fin (n + 1 - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hhs := (mem_setA3_iff q _).mp (hh s)
        rw [hhs]; rfl
      have hp_v :
          (∏ s : Fin (j - i), v s fun _ ↦
              if (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) =
            ∏ s : Fin (j - i), v s (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hne : (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
          have hval := congrArg Fin.val h'; dsimp at hval; omega
        simp [hne]
      rw [hp_g, hp_h, hp_v]
    · let s₀ : Fin (j - i) := ⟨r.1 - (2 * i + (n + 1 - i - j)), by omega⟩
      let v' : Fin (j - i) → (Fin 1 → Fin q) → ℝ :=
        fun s ↦ if s = s₀ then coordSwap (n := 0) 0 a b (v s) else v s
      refine ⟨hij, hn, c, g, h, v', hc, hg, hh, fun s ↦ ?_, ?_⟩
      · dsimp [v']; split_ifs with hs
        · obtain ⟨m, hm⟩ := (mem_setA4_iff q _).mp (hv s)
          rw [hm, coordSwap_elemA4]; exact (mem_setA4_iff q _).mpr ⟨_, rfl⟩
        · exact hv s
      · ext x
        rw [coordSwap_apply, funcClassF1_eval, funcClassF1_eval]
        congr 1
        have hp_g :
            (∏ s : Fin i, g s ![if (⟨2 * s.1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * s.1, by omega⟩,
                if (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) = r then
                Equiv.swap a b (x r) else x ⟨2 * s.1 + 1, by omega⟩]) =
              ∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          have hsi := s.2
          have hs0 : (⟨2 * s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
            have hval := congrArg Fin.val h'; dsimp at hval; omega
          have hs1 : (⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
            have hval := congrArg Fin.val h'; dsimp at hval; omega
          simp [hs0, hs1]
        have hp_h :
            (∏ s : Fin (n + 1 - i - j), h s fun _ ↦
                if (⟨2 * i + s.1, by omega⟩ : Fin (n + 1)) = r then
                  Equiv.swap a b (x r) else x ⟨2 * i + s.1, by omega⟩) =
              ∏ s : Fin (n + 1 - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          have hsn := s.2
          have hne : (⟨2 * i + s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
            have hval := congrArg Fin.val h'; dsimp at hval; omega
          simp [hne]
        have hp_v :
            (∏ s : Fin (j - i), v s fun _ ↦
                if (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) = r then
                  Equiv.swap a b (x r) else x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) =
              ∏ s : Fin (j - i), v' s (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          by_cases hs : s = s₀
          · subst hs
            have hr_eq : (⟨2 * i + (n + 1 - i - j) + s₀.1, by omega⟩ : Fin (n + 1)) = r :=
              Fin.ext (by dsimp [s₀]; omega)
            simp only [v', ↓reduceIte, hr_eq, coordSwap_apply]
            refine congrArg (v s₀) (funext fun t ↦ ?_)
            rw [Fin.fin_one_eq_zero t]; rfl
          · have hs_ne : s.1 ≠ r.1 - (2 * i + (n + 1 - i - j)) := fun heq ↦ hs (Fin.ext heq)
            have hne : (⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩ : Fin (n + 1)) ≠ r := fun h' ↦ by
              have hval := congrArg Fin.val h'; dsimp at hval; omega
            simp [v', hs, hne]
        rw [hp_g, hp_h, hp_v]

/-- Lifting `f_σ ∈ F₁` across `coordSwap r a b` gives membership in `F₁` for a permutation of
`f`. -/
theorem exists_perm_funcClassF1_of_coordSwap {n q i j : ℕ} (r : Fin (n + 1))
    (a b : Fin q) {f : (Fin (n + 1) → Fin q) → ℝ}
    (h : ∃ σ : Equiv.Perm (Fin (n + 1)),
      SimpleGraph.uniformHammingPerm (coordSwap r a b f) σ ∈ funcClassF1 (n + 1) q i j) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (n + 1) q i j := by
  obtain ⟨σ, hσ⟩ := h
  rw [uniformHammingPerm_coordSwap] at hσ
  refine ⟨σ, ?_⟩
  have hback := coordSwap_mem_funcClassF1 (σ r) a b hσ
  rwa [coordSwap_involutive] at hback

/-- Iterated slicing along `Fin.last (m + 1)` and `Fin.last m` commutes with slicing along
`(Fin.last m).castSucc` and `Fin.last m`. -/
theorem slice_last_castSucc_eq {m q : ℕ} (f : (Fin (m + 2) → Fin q) → ℝ) (a b : Fin q) :
    SimpleGraph.uniformHammingSlice
        (SimpleGraph.uniformHammingSlice f (Fin.last (m + 1)) b) (Fin.last m) a =
      SimpleGraph.uniformHammingSlice
        (SimpleGraph.uniformHammingSlice f (Fin.last m).castSucc a) (Fin.last m) b := by
  ext y
  simp only [SimpleGraph.uniformHammingSlice_apply]
  refine congrArg f (funext fun i ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove (Fin.last (m + 1)) i with rfl | ⟨s, rfl⟩
  · have hlast : Fin.last (m + 1) = (Fin.last m).castSucc.succAbove (Fin.last m) :=
      Fin.ext (by simp)
    rw [Fin.insertNth_apply_same]
    conv_rhs => rw [hlast, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rcases Fin.eq_self_or_eq_succAbove (Fin.last m) s with rfl | ⟨t, rfl⟩
    · conv_lhs => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [Fin.succAbove_last, Fin.insertNth_apply_same]
    · have hcast : (t.castSucc).castSucc = (Fin.last m).castSucc.succAbove t.castSucc :=
        Fin.ext (by simp [Fin.succAbove])
      have hsucc1 : ∀ u : Fin (m + 1), (Fin.last (m + 1)).succAbove u = u.castSucc :=
        congrFun Fin.succAbove_last
      have hsucc0 : ∀ u : Fin m, (Fin.last m).succAbove u = u.castSucc :=
        congrFun Fin.succAbove_last
      conv_lhs =>
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      conv_rhs =>
        rw [hsucc1, hsucc0, hcast, Fin.insertNth_apply_succAbove, ← hsucc0 t,
          Fin.insertNth_apply_succAbove]

/-- Reassembling a tuple in `Fin (m + 2) → Fin q` from its `Fin.castAdd 2` prefix and `Fin.natAdd`
tail via nested `Fin.insertNth`. -/
theorem insertNth_last_castAdd {m q : ℕ} (x : Fin (m + 2) → Fin q) :
    Fin.insertNth (Fin.last (m + 1)) (x (Fin.natAdd m 1))
        (Fin.insertNth (Fin.last m) (x (Fin.natAdd m 0)) (fun t : Fin m ↦ x (Fin.castAdd 2 t))) =
      x := by
  refine funext fun i ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove (Fin.last (m + 1)) i with rfl | ⟨s, rfl⟩
  · rw [Fin.insertNth_apply_same]
    exact congrArg x (Fin.ext (by dsimp [Fin.natAdd]))
  · rw [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove (Fin.last m) s with rfl | ⟨t, rfl⟩
    · rw [Fin.insertNth_apply_same, Fin.succAbove_last]
      exact congrArg x (Fin.ext (by dsimp [Fin.natAdd]))
    · rw [Fin.insertNth_apply_succAbove, Fin.succAbove_last, Fin.succAbove_last]
      exact congrArg x (Fin.ext (by dsimp [Fin.castAdd]))

/-- Swapping `p` and `q₁` at the last coordinate sends `f₀' ⊗ elemA4 q p` to `f₀' ⊗ elemA4 q q₁`. -/
theorem coordSwap_last_tensorFun_elemA4 {m q : ℕ} (f₀' : (Fin m → Fin q) → ℝ) (p q₁ : Fin q) :
    coordSwap (Fin.last m) p q₁ (SimpleGraph.uniformHammingTensorFun f₀' (elemA4 q p)) =
      SimpleGraph.uniformHammingTensorFun f₀' (elemA4 q q₁) := by
  ext y
  rw [coordSwap_apply, SimpleGraph.uniformHammingTensorFun_apply,
    SimpleGraph.uniformHammingTensorFun_apply, elemA4_apply, elemA4_apply]
  have hcast : ∀ s : Fin m, (Fin.castAdd 1 s : Fin (m + 1)) ≠ Fin.last m := fun s h ↦ by
    have hval := congrArg Fin.val h
    simp [Fin.castAdd] at hval
    have hs := s.2
    omega
  have h1 : (fun s : Fin m ↦
      if (Fin.castAdd 1 s : Fin (m + 1)) = Fin.last m then
        Equiv.swap p q₁ (y (Fin.last m)) else y (Fin.castAdd 1 s)) =
      fun s : Fin m ↦ y (Fin.castAdd 1 s) := funext fun s ↦ ite_eq_right_iff.mpr fun h ↦
    False.elim (hcast s h)
  have hnat : (Fin.natAdd m (0 : Fin 1) : Fin (m + 1)) = Fin.last m := Fin.ext rfl
  have heq : (Equiv.swap p q₁ (y (Fin.last m)) = p) ↔ (y (Fin.last m) = q₁) := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left, eq_comm]
  simp [h1, hnat, heq]

end Helpers

/-! ### 2. Elementary Proof of the Base Case `n = 2, i = 1, j = 1, q ≥ 3` -/

section BaseCaseTwoOneOne

private lemma nat_mul_q_sub_two_lt {q : ℕ} (hq : 2 ≤ q) : q * (q - 2) < (q - 1) ^ 2 + 1 := by
  zify [hq, show 1 ≤ q by omega]; ring_nf; omega

private lemma nat_q_sub_three_mul_lt {q : ℕ} (hq : 3 ≤ q) : (q - 3) * q < (q - 1) ^ 2 + 1 := by
  zify [hq, show 1 ≤ q by omega]; ring_nf; omega

private lemma nat_q_sub_two_mul_q_sub_one_lt {q : ℕ} (hq : 4 ≤ q) :
    (q - 2) * (q - 1) + 2 < (q - 1) ^ 2 + 1 := by
  zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; ring_nf; omega

private lemma nat_q_sub_two_sq_add_four_lt {q : ℕ} (hq : 4 ≤ q) :
    2 * q + (q - 4) * (q - 2) < (q - 1) ^ 2 + 1 := by
  zify [hq, show 2 ≤ q by omega, show 1 ≤ q by omega]; ring_nf; omega

private lemma nat_q_sub_one_mul_q_sub_two_lt {q : ℕ} (hq : 3 ≤ q) :
    (q - 2) * (q - 2) + q < (q - 1) ^ 2 + 1 := by
  zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; ring_nf; omega

private lemma zero_of_sum_zero_filter_card_ge_pred {q : ℕ} (_hq : 1 ≤ q) (γ : Fin q → ℝ)
    (hsum : ∑ a : Fin q, γ a = 0) {u : ℝ}
    (hcard : q - 1 ≤ (Finset.univ.filter fun a ↦ γ a = u).card) (hu0 : u = 0) :
    ∀ a : Fin q, γ a = 0 := by
  let F := Finset.univ.filter fun a ↦ γ a = u
  have hcard' : q - 1 ≤ F.card := hcard
  have hle : F.card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  by_cases hFq : F.card = q
  · have hFuniv : F = Finset.univ := Finset.eq_univ_of_card F (by simpa using hFq)
    intro a
    have ha : a ∈ F := hFuniv ▸ Finset.mem_univ a
    exact ((Finset.mem_filter.mp ha).2).trans hu0
  · have hFqm1 : F.card = q - 1 := by omega
    have hdiff_card : (Finset.univ \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hFqm1]
      omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hdiff_card
    have hother : ∀ a : Fin q, a ≠ a₀ → γ a = 0 := fun a haa₀ ↦ by
      have ha_not : a ∉ Finset.univ \ F := by rw [ha₀]; simpa using haa₀
      have ha : a ∈ F := by
        by_contra han
        exact ha_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, han⟩)
      exact ((Finset.mem_filter.mp ha).2).trans hu0
    have hadd := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a₀)
    have hrest : ∑ a ∈ Finset.univ.erase a₀, γ a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hother a (Finset.mem_erase.mp ha).1
    rw [hsum, hrest, add_zero] at hadd
    intro a
    by_cases ha : a = a₀
    · subst ha; exact hadd
    · exact hother a ha

private lemma two_one_one_decomp {q : ℕ} (hq : 1 ≤ q) {f : (Fin 2 → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspace 2 q 1) :
    ∃ α β : Fin q → ℝ, (∑ a : Fin q, α a = 0) ∧ (∑ b : Fin q, β b = 0) ∧
      ∀ a b : Fin q, f ![a, b] = α a + β b := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset] at hf
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  let α : Fin q → ℝ := fun a ↦ (∑ b : Fin q, f ![a, b]) / (q : ℝ)
  let β : Fin q → ℝ := fun b ↦ (∑ a : Fin q, f ![a, b]) / (q : ℝ)
  have hfab : ∀ a b : Fin q, f ![a, b] = α a + β b := by
    intro a b
    let f₀ : Fin q → Fin 2 → Fin q := fun a' ↦ ![a', b]
    let f₁ : Fin q → Fin 2 → Fin q := fun b' ↦ ![a, b']
    have hf₀_inj : Function.Injective f₀ := fun _ _ h ↦ congrFun h 0
    have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦ congrFun h 1
    let s₁ : Finset (Fin 2 → Fin q) := (Finset.univ.erase a).image f₀
    let s₂ : Finset (Fin 2 → Fin q) := (Finset.univ.erase b).image f₁
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [s₁, s₂, Finset.mem_image, Finset.mem_erase] at hy₁ hy₂
      rcases hy₁ with ⟨a', ⟨ha', _⟩, rfl⟩
      rcases hy₂ with ⟨b', ⟨_, _⟩, hb'⟩
      exact ha' (congrFun hb' 0).symm
    have hunion : (SimpleGraph.uniformHammingGraph 2 q).neighborFinset ![a, b] = s₁ ∪ s₂ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.uniformHammingGraph_adj,
        Finset.mem_union, s₁, s₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hne, heq⟩
        fin_cases i
        · left
          refine ⟨y 0, hne.symm, funext fun j ↦ ?_⟩
          fin_cases j
          · rfl
          · simpa [f₀] using heq 1 (by decide)
        · right
          refine ⟨y 1, hne.symm, funext fun j ↦ ?_⟩
          fin_cases j
          · simpa [f₁] using heq 0 (by decide)
          · rfl
      · rintro (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩)
        · refine ⟨0, by simpa [f₀] using ha'.symm, fun j hj ↦ ?_⟩
          fin_cases j
          · exact (hj rfl).elim
          · rfl
        · refine ⟨1, by simpa [f₁] using hb'.symm, fun j hj ↦ ?_⟩
          fin_cases j
          · rfl
          · exact (hj rfl).elim
    have hsum := hf ![a, b]
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ hf₀_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hf₁_inj h)] at hsum
    have heig : SimpleGraph.uniformHammingEigenvalue 2 q 1 = (q : ℝ) - 2 := by
      simp [SimpleGraph.uniformHammingEigenvalue_def]; ring
    rw [heig] at hsum
    have hadd₀ := Finset.add_sum_erase Finset.univ (fun a' ↦ f (f₀ a')) (Finset.mem_univ a)
    have hadd₁ := Finset.add_sum_erase Finset.univ (fun b' ↦ f (f₁ b')) (Finset.mem_univ b)
    have hmul : (q : ℝ) * f ![a, b] =
        (∑ b' : Fin q, f ![a, b']) + ∑ a' : Fin q, f ![a', b] := by
      dsimp [f₀, f₁] at hadd₀ hadd₁ hsum
      linarith
    have hdiv : f ![a, b] = ((∑ b' : Fin q, f ![a, b']) + ∑ a' : Fin q, f ![a', b]) / (q : ℝ) :=
      eq_div_of_mul_eq hq0 (by linarith)
    dsimp [α, β]
    rw [hdiv, add_div]
  have hsumβ : ∑ b : Fin q, β b = 0 := by
    let a₀ : Fin q := ⟨0, hq⟩
    have h1 : ∑ b : Fin q, f ![a₀, b] = (q : ℝ) * α a₀ := by
      dsimp [α]; rw [mul_div_cancel₀ _ hq0]
    have h2 : ∑ b : Fin q, f ![a₀, b] = ∑ b : Fin q, (α a₀ + β b) :=
      Finset.sum_congr rfl fun b _ ↦ hfab a₀ b
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    linarith
  have hsumα : ∑ a : Fin q, α a = 0 := by
    let b₀ : Fin q := ⟨0, hq⟩
    have h1 : ∑ a : Fin q, f ![a, b₀] = (q : ℝ) * β b₀ := by
      dsimp [β]; rw [mul_div_cancel₀ _ hq0]
    have h2 : ∑ a : Fin q, f ![a, b₀] = ∑ a : Fin q, (α a + β b₀) :=
      Finset.sum_congr rfl fun a _ ↦ hfab a b₀
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    linarith
  exact ⟨α, β, hsumα, hsumβ, hfab⟩

private lemma two_one_one_char {q : ℕ} (hq : 3 ≤ q) {f : (Fin 2 → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspace 2 q 1) (hne : f ≠ 0)
    (hle : (Function.support f).ncard ≤ 2 * (q - 1)) :
    ∃ k m : Fin q, ∃ c : ℝ, c ≠ 0 ∧ f = c • elemA1 q k m := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨α, β, hsumα, hsumβ, hfab⟩ := two_one_one_decomp (by omega) hf
  let Z : Finset (Fin q × Fin q) := Finset.univ.filter fun p ↦ α p.1 + β p.2 = 0
  let e : Fin q × Fin q ≃ (Fin 2 → Fin q) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have hsupp_card :
      (Function.support f).ncard =
        (Finset.univ.filter fun p : Fin q × Fin q ↦ f ![p.1, p.2] ≠ 0).card := by
    let s : Finset (Fin 2 → Fin q) :=
      (Finset.univ.filter fun p : Fin q × Fin q ↦ f ![p.1, p.2] ≠ 0).map e.toEmbedding
    have hs : Function.support f = (s : Set (Fin 2 → Fin q)) := by
      ext x
      simp only [Function.mem_support, Finset.mem_coe, s, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · intro hx
        refine ⟨(x 0, x 1), ?_, e.right_inv x⟩
        simpa [show ![x 0, x 1] = x from e.right_inv x] using hx
      · rintro ⟨p, hp, rfl⟩
        exact hp
    rw [hs, Set.ncard_coe_finset, Finset.card_map]
  have hcomp :
      Z.card + (Finset.univ.filter fun p : Fin q × Fin q ↦ f ![p.1, p.2] ≠ 0).card = q * q := by
    have hdisj : Disjoint Z (Finset.univ.filter fun p : Fin q × Fin q ↦ f ![p.1, p.2] ≠ 0) := by
      rw [Finset.disjoint_left]
      intro p hpZ hpf
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hpZ hpf
      exact hpf (by rw [hfab p.1 p.2, hpZ])
    have hunion : Z ∪ (Finset.univ.filter fun p : Fin q × Fin q ↦ f ![p.1, p.2] ≠ 0) =
        Finset.univ := by
      ext p
      simp only [Finset.mem_union, Z, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hfab p.1 p.2]
      exact eq_or_ne (α p.1 + β p.2) 0
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hZ_lb : (q - 1) ^ 2 + 1 ≤ Z.card := by
    have h1 : (q - 1) ^ 2 + 1 + 2 * (q - 1) = q * q := by
      zify [show 1 ≤ q by omega]; ring
    omega
  let S : Finset ℝ := Finset.univ.image α
  let A : ℝ → Finset (Fin q) := fun u ↦ Finset.univ.filter fun a ↦ α a = u
  let B : ℝ → Finset (Fin q) := fun u ↦ Finset.univ.filter fun b ↦ β b = -u
  have hZ_eq : Z = S.biUnion fun u ↦ A u ×ˢ B u := by
    ext ⟨a, b⟩
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, A, B, S, Finset.mem_image]
    constructor
    · intro h0
      refine ⟨α a, ⟨a, rfl⟩, rfl, ?_⟩
      linarith
    · rintro ⟨u, _, ha, hb⟩
      linarith
  have hAB_disj : Set.PairwiseDisjoint (S : Set ℝ) fun u ↦ A u ×ˢ B u := by
    intro u₁ _ u₂ _ hne_u
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_product, A, Finset.mem_filter] at h₁ h₂
    exact hne_u (h₁.1.2.symm.trans h₂.1.2)
  have hZ_card : Z.card = ∑ u ∈ S, (A u).card * (B u).card := by
    rw [hZ_eq, Finset.card_biUnion hAB_disj]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.card_product (A u) (B u)
  have hsumA : ∑ u ∈ S, (A u).card = q := by
    have hdisjA : Set.PairwiseDisjoint (S : Set ℝ) A := by
      intro u₁ _ u₂ _ hne_u
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      simp only [A, Finset.mem_filter] at h₁ h₂
      exact hne_u (h₁.2.symm.trans h₂.2)
    have hunionA : S.biUnion A = Finset.univ := by
      ext a
      simp only [Finset.mem_biUnion, S, Finset.mem_image, Finset.mem_univ, true_and, A,
        Finset.mem_filter]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨α a, ⟨a, rfl⟩, rfl⟩⟩
    rw [← Finset.card_biUnion hdisjA, hunionA, Finset.card_univ, Fintype.card_fin]
  have hsumB : ∑ u ∈ S, (B u).card ≤ q := by
    have hdisjB : Set.PairwiseDisjoint (S : Set ℝ) B := by
      intro u₁ _ u₂ _ hne_u
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro b h₁ h₂
      simp only [B, Finset.mem_filter] at h₁ h₂
      exact hne_u (by linarith [h₁.2, h₂.2])
    rw [← Finset.card_biUnion hdisjB]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hA_lt : ∀ u ∈ S, (A u).card < q := by
    intro u hu
    by_contra hge
    have hle_q : (A u).card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have heq_q : (A u).card = q := by omega
    have hAuniv : A u = Finset.univ := Finset.eq_univ_of_card (A u) (by simpa using heq_q)
    have hα_const : ∀ a : Fin q, α a = u := fun a ↦ by
      have ha : a ∈ A u := by rw [hAuniv]; exact Finset.mem_univ a
      exact (Finset.mem_filter.mp ha).2
    have hu0 : u = 0 := by
      have hs : ∑ a : Fin q, α a = (q : ℝ) * u := by
        simp [hα_const, Finset.sum_const, nsmul_eq_mul]
      rw [hsumα] at hs
      exact mul_left_cancel₀ hq0 (hs.symm.trans (mul_zero _).symm)
    have hα0 : ∀ a : Fin q, α a = 0 := fun a ↦ (hα_const a).trans hu0
    have hS_sub : ∀ v ∈ S, v = 0 := fun v hv ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      exact hα0 a
    have hB0_lt : (B 0).card ≤ q - 2 := by
      by_contra hgt
      have hcard_B : q - 1 ≤ (Finset.univ.filter fun b ↦ β b = -(0 : ℝ)).card := by
        change q - 1 ≤ (B 0).card; omega
      have hβ0 : ∀ b : Fin q, β b = 0 :=
        zero_of_sum_zero_filter_card_ge_pred (by omega) β hsumβ hcard_B neg_zero
      exact hne (funext fun x ↦ by
        have hx : x = ![x 0, x 1] := e.right_inv x |>.symm
        rw [hx, hfab, hα0, hβ0, add_zero]; rfl)
    have hZ_ub : Z.card ≤ q * (q - 2) := by
      rw [hZ_card]
      calc
        ∑ v ∈ S, (A v).card * (B v).card
            = ∑ v ∈ S, if v = 0 then (A 0).card * (B 0).card else 0 := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                rw [hS_sub v hv]; simp
        _ ≤ (A 0).card * (B 0).card := by
              by_cases h0 : (0 : ℝ) ∈ S <;> simp [Finset.sum_ite_eq', h0]
        _ ≤ q * (q - 2) := Nat.mul_le_mul (by rw [hu0] at hle_q; exact hle_q) hB0_lt
    have hcontra := nat_mul_q_sub_two_lt (show 2 ≤ q by omega)
    omega
  have hB_lt : ∀ u ∈ S, (B u).card < q := by
    intro u _
    by_contra hge
    have hle_q : (B u).card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    have heq_q : (B u).card = q := by omega
    have hBuniv : B u = Finset.univ := Finset.eq_univ_of_card (B u) (by simpa using heq_q)
    have hβ_const : ∀ b : Fin q, β b = -u := fun b ↦ by
      have hb : b ∈ B u := by rw [hBuniv]; exact Finset.mem_univ b
      exact (Finset.mem_filter.mp hb).2
    have hu0 : u = 0 := by
      have hs : ∑ b : Fin q, β b = (q : ℝ) * (-u) := by
        simp [hβ_const, Finset.sum_const, nsmul_eq_mul]
      rw [hsumβ] at hs
      have hneg : -u = 0 := mul_left_cancel₀ hq0 (hs.symm.trans (mul_zero _).symm)
      linarith
    have hβ0 : ∀ b : Fin q, β b = 0 := fun b ↦ by rw [hβ_const b, hu0, neg_zero]
    have hA0_lt : (A 0).card ≤ q - 2 := by
      by_contra hgt
      have hcard_A : q - 1 ≤ (Finset.univ.filter fun a ↦ α a = (0 : ℝ)).card := by
        change q - 1 ≤ (A 0).card; omega
      have hα0 : ∀ a : Fin q, α a = 0 :=
        zero_of_sum_zero_filter_card_ge_pred (by omega) α hsumα hcard_A rfl
      exact hne (funext fun x ↦ by
        have hx : x = ![x 0, x 1] := e.right_inv x |>.symm
        rw [hx, hfab, hα0, hβ0, add_zero]; rfl)
    have hB_zero_of_ne : ∀ v ∈ S, v ≠ 0 → (B v).card = 0 := fun v _ hv0 ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro b hb
      have hbv := (Finset.mem_filter.mp hb).2
      rw [hβ0 b] at hbv
      exact hv0 (by linarith)
    have hZ_ub : Z.card ≤ (q - 2) * q := by
      rw [hZ_card]
      calc
        ∑ v ∈ S, (A v).card * (B v).card
            = ∑ v ∈ S, if v = 0 then (A 0).card * (B 0).card else 0 := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                by_cases hv0 : v = 0
                · subst hv0; simp
                · simp [hv0, hB_zero_of_ne v hv hv0]
        _ ≤ (A 0).card * (B 0).card := by
              by_cases h0 : (0 : ℝ) ∈ S <;> simp [Finset.sum_ite_eq', h0]
        _ ≤ (q - 2) * q := Nat.mul_le_mul hA0_lt (by rw [hu0] at hle_q; exact hle_q)
    have hcontra : (q - 2) * q < (q - 1) ^ 2 + 1 := by
      rw [Nat.mul_comm]; exact nat_mul_q_sub_two_lt (show 2 ≤ q by omega)
    omega
  have h_exists_A : ∃ u₀ ∈ S, (A u₀).card = q - 1 := by
    by_contra hno
    push Not at hno
    have hA_le : ∀ u ∈ S, (A u).card ≤ q - 2 := fun u hu ↦ by
      have h1 := hA_lt u hu
      have h2 := hno u hu
      omega
    by_cases hq3 : q = 3
    · subst hq3
      have hZ_ub : Z.card ≤ 3 := by
        rw [hZ_card]
        calc
          ∑ u ∈ S, (A u).card * (B u).card
              ≤ ∑ u ∈ S, 1 * (B u).card :=
                Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (by have := hA_le u hu; omega)
          _ = ∑ u ∈ S, (B u).card := by simp
          _ ≤ 3 := hsumB
      omega
    · have hq4 : 4 ≤ q := by omega
      by_cases hex2 : ∃ u₀ ∈ S, (A u₀).card = q - 2
      · obtain ⟨u₀, hu₀, hAu₀⟩ := hex2
        have hsumA_rest : ∑ u ∈ S.erase u₀, (A u).card = 2 := by
          have := Finset.add_sum_erase S (fun u ↦ (A u).card) hu₀
          omega
        have hsumB_rest : ∑ u ∈ S.erase u₀, (B u).card ≤ q - (B u₀).card := by
          have := Finset.add_sum_erase S (fun u ↦ (B u).card) hu₀
          omega
        have hrest_ub :
            ∑ u ∈ S.erase u₀, (A u).card * (B u).card ≤ 2 * (q - (B u₀).card) := by
          calc
            ∑ u ∈ S.erase u₀, (A u).card * (B u).card
                ≤ ∑ u ∈ S.erase u₀, 2 * (B u).card := by
                    refine Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ ?_
                    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu).trans_eq hsumA_rest
            _ = 2 * ∑ u ∈ S.erase u₀, (B u).card := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * (q - (B u₀).card) := Nat.mul_le_mul_left 2 hsumB_rest
        have hZ_split : Z.card ≤ (q - 2) * (B u₀).card + 2 * (q - (B u₀).card) := by
          rw [hZ_card, ← Finset.add_sum_erase S (fun u ↦ (A u).card * (B u).card) hu₀, hAu₀]
          exact Nat.add_le_add_left hrest_ub _
        by_cases hBu₀ : (B u₀).card = q - 1
        · rw [hBu₀, show q - (q - 1) = 1 by omega, mul_one] at hZ_split
          have hcontra := nat_q_sub_two_mul_q_sub_one_lt hq4
          omega
        · have hBu₀_le : (B u₀).card ≤ q - 2 := by have := hB_lt u₀ hu₀; omega
          have hrewrite :
              (q - 2) * (B u₀).card + 2 * (q - (B u₀).card) =
                2 * q + (q - 4) * (B u₀).card := by
            zify [hq4, show 2 ≤ q by omega, show (B u₀).card ≤ q by omega]; ring
          have hmul_le : (q - 4) * (B u₀).card ≤ (q - 4) * (q - 2) :=
            Nat.mul_le_mul_left _ hBu₀_le
          have hcontra := nat_q_sub_two_sq_add_four_lt hq4
          omega
      · push Not at hex2
        have hA_le3 : ∀ u ∈ S, (A u).card ≤ q - 3 := fun u hu ↦ by
          have h1 := hA_le u hu
          have h2 := hex2 u hu
          omega
        have hZ_ub : Z.card ≤ (q - 3) * q := by
          rw [hZ_card]
          calc
            ∑ u ∈ S, (A u).card * (B u).card
                ≤ ∑ u ∈ S, (q - 3) * (B u).card :=
                  Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hA_le3 u hu)
            _ = (q - 3) * ∑ u ∈ S, (B u).card := (Finset.mul_sum _ _ _).symm
            _ ≤ (q - 3) * q := Nat.mul_le_mul_left _ hsumB
        have hcontra := nat_q_sub_three_mul_lt hq
        omega
  obtain ⟨u₀, hu₀, hAu₀⟩ := h_exists_A
  have hBu₀ : (B u₀).card = q - 1 := by
    have hsumA_rest : ∑ u ∈ S.erase u₀, (A u).card = 1 := by
      have := Finset.add_sum_erase S (fun u ↦ (A u).card) hu₀
      omega
    have hsumB_rest : ∑ u ∈ S.erase u₀, (B u).card ≤ q - (B u₀).card := by
      have := Finset.add_sum_erase S (fun u ↦ (B u).card) hu₀
      omega
    have hrest_ub :
        ∑ u ∈ S.erase u₀, (A u).card * (B u).card ≤ 1 * (q - (B u₀).card) := by
      calc
        ∑ u ∈ S.erase u₀, (A u).card * (B u).card
            ≤ ∑ u ∈ S.erase u₀, 1 * (B u).card := by
                refine Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ ?_
                exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu).trans_eq hsumA_rest
        _ = 1 * ∑ u ∈ S.erase u₀, (B u).card := (Finset.mul_sum _ _ _).symm
        _ ≤ 1 * (q - (B u₀).card) := Nat.mul_le_mul_left 1 hsumB_rest
    have hZ_split : Z.card ≤ (q - 1) * (B u₀).card + (q - (B u₀).card) := by
      rw [hZ_card, ← Finset.add_sum_erase S (fun u ↦ (A u).card * (B u).card) hu₀, hAu₀]
      have := Nat.add_le_add_left hrest_ub ((q - 1) * (B u₀).card)
      simpa using this
    by_contra hne_B
    have hBu₀_le : (B u₀).card ≤ q - 2 := by have := hB_lt u₀ hu₀; omega
    have hrewrite :
        (q - 1) * (B u₀).card + (q - (B u₀).card) = (q - 2) * (B u₀).card + q := by
      zify [show 2 ≤ q by omega, show 1 ≤ q by omega, show (B u₀).card ≤ q by omega]; ring
    have hmul_le : (q - 2) * (B u₀).card ≤ (q - 2) * (q - 2) := Nat.mul_le_mul_left _ hBu₀_le
    have hcontra := nat_q_sub_one_mul_q_sub_two_lt hq
    omega
  have hdiffA : (Finset.univ \ A u₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hAu₀]
    omega
  have hdiffB : (Finset.univ \ B u₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hBu₀]
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiffA
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hdiffB
  have hα_other : ∀ a : Fin q, a ≠ k → α a = u₀ := fun a hak ↦ by
    have ha_not : a ∉ Finset.univ \ A u₀ := by rw [hk]; simpa using hak
    have ha : a ∈ A u₀ := by
      by_contra han
      exact ha_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, han⟩)
    exact (Finset.mem_filter.mp ha).2
  have hβ_other : ∀ b : Fin q, b ≠ m → β b = -u₀ := fun b hbm ↦ by
    have hb_not : b ∉ Finset.univ \ B u₀ := by rw [hm]; simpa using hbm
    have hb : b ∈ B u₀ := by
      by_contra hbn
      exact hb_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbn⟩)
    exact (Finset.mem_filter.mp hb).2
  have hαk : α k = -(((q : ℝ) - 1) * u₀) := by
    have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
    have hrest : ∑ a ∈ Finset.univ.erase k, α a = ((q : ℝ) - 1) * u₀ := by
      have hcongr : ∑ a ∈ Finset.univ.erase k, α a = ∑ _a ∈ Finset.univ.erase k, u₀ :=
        Finset.sum_congr rfl fun a ha ↦ hα_other a (Finset.mem_erase.mp ha).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsumα, hrest] at hadd
    linarith
  have hβm : β m = ((q : ℝ) - 1) * u₀ := by
    have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ m)
    have hrest : ∑ b ∈ Finset.univ.erase m, β b = ((q : ℝ) - 1) * (-u₀) := by
      have hcongr : ∑ b ∈ Finset.univ.erase m, β b = ∑ _b ∈ Finset.univ.erase m, (-u₀) :=
        Finset.sum_congr rfl fun b hb ↦ hβ_other b (Finset.mem_erase.mp hb).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsumβ, hrest] at hadd
    linarith
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu0
    apply hne
    ext x
    have hx : x = ![x 0, x 1] := e.right_inv x |>.symm
    rw [hx, hfab]
    by_cases hx0 : x 0 = k <;> by_cases hx1 : x 1 = m
    · rw [hx0, hx1, hαk, hβm, hu0]; simp
    · rw [hx0, hαk, hβ_other (x 1) hx1, hu0]; simp
    · rw [hx1, hα_other (x 0) hx0, hβm, hu0]; simp
    · rw [hα_other (x 0) hx0, hβ_other (x 1) hx1, hu0]; simp
  let c : ℝ := -(q : ℝ) * u₀
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) hu₀_ne
  refine ⟨k, m, c, hc, funext fun x ↦ ?_⟩
  have hx : x = ![x 0, x 1] := e.right_inv x |>.symm
  calc
    f x = f ![x 0, x 1] := congrArg f hx
    _ = α (x 0) + β (x 1) := hfab (x 0) (x 1)
    _ = (c • elemA1 q k m) x := by
      rw [Pi.smul_apply, smul_eq_mul, elemA1_apply]
      dsimp [c]
      by_cases hx0 : x 0 = k <;> by_cases hx1 : x 1 = m
      · simp [hx0, hx1, hαk, hβm]
      · simp [hx0, hx1, hαk, hβ_other (x 1) hx1]; ring
      · simp [hx0, hx1, hα_other (x 0) hx0, hβm]; ring
      · simp [hx0, hx1, hα_other (x 0) hx0, hβ_other (x 1) hx1]

private lemma smul_elemA1_mem_funcClassF1 {q : ℕ} {k m : Fin q} {c : ℝ} (hc : c ≠ 0) :
    c • elemA1 q k m ∈ funcClassF1 2 q 1 1 := by
  let g : Fin 1 → (Fin 2 → Fin q) → ℝ := fun _ ↦ elemA1 q k m
  let h : Fin 0 → (Fin 1 → Fin q) → ℝ := Fin.elim0
  let v : Fin 0 → (Fin 1 → Fin q) → ℝ := Fin.elim0
  refine ⟨le_rfl, le_rfl, c, g, h, v, hc, fun _ ↦ (mem_setA1_iff q _).mpr ⟨k, m, rfl⟩,
    fun s ↦ s.elim0, fun s ↦ s.elim0, ?_⟩
  ext x
  rw [Pi.smul_apply, smul_eq_mul, funcClassF1_eval]
  have hp1 : (∏ s : Fin (2 - 1 - 1), h s (fun _ ↦ x ⟨2 * 1 + s.1, by omega⟩)) = 1 :=
    Finset.prod_eq_one fun s _ ↦ False.elim (Nat.not_lt_zero s.1 (by have := s.2; omega))
  rw [hp1]
  simp only [Fin.prod_univ_one, mul_one]
  dsimp only [g]
  congr 1

/-- Elementary base case at `n = 2, i = 1, j = 1, q ≥ 3`: any nonzero `f ∈ U_{[1, 1]}(2, q)`
satisfies `|f| ≥ 2 * (q - 1)`, with equality iff `f_σ ∈ F₁(2, q, 1, 1)` for some `σ`. -/
theorem base_case_two_one_one {q : ℕ} (hq : 3 ≤ q) {f : (Fin 2 → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum 2 q 1 1) (hne : f ≠ 0) :
    2 ^ 1 * (q - 1) ^ 1 * q ^ (2 - 1 - 1) ≤ (Function.support f).ncard ∧
      ((Function.support f).ncard = 2 ^ 1 * (q - 1) ^ 1 * q ^ (2 - 1 - 1) ↔
        ∃ σ : Equiv.Perm (Fin 2), SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 2 q 1 1) := by
  rw [SimpleGraph.uniformHammingEigenspaceSum_self] at hf
  have htarget : 2 ^ 1 * (q - 1) ^ 1 * q ^ (2 - 1 - 1) = 2 * (q - 1) := by simp
  rw [htarget]
  have hle_impl : (Function.support f).ncard ≤ 2 * (q - 1) →
      (Function.support f).ncard = 2 * (q - 1) ∧
        ∃ σ : Equiv.Perm (Fin 2), SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 2 q 1 1 := by
    intro hle
    obtain ⟨k, m, c, hc, rfl⟩ := two_one_one_char hq hf hne hle
    have hmem : c • elemA1 q k m ∈ funcClassF1 2 q 1 1 := smul_elemA1_mem_funcClassF1 hc
    have hcard : (Function.support (c • elemA1 q k m)).ncard = 2 * (q - 1) := by
      have hsupp : Function.support (c • elemA1 q k m) = Function.support (elemA1 q k m) := by
        ext x
        simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
          and_iff_right hc]
      rw [hsupp, ncard_support_elemA1]
    exact ⟨hcard, 1, by simpa using hmem⟩
  refine ⟨?_, ⟨fun heq ↦ (hle_impl heq.le).2, fun ⟨σ, hσ⟩ ↦ ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have heq := (hle_impl hlt.le).1
    omega
  · have h := (constructions_of_eigenfunctions_one (by decide : 1 + 1 ≤ 2) hσ).2
    rw [SimpleGraph.ncard_support_uniformHammingPerm, htarget] at h
    exact h

end BaseCaseTwoOneOne

/-! ### 3. Base Case `i = 0` -/

section LemmaOneOne

/-- If all slices of `f` along `Fin.last n` except `p` vanish, then `f` factors as the tensor
product of its `p`-slice with `elemA4 q p`. -/
theorem slice_tensor_elemA4 {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ) (p : Fin q)
    (hvan : ∀ k : Fin q, k ≠ p → SimpleGraph.uniformHammingSlice f (Fin.last n) k = 0) :
    f = SimpleGraph.uniformHammingTensorFun
      (SimpleGraph.uniformHammingSlice f (Fin.last n) p) (elemA4 q p) := by
  ext x
  rw [SimpleGraph.uniformHammingTensorFun_apply, elemA4_apply]
  have hnat : (Fin.natAdd n (0 : Fin 1)) = Fin.last n := Fin.ext rfl
  have h0 : x (Fin.natAdd n 0) = x (Fin.last n) := congrArg x hnat
  rw [h0]
  have hx : x = Fin.insertNth (Fin.last n) (x (Fin.last n)) (fun i : Fin n ↦ x (Fin.castAdd 1 i)) :=
    funext fun i ↦ by
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) i with rfl | ⟨s, rfl⟩
      · simp
      · simp [Fin.succAbove_last, Fin.castAdd]; rfl
  by_cases hxp : x (Fin.last n) = p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxp h, mul_one, SimpleGraph.uniformHammingSlice_apply]
    conv_lhs => rw [hx, hxp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxp, mul_zero]
    have hs0 := congrFun (hvan (x (Fin.last n)) hxp) (fun i : Fin n ↦ x (Fin.castAdd 1 i))
    rw [SimpleGraph.uniformHammingSlice_apply] at hs0
    conv_lhs => rw [hx]
    exact hs0

/-- **Lemma 7** (`MSV2.tex:262-265`): sharp lower bound and characterization at `i = 0`: for
`j ≤ n`, `3 ≤ q`, and any nonzero `f ∈ U_{[0, j]}(n, q)`, `|f| ≥ q^(n - j)`, with equality if and
only if `f_σ ∈ F₁(n, q, 0, j)` for some coordinate permutation `σ`. -/
theorem lemma_1_1 {n q j : ℕ} (hn : j ≤ n) (hq : 3 ≤ q) {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q 0 j) (hne : f ≠ 0) :
    q ^ (n - j) ≤ (Function.support f).ncard ∧
      ((Function.support f).ncard = q ^ (n - j) ↔
        ∃ σ : Equiv.Perm (Fin n), SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 n q 0 j) := by
  induction n generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    have hcard : (Function.support f).ncard = 1 := by
      have hc : f Fin.elim0 ≠ 0 := fun h ↦ hne (funext fun x ↦ by
        rw [Subsingleton.elim x Fin.elim0]; exact h)
      have hsupp : Function.support f = ((Finset.univ : Finset (Fin 0 → Fin q)) : Set _) := by
        ext x
        simp only [Function.mem_support, Finset.mem_coe, Finset.mem_univ, iff_true]
        rw [Subsingleton.elim x Fin.elim0]; exact hc
      rw [hsupp, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, pow_zero]
    have hmem : f ∈ funcClassF1 0 q 0 0 := by
      have hc : f Fin.elim0 ≠ 0 := fun h ↦ hne (funext fun x ↦ by
        rw [Subsingleton.elim x Fin.elim0]; exact h)
      refine ⟨le_rfl, le_rfl, f Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, hc,
        fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, ?_⟩
      ext x
      rw [funcClassF1_eval, Subsingleton.elim x Fin.elim0]
      simp
    simp only [Nat.sub_zero, pow_zero, hcard, le_refl, true_and, true_iff]
    exact ⟨1, by simpa using hmem⟩
  | succ n ih =>
    have hback : (∃ σ : Equiv.Perm (Fin (n + 1)),
        SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (n + 1) q 0 j) →
        (Function.support f).ncard = q ^ (n + 1 - j) := by
      rintro ⟨σ, hσ⟩
      have h := (constructions_of_eigenfunctions_one (by omega : 0 + j ≤ n + 1) hσ).2
      rw [SimpleGraph.ncard_support_uniformHammingPerm] at h
      simpa using h
    have hle_impl : (Function.support f).ncard ≤ q ^ (n + 1 - j) →
        (Function.support f).ncard = q ^ (n + 1 - j) ∧
          ∃ σ : Equiv.Perm (Fin (n + 1)),
            SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (n + 1) q 0 j := by
      intro hle
      cases j with
      | zero =>
        simp only [Nat.cast_zero, SimpleGraph.uniformHammingEigenspaceSum_self] at hf
        obtain ⟨c, rfl⟩ := eq_const_of_mem_eigenspace_zero (by omega) hf
        have hc : c ≠ 0 := fun h ↦ hne (funext fun _ ↦ h)
        have hcard : (Function.support (fun _ : Fin (n + 1) → Fin q ↦ c)).ncard =
            q ^ (n + 1) := ncard_support_const_ne_zero hc
        have hmem : (fun _ : Fin (n + 1) → Fin q ↦ c) ∈ funcClassF1 (n + 1) q 0 0 := by
          refine ⟨le_rfl, by omega, c, Fin.elim0, fun _ ↦ elemA3 q, Fin.elim0, hc,
            fun s ↦ s.elim0, fun _ ↦ rfl, fun s ↦ s.elim0, ?_⟩
          ext x; rw [funcClassF1_eval]; simp [elemA3_apply]
        exact ⟨by simpa using hcard, 1, by simpa using hmem⟩
      | succ j' =>
        have hdiff_ex : ∃ (r : Fin (n + 1)) (k m : Fin q),
            SimpleGraph.uniformHammingSlice f r k ≠ SimpleGraph.uniformHammingSlice f r m := by
          by_contra hall
          push Not at hall
          obtain ⟨c, rfl⟩ := eq_const_of_all_slices_eq hall
          have hc : c ≠ 0 := fun h ↦ hne (funext fun _ ↦ h)
          have hcard := ncard_support_const_ne_zero (n := n + 1) (q := q) hc
          rw [hcard] at hle
          have hlt : q ^ (n + 1 - (j' + 1)) < q ^ (n + 1) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        obtain ⟨r, k, m, hkm_slice⟩ := hdiff_ex
        have hkm : k ≠ m := fun h ↦ hkm_slice (by subst h; rfl)
        let τ₁ : Equiv.Perm (Fin (n + 1)) := Equiv.swap r (Fin.last n)
        let g : (Fin (n + 1) → Fin q) → ℝ := SimpleGraph.uniformHammingPerm f τ₁
        have hg_mem : g ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q 0 (j' + 1 : ℕ) :=
          (SimpleGraph.uniformHammingPerm_mem_uniformHammingEigenspaceSum_iff _ _ _ _).mpr hf
        have hg_card : (Function.support g).ncard = (Function.support f).ncard :=
          SimpleGraph.ncard_support_uniformHammingPerm f τ₁
        have hkm_g : SimpleGraph.uniformHammingSlice g (Fin.last n) k ≠
            SimpleGraph.uniformHammingSlice g (Fin.last n) m := by
          intro heq
          exact hkm_slice ((uniformHammingSlice_swap_last_eq_iff f r k m).mp heq)
        let gk := SimpleGraph.uniformHammingSlice g (Fin.last n) k
        let gm := SimpleGraph.uniformHammingSlice g (Fin.last n) m
        have hdiff_mem : gk - gm ∈ SimpleGraph.uniformHammingEigenspaceSum n q 0 j' := by
          have hred := (lemma_reduction_2 hg_mem (Fin.last n)).1 k m
          rw [zero_sub, uniformHammingEigenspaceSum_neg_one_left] at hred
          simpa using hred
        have hdiff_lb := (ih (by omega) hdiff_mem (sub_ne_zero.mpr hkm_g)).1
        have hsum_g := SimpleGraph.sum_ncard_support_uniformHammingSlice g (Fin.last n)
        have hm_mem : m ∈ (Finset.univ.erase k : Finset (Fin q)) :=
          Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ _⟩
        have hsplit : (Function.support g).ncard =
            (Function.support gk).ncard + (Function.support gm).ncard +
              ∑ a ∈ (Finset.univ.erase k).erase m,
                (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) a)).ncard := by
          rw [hsum_g, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase (Finset.univ.erase k) _ hm_mem]
          change (Function.support gk).ncard +
              ((Function.support gm).ncard + _) = _
          omega
        have htri := ncard_support_sub_le gk gm
        have hpow_eq : q ^ (n - j') = q ^ (n + 1 - (j' + 1)) := by congr 1; omega
        rw [hpow_eq] at hdiff_lb
        have hkm_eq : (Function.support gk).ncard + (Function.support gm).ncard =
            q ^ (n + 1 - (j' + 1)) := by omega
        have hrest_zero : ∀ a : Fin q, a ≠ k → a ≠ m →
            SimpleGraph.uniformHammingSlice g (Fin.last n) a = 0 := by
          intro a hak ham
          have ha_mem : a ∈ (Finset.univ.erase k).erase m :=
            Finset.mem_erase.mpr ⟨ham, Finset.mem_erase.mpr ⟨hak, Finset.mem_univ _⟩⟩
          have hle_sum :
              (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) a)).ncard ≤
                ∑ b ∈ (Finset.univ.erase k).erase m,
                  (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) b)).ncard :=
            Finset.single_le_sum (f := fun b ↦
              (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) b)).ncard)
              (fun _ _ ↦ Nat.zero_le _) ha_mem
          have hzero : (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) a)).ncard =
              0 := by omega
          exact (ncard_support_eq_zero_iff _).mp hzero
        have hex_other : ∃ a₀ : Fin q, a₀ ≠ k ∧ a₀ ≠ m := by
          have hcard : ((Finset.univ.erase k).erase m : Finset (Fin q)).card = q - 2 := by
            rw [Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨a₀, ha₀⟩ :=
            Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase k).erase m).card)
          have h1 := Finset.mem_erase.mp ha₀
          have h2 := Finset.mem_erase.mp h1.2
          exact ⟨a₀, h2.1, h1.1⟩
        obtain ⟨a₀, ha0k, ha0m⟩ := hex_other
        have ha0_zero := hrest_zero a₀ ha0k ha0m
        have hgk_mem : gk ∈ SimpleGraph.uniformHammingEigenspaceSum n q 0 j' := by
          have hred := (lemma_reduction_2 hg_mem (Fin.last n)).1 k a₀
          rw [zero_sub, uniformHammingEigenspaceSum_neg_one_left, ha0_zero, sub_zero] at hred
          simpa using hred
        have hgm_mem : gm ∈ SimpleGraph.uniformHammingEigenspaceSum n q 0 j' := by
          have hred := (lemma_reduction_2 hg_mem (Fin.last n)).1 m a₀
          rw [zero_sub, uniformHammingEigenspaceSum_neg_one_left, ha0_zero, sub_zero] at hred
          simpa using hred
        have hnot_both : gk = 0 ∨ gm = 0 := by
          by_contra hboth
          push Not at hboth
          have hlb1 := (ih (by omega) hgk_mem hboth.1).1
          have hlb2 := (ih (by omega) hgm_mem hboth.2).1
          have hpos : 0 < q ^ (n + 1 - (j' + 1)) := Nat.pow_pos (by omega)
          rw [hpow_eq] at hlb1 hlb2
          omega
        have hpair : ∃ p : Fin q, (p = k ∨ p = m) ∧
            SimpleGraph.uniformHammingSlice g (Fin.last n) p ∈
              SimpleGraph.uniformHammingEigenspaceSum n q 0 j' ∧
            SimpleGraph.uniformHammingSlice g (Fin.last n) p ≠ 0 ∧
            (∀ a : Fin q, a ≠ p → SimpleGraph.uniformHammingSlice g (Fin.last n) a = 0) := by
          rcases hnot_both with hgk0 | hgm0
          · have hgm_ne : gm ≠ 0 := by
              intro h
              apply hkm_g
              change gk = gm
              rw [hgk0, h]
            refine ⟨m, Or.inr rfl, hgm_mem, hgm_ne, fun a ham ↦ ?_⟩
            by_cases hak : a = k
            · subst hak; exact hgk0
            · exact hrest_zero a hak ham
          · have hgk_ne : gk ≠ 0 := by
              intro h
              apply hkm_g
              change gk = gm
              rw [h, hgm0]
            refine ⟨k, Or.inl rfl, hgk_mem, hgk_ne, fun a hak ↦ ?_⟩
            by_cases ham : a = m
            · subst ham; exact hgm0
            · exact hrest_zero a hak ham
        obtain ⟨p, _, hp_mem, hp_ne, hp_van⟩ := hpair
        have hgp := ih (by omega) hp_mem hp_ne
        have hp_le : (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) p)).ncard ≤
            (Function.support g).ncard := by
          rw [hsum_g]
          exact Finset.single_le_sum (f := fun b ↦
            (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) b)).ncard)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        have hp_card : (Function.support (SimpleGraph.uniformHammingSlice g (Fin.last n) p)).ncard =
            q ^ (n - j') := by omega
        obtain ⟨π, hπ⟩ := hgp.2.mp hp_card
        have hg_tensor : g = SimpleGraph.uniformHammingTensorFun
            (SimpleGraph.uniformHammingSlice g (Fin.last n) p) (elemA4 q p) :=
          slice_tensor_elemA4 g p hp_van
        have hperm_mem :
            SimpleGraph.uniformHammingPerm g (liftLastPerm π) ∈
              funcClassF1 (n + 1) q 0 (j' + 1) := by
          rw [hg_tensor, uniformHammingPerm_tensorFun_liftLastPerm]
          exact funcClassF1_append_elemA4 hπ ((mem_setA4_iff q _).mpr ⟨p, rfl⟩)
        refine ⟨by omega, liftLastPerm π * τ₁, ?_⟩
        rwa [← SimpleGraph.uniformHammingPerm_mul]
    refine ⟨?_, ⟨fun heq ↦ (hle_impl heq.le).2, hback⟩⟩
    by_contra hlt
    push Not at hlt
    have heq := (hle_impl hlt.le).1
    omega

end LemmaOneOne

end Papers.arxiv_1807_09139
