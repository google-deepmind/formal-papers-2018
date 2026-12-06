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

public import PaperLib.Combinatorics.SpectralGraph.HammingSpectrum
import Papers.arxiv_1807_09139.Constructions

/-!
# Slice Reduction, Uniformity, and Lower Bounds on Hamming Graphs

Formalizes Section 2 (`uniform` functions) and Section 4 (Reduction Lemma, Lemmas 3–6) of
*Minimum supports of functions on the Hamming graphs with spectral constraints*
(`arXiv:1807.09139v3`), plus slice-permutation normalization helpers used in the inductive proofs
of Sections 5 and 6.

## Main declarations

- `Papers.arxiv_1807_09139.IsUniform`: coordinate-slice uniformity predicate.
- `Papers.arxiv_1807_09139.lemma_reduction_1`: Lemma 3, slice reduction for a single eigenspace
  $U_i(n, q)$.
- `Papers.arxiv_1807_09139.lemma_reduction_2`: Lemma 4, slice reduction for a band sum
  $U_{[i, j]}(n, q)$.
- `Papers.arxiv_1807_09139.lemma_reduction_3`: Lemma 5, vanishing-slices reduction onto
  $U_{[i, j - 1]}(n - 1, q)$ (on `Fin n → Fin q` for `f : (Fin (n + 1) → Fin q) → ℝ`).
- `Papers.arxiv_1807_09139.lemma_nizhnya_ocenka`: Lemma 6, lower bound for nearly constant slices.
- `Papers.arxiv_1807_09139.ncard_support_pos_iff`: positivity of support cardinality.

## Source correspondence

- Section 2 (`MSV2.tex`, line 91):
  - `uniform` function: `IsUniform`.
- Section 4 (`MSV2.tex`, lines 189–246):
  - Lemma 3 (lines 192–201): `lemma_reduction_1`.
  - Lemma 4 (lines 220–229): `lemma_reduction_2`.
  - Lemma 5 (lines 231–236): `lemma_reduction_3`.
  - Lemma 6 (lines 239–244): `lemma_nizhnya_ocenka`.

## Formalization notes

In `MSV2.tex` (line 232), the statement of Lemma 5 prints $f_m^r \in U_{[i, j-1]}(n, q)$ instead
of $U_{[i, j-1]}(n - 1, q)$ (as proved at line 235 and used downstream at lines 314, 339, 380,
391, and 416), and its proof implicitly requires $q \ge 2$ so that an index $k \ne m$ exists.
`lemma_reduction_3` formalizes the intended codomain dimension on `Fin n → Fin q` with `2 ≤ q`,
and `reduction_3_literal_counterexample` constructs an explicit witness to the literal dimension
mismatch. Similarly, Lemma 6 (`MSV2.tex`, line 240) uses distinct slice indices
$0, \ldots, q - 2, q - 1$, so `lemma_nizhnya_ocenka` makes the implicit guard `2 ≤ q` explicit.
See `README.md` (`Formalization Notes`).
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Coordinate-Slice Uniformity and Basic Normalization -/

section Uniformity

/-- A function `f : (Fin n → Fin q) → ℝ` is uniform if for every coordinate `r : Fin n`
(when `n = m + 1`), there exists `l : Fin q` such that all slices `f_k^r` for `k ≠ l` agree;
for `n = 0` this holds vacuously. -/
@[expose, nolint defsWithUnderscore] def IsUniform : {n q : ℕ} → ((Fin n → Fin q) → ℝ) → Prop
  | 0, _, _ => True
  | _ + 1, _, f => ∀ r : Fin (_ + 1), ∃ l : Fin _, ∀ k m : Fin _,
      k ≠ l → m ≠ l → SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m

/-- Definitional expansion of `IsUniform` at `n + 1`. -/
theorem isUniform_def {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ) :
    IsUniform f =
      ∀ r : Fin (n + 1), ∃ l : Fin q, ∀ k m : Fin q,
        k ≠ l → m ≠ l →
        SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m := rfl

@[simp, grind =]
theorem isUniform_iff {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ) :
    IsUniform f ↔
      ∀ r : Fin (n + 1), ∃ l : Fin q, ∀ k m : Fin q,
        k ≠ l → m ≠ l →
        SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m := Iff.rfl

@[simp]
theorem isUniform_zero_dim {q : ℕ} (f : (Fin 0 → Fin q) → ℝ) : IsUniform f := trivial

/-- Triangle-inequality bound on the support cardinality of a difference `f - g`. -/
theorem ncard_support_sub_le {V : Type*} [Finite V] (f g : V → ℝ) :
    (Function.support (f - g)).ncard ≤
      (Function.support f).ncard + (Function.support g).ncard := by
  classical
  have hsub : Function.support (f - g) ⊆ Function.support f ∪ Function.support g := by
    intro x hx
    simp only [Function.mem_support, Pi.sub_apply, Set.mem_union] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by rw [h.1, h.2, sub_self])
  have hfin1 : (Function.support f).Finite := Set.toFinite _
  have hfin2 : (Function.support g).Finite := Set.toFinite _
  exact (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)

/-- Triangle-inequality bound on the support cardinality of a sum `f + g`. -/
theorem ncard_support_add_le {V : Type*} [Finite V] (f g : V → ℝ) :
    (Function.support (f + g)).ncard ≤
      (Function.support f).ncard + (Function.support g).ncard := by
  have h : f + g = f - (-g) := by ext x; simp [sub_neg_eq_add]
  rw [h]
  simpa [Function.support_neg] using ncard_support_sub_le f (-g)

/-- Triangle-inequality bound on `a • f + g` for `a : ℝ`. -/
theorem ncard_support_smul_add_le {V : Type*} [Finite V] (a : ℝ) (f g : V → ℝ) :
    (Function.support (a • f + g)).ncard ≤
      (Function.support f).ncard + (Function.support g).ncard := by
  have hsub : (Function.support (a • f)).ncard ≤ (Function.support f).ncard := by
    refine Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)
    simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact right_ne_zero_of_mul hx
  exact (ncard_support_add_le (a • f) g).trans (Nat.add_le_add_right hsub _)

/-- A real function on a finite domain is nonzero iff its support cardinality is positive. -/
theorem ncard_support_pos_iff {V : Type*} [Finite V] (f : V → ℝ) :
    0 < (Function.support f).ncard ↔ f ≠ 0 := by
  rw [Set.ncard_pos (Set.toFinite _), Function.support_nonempty_iff]

/-- A real function on a finite domain vanishes iff its support cardinality is zero. -/
theorem ncard_support_eq_zero_iff {V : Type*} [Finite V] (f : V → ℝ) :
    (Function.support f).ncard = 0 ↔ f = 0 := by
  have h := ncard_support_pos_iff f
  exact ⟨fun h0 ↦ by_contra fun hne ↦ by have hp := h.mpr hne; omega,
    fun hf ↦ by subst hf; simp⟩

/-- Swapping `k` and `m` in coordinate `r` is an involution on `Fin (n + 1) → Fin q`, preserving
support cardinality, spectral membership, and uniformity, while moving slice `r k` to `r m`. -/
@[expose, nolint defsWithUnderscore] def coordSwap {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q) :
    ((Fin (n + 1) → Fin q) → ℝ) → ((Fin (n + 1) → Fin q) → ℝ) :=
  fun f x ↦ f (fun i ↦ if i = r then Equiv.swap k m (x r) else x i)

/-- Definitional expansion of `coordSwap`. -/
theorem coordSwap_def {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    coordSwap r k m f = fun x ↦ f (fun i ↦ if i = r then Equiv.swap k m (x r) else x i) := rfl

@[simp, grind =]
theorem coordSwap_apply {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) (x : Fin (n + 1) → Fin q) :
    coordSwap r k m f x = f (fun i ↦ if i = r then Equiv.swap k m (x r) else x i) := rfl

private def coordSwapEquiv {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q) :
    SimpleGraph.uniformHammingGraph (n + 1) q ≃g SimpleGraph.uniformHammingGraph (n + 1) q :=
  SimpleGraph.piHammingGraphCongr (Equiv.refl (Fin (n + 1)))
    (fun i ↦ if i = r then Equiv.swap k m else Equiv.refl (Fin q))

private lemma coordSwap_eq_comp {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    coordSwap r k m f = f ∘ coordSwapEquiv r k m := by
  ext x
  rw [coordSwap_apply, Function.comp_apply]
  refine congrArg f (funext fun i ↦ ?_)
  change _ = (if i = r then Equiv.swap k m else Equiv.refl (Fin q)) (x i)
  split_ifs with h
  · subst h; rfl
  · rfl

@[simp]
theorem ncard_support_coordSwap {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    (Function.support (coordSwap r k m f)).ncard = (Function.support f).ncard := by
  rw [coordSwap_eq_comp]
  let e := coordSwapEquiv r k m
  have hpre : Function.support (f ∘ e) = e.toEquiv ⁻¹' Function.support f := by
    ext x; simp [Function.mem_support]
  rw [hpre]
  exact Set.ncard_congr (fun x _ ↦ e x) (fun _ hx ↦ hx) (fun _ _ _ _ h ↦ e.injective h)
    fun y hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩

@[simp]
theorem coordSwap_eq_zero_iff {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    coordSwap r k m f = 0 ↔ f = 0 := by
  rw [← ncard_support_eq_zero_iff, ncard_support_coordSwap, ncard_support_eq_zero_iff]

@[simp]
theorem coordSwap_mem_uniformHammingEigenspace_iff {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) (i : ℤ) :
    coordSwap r k m f ∈ SimpleGraph.uniformHammingEigenspace (n + 1) q i ↔
      f ∈ SimpleGraph.uniformHammingEigenspace (n + 1) q i := by
  by_cases hi : 0 ≤ i ∧ i ≤ ((n + 1 : ℕ) : ℤ)
  · rw [SimpleGraph.uniformHammingEigenspace_of_mem hi.1 hi.2, coordSwap_eq_comp]
    exact (coordSwapEquiv r k m).mem_eigenspace_comp_iff _ f
  · simp [SimpleGraph.uniformHammingEigenspace_of_notMem hi]

@[simp]
theorem coordSwap_mem_uniformHammingEigenspaceSum_iff {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) (i j : ℤ) :
    coordSwap r k m f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j ↔
      f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j := by
  have himp : ∀ g : (Fin (n + 1) → Fin q) → ℝ,
      g ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j →
      coordSwap r k m g ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := (SimpleGraph.mem_uniformHammingEigenspaceSum_iff_exists_sum g).mp hg
    rw [SimpleGraph.mem_uniformHammingEigenspaceSum_iff_exists_sum]
    refine ⟨fun t ↦ coordSwap r k m (c t), fun t ht ↦ ?_, ?_⟩
    · exact (coordSwap_mem_uniformHammingEigenspace_iff r k m (c t) t).mpr (hc t ht)
    · ext x; simp [coordSwap_apply]
  refine ⟨fun h ↦ ?_, himp f⟩
  have h2 : coordSwap r k m (coordSwap r k m f) = f := by
    ext x
    rw [coordSwap_apply, coordSwap_apply]
    refine congrArg f (funext fun s ↦ ?_)
    by_cases hs : s = r <;> simp [hs]
  have h1 := himp (coordSwap r k m f) h
  rwa [h2] at h1

theorem coordSwap_slice {n q : ℕ} (r : Fin (n + 1)) (k m a : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    SimpleGraph.uniformHammingSlice (coordSwap r k m f) r a =
      SimpleGraph.uniformHammingSlice f r (Equiv.swap k m a) := by
  ext y
  rw [SimpleGraph.uniformHammingSlice_apply, coordSwap_apply,
    SimpleGraph.uniformHammingSlice_apply]
  refine congrArg f (funext fun i ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨s, rfl⟩
  · simp
  · have hne : r.succAbove s ≠ r := Fin.succAbove_ne r s
    simp [hne]

private lemma exists_succAbove_eq_of_ne {n : ℕ} (v r : Fin (n + 1)) (hvr : v ≠ r) :
    ∃ s : Fin n, v.succAbove s = r := by
  rcases Fin.eq_self_or_eq_succAbove v r with h | ⟨s, hs⟩
  · exact (hvr h.symm).elim
  · exact ⟨s, hs.symm⟩

theorem coordSwap_slice_other {n q : ℕ} {r v : Fin (n + 2)} (hvr : v ≠ r) (k m a : Fin q)
    (f : (Fin (n + 2) → Fin q) → ℝ) :
    ∃ s : Fin (n + 1), v.succAbove s = r ∧
      SimpleGraph.uniformHammingSlice (coordSwap r k m f) v a =
        coordSwap s k m (SimpleGraph.uniformHammingSlice f v a) := by
  obtain ⟨s, hs⟩ := exists_succAbove_eq_of_ne v r hvr
  refine ⟨s, hs, ?_⟩
  ext y
  simp only [SimpleGraph.uniformHammingSlice_apply, coordSwap_apply]
  refine congrArg f (funext fun i ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove v i with hvi | ⟨t, hti⟩
  · rw [hvi]
    simp [hvr]
  · rw [hti, Fin.insertNth_apply_succAbove]
    by_cases ht : t = s
    · subst ht
      rw [← hs, Fin.insertNth_apply_succAbove]
      simp
    · have hne : v.succAbove t ≠ r := fun h ↦
        ht (Fin.succAbove_right_injective (h.trans hs.symm))
      simp [hne, ht]

/-- Any coordinate-slice swap preserves `IsUniform`. -/
theorem isUniform_coordSwap_iff {n q : ℕ} (r : Fin (n + 1)) (k m : Fin q)
    (f : (Fin (n + 1) → Fin q) → ℝ) :
    IsUniform (coordSwap r k m f) ↔ IsUniform f := by
  cases n with
  | zero =>
    have himp : ∀ g : (Fin 1 → Fin q) → ℝ, IsUniform g → IsUniform (coordSwap r k m g) := by
      intro g hg v
      have hr : v = r := Fin.fin_one_eq_zero v ▸ Fin.fin_one_eq_zero r ▸ rfl
      subst hr
      obtain ⟨l, hl⟩ := hg v
      refine ⟨Equiv.swap k m l, fun a b ha hb ↦ ?_⟩
      rw [coordSwap_slice, coordSwap_slice]
      refine hl _ _ (fun h ↦ ha ?_) (fun h ↦ hb ?_)
      · rw [← h, Equiv.swap_apply_self]
      · rw [← h, Equiv.swap_apply_self]
    refine ⟨fun h ↦ ?_, himp f⟩
    have h2 : coordSwap r k m (coordSwap r k m f) = f := by
      ext x
      rw [coordSwap_apply, coordSwap_apply]
      refine congrArg f (funext fun s ↦ ?_)
      by_cases hs : s = r <;> simp [hs]
    have h1 := himp (coordSwap r k m f) h
    rwa [h2] at h1
  | succ m' =>
    have himp : ∀ g : (Fin (m' + 2) → Fin q) → ℝ, IsUniform g → IsUniform (coordSwap r k m g) := by
      intro g hg v
      by_cases hv : v = r
      · subst hv
        obtain ⟨l, hl⟩ := hg v
        refine ⟨Equiv.swap k m l, fun a b ha hb ↦ ?_⟩
        rw [coordSwap_slice, coordSwap_slice]
        refine hl _ _ (fun h ↦ ha ?_) (fun h ↦ hb ?_)
        · rw [← h, Equiv.swap_apply_self]
        · rw [← h, Equiv.swap_apply_self]
      · obtain ⟨l, hl⟩ := hg v
        refine ⟨l, fun a b ha hb ↦ ?_⟩
        obtain ⟨sa, hsa_eq, hsa⟩ := coordSwap_slice_other hv k m a g
        obtain ⟨sb, hsb_eq, hsb⟩ := coordSwap_slice_other hv k m b g
        have hss : sa = sb := Fin.succAbove_right_injective (hsa_eq.trans hsb_eq.symm)
        rw [hsa, hsb, hss, hl a b ha hb]
    refine ⟨fun h ↦ ?_, himp f⟩
    have h2 : coordSwap r k m (coordSwap r k m f) = f := by
      ext x
      rw [coordSwap_apply, coordSwap_apply]
      refine congrArg f (funext fun s ↦ ?_)
      by_cases hs : s = r <;> simp [hs]
    have h1 := himp (coordSwap r k m f) h
    rwa [h2] at h1

/-- Permuting coordinates `r` and `Fin.last n` via `Equiv.swap r (Fin.last n)`. -/
theorem uniformHammingSlice_perm_last {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    ∃ τ : Equiv.Perm (Fin n),
      SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingPerm f (Equiv.swap r (Fin.last n)))
        (Fin.last n) k =
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingSlice f r k) τ := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap r (Fin.last n)
  let hbi : ∀ s : Fin n, r ≠ σ ((Fin.last n).succAbove s) := by
    intro s heq
    have h1 := congrArg σ heq.symm
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
    exact Fin.succAbove_ne (Fin.last n) s h1
  let hbi_inv : ∀ s : Fin n, Fin.last n ≠ σ (r.succAbove s) := by
    intro s heq
    have h1 := congrArg σ heq.symm
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
    exact Fin.succAbove_ne r s h1
  let f1 : Fin n → Fin n := fun s ↦ Classical.choose (exists_succAbove_eq_of_ne r _ (hbi s))
  let f2 : Fin n → Fin n :=
    fun s ↦ Classical.choose (exists_succAbove_eq_of_ne (Fin.last n) _ (hbi_inv s))
  have hf1 : ∀ s : Fin n, r.succAbove (f1 s) = σ ((Fin.last n).succAbove s) :=
    fun s ↦ Classical.choose_spec (exists_succAbove_eq_of_ne r _ (hbi s))
  have hf2 : ∀ s : Fin n, (Fin.last n).succAbove (f2 s) = σ (r.succAbove s) :=
    fun s ↦ Classical.choose_spec (exists_succAbove_eq_of_ne (Fin.last n) _ (hbi_inv s))
  let e : Fin n ≃ Fin n :=
    { toFun := f1
      invFun := f2
      left_inv := fun s ↦ by
        have h1 : (Fin.last n).succAbove (f2 (f1 s)) = (Fin.last n).succAbove s := by
          rw [hf2, hf1, Equiv.swap_apply_self]
        exact Fin.succAbove_right_injective h1
      right_inv := fun s ↦ by
        have h1 : r.succAbove (f1 (f2 s)) = r.succAbove s := by
          rw [hf1, hf2, Equiv.swap_apply_self]
        exact Fin.succAbove_right_injective h1 }
  refine ⟨e.symm, ?_⟩
  ext y
  rw [SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingPerm_apply,
    SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingSlice_apply]
  refine congrArg f (funext fun j ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove r j with hjr | ⟨s, hjs⟩
  · rw [hjr]
    have hlast : σ r = Fin.last n := Equiv.swap_apply_left r (Fin.last n)
    rw [hlast, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rw [hjs, Fin.insertNth_apply_succAbove]
    have hs : σ (r.succAbove s) = (Fin.last n).succAbove (e.symm s) := (hf2 s).symm
    rw [hs, Fin.insertNth_apply_succAbove]

/-- Permuting coordinates preserves `IsUniform`. -/
theorem isUniform_uniformHammingPerm_iff {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsUniform (SimpleGraph.uniformHammingPerm f σ) ↔ IsUniform f := by
  cases n with
  | zero => simp
  | succ m =>
    have himp : ∀ g : (Fin (m + 1) → Fin q) → ℝ, ∀ π : Equiv.Perm (Fin (m + 1)),
        IsUniform g → IsUniform (SimpleGraph.uniformHammingPerm g π) := by
      intro g π hg r
      obtain ⟨l, hl⟩ := hg (π⁻¹ r)
      refine ⟨l, fun a b ha hb ↦ ?_⟩
      ext y
      simp only [SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingPerm_apply]
      let hne_sub : ∀ s : Fin m, π⁻¹ r ≠ π⁻¹ (r.succAbove s) :=
        fun s h ↦ Fin.succAbove_ne r s (π⁻¹.injective h).symm
      let sub : Fin m → Fin m :=
        fun s ↦ Classical.choose (exists_succAbove_eq_of_ne (π⁻¹ r) _ (hne_sub s))
      have hsub_spec : ∀ s : Fin m, (π⁻¹ r).succAbove (sub s) = π⁻¹ (r.succAbove s) :=
        fun s ↦ Classical.choose_spec (exists_succAbove_eq_of_ne (π⁻¹ r) _ (hne_sub s))
      have hsub_inj : Function.Injective sub := fun s₁ s₂ h ↦ by
        have h1 : (π⁻¹ r).succAbove (sub s₁) = (π⁻¹ r).succAbove (sub s₂) :=
          congrArg (π⁻¹ r).succAbove h
        rw [hsub_spec s₁, hsub_spec s₂] at h1
        exact Fin.succAbove_right_injective (π⁻¹.injective h1)
      have hsub_surj : Function.Surjective sub := Finite.surjective_of_injective hsub_inj
      let e := Equiv.ofBijective sub ⟨hsub_inj, hsub_surj⟩
      have hy : ∀ k : Fin q,
          g (fun i ↦ Fin.insertNth (α := fun _ ↦ Fin q) r k y (π i)) =
            SimpleGraph.uniformHammingSlice g (π⁻¹ r) k (y ∘ e.symm) := fun k ↦ by
        rw [SimpleGraph.uniformHammingSlice_apply]
        refine congrArg g (funext fun i ↦ ?_)
        rcases Fin.eq_self_or_eq_succAbove (π⁻¹ r) i with hi | ⟨t, hi⟩
        · rw [hi]
          have hπ : π (π⁻¹ r) = r := π.apply_symm_apply r
          rw [hπ, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · rw [hi]
          have ht : π ((π⁻¹ r).succAbove t) = r.succAbove (e.symm t) := by
            have h1 : (π⁻¹ r).succAbove (sub (e.symm t)) = π⁻¹ (r.succAbove (e.symm t)) :=
              hsub_spec (e.symm t)
            have h2 : sub (e.symm t) = t := e.apply_symm_apply t
            rw [h2] at h1
            have h3 := congrArg π h1
            simpa [Equiv.Perm.inv_def] using h3
          rw [ht, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          rfl
      rw [hy a, hy b, hl a b ha hb]
    refine ⟨fun h ↦ ?_, himp f σ⟩
    have h1 := himp (SimpleGraph.uniformHammingPerm f σ) σ⁻¹ h
    simpa [SimpleGraph.uniformHammingPerm_mul] using h1

/-- When `f : (Fin (n + 1) → Fin q) → ℝ` is not uniform, there is a coordinate `r` where no
single value `l` accounts for all slice equalities. -/
theorem not_isUniform_exists_slices {n q : ℕ} {f : (Fin (n + 1) → Fin q) → ℝ}
    (hnu : ¬ IsUniform f) :
    ∃ r : Fin (n + 1), ¬ ∃ l : Fin q, ∀ k m : Fin q, k ≠ l → m ≠ l →
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r m := by
  dsimp [isUniform_def] at hnu
  simpa using hnu

end Uniformity

/-! ### 2. Reduction Lemmas and Slice Lower Bounds -/

section Reduction

/-- **Lemma 3** (`MSV2.tex:192-201`): slice properties for `f ∈ U_i(n + 1, q)`:
1. `f_k^r - f_m^r ∈ U_{i - 1}(n, q)` for all `k, m : Fin q`,
2. `∑ k : Fin q, f_k^r ∈ U_i(n, q)`,
3. `f_k^r ∈ U_{i - 1}(n, q) ⊔ U_i(n, q)` for all `k : Fin q`. -/
theorem lemma_reduction_1 {n q : ℕ} {i : ℤ} {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspace (n + 1) q i) (r : Fin (n + 1)) :
    (∀ k m : Fin q, SimpleGraph.uniformHammingSlice f r k - SimpleGraph.uniformHammingSlice f r m ∈
        SimpleGraph.uniformHammingEigenspace n q (i - 1)) ∧
    (∑ k : Fin q, SimpleGraph.uniformHammingSlice f r k ∈
        SimpleGraph.uniformHammingEigenspace n q i) ∧
    (∀ k : Fin q, SimpleGraph.uniformHammingSlice f r k ∈
        SimpleGraph.uniformHammingEigenspace n q (i - 1) ⊔
          SimpleGraph.uniformHammingEigenspace n q i) :=
  ⟨fun k m ↦ SimpleGraph.uniformHammingSlice_sub_mem_eigenspace hf r k m,
   SimpleGraph.sum_uniformHammingSlice_mem_eigenspace hf r,
   fun k ↦ SimpleGraph.uniformHammingSlice_mem_eigenspace_sup hf r k⟩

/-- **Lemma 4** (`MSV2.tex:220-229`): slice properties for `f ∈ U_{[i, j]}(n + 1, q)`:
1. `f_k^r - f_m^r ∈ U_{[i - 1, j - 1]}(n, q)` for all `k, m : Fin q`,
2. `∑ k : Fin q, f_k^r ∈ U_{[i, j]}(n, q)`,
3. `f_k^r ∈ U_{[i - 1, j]}(n, q)` for all `k : Fin q`. -/
theorem lemma_reduction_2 {n q : ℕ} {i j : ℤ} {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j) (r : Fin (n + 1)) :
    (∀ k m : Fin q, SimpleGraph.uniformHammingSlice f r k - SimpleGraph.uniformHammingSlice f r m ∈
        SimpleGraph.uniformHammingEigenspaceSum n q (i - 1) (j - 1)) ∧
    (∑ k : Fin q, SimpleGraph.uniformHammingSlice f r k ∈
        SimpleGraph.uniformHammingEigenspaceSum n q i j) ∧
    (∀ k : Fin q, SimpleGraph.uniformHammingSlice f r k ∈
        SimpleGraph.uniformHammingEigenspaceSum n q (i - 1) j) :=
  ⟨fun k m ↦ SimpleGraph.uniformHammingSlice_sub_mem_eigenspaceSum hf r k m,
   SimpleGraph.sum_uniformHammingSlice_mem_eigenspaceSum hf r,
   fun k ↦ SimpleGraph.uniformHammingSlice_mem_eigenspaceSum hf r k⟩

/-- **Lemma 5** (`MSV2.tex:231-233`): if `f ∈ U_{[i, j]}(n + 1, q)` and every slice `f_k^r` for
`k ≠ m` vanishes identically (with `2 ≤ q`), then `f_m^r ∈ U_{[i, j - 1]}(n, q)`. (Amends the
codomain dimension index `n` to `n - 1` and makes the `2 ≤ q` guard explicit; see `README.md`.) -/
theorem lemma_reduction_3 {n q : ℕ} (hq : 2 ≤ q) {i j : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j)
    (r : Fin (n + 1)) (m : Fin q)
    (hvan : ∀ k : Fin q, k ≠ m → SimpleGraph.uniformHammingSlice f r k = 0) :
    SimpleGraph.uniformHammingSlice f r m ∈
      SimpleGraph.uniformHammingEigenspaceSum n q i (j - 1) := by
  have hk_exists : ∃ k : Fin q, k ≠ m := by
    by_cases hm0 : m.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hval := congrArg Fin.val h
      simp [hm0] at hval
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      exact hm0 (congrArg Fin.val h).symm
  obtain ⟨k, hkm⟩ := hk_exists
  have h1 : SimpleGraph.uniformHammingSlice f r m ∈
      SimpleGraph.uniformHammingEigenspaceSum n q (i - 1) (j - 1) := by
    have hdiff := SimpleGraph.uniformHammingSlice_sub_mem_eigenspaceSum hf r k m
    rw [hvan k hkm, zero_sub] at hdiff
    have hneg := Submodule.neg_mem _ hdiff
    rwa [neg_neg] at hneg
  have h2 : SimpleGraph.uniformHammingSlice f r m ∈
      SimpleGraph.uniformHammingEigenspaceSum n q i j := by
    have hsum := SimpleGraph.sum_uniformHammingSlice_mem_eigenspaceSum hf r
    have heq : ∑ a : Fin q, SimpleGraph.uniformHammingSlice f r a =
        SimpleGraph.uniformHammingSlice f r m := by
      refine Finset.sum_eq_single m (fun b _ hbm ↦ hvan b hbm) fun hnot ↦ ?_
      exact (hnot (Finset.mem_univ m)).elim
    rwa [heq] at hsum
  have hinf : SimpleGraph.uniformHammingSlice f r m ∈
      SimpleGraph.uniformHammingEigenspaceSum n q (max (i - 1) i) (min (j - 1) j) := by
    rw [← SimpleGraph.uniformHammingEigenspaceSum_inf]
    exact Submodule.mem_inf.mpr ⟨h1, h2⟩
  have hmax : max (i - 1) i = i := max_eq_right (sub_le_self i zero_le_one)
  have hmin : min (j - 1) j = j - 1 := min_eq_left (sub_le_self j zero_le_one)
  rwa [hmax, hmin] at hinf

/-- Witness showing that the literal codomain dimension `(n, q)` printed in Lemma 5 (`MSV2.tex`,
line 232: `f_m^r ∈ U_{[i, j-1]}(n, q)` instead of `(n - 1, q)`) is mismatched: for
`(n + 1, q, i, j) = (2, 3, 1, 2)` and `f = a₂(0, 1) · a₄(2)`, `f ∈ U_{[1, 2]}(2, 3)` with
`f_k^1 = 0` for `k ≠ 2` and `f_2^1 = a₂(0, 1) ≠ 0`, yet `f_2^1` lives on `Fin 1 → Fin 3`
(`card = 3 ≠ 9`), the eigenvalues differ (`λ₁(1, 3) ≠ λ₁(2, 3)`), and `f ∉ U_{[1, 1]}(2, 3)`
while `f_2^1 ∈ U_{[1, 1]}(1, 3)`. -/
theorem reduction_3_literal_counterexample :
    ∃ (n q : ℕ) (i j : ℤ) (r : Fin (n + 1)) (m : Fin q)
      (f : (Fin (n + 1) → Fin q) → ℝ),
      2 ≤ q ∧ 0 ≤ i ∧ i ≤ j ∧ j ≤ (n + 1 : ℤ) ∧
      f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j ∧
      (∀ k : Fin q, k ≠ m → SimpleGraph.uniformHammingSlice f r k = 0) ∧
      SimpleGraph.uniformHammingSlice f r m ∈
        SimpleGraph.uniformHammingEigenspaceSum n q i (j - 1) ∧
      Fintype.card (Fin n → Fin q) ≠ Fintype.card (Fin (n + 1) → Fin q) ∧
      SimpleGraph.uniformHammingEigenvalue n q i ≠
        SimpleGraph.uniformHammingEigenvalue (n + 1) q i ∧
      f ∉ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i (j - 1) ∧
      SimpleGraph.uniformHammingSlice f r m ≠ 0 := by
  let f : (Fin 2 → Fin 3) → ℝ :=
    SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1) (elemA4 3 2)
  refine ⟨1, 3, 1, 2, 1, 2, f, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    by decide, ?_, ?_, ?_⟩
  · have h1 : elemA2 3 0 1 ∈ SimpleGraph.uniformHammingEigenspaceSum 1 3 1 1 := by
      rw [SimpleGraph.uniformHammingEigenspaceSum_self]
      exact elemA2_mem_eigenspace 3 (by decide)
    have h2 : elemA4 3 2 ∈ SimpleGraph.uniformHammingEigenspaceSum 1 3 0 1 :=
      elemA4_mem_eigenspaceSum 3 2
    simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum h1 h2
  · intro k hk
    ext y
    simp only [f, SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingTensorFun_apply,
      elemA4_apply, Pi.zero_apply]
    have h1 : Fin.insertNth (α := fun _ ↦ Fin 3) 1 k y (Fin.natAdd 1 (0 : Fin 1)) = k := rfl
    rw [h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
  · have hslice : SimpleGraph.uniformHammingSlice f 1 2 = elemA2 3 0 1 := by
      ext y
      simp only [f, SimpleGraph.uniformHammingSlice_apply,
        SimpleGraph.uniformHammingTensorFun_apply, elemA4_apply]
      have h0 : (fun i : Fin 1 ↦ Fin.insertNth (α := fun _ ↦ Fin 3) 1 2 y (Fin.castAdd 1 i)) =
          y := by
        ext i; rw [Fin.fin_one_eq_zero i]; rfl
      have h1 : Fin.insertNth (α := fun _ ↦ Fin 3) 1 2 y (Fin.natAdd 1 (0 : Fin 1)) = 2 := rfl
      rw [h0, h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    rw [hslice, show (2 : ℤ) - 1 = 1 by norm_num, SimpleGraph.uniformHammingEigenspaceSum_self]
    exact elemA2_mem_eigenspace 3 (by decide)
  · rw [SimpleGraph.uniformHammingEigenvalue_def, SimpleGraph.uniformHammingEigenvalue_def]
    norm_num
  · intro hf_mem
    simp only [SimpleGraph.uniformHammingEigenspaceSum_self, Int.reduceSub] at hf_mem
    have h1 : elemA2 3 0 1 ∈ SimpleGraph.uniformHammingEigenspace 1 3 1 :=
      elemA2_mem_eigenspace 3 (by decide)
    have hu0 : ((1 / 3 : ℝ) • elemA3 3) ∈ SimpleGraph.uniformHammingEigenspace 1 3 0 :=
      Submodule.smul_mem _ _ (elemA3_mem_eigenspace 3)
    have hu1 : (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) ∈
        SimpleGraph.uniformHammingEigenspace 1 3 1 := by
      rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
        SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
      intro y
      have hy0 : ∃ a : Fin 3, y 0 = a := ⟨y 0, rfl⟩
      rcases hy0 with ⟨a, ha⟩
      have hy : y = fun _ ↦ a := funext fun i ↦ by rw [Fin.fin_one_eq_zero i, ha]
      subst hy
      have heig : SimpleGraph.uniformHammingEigenvalue 1 3 1 = -1 := by
        simp [SimpleGraph.uniformHammingEigenvalue_def]; norm_num
      rw [heig]
      have hnbr : (SimpleGraph.uniformHammingGraph 1 3).neighborFinset (fun _ : Fin 1 ↦ a) =
          (Finset.univ.erase a).image (fun b _ ↦ b) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.uniformHammingGraph_adj,
          Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨w, hne, _⟩
          refine ⟨z 0, ?_, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
          rw [Fin.fin_one_eq_zero w] at hne; exact hne.symm
        · rintro ⟨b, hba, rfl⟩
          exact ⟨0, hba.symm, fun j hj ↦ (hj (Fin.fin_one_eq_zero j)).elim⟩
      rw [hnbr, Finset.sum_image (fun b₁ _ b₂ _ h ↦ congrFun h 0)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, elemA4_apply, elemA3_apply]
      fin_cases a <;> norm_num [Fin.sum_univ_three]
    have hsplit : f =
        SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1) ((1 / 3 : ℝ) • elemA3 3) +
          SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
            (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) := by
      ext x
      simp only [f, Pi.add_apply, SimpleGraph.uniformHammingTensorFun_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hm1 : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1) ((1 / 3 : ℝ) • elemA3 3) ∈
        SimpleGraph.uniformHammingEigenspace 2 3 1 := by
      simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace h1 hu0
    have hm2 : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
        (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) ∈
        SimpleGraph.uniformHammingEigenspace 2 3 2 := by
      simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace h1 hu1
    have hm2_sub : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
        (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) ∈
        SimpleGraph.uniformHammingEigenspace 2 3 1 := by
      have heq : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
          (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) =
          f - SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1) ((1 / 3 : ℝ) • elemA3 3) :=
        eq_sub_of_add_eq' hsplit.symm
      rw [heq]
      exact Submodule.sub_mem _ hf_mem hm1
    have hbot : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
        (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) = 0 := by
      have hinf : SimpleGraph.uniformHammingTensorFun (elemA2 3 0 1)
          (elemA4 3 2 - (1 / 3 : ℝ) • elemA3 3) ∈
          SimpleGraph.uniformHammingEigenspace 2 3 1 ⊓
            SimpleGraph.uniformHammingEigenspace 2 3 2 :=
        Submodule.mem_inf.mpr ⟨hm2_sub, hm2⟩
      have heig_bot :
          SimpleGraph.uniformHammingEigenspace 2 3 1 ⊓
            SimpleGraph.uniformHammingEigenspace 2 3 2 = ⊥ := by
        rw [← SimpleGraph.uniformHammingEigenspaceSum_self 2 3 1,
          ← SimpleGraph.uniformHammingEigenspaceSum_self 2 3 2,
          SimpleGraph.uniformHammingEigenspaceSum_inf,
          SimpleGraph.uniformHammingEigenspaceSum_of_lt 2 3 (by decide)]
      rwa [heig_bot, Submodule.mem_bot] at hinf
    have hv := congrFun hbot ![0, 2]
    simp [SimpleGraph.uniformHammingTensorFun_apply, elemA2_apply, elemA4_apply, elemA3_apply] at hv
    norm_num at hv
  · intro h0
    have hv := congrFun h0 (fun _ ↦ 0)
    simp only [f, SimpleGraph.uniformHammingSlice_apply, SimpleGraph.uniformHammingTensorFun_apply,
      elemA2_apply, elemA4_apply, Pi.zero_apply] at hv
    have hc : Fin.insertNth (α := fun _ ↦ Fin 3) 1 2 (fun _ : Fin 1 ↦ (0 : Fin 3))
        (Fin.castAdd 1 0) = 0 := rfl
    have hn : Fin.insertNth (α := fun _ ↦ Fin 3) 1 2 (fun _ : Fin 1 ↦ (0 : Fin 3))
        (Fin.natAdd 1 0) = 2 := rfl
    rw [hc, hn] at hv
    norm_num at hv

/-- **Lemma 6** (`MSV2.tex:239-241`): slice lower bound: when `2 ≤ q` and all slices `f_k^r` for
`k.1 ≤ q - 2` coincide (`= f_0^r`), the support size satisfies
`|f| ≥ (q - 2) * |f_0^r| + |f_{q - 2}^r - f_{q - 1}^r|`. -/
theorem lemma_nizhnya_ocenka {n q : ℕ} (hq : 2 ≤ q) (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1))
    (hconst : ∀ k : Fin q, k.1 ≤ q - 2 →
      SimpleGraph.uniformHammingSlice f r k =
        SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩) :
    (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)).ncard +
        (Function.support
          (SimpleGraph.uniformHammingSlice f r ⟨q - 2, by omega⟩ -
            SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩)).ncard ≤
      (Function.support f).ncard := by
  let a0 : Fin q := ⟨0, by omega⟩
  let a1 : Fin q := ⟨q - 2, by omega⟩
  let a2 : Fin q := ⟨q - 1, by omega⟩
  have ha2_mem : a2 ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  have ha12_ne : a1 ≠ a2 := fun h ↦ by
    have := congrArg Fin.val h
    simp [a1, a2] at this; omega
  have ha1_mem : a1 ∈ Finset.univ.erase a2 := Finset.mem_erase.mpr ⟨ha12_ne, Finset.mem_univ _⟩
  rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r,
    ← Finset.add_sum_erase Finset.univ _ ha2_mem,
    ← Finset.add_sum_erase (Finset.univ.erase a2) _ ha1_mem]
  have hsum_rest :
      ∑ k ∈ (Finset.univ.erase a2).erase a1,
          (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
        (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r a0)).ncard := by
    have hcongr : ∀ k ∈ (Finset.univ.erase a2).erase a1,
        (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
          (Function.support (SimpleGraph.uniformHammingSlice f r a0)).ncard := by
      intro k hk
      have hk1 := (Finset.mem_erase.mp hk).1
      have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkle : k.1 ≤ q - 2 := by
        have h1 : k.1 ≠ q - 2 := fun h ↦ hk1 (Fin.ext h)
        have h2 : k.1 ≠ q - 1 := fun h ↦ hk2 (Fin.ext h)
        have hklt : k.1 < q := k.2
        omega
      rw [hconst k hkle]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem ha1_mem, Finset.card_erase_of_mem ha2_mem,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      show q - 1 - 1 = q - 2 by omega]
  have htri := ncard_support_sub_le
    (SimpleGraph.uniformHammingSlice f r a1) (SimpleGraph.uniformHammingSlice f r a2)
  change (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r a0)).ncard +
      (Function.support
        (SimpleGraph.uniformHammingSlice f r a1 - SimpleGraph.uniformHammingSlice f r a2)).ncard ≤
    _
  rw [hsum_rest]
  omega

/-- Coordinate-permutation variant of `lemma_nizhnya_ocenka` when the distinguished slice in
`IsUniform` is any index `l : Fin q`:
`|f| ≥ (q - 2) * |f_{k₀}^r| + |f_{k₀}^r - f_l^r|` for any `k₀ ≠ l`. -/
theorem ncard_support_uniform_lower {n q : ℕ} (hq : 2 ≤ q) (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) {l k₀ : Fin q} (hkl : k₀ ≠ l)
    (hunif : ∀ k : Fin q, k ≠ l →
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r k₀) :
    (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r k₀)).ncard +
        (Function.support
          (SimpleGraph.uniformHammingSlice f r k₀ -
            SimpleGraph.uniformHammingSlice f r l)).ncard ≤
      (Function.support f).ncard := by
  have hk0_mem : k₀ ∈ (Finset.univ.erase l : Finset (Fin q)) :=
    Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ _⟩
  rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase (Finset.univ.erase l) _ hk0_mem]
  have hsum_rest :
      ∑ k ∈ (Finset.univ.erase l).erase k₀,
          (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
        (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r k₀)).ncard := by
    have hcongr : ∀ k ∈ (Finset.univ.erase l).erase k₀,
        (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
          (Function.support (SimpleGraph.uniformHammingSlice f r k₀)).ncard := fun k hk ↦ by
      have hkl' : k ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [hunif k hkl']
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem hk0_mem, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      show q - 1 - 1 = q - 2 by omega]
  have htri := ncard_support_sub_le
    (SimpleGraph.uniformHammingSlice f r k₀) (SimpleGraph.uniformHammingSlice f r l)
  rw [hsum_rest]
  omega

end Reduction

end Papers.arxiv_1807_09139
