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
import Papers.arxiv_1807_09139.SmallRange

/-!
# Minimum Supports in the Large Range $i + j > n$

Formalizes Section 6 (Case $i + j > n$) of *Minimum supports of functions on the Hamming graphs
with spectral constraints* (`arXiv:1807.09139v3`), establishing the support lower bound for
uniform functions in $U_{[i, j]}(n, q)$ when $i + j \ge n$ and $q \ge 3$ (Theorem 2,
`theorem_for_uniform`, with boundary case $j = n$ in Lemma 10, `lemma_case_n_eq_j`), the main
support lower bound and $F_2(n, q, i, i)$ characterization for $U_{[i, j]}(n, q)$ when
$i + j > n$ and $q \ge 4$ (Theorem 3, `theorem_2_1`), the non-uniform slice-nonvanishing bound
(Lemma 11, `lemma_o_ravnomernosti_2`), and the single-eigenspace specialization (Corollary 3,
`corollary_2_1`).

## Main declarations

- `Papers.arxiv_1807_09139.lemma_case_n_eq_j`: Lemma 10, support bound $|f| \ge q^i$ for uniform
  functions in $U_{[i, n]}(n, q)$ when $i \le n$ and $q \ge 3$.
- `Papers.arxiv_1807_09139.theorem_for_uniform`: Theorem 2, support bound
  $|f| \ge 2^{n - j} (q - 1)^{n - j} q^{i + j - n}$ for uniform functions in $U_{[i, j]}(n, q)$
  when $i \le j \le n \le i + j$ and $q \ge 3$.
- `Papers.arxiv_1807_09139.theorem_2_1`: Theorem 3, support bound $|f| \ge 2^i (q - 1)^{n - j}$
  for nonzero $f \in U_{[i, j]}(n, q)$ when $i \le j \le n < i + j$ and $q \ge 4$, with the
  $F_2(n, q, i, i)$ characterization for $i = j$ and $q \ge 5$.
- `Papers.arxiv_1807_09139.lemma_o_ravnomernosti_2`: Lemma 11, strict ($q > 4$) and weak ($q = 4$)
  lower bounds for non-uniform functions in $U_{[i, j]}(n + 1, q)$ with all slices nonzero.
- `Papers.arxiv_1807_09139.corollary_2_1`: Corollary 3, single-eigenspace specialization to
  $U_i(n, q)$ for $\lfloor n / 2 \rfloor < i \le n$ and $q \ge 4$.

## Source correspondence

- Section 6, Case $i + j > n$ (`MSV2.tex`, lines 357–446):
  - Theorem 2 (lines 362–402): `theorem_for_uniform`.
  - Lemma 10 (lines 372–386): `lemma_case_n_eq_j`.
  - Theorem 3 (lines 405–440): `theorem_2_1`.
  - Lemma 11 (lines 425–435): `lemma_o_ravnomernosti_2`.
  - Corollary 3 (lines 444–446): `corollary_2_1`.
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Auxiliary Spectral, Uniformity, Combinatorial, and Permutation Helpers -/

section Helpers

private lemma uniformHammingEigenspaceSum_le_cap_right (n q : ℕ) (i b : ℤ) :
    SimpleGraph.uniformHammingEigenspaceSum n q i b ≤
      SimpleGraph.uniformHammingEigenspaceSum n q i n := by
  rw [SimpleGraph.uniformHammingEigenspaceSum_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  by_cases hkn : k ≤ (n : ℤ)
  · exact SimpleGraph.uniformHammingEigenspace_le_uniformHammingEigenspaceSum hk'.1 hkn
  · rw [SimpleGraph.uniformHammingEigenspace_of_gt (lt_of_not_ge hkn)]
    exact bot_le

private lemma uniformHammingEigenspaceSum_inter_adj_eq_bot (n q : ℕ) (i : ℤ) :
    SimpleGraph.uniformHammingEigenspaceSum n q i i ⊓
        SimpleGraph.uniformHammingEigenspaceSum n q (i - 1) (i - 1) = ⊥ := by
  rw [SimpleGraph.uniformHammingEigenspaceSum_inf,
    SimpleGraph.uniformHammingEigenspaceSum_of_lt n q (by omega)]

private lemma insertNth_succAbove_insertNth {n : ℕ} {α : Type*}
    (r : Fin (n + 2)) (s : Fin (n + 1)) (k a c : α) (y : Fin n → α) :
    Fin.insertNth (α := fun _ ↦ α) r k (Fin.insertNth (α := fun _ ↦ α) s a y) =
      Fin.insertNth (α := fun _ ↦ α) (r.succAbove s) a
        (Fin.removeNth (r.succAbove s)
          (Fin.insertNth (α := fun _ ↦ α) r k (Fin.insertNth (α := fun _ ↦ α) s c y))) := by
  let v : Fin (n + 2) := r.succAbove s
  let xa : Fin (n + 2) → α := Fin.insertNth (α := fun _ ↦ α) r k
    (Fin.insertNth (α := fun _ ↦ α) s a y)
  let xc : Fin (n + 2) → α := Fin.insertNth (α := fun _ ↦ α) r k
    (Fin.insertNth (α := fun _ ↦ α) s c y)
  have hva : xa v = a := by
    simp [xa, v]
  have hrem : Fin.removeNth v xa = Fin.removeNth v xc := by
    funext t
    simp only [Fin.removeNth, xa, xc]
    rcases Fin.eq_self_or_eq_succAbove r (v.succAbove t) with hvr | ⟨u, hu⟩
    · rw [hvr, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [hu, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      have hus : u ≠ s := fun h ↦ by
        rw [h] at hu
        exact Fin.succAbove_ne v t hu
      rcases Fin.eq_self_or_eq_succAbove s u with rfl | ⟨u', rfl⟩
      · exact (hus rfl).elim
      · simp
  calc
    xa = Fin.insertNth (α := fun _ ↦ α) v (xa v) (Fin.removeNth v xa) :=
      (Fin.insertNth_self_removeNth v xa).symm
    _ = Fin.insertNth (α := fun _ ↦ α) v a (Fin.removeNth v xc) := by rw [hva, hrem]

private lemma uniformHammingSlice_uniformHammingSlice_eq {n q : ℕ}
    (f : (Fin (n + 2) → Fin q) → ℝ) (r : Fin (n + 2)) (s : Fin (n + 1))
    (k a c : Fin q) (y : Fin n → Fin q) :
    SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingSlice f r k) s a y =
      SimpleGraph.uniformHammingSlice f (r.succAbove s) a
        (Fin.removeNth (r.succAbove s)
          (Fin.insertNth (α := fun _ ↦ Fin q) r k
            (Fin.insertNth (α := fun _ ↦ Fin q) s c y))) := by
  simp only [SimpleGraph.uniformHammingSlice_apply]
  exact congrArg f (insertNth_succAbove_insertNth r s k a c y)

private lemma isUniform_slice {n q : ℕ} {f : (Fin (n + 1) → Fin q) → ℝ} (hf : IsUniform f)
    (r : Fin (n + 1)) (k : Fin q) :
    IsUniform (SimpleGraph.uniformHammingSlice f r k) := by
  cases n with
  | zero => exact isUniform_zero_dim _
  | succ m =>
    intro s
    obtain ⟨l, hl⟩ := hf (r.succAbove s)
    refine ⟨l, fun a b ha hb ↦ ?_⟩
    ext y
    rw [uniformHammingSlice_uniformHammingSlice_eq f r s k a k y,
      uniformHammingSlice_uniformHammingSlice_eq f r s k b k y, hl a b ha hb]

private lemma isUniform_sum_slices {n q : ℕ} {f : (Fin (n + 1) → Fin q) → ℝ} (hf : IsUniform f)
    (r : Fin (n + 1)) :
    IsUniform (∑ k : Fin q, SimpleGraph.uniformHammingSlice f r k) := by
  cases n with
  | zero => exact isUniform_zero_dim _
  | succ m =>
    intro s
    obtain ⟨l, hl⟩ := hf (r.succAbove s)
    refine ⟨l, fun a b ha hb ↦ ?_⟩
    ext y
    simp only [SimpleGraph.uniformHammingSlice_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingSlice f r k) s a y =
      SimpleGraph.uniformHammingSlice (SimpleGraph.uniformHammingSlice f r k) s b y
    rw [uniformHammingSlice_uniformHammingSlice_eq f r s k a k y,
      uniformHammingSlice_uniformHammingSlice_eq f r s k b k y, hl a b ha hb]

private lemma sum_slices_eq_of_uniform {n q : ℕ} (_hq : 1 ≤ q)
    (f : (Fin (n + 1) → Fin q) → ℝ) (r : Fin (n + 1)) {l k₀ : Fin q} (_hkl : k₀ ≠ l)
    (hunif : ∀ k : Fin q, k ≠ l →
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r k₀) :
    ∑ k : Fin q, SimpleGraph.uniformHammingSlice f r k =
      ((q - 1 : ℕ) : ℝ) • SimpleGraph.uniformHammingSlice f r k₀ +
        SimpleGraph.uniformHammingSlice f r l := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
  have hcongr : ∑ k ∈ Finset.univ.erase l, SimpleGraph.uniformHammingSlice f r k =
      ((q - 1 : ℕ) : ℝ) • SimpleGraph.uniformHammingSlice f r k₀ := by
    have h1 : ∀ k ∈ Finset.univ.erase l,
        SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r k₀ :=
      fun k hk ↦ hunif k (Finset.mem_erase.mp hk).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hcongr, add_comm]

private lemma le_ncard_support_of_slice {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard ≤
      (Function.support f).ncard := by
  rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
  exact Finset.single_le_sum (f := fun j ↦
    (Function.support (SimpleGraph.uniformHammingSlice f r j)).ncard)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)

private lemma exists_ne_fin {q : ℕ} (hq : 2 ≤ q) (l : Fin q) : ∃ k : Fin q, k ≠ l := by
  by_cases hl0 : l.1 = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hv := congrArg Fin.val h
    simp [hl0] at hv
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    exact hl0 (congrArg Fin.val h).symm

private lemma not_isUniform_exists_four_slices {n q : ℕ} (hq : 4 ≤ q)
    {f : (Fin (n + 1) → Fin q) → ℝ} (hnu : ¬ IsUniform f) :
    ∃ (r : Fin (n + 1)) (k m s t : Fin q),
      k ≠ m ∧ k ≠ s ∧ k ≠ t ∧ m ≠ s ∧ m ≠ t ∧ s ≠ t ∧
      SimpleGraph.uniformHammingSlice f r k ≠ SimpleGraph.uniformHammingSlice f r m ∧
      SimpleGraph.uniformHammingSlice f r s ≠ SimpleGraph.uniformHammingSlice f r t := by
  obtain ⟨r, hr⟩ := not_isUniform_exists_slices hnu
  let g : Fin q → (Fin n → Fin q) → ℝ := fun a ↦ SimpleGraph.uniformHammingSlice f r a
  have hkm : ∃ k m : Fin q, k ≠ m ∧ g k ≠ g m := by
    by_contra h
    push Not at h
    refine hr ⟨⟨0, by omega⟩, fun a b _ _ ↦ ?_⟩
    by_cases hab : a = b
    · rw [hab]
    · exact h a b hab
  obtain ⟨k, m, hkm_ne, hkm_diff⟩ := hkm
  let S : Finset (Fin q) := (Finset.univ.erase k).erase m
  have hm_mem : m ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkm_ne.symm, Finset.mem_univ _⟩
  have hS_card : 1 < S.card := by
    rw [Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hpair : ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ g s ≠ g t
  · obtain ⟨s, hs, t, ht, hst, hst_diff⟩ := hpair
    have hsk : s ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have hsm : s ≠ m := (Finset.mem_erase.mp hs).1
    have htk : t ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htm : t ≠ m := (Finset.mem_erase.mp ht).1
    exact ⟨r, k, m, s, t, hkm_ne, hsk.symm, htk.symm, hsm.symm, htm.symm, hst, hkm_diff, hst_diff⟩
  · push Not at hpair
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hS_card
    have hsk : s ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have hsm : s ≠ m := (Finset.mem_erase.mp hs).1
    have htk : t ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htm : t ≠ m := (Finset.mem_erase.mp ht).1
    have hconstS : ∀ a ∈ S, ∀ b ∈ S, g a = g b := fun a ha b hb ↦ by
      by_cases hab : a = b
      · rw [hab]
      · exact hpair a ha b hb hab
    have hks_diff : g k ≠ g s := by
      have hm_fail : ∃ a b : Fin q, a ≠ m ∧ b ≠ m ∧ g a ≠ g b := by
        by_contra h
        push Not at h
        exact hr ⟨m, h⟩
      obtain ⟨a, b, ham, hbm, hab⟩ := hm_fail
      by_cases hak : a = k
      · have hbk : b ≠ k := fun h ↦ hab (by rw [hak, h])
        have hbS : b ∈ S :=
          Finset.mem_erase.mpr ⟨hbm, Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ _⟩⟩
        rw [hak, hconstS b hbS s hs] at hab
        exact hab
      · have haS : a ∈ S :=
          Finset.mem_erase.mpr ⟨ham, Finset.mem_erase.mpr ⟨hak, Finset.mem_univ _⟩⟩
        by_cases hbk : b = k
        · rw [hbk, hconstS a haS s hs] at hab
          exact fun h ↦ hab h.symm
        · have hbS : b ∈ S :=
            Finset.mem_erase.mpr ⟨hbm, Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ _⟩⟩
          exact (hab (hconstS a haS b hbS)).elim
    have hmt_diff : g m ≠ g t := by
      have hk_fail : ∃ a b : Fin q, a ≠ k ∧ b ≠ k ∧ g a ≠ g b := by
        by_contra h
        push Not at h
        exact hr ⟨k, h⟩
      obtain ⟨a, b, hak, hbk, hab⟩ := hk_fail
      by_cases ham : a = m
      · have hbm : b ≠ m := fun h ↦ hab (by rw [ham, h])
        have hbS : b ∈ S :=
          Finset.mem_erase.mpr ⟨hbm, Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ _⟩⟩
        rw [ham, hconstS b hbS t ht] at hab
        exact hab
      · have haS : a ∈ S :=
          Finset.mem_erase.mpr ⟨ham, Finset.mem_erase.mpr ⟨hak, Finset.mem_univ _⟩⟩
        by_cases hbm : b = m
        · rw [hbm, hconstS a haS t ht] at hab
          exact fun h ↦ hab h.symm
        · have hbS : b ∈ S :=
            Finset.mem_erase.mpr ⟨hbm, Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ _⟩⟩
          exact (hab (hconstS a haS b hbS)).elim
    exact ⟨r, k, s, m, t, hsk.symm, hkm_ne, htk.symm, hsm, hst, htm.symm, hks_diff, hmt_diff⟩

private lemma exists_perm_eq_tensorFun_elemA2 {m q : ℕ}
    {f : (Fin (m + 1) → Fin q) → ℝ} (r : Fin (m + 1)) {p₀ p₁ : Fin q} (hp : p₀ ≠ p₁)
    (h1 : SimpleGraph.uniformHammingSlice f r p₁ = -SimpleGraph.uniformHammingSlice f r p₀)
    (h0 : ∀ p : Fin q, p ≠ p₀ → p ≠ p₁ → SimpleGraph.uniformHammingSlice f r p = 0)
    (τ : Equiv.Perm (Fin m)) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      SimpleGraph.uniformHammingPerm f σ =
        SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingSlice f r p₀) τ)
          (elemA2 q p₀ p₁) := by
  let subIdx : (j : Fin (m + 1)) → j ≠ r → Fin m := fun j hj ↦
    ⟨if j.1 < r.1 then j.1 else j.1 - 1, by
      have hne : j.1 ≠ r.1 := fun h ↦ hj (Fin.ext h)
      split_ifs with hlt <;> omega⟩
  have hsubIdx : ∀ s : Fin m, subIdx (r.succAbove s) (Fin.succAbove_ne r s) = s := fun s ↦ by
    ext
    dsimp [subIdx]
    by_cases hs : s.castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt r s hs]
      have hlt : s.1 < r.1 := hs
      split_ifs with hlt'
      · simp
      · simp [Fin.val_castSucc] at hlt'; omega
    · rw [Fin.succAbove_of_le_castSucc r s (not_lt.mp hs)]
      have hle : r.1 ≤ s.1 := not_lt.mp hs
      split_ifs with hlt'
      · simp [Fin.val_succ] at hlt'; omega
      · simp [Fin.val_succ]
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun j ↦ if hj : j = r then Fin.last m else Fin.castAdd 1 (τ (subIdx j hj))
      invFun := fun k ↦ if hk : k.1 < m then r.succAbove (τ⁻¹ ⟨k.1, hk⟩) else r
      left_inv := fun j ↦ by
        rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨s, rfl⟩
        · simp
        · have hne : r.succAbove s ≠ r := Fin.succAbove_ne r s
          simp only [hne, ↓reduceDIte]
          split_ifs with hlt
          · refine congrArg r.succAbove ?_
            have hfin :
                (⟨(Fin.castAdd 1 (τ (subIdx (r.succAbove s) hne))).1, hlt⟩ : Fin m) = τ s := by
              ext; simp [hsubIdx]
            rw [hfin]
            exact τ.symm_apply_apply s
          · exact False.elim (hlt (τ (subIdx (r.succAbove s) hne)).2)
      right_inv := fun k ↦ by
        dsimp
        split_ifs with hk heq hr
        · exact False.elim (Fin.succAbove_ne r _ heq)
        · ext
          simp [hsubIdx]
        · exact Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
        · exact False.elim (hr rfl) }
  refine ⟨σ, ?_⟩
  ext x
  rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
    SimpleGraph.uniformHammingPerm_apply]
  let z : Fin (m + 1) → Fin q := fun i ↦ x (σ i)
  have hz_eq : z = Fin.insertNth (α := fun _ ↦ Fin q) r (z r) (Fin.removeNth r z) :=
    (Fin.insertNth_self_removeNth r z).symm
  have hzr : z r = x (Fin.last m) := by
    simp [z, σ]
  have hzrem : Fin.removeNth r z = fun s : Fin m ↦ x (Fin.castAdd 1 (τ s)) := by
    funext s
    have hne : r.succAbove s ≠ r := Fin.succAbove_ne r s
    simp [z, σ, Fin.removeNth, hne, hsubIdx]
  have hnat : (Fin.natAdd m (0 : Fin 1)) = Fin.last m := Fin.ext rfl
  change f z =
    SimpleGraph.uniformHammingSlice f r p₀ (fun i ↦ x (Fin.castAdd 1 (τ i))) *
      elemA2 q p₀ p₁ (fun j ↦ x (Fin.natAdd m j))
  rw [hz_eq, hzr, hzrem]
  have helem : elemA2 q p₀ p₁ (fun j ↦ x (Fin.natAdd m j)) =
      if x (Fin.last m) = p₀ then 1 else if x (Fin.last m) = p₁ then -1 else 0 := by
    simp only [elemA2_apply, hnat]
  rw [helem]
  change SimpleGraph.uniformHammingSlice f r (x (Fin.last m))
      (fun s ↦ x (Fin.castAdd 1 (τ s))) = _
  by_cases hxp0 : x (Fin.last m) = p₀
  · simp [hxp0]
  · by_cases hxp1 : x (Fin.last m) = p₁
    · have hp10 : p₁ ≠ p₀ := hp.symm
      simp only [hxp1, hp10, ↓reduceIte, mul_neg, mul_one, h1, Pi.neg_apply]
    · simp only [hxp0, hxp1, ↓reduceIte, mul_zero]
      exact congrFun (h0 _ hxp0 hxp1) _

end Helpers

/-! ### 2. Boundary Case $j = n$ (`lemma_case_n_eq_j`) -/

section LargeRangeTheorems

/-- **Lemma 10** (`MSV2.tex:372-374`): support lower bound `|f| ≥ q ^ i` for nonzero uniform
functions `f ∈ U_{[i, n]}(n, q)` when `i ≤ n` and `3 ≤ q`. -/
theorem lemma_case_n_eq_j {n q i : ℕ} (hi : i ≤ n) (hq : 3 ≤ q)
    {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i n)
    (hunif : IsUniform f) (hne : f ≠ 0) :
    q ^ i ≤ (Function.support f).ncard := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rw [pow_zero]
    exact (ncard_support_pos_iff f).mpr hne
  | succ m ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      exact (ncard_support_pos_iff f).mpr hne
    | succ i' =>
      let r : Fin (m + 1) := Fin.last m
      obtain ⟨l, hl⟩ := hunif r
      obtain ⟨k₀, hkl⟩ := exists_ne_fin (by omega : 2 ≤ q) l
      have hconst : ∀ k : Fin q, k ≠ l →
          SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r k₀ :=
        fun k hk ↦ hl k k₀ hk hkl
      by_cases hk₀_zero : SimpleGraph.uniformHammingSlice f r k₀ = 0
      · have hvan : ∀ k : Fin q, k ≠ l → SimpleGraph.uniformHammingSlice f r k = 0 :=
          fun k hk ↦ by rw [hconst k hk, hk₀_zero]
        have hfl_ne : SimpleGraph.uniformHammingSlice f r l ≠ 0 := by
          intro hfl
          refine hne ((SimpleGraph.uniformHammingSlice_eq_zero_iff f r).mpr fun k ↦ ?_)
          by_cases hk : k = l
          · rwa [hk]
          · exact hvan k hk
        have hfl_mem := lemma_reduction_3 (by omega : 2 ≤ q) hf r l hvan
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega] at hfl_mem
        by_cases him : i' + 1 ≤ m
        · have ih_res := ih him hfl_mem (isUniform_slice hunif r l) hfl_ne
          exact ih_res.trans (le_ncard_support_of_slice f r l)
        · rw [SimpleGraph.uniformHammingEigenspaceSum_of_lt m q (by omega), Submodule.mem_bot]
            at hfl_mem
          exact (hfl_ne hfl_mem).elim
      · by_cases hfl_zero : SimpleGraph.uniformHammingSlice f r l = 0
        · have hsum_mem := (lemma_reduction_2 hf r).2.1
          rw [sum_slices_eq_of_uniform (by omega : 1 ≤ q) f r hkl hconst, hfl_zero, add_zero]
            at hsum_mem
          have hq1_ne : (((q - 1 : ℕ) : ℝ)) ≠ 0 := by
            have : 1 < q := by omega
            exact Nat.cast_ne_zero.mpr (by omega)
          have hk₀_mem : SimpleGraph.uniformHammingSlice f r k₀ ∈
              SimpleGraph.uniformHammingEigenspaceSum m q (i' + 1 : ℕ) ((m + 1 : ℕ) : ℤ) := by
            have hs := Submodule.smul_mem _ (((q - 1 : ℕ) : ℝ))⁻¹ hsum_mem
            rwa [smul_smul, inv_mul_cancel₀ hq1_ne, one_smul] at hs
          have hk₀_mem' : SimpleGraph.uniformHammingSlice f r k₀ ∈
              SimpleGraph.uniformHammingEigenspaceSum m q (i' + 1 : ℕ) (m : ℤ) :=
            uniformHammingEigenspaceSum_le_cap_right m q _ (m + 1 : ℕ) hk₀_mem
          by_cases him : i' + 1 ≤ m
          · have ih_res := ih him hk₀_mem' (isUniform_slice hunif r k₀) hk₀_zero
            exact ih_res.trans (le_ncard_support_of_slice f r k₀)
          · rw [SimpleGraph.uniformHammingEigenspaceSum_of_lt m q (by omega), Submodule.mem_bot]
              at hk₀_mem'
            exact (hk₀_zero hk₀_mem').elim
        · have hall_ne : ∀ k : Fin q, SimpleGraph.uniformHammingSlice f r k ≠ 0 := by
            intro k
            by_cases hk : k = l
            · rwa [hk]
            · rw [hconst k hk]; exact hk₀_zero
          have hbound : ∀ k : Fin q,
              q ^ i' ≤ (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard := by
            intro k
            have hk_mem := (lemma_reduction_2 hf r).2.2 k
            rw [show ((i' + 1 : ℕ) : ℤ) - 1 = (i' : ℕ) by omega] at hk_mem
            have hk_mem' :=
              uniformHammingEigenspaceSum_le_cap_right m q (i' : ℕ) (m + 1 : ℕ) hk_mem
            exact ih (by omega) hk_mem' (isUniform_slice hunif r k) (hall_ne k)
          rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
          calc
            q ^ (i' + 1) = ∑ _k : Fin q, q ^ i' := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
                pow_succ]
            _ ≤ ∑ k : Fin q, (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard :=
              Finset.sum_le_sum fun k _ ↦ hbound k

/-- **Theorem 2** (`MSV2.tex:362-364`): support lower bound
`|f| ≥ 2^{n - j} (q - 1)^{n - j} q^{i + j - n}` for nonzero uniform functions `f ∈ U_{[i, j]}(n, q)`
when `i ≤ j ≤ n ≤ i + j` and `3 ≤ q`. -/
theorem theorem_for_uniform {n q i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (hn : n ≤ i + j)
    (hq : 3 ≤ q) {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j)
    (hunif : IsUniform f) (hne : f ≠ 0) :
    2 ^ (n - j) * (q - 1) ^ (n - j) * q ^ (i + j - n) ≤ (Function.support f).ncard := by
  induction n generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    simp only [Nat.sub_zero, Nat.add_zero, pow_zero, mul_one]
    exact (ncard_support_pos_iff f).mpr hne
  | succ m ih =>
    by_cases h_eq : i + j = m + 1
    · have h11 := (theorem_1_1 hij (le_of_eq h_eq) hq hf hne).1
      rw [show m + 1 - i - j = 0 by omega] at h11
      rwa [show m + 1 - j = i by omega, show i + j - (m + 1) = 0 by omega]
    · by_cases hjn_eq : j = m + 1
      · subst hjn_eq
        have hcase := lemma_case_n_eq_j hij hq hf hunif hne
        simpa [Nat.sub_self, show i + (m + 1) - (m + 1) = i by omega] using hcase
      · have hjm : j ≤ m := by omega
        have hgt : m + 1 < i + j := by omega
        have hi1 : 1 ≤ i := by omega
        have hj1 : 1 ≤ j := by omega
        let r : Fin (m + 1) := Fin.last m
        obtain ⟨l, hl⟩ := hunif r
        obtain ⟨k₀, hkl⟩ := exists_ne_fin (by omega : 2 ≤ q) l
        let f₀ : (Fin m → Fin q) → ℝ := SimpleGraph.uniformHammingSlice f r k₀
        let fl : (Fin m → Fin q) → ℝ := SimpleGraph.uniformHammingSlice f r l
        have hconst : ∀ k : Fin q, k ≠ l → SimpleGraph.uniformHammingSlice f r k = f₀ :=
          fun k hk ↦ hl k k₀ hk hkl
        by_cases hf₀ : f₀ = 0
        · have hvan : ∀ k : Fin q, k ≠ l → SimpleGraph.uniformHammingSlice f r k = 0 :=
            fun k hk ↦ by rw [hconst k hk, hf₀]
          have hfl_ne : fl ≠ 0 := by
            intro hfl0
            refine hne ((SimpleGraph.uniformHammingSlice_eq_zero_iff f r).mpr fun k ↦ ?_)
            by_cases hk : k = l
            · rwa [hk]
            · exact hvan k hk
          have hfl_mem := lemma_reduction_3 (by omega : 2 ≤ q) hf r l hvan
          by_cases hij_eq : i = j
          · rw [hij_eq, SimpleGraph.uniformHammingEigenspaceSum_of_lt m q (by omega),
              Submodule.mem_bot] at hfl_mem
            exact (hfl_ne hfl_mem).elim
          · rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega] at hfl_mem
            have ih_res := ih (by omega : i ≤ j - 1) (by omega : j - 1 ≤ m)
              (by omega : m ≤ i + (j - 1)) hfl_mem (isUniform_slice hunif r l) hfl_ne
            rw [show m - (j - 1) = m + 1 - j by omega,
              show i + (j - 1) - m = i + j - (m + 1) by omega] at ih_res
            exact ih_res.trans (le_ncard_support_of_slice f r l)
        · let s : (Fin m → Fin q) → ℝ := ∑ k : Fin q, SimpleGraph.uniformHammingSlice f r k
          have hs_eq : s = ((q - 1 : ℕ) : ℝ) • f₀ + fl :=
            sum_slices_eq_of_uniform (by omega : 1 ≤ q) f r hkl hconst
          have hs_mem : s ∈ SimpleGraph.uniformHammingEigenspaceSum m q i j :=
            (lemma_reduction_2 hf r).2.1
          by_cases hs0 : s = 0
          · have hfl_eq : fl = -(((q - 1 : ℕ) : ℝ) • f₀) :=
              eq_neg_of_add_eq_zero_right (hs_eq.symm.trans hs0)
            have hdiff_eq : f₀ - fl = (q : ℝ) • f₀ := by
              rw [hfl_eq, sub_neg_eq_add]
              ext y
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q),
                Nat.cast_one]
              ring
            have hdiff_mem := (lemma_reduction_2 hf r).1 k₀ l
            rw [hdiff_eq, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega,
              show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega] at hdiff_mem
            have hq0 : (q : ℝ) ≠ 0 := by positivity
            have hf₀_mem : f₀ ∈ SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ)
                (j - 1 : ℕ) := by
              have hinv := Submodule.smul_mem _ (q : ℝ)⁻¹ hdiff_mem
              rwa [smul_smul, inv_mul_cancel₀ hq0, one_smul] at hinv
            have hfl_mem : fl ∈ SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ)
                (j - 1 : ℕ) := by
              rw [hfl_eq]
              exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hf₀_mem)
            have hfl_ne : fl ≠ 0 := by
              rw [hfl_eq, neg_ne_zero]
              have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              exact smul_ne_zero hq1 hf₀
            have hslice_bound : ∀ k : Fin q,
                2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1) - 1) ≤
                  (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard := by
              intro k
              have hk_mem : SimpleGraph.uniformHammingSlice f r k ∈
                  SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (j - 1 : ℕ) := by
                by_cases hk : k = l
                · rwa [hk]
                · rw [hconst k hk]; exact hf₀_mem
              have hk_ne : SimpleGraph.uniformHammingSlice f r k ≠ 0 := by
                by_cases hk : k = l
                · rwa [hk]
                · rw [hconst k hk]; exact hf₀
              have ih_res := ih (by omega : i - 1 ≤ j - 1) (by omega : j - 1 ≤ m)
                (by omega : m ≤ (i - 1) + (j - 1)) hk_mem (isUniform_slice hunif r k) hk_ne
              rwa [show m - (j - 1) = m + 1 - j by omega,
                show (i - 1) + (j - 1) - m = i + j - (m + 1) - 1 by omega] at ih_res
            rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
            have hpow_q :
                2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1)) =
                  q * (2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) *
                    q ^ (i + j - (m + 1) - 1)) := by
              have hexp : i + j - (m + 1) = (i + j - (m + 1) - 1) + 1 := by omega
              conv_lhs => rw [hexp, pow_succ]
              ring
            calc
              2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1))
                  = ∑ _k : Fin q,
                      2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1) - 1) := by
                    rw [hpow_q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ ∑ k : Fin q,
                    (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard :=
                  Finset.sum_le_sum fun k _ ↦ hslice_bound k
          · have hs_ih := ih hij hjm (by omega : m ≤ i + j) hs_mem
              (isUniform_sum_slices hunif r) hs0
            have hs_tri : (Function.support s).ncard ≤
                (Function.support f₀).ncard + (Function.support fl).ncard := by
              rw [hs_eq]
              exact ncard_support_smul_add_le ((q - 1 : ℕ) : ℝ) f₀ fl
            have hf₀_mem := (lemma_reduction_2 hf r).2.2 k₀
            rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega] at hf₀_mem
            have hf₀_ih := ih (by omega : i - 1 ≤ j) hjm (by omega : m ≤ (i - 1) + j)
              hf₀_mem (isUniform_slice hunif r k₀) hf₀
            let A : ℕ := 2 ^ (m - j) * (q - 1) ^ (m - j) * q ^ (i + j - (m + 1))
            have hqA_le : q * A ≤ (Function.support f₀).ncard + (Function.support fl).ncard := by
              have hqA : q * A = 2 ^ (m - j) * (q - 1) ^ (m - j) * q ^ (i + j - m) := by
                have hexp : i + j - m = (i + j - (m + 1)) + 1 := by omega
                dsimp [A]
                rw [hexp, pow_succ]
                ring
              rw [hqA]
              exact hs_ih.trans hs_tri
            have hA_le : A ≤ (Function.support f₀).ncard := by
              rwa [show (i - 1) + j - m = i + j - (m + 1) by omega] at hf₀_ih
            have hf_sum : (Function.support f).ncard =
                (q - 2) * (Function.support f₀).ncard +
                  ((Function.support f₀).ncard + (Function.support fl).ncard) := by
              rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r,
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
              have hcongr :
                  ∑ k ∈ Finset.univ.erase l,
                      (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
                    (q - 1) * (Function.support f₀).ncard := by
                have h1 : ∀ k ∈ Finset.univ.erase l,
                    (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard =
                      (Function.support f₀).ncard :=
                  fun k hk ↦ by rw [hconst k (Finset.mem_erase.mp hk).1]
                rw [Finset.sum_congr rfl h1, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
              rw [hcongr]
              change (Function.support fl).ncard + (q - 1) * (Function.support f₀).ncard = _
              have hq_split : q - 1 = (q - 2) + 1 := by omega
              rw [hq_split, Nat.add_mul, Nat.one_mul]
              omega
            have htarget : 2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1)) =
                (q - 2) * A + q * A := by
              have hmj : m + 1 - j = (m - j) + 1 := by omega
              rw [hmj, pow_succ, pow_succ]
              have h2q : (q - 2) + q = 2 * (q - 1) := by omega
              calc
                (2 ^ (m - j) * 2) * ((q - 1) ^ (m - j) * (q - 1)) * q ^ (i + j - (m + 1))
                    = (2 * (q - 1)) * A := by dsimp [A]; ring
                _ = ((q - 2) + q) * A := by rw [h2q]
                _ = (q - 2) * A + q * A := by ring
            rw [hf_sum, htarget]
            exact Nat.add_le_add (Nat.mul_le_mul_left (q - 2) hA_le) hqA_le

private lemma lower_bound_sub_slice_of_ih {n q i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n + 1)
    (hn : n + 1 < i + j) (hq : 4 ≤ q) {g : (Fin n → Fin q) → ℝ}
    (hg : g ∈ SimpleGraph.uniformHammingEigenspaceSum n q ((i : ℤ) - 1) ((j : ℤ) - 1))
    (hgne : g ≠ 0)
    (hih : n < (i - 1) + (j - 1) → ∀ h : (Fin n → Fin q) → ℝ,
      h ∈ SimpleGraph.uniformHammingEigenspaceSum n q (i - 1 : ℕ) (j - 1 : ℕ) → h ≠ 0 →
      2 ^ (i - 1) * (q - 1) ^ (n - (j - 1)) ≤ (Function.support h).ncard) :
    2 ^ (i - 1) * (q - 1) ^ (n + 1 - j) ≤ (Function.support g).ncard := by
  have hi1 : 1 ≤ i := by omega
  have hj1 : 1 ≤ j := by omega
  rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega,
    show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega] at hg
  by_cases h_eq : (i - 1) + (j - 1) = n
  · have h11 := (theorem_1_1 (by omega : i - 1 ≤ j - 1) (le_of_eq h_eq) (by omega : 3 ≤ q)
      hg hgne).1
    rw [show n - (i - 1) - (j - 1) = 0 by omega, pow_zero, mul_one] at h11
    rwa [show n + 1 - j = i - 1 by omega]
  · have hlt : n < (i - 1) + (j - 1) := by omega
    have hres := hih hlt g hg hgne
    rwa [show n - (j - 1) = n + 1 - j by omega] at hres

private lemma not_uniform_slices_ne_zero_bound_of_ih {n q i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ n + 1) (hn : n + 1 < i + j) (hi : 1 ≤ i) (hq : 4 ≤ q)
    {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j)
    (hnu : ¬ IsUniform f)
    (hslice : ∀ (v : Fin (n + 1)) (k : Fin q), SimpleGraph.uniformHammingSlice f v k ≠ 0)
    (hih : n < (i - 1) + (j - 1) → ∀ h : (Fin n → Fin q) → ℝ,
      h ∈ SimpleGraph.uniformHammingEigenspaceSum n q (i - 1 : ℕ) (j - 1 : ℕ) → h ≠ 0 →
      2 ^ (i - 1) * (q - 1) ^ (n - (j - 1)) ≤ (Function.support h).ncard) :
    (4 < q → 2 ^ i * (q - 1) ^ (n + 1 - j) < (Function.support f).ncard) ∧
      (q = 4 → 2 ^ i * (q - 1) ^ (n + 1 - j) ≤ (Function.support f).ncard) := by
  obtain ⟨r, k, m, s, t, hkm, hks, hkt, hms, hmt, hst, hkm_ne, hst_ne⟩ :=
    not_isUniform_exists_four_slices hq hnu
  have hkm_mem := (lemma_reduction_2 hf r).1 k m
  have hst_mem := (lemma_reduction_2 hf r).1 s t
  have hkm_sub_ne :
      SimpleGraph.uniformHammingSlice f r k - SimpleGraph.uniformHammingSlice f r m ≠ 0 :=
    sub_ne_zero.mpr hkm_ne
  have hst_sub_ne :
      SimpleGraph.uniformHammingSlice f r s - SimpleGraph.uniformHammingSlice f r t ≠ 0 :=
    sub_ne_zero.mpr hst_ne
  have hkm_lb := lower_bound_sub_slice_of_ih hij hjn hn hq hkm_mem hkm_sub_ne hih
  have hst_lb := lower_bound_sub_slice_of_ih hij hjn hn hq hst_mem hst_sub_ne hih
  have hkm_tri := ncard_support_sub_le
    (SimpleGraph.uniformHammingSlice f r k) (SimpleGraph.uniformHammingSlice f r m)
  have hst_tri := ncard_support_sub_le
    (SimpleGraph.uniformHammingSlice f r s) (SimpleGraph.uniformHammingSlice f r t)
  let B : ℕ := 2 ^ (i - 1) * (q - 1) ^ (n + 1 - j)
  have h2B : 2 ^ i * (q - 1) ^ (n + 1 - j) = 2 * B := by
    have hexp : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    dsimp [B]; ring
  let T : Finset (Fin q) := {k, m, s, t}
  have hk_not : k ∉ ({m, s, t} : Finset (Fin q)) := by simp [hkm, hks, hkt]
  have hm_not : m ∉ ({s, t} : Finset (Fin q)) := by simp [hms, hmt]
  have hs_not : s ∉ ({t} : Finset (Fin q)) := by simp [hst]
  have hT_sum :
      ∑ p ∈ T, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard =
        (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard +
          (Function.support (SimpleGraph.uniformHammingSlice f r m)).ncard +
          (Function.support (SimpleGraph.uniformHammingSlice f r s)).ncard +
          (Function.support (SimpleGraph.uniformHammingSlice f r t)).ncard := by
    dsimp [T]
    rw [Finset.sum_insert hk_not, Finset.sum_insert hm_not, Finset.sum_insert hs_not,
      Finset.sum_singleton]
    omega
  have hT_card : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hk_not, Finset.card_insert_of_notMem hm_not,
      Finset.card_insert_of_notMem hs_not, Finset.card_singleton]
  have hT_lb : 2 * B ≤
      ∑ p ∈ T, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard := by
    rw [hT_sum]
    have h1 : B ≤ (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard +
        (Function.support (SimpleGraph.uniformHammingSlice f r m)).ncard := hkm_lb.trans hkm_tri
    have h2 : B ≤ (Function.support (SimpleGraph.uniformHammingSlice f r s)).ncard +
        (Function.support (SimpleGraph.uniformHammingSlice f r t)).ncard := hst_lb.trans hst_tri
    omega
  constructor
  · intro hq4
    have hdiff_ne : (Finset.univ \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, hT_card]
      omega
    obtain ⟨d, hd⟩ := hdiff_ne
    have hd_not : d ∉ T := (Finset.mem_sdiff.mp hd).2
    have hsub : insert d T ⊆ Finset.univ := Finset.subset_univ _
    have hle :
        ∑ p ∈ insert d T, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard ≤
          (Function.support f).ncard := by
      rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
      exact Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hd_not] at hle
    have hd_pos : 0 < (Function.support (SimpleGraph.uniformHammingSlice f r d)).ncard :=
      (ncard_support_pos_iff _).mpr (hslice r d)
    rw [h2B]
    omega
  · intro _
    have hle :
        ∑ p ∈ T, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard ≤
          (Function.support f).ncard := by
      rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    rw [h2B]
    exact hT_lb.trans hle

/-- **Theorem 3** (`MSV2.tex:405-407`): large-range minimum support bound
`|f| ≥ 2^i (q - 1)^{n - j}` for nonzero `f ∈ U_{[i, j]}(n, q)` with `i ≤ j ≤ n < i + j` and
`4 ≤ q`, together with the `F₂(n, q, i, i)` equality characterization when `i = j` and `5 ≤ q`. -/
theorem theorem_2_1 {n q i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) (hn : n < i + j)
    (hq : 4 ≤ q) {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j) (hne : f ≠ 0) :
    2 ^ i * (q - 1) ^ (n - j) ≤ (Function.support f).ncard ∧
      (i = j → 5 ≤ q →
        ((Function.support f).ncard = 2 ^ i * (q - 1) ^ (n - i) ↔
          ∃ σ : Equiv.Perm (Fin n),
            SimpleGraph.uniformHammingPerm f σ ∈ funcClassF2 n q i i)) := by
  induction n generalizing i j with
  | zero => omega
  | succ m ih =>
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    have hback : (i = j) →
        (∃ σ : Equiv.Perm (Fin (m + 1)),
          SimpleGraph.uniformHammingPerm f σ ∈ funcClassF2 (m + 1) q i i) →
        (Function.support f).ncard = 2 ^ i * (q - 1) ^ (m + 1 - i) := by
      rintro rfl ⟨σ, hσ⟩
      have hcard := (constructions_of_eigenfunctions_two hn hσ).2
      simpa [SimpleGraph.ncard_support_uniformHammingPerm] using hcard
    have hih_lb : m < (i - 1) + (j - 1) → ∀ h : (Fin m → Fin q) → ℝ,
        h ∈ SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (j - 1 : ℕ) → h ≠ 0 →
        2 ^ (i - 1) * (q - 1) ^ (m - (j - 1)) ≤ (Function.support h).ncard :=
      fun hlt h hh hhne ↦ (ih (by omega) (by omega) hlt hh hhne).1
    by_cases hzero : ∃ (r : Fin (m + 1)) (z : Fin q),
        SimpleGraph.uniformHammingSlice f r z = 0
    · obtain ⟨r, z, hz⟩ := hzero
      classical
      let S : Finset (Fin q) :=
        Finset.univ.filter fun p ↦ SimpleGraph.uniformHammingSlice f r p ≠ 0
      let B : ℕ := 2 ^ (i - 1) * (q - 1) ^ (m + 1 - j)
      have hB_pos : 0 < B :=
        Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by omega : 0 < q - 1) _)
      have h2B : 2 ^ i * (q - 1) ^ (m + 1 - j) = 2 * B := by
        have hexp : i = (i - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
        dsimp [B]; ring
      have hS_bound : ∀ p ∈ S,
          B ≤ (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard := by
        intro p hp
        have hp_ne : SimpleGraph.uniformHammingSlice f r p ≠ 0 := (Finset.mem_filter.mp hp).2
        have hdiff_mem := (lemma_reduction_2 hf r).1 p z
        rw [hz, sub_zero] at hdiff_mem
        exact lower_bound_sub_slice_of_ih hij hjn hn hq hdiff_mem hp_ne hih_lb
      have hf_eq_sum : (Function.support f).ncard =
          ∑ p ∈ S, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard := by
        rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r,
          ← Finset.sum_subset (Finset.subset_univ S)]
        intro p _ hpS
        have hp0 : SimpleGraph.uniformHammingSlice f r p = 0 := by
          by_contra hpne
          exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpne⟩)
        simp [hp0]
      by_cases hS0 : S.card = 0
      · rw [Finset.card_eq_zero] at hS0
        have hall0 : ∀ p : Fin q, SimpleGraph.uniformHammingSlice f r p = 0 := by
          intro p
          by_contra hpne
          have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpne⟩
          rw [hS0] at hmem
          exact Finset.notMem_empty p hmem
        exact (hne ((SimpleGraph.uniformHammingSlice_eq_zero_iff f r).mpr hall0)).elim
      · by_cases hS1 : S.card = 1
        · obtain ⟨p₀, hSp₀⟩ := Finset.card_eq_one.mp hS1
          have hvan : ∀ k : Fin q, k ≠ p₀ → SimpleGraph.uniformHammingSlice f r k = 0 := by
            intro k hkp
            by_contra hkne
            have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
            rw [hSp₀, Finset.mem_singleton] at hmem
            exact hkp hmem
          have hp₀_ne : SimpleGraph.uniformHammingSlice f r p₀ ≠ 0 := by
            have hmem : p₀ ∈ S := by rw [hSp₀]; exact Finset.mem_singleton_self p₀
            exact (Finset.mem_filter.mp hmem).2
          have hp₀_mem := lemma_reduction_3 (by omega : 2 ≤ q) hf r p₀ hvan
          by_cases hij_eq : i = j
          · rw [hij_eq, SimpleGraph.uniformHammingEigenspaceSum_of_lt m q (by omega),
              Submodule.mem_bot] at hp₀_mem
            exact (hp₀_ne hp₀_mem).elim
          · rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega] at hp₀_mem
            have ih_res := (ih (by omega : i ≤ j - 1) (by omega : j - 1 ≤ m)
              (by omega : m < i + (j - 1)) hp₀_mem hp₀_ne).1
            rw [show m - (j - 1) = m + 1 - j by omega] at ih_res
            refine ⟨ih_res.trans (le_ncard_support_of_slice f r p₀), ?_⟩
            intro hij'
            exact (hij_eq hij').elim
        · by_cases hS2 : S.card = 2
          · obtain ⟨p₀, p₁, hp₀₁, hSp⟩ := Finset.card_eq_two.mp hS2
            have hp₀_mem_S : p₀ ∈ S := by rw [hSp]; simp
            have hp₁_mem_S : p₁ ∈ S := by rw [hSp]; simp
            have hp₀_lb : B ≤ (Function.support (SimpleGraph.uniformHammingSlice f r p₀)).ncard :=
              hS_bound p₀ hp₀_mem_S
            have hp₁_lb : B ≤ (Function.support (SimpleGraph.uniformHammingSlice f r p₁)).ncard :=
              hS_bound p₁ hp₁_mem_S
            have hf_pair : (Function.support f).ncard =
                (Function.support (SimpleGraph.uniformHammingSlice f r p₀)).ncard +
                  (Function.support (SimpleGraph.uniformHammingSlice f r p₁)).ncard := by
              rw [hf_eq_sum, hSp, Finset.sum_pair hp₀₁]
            have hlb : 2 ^ i * (q - 1) ^ (m + 1 - j) ≤ (Function.support f).ncard := by
              rw [h2B, hf_pair]; omega
            refine ⟨hlb, fun hij_eq hq5 ↦ ⟨fun hcard ↦ ?_, hback hij_eq⟩⟩
            subst hij_eq
            have hp₀_eq : (Function.support (SimpleGraph.uniformHammingSlice f r p₀)).ncard = B :=
              by omega
            have hother : ∀ p : Fin q, p ≠ p₀ → p ≠ p₁ →
                SimpleGraph.uniformHammingSlice f r p = 0 := by
              intro p hp0 hp1
              by_contra hpne
              have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpne⟩
              rw [hSp, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hp0 rfl
              · exact hp1 rfl
            have hsum_mem : SimpleGraph.uniformHammingSlice f r p₀ +
                SimpleGraph.uniformHammingSlice f r p₁ ∈
                SimpleGraph.uniformHammingEigenspaceSum m q i i := by
              have hsum := (lemma_reduction_2 hf r).2.1
              have heq_sum : ∑ p : Fin q, SimpleGraph.uniformHammingSlice f r p =
                  SimpleGraph.uniformHammingSlice f r p₀ +
                    SimpleGraph.uniformHammingSlice f r p₁ := by
                rw [← Finset.sum_subset (Finset.subset_univ S), hSp, Finset.sum_pair hp₀₁]
                intro p _ hpS
                by_contra hpne
                exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpne⟩)
              rwa [heq_sum] at hsum
            have hp₀_mem_eig : SimpleGraph.uniformHammingSlice f r p₀ ∈
                SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (i - 1 : ℕ) := by
              have hd := (lemma_reduction_2 hf r).1 p₀ z
              rw [hz, sub_zero, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega] at hd
              exact hd
            have hp₁_mem_eig : SimpleGraph.uniformHammingSlice f r p₁ ∈
                SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (i - 1 : ℕ) := by
              have hd := (lemma_reduction_2 hf r).1 p₁ z
              rw [hz, sub_zero, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega] at hd
              exact hd
            have hsum_bot : SimpleGraph.uniformHammingSlice f r p₀ +
                SimpleGraph.uniformHammingSlice f r p₁ = 0 := by
              have hmem_inf : SimpleGraph.uniformHammingSlice f r p₀ +
                  SimpleGraph.uniformHammingSlice f r p₁ ∈
                  SimpleGraph.uniformHammingEigenspaceSum m q (i : ℤ) (i : ℤ) ⊓
                    SimpleGraph.uniformHammingEigenspaceSum m q ((i : ℤ) - 1) ((i : ℤ) - 1) := by
                refine Submodule.mem_inf.mpr ⟨hsum_mem, ?_⟩
                rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega]
                exact Submodule.add_mem _ hp₀_mem_eig hp₁_mem_eig
              rwa [uniformHammingEigenspaceSum_inter_adj_eq_bot, Submodule.mem_bot] at hmem_inf
            have hneg : SimpleGraph.uniformHammingSlice f r p₁ =
                -SimpleGraph.uniformHammingSlice f r p₀ :=
              eq_neg_of_add_eq_zero_right hsum_bot
            have hp₀_ne : SimpleGraph.uniformHammingSlice f r p₀ ≠ 0 :=
              (Finset.mem_filter.mp hp₀_mem_S).2
            have ha2 : elemA2 q p₀ p₁ ∈ setA2 q :=
              (mem_setA2_iff q _).mpr ⟨p₀, p₁, hp₀₁, rfl⟩
            by_cases h_bdry : (i - 1) + (i - 1) = m
            · have hp₀_card_11 :
                  (Function.support (SimpleGraph.uniformHammingSlice f r p₀)).ncard =
                    2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m - (i - 1) - (i - 1)) := by
                rw [hp₀_eq]
                dsimp [B]
                rw [show m + 1 - i = i - 1 by omega, show m - (i - 1) - (i - 1) = 0 by omega,
                  pow_zero, mul_one]
              obtain ⟨τ, hτ⟩ := ((theorem_1_1 le_rfl (le_of_eq h_bdry) (by omega : 3 ≤ q)
                hp₀_mem_eig hp₀_ne).2).mp hp₀_card_11
              obtain ⟨σ₁, hσ₁⟩ := exists_perm_eq_tensorFun_elemA2 r hp₀₁ hneg hother τ
              obtain ⟨σ₂, hσ₂⟩ := funcClassF1_append_elemA2_boundary h_bdry hτ ha2
              rw [← hσ₁, SimpleGraph.uniformHammingPerm_mul, show i - 1 + 1 = i by omega] at hσ₂
              exact ⟨σ₂ * σ₁, hσ₂⟩
            · have hlt' : m < (i - 1) + (i - 1) := by omega
              have hp₀_card_21 :
                  (Function.support (SimpleGraph.uniformHammingSlice f r p₀)).ncard =
                    2 ^ (i - 1) * (q - 1) ^ (m - (i - 1)) := by
                rw [hp₀_eq]
                dsimp [B]
                rw [show m + 1 - i = m - (i - 1) by omega]
              obtain ⟨τ, hτ⟩ := ((ih le_rfl (by omega : i - 1 ≤ m) hlt' hp₀_mem_eig hp₀_ne).2
                rfl hq5).mp hp₀_card_21
              obtain ⟨σ₁, hσ₁⟩ := exists_perm_eq_tensorFun_elemA2 r hp₀₁ hneg hother τ
              obtain ⟨σ₂, hσ₂⟩ := funcClassF2_append_elemA2 hτ ha2
              rw [← hσ₁, SimpleGraph.uniformHammingPerm_mul, show i - 1 + 1 = i by omega] at hσ₂
              exact ⟨σ₂ * σ₁, hσ₂⟩
          · have hS3 : 3 ≤ S.card := by omega
            have hsum_lb : S.card * B ≤ (Function.support f).ncard := by
              rw [hf_eq_sum]
              calc
                S.card * B = ∑ _p ∈ S, B := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ p ∈ S, (Function.support (SimpleGraph.uniformHammingSlice f r p)).ncard :=
                    Finset.sum_le_sum fun p hp ↦ hS_bound p hp
            have hstrict : 2 ^ i * (q - 1) ^ (m + 1 - j) < (Function.support f).ncard := by
              rw [h2B]
              have : 2 * B < S.card * B := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
              exact this.trans_le hsum_lb
            refine ⟨hstrict.le, fun hij_eq _ ↦ ⟨fun hcard ↦ ?_, hback hij_eq⟩⟩
            subst hij_eq
            omega
    · push Not at hzero
      by_cases hunif : IsUniform f
      · have huf := theorem_for_uniform hij hjn (le_of_lt hn) (by omega : 3 ≤ q) hf hunif hne
        have hlt_exp : 2 ^ i * (q - 1) ^ (m + 1 - j) <
            2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1)) := by
          have hexp : i = (m + 1 - j) + (i + j - (m + 1)) := by omega
          have hpow : 2 ^ (i + j - (m + 1)) < q ^ (i + j - (m + 1)) :=
            Nat.pow_lt_pow_left (by omega : 2 < q) (by omega : i + j - (m + 1) ≠ 0)
          have hpos : 0 < 2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) :=
            Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by omega : 0 < q - 1) _)
          have hexp2 : 2 ^ i = 2 ^ (m + 1 - j) * 2 ^ (i + j - (m + 1)) := by
            rw [← pow_add, ← hexp]
          calc
            2 ^ i * (q - 1) ^ (m + 1 - j)
                = (2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j)) * 2 ^ (i + j - (m + 1)) := by
                  rw [hexp2]; ring
            _ < (2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j)) * q ^ (i + j - (m + 1)) :=
                Nat.mul_lt_mul_of_pos_left hpow hpos
            _ = 2 ^ (m + 1 - j) * (q - 1) ^ (m + 1 - j) * q ^ (i + j - (m + 1)) := by ring
        have hstrict : 2 ^ i * (q - 1) ^ (m + 1 - j) < (Function.support f).ncard :=
          hlt_exp.trans_le huf
        refine ⟨hstrict.le, fun hij_eq _ ↦ ⟨fun hcard ↦ ?_, hback hij_eq⟩⟩
        subst hij_eq
        omega
      · have hnu := not_uniform_slices_ne_zero_bound_of_ih hij hjn hn hi1 hq hf hunif hzero hih_lb
        have hlb : 2 ^ i * (q - 1) ^ (m + 1 - j) ≤ (Function.support f).ncard := by
          by_cases hq4 : q = 4
          · exact hnu.2 hq4
          · exact (hnu.1 (by omega)).le
        refine ⟨hlb, fun hij_eq hq5 ↦ ⟨fun hcard ↦ ?_, hback hij_eq⟩⟩
        have hstrict := hnu.1 (by omega)
        subst hij_eq
        omega

/-- **Lemma 11** (`MSV2.tex:425-427`): non-uniform slice-nonvanishing lower bound: if
`1 ≤ i ≤ j ≤ n + 1 < i + j`, `4 ≤ q`, `f ∈ U_{[i, j]}(n + 1, q)` is not uniform, and every
coordinate slice `f_k^v` is nonzero, then `|f| > 2^i (q - 1)^{n + 1 - j}` for `q > 4` and
`|f| ≥ 2^i (q - 1)^{n + 1 - j}` for `q = 4`. -/
theorem lemma_o_ravnomernosti_2 {n q i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n + 1)
    (hn : n + 1 < i + j) (hi : 1 ≤ i) (hq : 4 ≤ q)
    {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j)
    (hnu : ¬ IsUniform f)
    (hslice : ∀ (v : Fin (n + 1)) (k : Fin q), SimpleGraph.uniformHammingSlice f v k ≠ 0) :
    (4 < q → 2 ^ i * (q - 1) ^ (n + 1 - j) < (Function.support f).ncard) ∧
      (q = 4 → 2 ^ i * (q - 1) ^ (n + 1 - j) ≤ (Function.support f).ncard) :=
  not_uniform_slices_ne_zero_bound_of_ih hij hjn hn hi hq hf hnu hslice
    fun hlt _ hh hhne ↦ (theorem_2_1 (by omega) (by omega) hlt hq hh hhne).1

/-- **Corollary 3** (`MSV2.tex:444-446`): single-eigenspace specialization for `f ∈ U_i(n, q)` with
`n / 2 < i ≤ n` and `4 ≤ q`: `|f| ≥ 2^i (q - 1)^{n - i}`, and for `5 ≤ q` equality holds if and
only if `f_σ ∈ F₂(n, q, i, i)` for some coordinate permutation `σ`. -/
theorem corollary_2_1 {n q i : ℕ} (hi_gt : n / 2 < i) (hi_le : i ≤ n) (hq : 4 ≤ q)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ SimpleGraph.uniformHammingEigenspace n q i)
    (hne : f ≠ 0) :
    2 ^ i * (q - 1) ^ (n - i) ≤ (Function.support f).ncard ∧
      (5 ≤ q →
        ((Function.support f).ncard = 2 ^ i * (q - 1) ^ (n - i) ↔
          ∃ σ : Equiv.Perm (Fin n),
            SimpleGraph.uniformHammingPerm f σ ∈ funcClassF2 n q i i)) := by
  have hf_sum : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i i := by
    rwa [SimpleGraph.uniformHammingEigenspaceSum_self]
  have h := theorem_2_1 le_rfl hi_le (by omega : n < i + i) hq hf_sum hne
  exact ⟨h.1, h.2 rfl⟩

end LargeRangeTheorems

end Papers.arxiv_1807_09139
