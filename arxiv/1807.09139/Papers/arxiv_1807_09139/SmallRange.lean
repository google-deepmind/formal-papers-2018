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
import Papers.arxiv_1807_09139.SmallRangeBase

/-!
# Minimum Supports in the Small Range $i + j \le n$

Formalizes Section 5 (Case $i + j \le n$) of *Minimum supports of functions on the Hamming graphs
with spectral constraints* (`arXiv:1807.09139v3`), establishing the sharp support lower bound and
structural characterization for nonzero functions in $U_{[i, j]}(n, q)$ when $i \le j$,
$i + j \le n$, and $q \ge 3$ (building on Lemma 7, `lemma_1_1`, from `SmallRangeBase`).

## Main declarations

- `Papers.arxiv_1807_09139.theorem_1_1`: Theorem 1, sharp support bound
  $|f| \ge 2^i (q - 1)^i q^{n - i - j}$ and $F_1(n, q, i, j)$ characterization for $i \le j$,
  $i + j \le n$, and $q \ge 3$.
- `Papers.arxiv_1807_09139.lemma_o_ravnomernosti_1`: Lemma 8, strict lower bound for non-uniform
  functions in $U_{[i, j]}(n, q)$ when $1 \le i$.
- `Papers.arxiv_1807_09139.lemma_o_tom_cto_mozno_induction_delat_1`: Lemma 9, strict lower bound
  when $q - 1$ parallel slices coincide with support exceeding $2^{i-1}(q-1)^{i-1}q^{n-i-j}$.
- `Papers.arxiv_1807_09139.corollary_1_1`: Corollary 2, single-eigenspace specialization to
  $U_i(n, q)$ for $i \le \lfloor n / 2 \rfloor$ and $q \ge 3$.

## Source correspondence

- Section 5, Case $i + j \le n$ (`MSV2.tex`, lines 248–355):
  - Theorem 1 (lines 250–349): `theorem_1_1`.
  - Lemma 7 (lines 262–285): `lemma_1_1` (exported via `SmallRangeBase`).
  - Lemma 8 (lines 289–303): `lemma_o_ravnomernosti_1`.
  - Lemma 9 (lines 304–309): `lemma_o_tom_cto_mozno_induction_delat_1`.
  - Corollary 2 (lines 353–355): `corollary_1_1`.
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Inductive Machinery and Theorem for `i + j ≤ n` -/

section SmallRangeMain

private lemma exists_four_distinct_slices_of_not_uniform {q : ℕ} (hq : 4 ≤ q) {α : Type*}
    (g : Fin q → α) (h : ¬ ∃ l : Fin q, ∀ k m : Fin q, k ≠ l → m ≠ l → g k = g m) :
    ∃ k m s t : Fin q,
      k ≠ m ∧ k ≠ s ∧ k ≠ t ∧ m ≠ s ∧ m ≠ t ∧ s ≠ t ∧ g k ≠ g m ∧ g s ≠ g t := by
  have hex : ∃ k m : Fin q, k ≠ m ∧ g k ≠ g m := by
    by_contra hno
    push Not at hno
    apply h
    refine ⟨⟨0, by omega⟩, fun a b _ _ ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; rfl
    · exact hno a b hab
  obtain ⟨k, m, hkm, hgkm⟩ := hex
  let R : Finset (Fin q) := (Finset.univ.erase k).erase m
  have hm_mem : m ∈ (Finset.univ.erase k : Finset (Fin q)) :=
    Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ _⟩
  have hR_card : R.card = q - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, haR, b, hbR, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have hak : a ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp haR).2).1
  have ham : a ≠ m := (Finset.mem_erase.mp haR).1
  have hbk : b ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hbR).2).1
  have hbm : b ≠ m := (Finset.mem_erase.mp hbR).1
  by_cases hgab : g a ≠ g b
  · exact ⟨k, m, a, b, hkm, hak.symm, hbk.symm, ham.symm, hbm.symm, hab, hgkm, hgab⟩
  · push Not at hgab
    by_cases hexR : ∃ x ∈ R, g x ≠ g a
    · obtain ⟨x, hxR, hgx⟩ := hexR
      have hxk : x ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
      have hxm : x ≠ m := (Finset.mem_erase.mp hxR).1
      have hax : a ≠ x := fun h' ↦ hgx (h' ▸ rfl)
      exact ⟨k, m, a, x, hkm, hak.symm, hxk.symm, ham.symm, hxm.symm, hax, hgkm, hgx.symm⟩
    · push Not at hexR
      have hka : g k ≠ g a := by
        intro heq
        apply h
        refine ⟨m, fun u v hum hvm ↦ ?_⟩
        have hu : u = k ∨ u ∈ R := by
          by_cases huk : u = k
          · exact Or.inl huk
          · exact Or.inr (Finset.mem_erase.mpr ⟨hum, Finset.mem_erase.mpr ⟨huk, Finset.mem_univ _⟩⟩)
        have hv : v = k ∨ v ∈ R := by
          by_cases hvk : v = k
          · exact Or.inl hvk
          · exact Or.inr (Finset.mem_erase.mpr ⟨hvm, Finset.mem_erase.mpr ⟨hvk, Finset.mem_univ _⟩⟩)
        have hgu : g u = g a := hu.elim (fun h1 ↦ h1 ▸ heq) (fun h1 ↦ hexR u h1)
        have hgv : g v = g a := hv.elim (fun h1 ↦ h1 ▸ heq) (fun h1 ↦ hexR v h1)
        exact hgu.trans hgv.symm
      have hma : g m ≠ g a := by
        intro heq
        apply h
        refine ⟨k, fun u v huk hvk ↦ ?_⟩
        have hu : u = m ∨ u ∈ R := by
          by_cases hum : u = m
          · exact Or.inl hum
          · exact Or.inr (Finset.mem_erase.mpr ⟨hum, Finset.mem_erase.mpr ⟨huk, Finset.mem_univ _⟩⟩)
        have hv : v = m ∨ v ∈ R := by
          by_cases hvm : v = m
          · exact Or.inl hvm
          · exact Or.inr (Finset.mem_erase.mpr ⟨hvm, Finset.mem_erase.mpr ⟨hvk, Finset.mem_univ _⟩⟩)
        have hgu : g u = g a := hu.elim (fun h1 ↦ h1 ▸ heq) (fun h1 ↦ hexR u h1)
        have hgv : g v = g a := hv.elim (fun h1 ↦ h1 ▸ heq) (fun h1 ↦ hexR v h1)
        exact hgu.trans hgv.symm
      exact ⟨k, a, m, b, hak.symm, hkm, hbk.symm, ham, hab, hbm.symm, hka, hgab ▸ hma⟩

private lemma uniform_strict_gt_of_ih {n' q i j : ℕ} (hij : i ≤ j) (hn : i + j ≤ n' + 1)
    (hi : 1 ≤ i) (hq : 3 ≤ q) {f : (Fin (n' + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n' + 1) q i j) (hnu : ¬ IsUniform f)
    (ih_bound : ∀ g : (Fin n' → Fin q) → ℝ,
      g ∈ SimpleGraph.uniformHammingEigenspaceSum n' q (i - 1 : ℕ) (j - 1 : ℕ) → g ≠ 0 →
      2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n' - (i - 1) - (j - 1)) ≤
        (Function.support g).ncard) :
    2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) < (Function.support f).ncard := by
  obtain ⟨r, hr⟩ := not_isUniform_exists_slices hnu
  let A : ℕ := 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n' + 1 - i - j)
  have hq1_pos : 0 < q - 1 := by omega
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have htarget : 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) = 2 * (q - 1) * A := by
    have hpow2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    have hpowq : (q - 1) ^ i = (q - 1) * (q - 1) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    dsimp [A]
    rw [hpow2, hpowq]
    ring
  have hexp : n' - (i - 1) - (j - 1) = n' + 1 - i - j + 1 := by omega
  have hih_A : ∀ k m : Fin q,
      SimpleGraph.uniformHammingSlice f r k ≠ SimpleGraph.uniformHammingSlice f r m →
      q * A ≤ (Function.support
        (SimpleGraph.uniformHammingSlice f r k - SimpleGraph.uniformHammingSlice f r m)).ncard := by
    intro k m hne
    have hmem : SimpleGraph.uniformHammingSlice f r k - SimpleGraph.uniformHammingSlice f r m ∈
        SimpleGraph.uniformHammingEigenspaceSum n' q (i - 1 : ℕ) (j - 1 : ℕ) := by
      have hred := (lemma_reduction_2 hf r).1 k m
      have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
      have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      rwa [hi_cast, hj_cast] at hred
    have hlb := ih_bound _ hmem (sub_ne_zero.mpr hne)
    rw [hexp, pow_succ] at hlb
    dsimp [A]
    linarith
  rw [htarget]
  by_cases hq3 : q = 3
  · subst hq3
    have h01 : SimpleGraph.uniformHammingSlice f r (0 : Fin 3) ≠
        SimpleGraph.uniformHammingSlice f r (1 : Fin 3) := by
      intro heq
      apply hr
      refine ⟨(2 : Fin 3), fun k m hk hm ↦ ?_⟩
      fin_cases k <;> fin_cases m <;>
        first | rfl | exact heq | exact heq.symm | (exfalso; simp_all)
    have h12 : SimpleGraph.uniformHammingSlice f r (1 : Fin 3) ≠
        SimpleGraph.uniformHammingSlice f r (2 : Fin 3) := by
      intro heq
      apply hr
      refine ⟨(0 : Fin 3), fun k m hk hm ↦ ?_⟩
      fin_cases k <;> fin_cases m <;>
        first | rfl | exact heq | exact heq.symm | (exfalso; simp_all)
    have h02 : SimpleGraph.uniformHammingSlice f r (0 : Fin 3) ≠
        SimpleGraph.uniformHammingSlice f r (2 : Fin 3) := by
      intro heq
      apply hr
      refine ⟨(1 : Fin 3), fun k m hk hm ↦ ?_⟩
      fin_cases k <;> fin_cases m <;>
        first | rfl | exact heq | exact heq.symm | (exfalso; simp_all)
    have hsum_f : (Function.support f).ncard =
        (Function.support (SimpleGraph.uniformHammingSlice f r (0 : Fin 3))).ncard +
          (Function.support (SimpleGraph.uniformHammingSlice f r (1 : Fin 3))).ncard +
          (Function.support (SimpleGraph.uniformHammingSlice f r (2 : Fin 3))).ncard := by
      rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r, Fin.sum_univ_three]
    have hlb01 := hih_A 0 1 h01
    have hlb12 := hih_A 1 2 h12
    have hlb02 := hih_A 0 2 h02
    have ht01 := ncard_support_sub_le
      (SimpleGraph.uniformHammingSlice f r 0) (SimpleGraph.uniformHammingSlice f r 1)
    have ht12 := ncard_support_sub_le
      (SimpleGraph.uniformHammingSlice f r 1) (SimpleGraph.uniformHammingSlice f r 2)
    have ht02 := ncard_support_sub_le
      (SimpleGraph.uniformHammingSlice f r 0) (SimpleGraph.uniformHammingSlice f r 2)
    omega
  · have hq4 : 4 ≤ q := by omega
    obtain ⟨k, m, s, t, hkm, hks, hkt, hms, hmt, hst, hne_km, hne_st⟩ :=
      exists_four_distinct_slices_of_not_uniform hq4 (SimpleGraph.uniformHammingSlice f r) hr
    have hsum_f :
        (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard +
            (Function.support (SimpleGraph.uniformHammingSlice f r m)).ncard +
            (Function.support (SimpleGraph.uniformHammingSlice f r s)).ncard +
            (Function.support (SimpleGraph.uniformHammingSlice f r t)).ncard ≤
          (Function.support f).ncard := by
      rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f r]
      have hsub : ({k, m, s, t} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun a ↦ (Function.support (SimpleGraph.uniformHammingSlice f r a)).ncard)
        hsub (fun _ _ _ ↦ Nat.zero_le _)
      have hcard4 :
          ∑ a ∈ ({k, m, s, t} : Finset (Fin q)),
              (Function.support (SimpleGraph.uniformHammingSlice f r a)).ncard =
            (Function.support (SimpleGraph.uniformHammingSlice f r k)).ncard +
              (Function.support (SimpleGraph.uniformHammingSlice f r m)).ncard +
              (Function.support (SimpleGraph.uniformHammingSlice f r s)).ncard +
              (Function.support (SimpleGraph.uniformHammingSlice f r t)).ncard := by
        rw [Finset.sum_insert (by simp [hkm, hks, hkt]),
          Finset.sum_insert (by simp [hms, hmt]),
          Finset.sum_pair hst]
        omega
      omega
    have hlb1 := hih_A k m hne_km
    have hlb2 := hih_A s t hne_st
    have ht1 := ncard_support_sub_le
      (SimpleGraph.uniformHammingSlice f r k) (SimpleGraph.uniformHammingSlice f r m)
    have ht2 := ncard_support_sub_le
      (SimpleGraph.uniformHammingSlice f r s) (SimpleGraph.uniformHammingSlice f r t)
    have h2q : 2 * (q - 1) * A < 2 * q * A := by
      zify [show 1 ≤ q by omega]; nlinarith
    have hle_2q : 2 * q * A ≤ (Function.support f).ncard := by linarith
    exact lt_of_lt_of_le h2q hle_2q

private lemma equal_slices_strict_gt_of_ih {n' q i j : ℕ} (hij : i ≤ j) (hn : i + j ≤ n' + 1)
    (hi : 1 ≤ i) (hq : 3 ≤ q) {f : (Fin (n' + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n' + 1) q i j) (r : Fin (n' + 1))
    (hconst : ∀ k : Fin q, k.1 ≤ q - 2 →
      SimpleGraph.uniformHammingSlice f r k = SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)
    (hne_last : SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩ ≠
      SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩)
    (hgt : 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n' + 1 - i - j) <
      (Function.support (SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)).ncard)
    (ih_bound : ∀ g : (Fin n' → Fin q) → ℝ,
      g ∈ SimpleGraph.uniformHammingEigenspaceSum n' q (i - 1 : ℕ) (j - 1 : ℕ) → g ≠ 0 →
      2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n' - (i - 1) - (j - 1)) ≤
        (Function.support g).ncard) :
    2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) < (Function.support f).ncard := by
  let A : ℕ := 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n' + 1 - i - j)
  have htarget : 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) = 2 * (q - 1) * A := by
    have hpow2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    have hpowq : (q - 1) ^ i = (q - 1) * (q - 1) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    dsimp [A]
    rw [hpow2, hpowq]
    ring
  have hdiff_ne :
      SimpleGraph.uniformHammingSlice f r ⟨q - 2, by omega⟩ -
        SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩ ≠ 0 := by
    rw [hconst ⟨q - 2, by omega⟩ le_rfl]
    exact sub_ne_zero.mpr hne_last
  have hdiff_mem :
      SimpleGraph.uniformHammingSlice f r ⟨q - 2, by omega⟩ -
          SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩ ∈
        SimpleGraph.uniformHammingEigenspaceSum n' q (i - 1 : ℕ) (j - 1 : ℕ) := by
    have hred := (lemma_reduction_2 hf r).1 ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩
    have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
    have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
    rwa [hi_cast, hj_cast] at hred
  have hdiff_lb := ih_bound _ hdiff_mem hdiff_ne
  have hexp : n' - (i - 1) - (j - 1) = n' + 1 - i - j + 1 := by omega
  rw [hexp, pow_succ] at hdiff_lb
  have hdiff_lb' : q * A ≤
      (Function.support (SimpleGraph.uniformHammingSlice f r ⟨q - 2, by omega⟩ -
        SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩)).ncard := by
    dsimp [A]; linarith
  have hniz := lemma_nizhnya_ocenka (by omega : 2 ≤ q) f r hconst
  have hmul1 : (q - 2) * (A + 1) ≤
      (q - 2) * (Function.support (SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)).ncard :=
    Nat.mul_le_mul_left _ hgt
  have hmul2 : (q - 2) * A + q * A = 2 * (q - 1) * A := by
    zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; ring
  have hq2 : 1 ≤ q - 2 := by omega
  rw [htarget]
  nlinarith

private lemma case_zero_slices {n' q i j : ℕ} (hij : i ≤ j) (hn : i + j ≤ n' + 1)
    (hi : 1 ≤ i) (hq : 3 ≤ q) {f : (Fin (n' + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n' + 1) q i j) (hne : f ≠ 0)
    (hle : (Function.support f).ncard ≤ 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j))
    (r : Fin (n' + 1)) (l : Fin q)
    (hvan : ∀ k : Fin q, k ≠ l → SimpleGraph.uniformHammingSlice f r k = 0)
    (ih_n' : ∀ (j' : ℕ), i ≤ j' → i + j' ≤ n' →
      ∀ (g : (Fin n' → Fin q) → ℝ),
        g ∈ SimpleGraph.uniformHammingEigenspaceSum n' q i j' → g ≠ 0 →
        2 ^ i * (q - 1) ^ i * q ^ (n' - i - j') ≤ (Function.support g).ncard ∧
          ((Function.support g).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n' - i - j') ↔
            ∃ π : Equiv.Perm (Fin n'),
              SimpleGraph.uniformHammingPerm g π ∈ funcClassF1 n' q i j')) :
    (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) ∧
      ∃ σ : Equiv.Perm (Fin (n' + 1)),
        SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (n' + 1) q i j := by
  let τ : Equiv.Perm (Fin (n' + 1)) := Equiv.swap r (Fin.last n')
  let g : (Fin (n' + 1) → Fin q) → ℝ := SimpleGraph.uniformHammingPerm f τ
  have hg_mem : g ∈ SimpleGraph.uniformHammingEigenspaceSum (n' + 1) q i j :=
    (SimpleGraph.uniformHammingPerm_mem_uniformHammingEigenspaceSum_iff _ _ _ _).mpr hf
  have hg_ne : g ≠ 0 := by
    intro h0; exact hne ((SimpleGraph.uniformHammingPerm_eq_zero_iff f τ).mp h0)
  have hg_card : (Function.support g).ncard = (Function.support f).ncard :=
    SimpleGraph.ncard_support_uniformHammingPerm f τ
  have hvan_g : ∀ k : Fin q, k ≠ l →
      SimpleGraph.uniformHammingSlice g (Fin.last n') k = 0 := by
    intro k hkl
    obtain ⟨π₀, hπ₀⟩ := uniformHammingSlice_perm_last f r k
    rw [hπ₀, hvan k hkl]; rfl
  let gl := SimpleGraph.uniformHammingSlice g (Fin.last n') l
  have hgl_ne : gl ≠ 0 := by
    intro h0
    apply hg_ne
    rw [SimpleGraph.uniformHammingSlice_eq_zero_iff g (Fin.last n')]
    intro k
    by_cases hkl : k = l
    · subst hkl; exact h0
    · exact hvan_g k hkl
  have hgl_mem : gl ∈ SimpleGraph.uniformHammingEigenspaceSum n' q i (j - 1 : ℕ) := by
    have hred := lemma_reduction_3 (by omega : 2 ≤ q) hg_mem (Fin.last n') l hvan_g
    by_cases hj0 : j = 0
    · omega
    · have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      rwa [hj_cast] at hred
  have hij_lt : i < j := by
    by_contra hnot
    have heq : i = j := by omega
    subst heq
    have hbot : SimpleGraph.uniformHammingEigenspaceSum n' q i (i - 1 : ℕ) = ⊥ :=
      SimpleGraph.uniformHammingEigenspaceSum_of_lt n' q (by omega)
    rw [hbot, Submodule.mem_bot] at hgl_mem
    exact hgl_ne hgl_mem
  have hgl_ih := ih_n' (j - 1) (by omega) (by omega) gl hgl_mem hgl_ne
  have hexp : n' - i - (j - 1) = n' + 1 - i - j := by omega
  have hg_eq_gl : (Function.support g).ncard = (Function.support gl).ncard := by
    rw [SimpleGraph.sum_ncard_support_uniformHammingSlice g (Fin.last n')]
    exact Finset.sum_eq_single l
      (fun k _ hkl ↦ by rw [hvan_g k hkl]; simp)
      (fun hnot ↦ absurd (Finset.mem_univ l) hnot)
  have hgl_lb : 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) ≤ (Function.support gl).ncard := by
    simpa [hexp] using hgl_ih.1
  have hcard_f : (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n' + 1 - i - j) := by
    omega
  have hcard_gl : (Function.support gl).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n' - i - (j - 1)) := by
    rw [hexp]; omega
  obtain ⟨π, hπ⟩ := hgl_ih.2.mp hcard_gl
  have hg_tensor : g = SimpleGraph.uniformHammingTensorFun gl (elemA4 q l) :=
    slice_tensor_elemA4 g l hvan_g
  have hmem :
      SimpleGraph.uniformHammingPerm g (liftLastPerm π) ∈ funcClassF1 (n' + 1) q i j := by
    rw [hg_tensor, uniformHammingPerm_tensorFun_liftLastPerm]
    have hadd := funcClassF1_append_elemA4 hπ ((mem_setA4_iff q _).mpr ⟨l, rfl⟩)
    rwa [show j - 1 + 1 = j by omega] at hadd
  refine ⟨hcard_f, liftLastPerm π * τ, ?_⟩
  rwa [← SimpleGraph.uniformHammingPerm_mul]

private theorem theorem_1_1_aux (n : ℕ) :
    ∀ (q i j : ℕ), i ≤ j → i + j ≤ n → 3 ≤ q →
      ∀ (f : (Fin n → Fin q) → ℝ),
        f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j → f ≠ 0 →
        2 ^ i * (q - 1) ^ i * q ^ (n - i - j) ≤ (Function.support f).ncard ∧
          ((Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n - i - j) ↔
            ∃ σ : Equiv.Perm (Fin n),
              SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 n q i j) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q i j hij hn hq f hf hne
    by_cases hi0 : i = 0
    · subst hi0
      simpa using lemma_1_1 (by omega) hq hf hne
    · have hi1 : 1 ≤ i := by omega
      have hn2 : 2 ≤ n := by omega
      rcases eq_or_lt_of_le hn2 with rfl | hn3
      · have hi_eq : i = 1 := by omega
        have hj_eq : j = 1 := by omega
        subst hi_eq hj_eq
        exact base_case_two_one_one hq hf hne
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hback : (∃ σ : Equiv.Perm (Fin (m + 2)),
            SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (m + 2) q i j) →
            (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) := by
          rintro ⟨σ, hσ⟩
          have h := (constructions_of_eigenfunctions_one hn hσ).2
          rwa [SimpleGraph.ncard_support_uniformHammingPerm] at h
        have hle_impl :
            (Function.support f).ncard ≤ 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) →
            (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) ∧
              ∃ σ : Equiv.Perm (Fin (m + 2)),
                SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (m + 2) q i j := by
          intro hle
          have hih_sub : ∀ g : (Fin (m + 1) → Fin q) → ℝ,
              g ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 1) q (i - 1 : ℕ) (j - 1 : ℕ) →
              g ≠ 0 →
              2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 1 - (i - 1) - (j - 1)) ≤
                (Function.support g).ncard := fun g hg hgne ↦
            (ih (m + 1) (by omega) q (i - 1) (j - 1) (by omega) (by omega) hq g hg hgne).1
          have hunif : IsUniform f := by
            by_contra hnu
            have hgt := uniform_strict_gt_of_ih hij (show i + j ≤ m + 1 + 1 by omega) hi1 hq hf
              hnu hih_sub
            change 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) < (Function.support f).ncard at hgt
            omega
          have hdiff_ex : ∃ (r : Fin (m + 2)) (k₀ m₀ : Fin q),
              SimpleGraph.uniformHammingSlice f r k₀ ≠ SimpleGraph.uniformHammingSlice f r m₀ := by
            by_contra hall
            push Not at hall
            obtain ⟨c, rfl⟩ := eq_const_of_all_slices_eq hall
            exact hne (eq_zero_of_const_mem_eigenspaceSum hi1 hf)
          obtain ⟨r, k₀, m₀, hkm₀⟩ := hdiff_ex
          let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap r (Fin.last (m + 1))
          let f_sw : (Fin (m + 2) → Fin q) → ℝ := SimpleGraph.uniformHammingPerm f τ₁
          have hf_sw_mem : f_sw ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 2) q i j :=
            (SimpleGraph.uniformHammingPerm_mem_uniformHammingEigenspaceSum_iff _ _ _ _).mpr hf
          have hf_sw_unif : IsUniform f_sw :=
            (isUniform_uniformHammingPerm_iff f τ₁).mpr hunif
          have hkm_sw : SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) k₀ ≠
              SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) m₀ := fun heq ↦
            hkm₀ ((uniformHammingSlice_swap_last_eq_iff f r k₀ m₀).mp heq)
          obtain ⟨l, hl⟩ := hf_sw_unif (Fin.last (m + 1))
          have hl_ne : ∀ a : Fin q, a ≠ l →
              SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) a ≠
                SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) l := by
            intro a hal heq
            apply hkm_sw
            have h1 : SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) k₀ =
                SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) l := by
              by_cases hk : k₀ = l
              · subst hk; rfl
              · exact (hl k₀ a hk hal).trans heq
            have h2 : SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) m₀ =
                SimpleGraph.uniformHammingSlice f_sw (Fin.last (m + 1)) l := by
              by_cases hm' : m₀ = l
              · subst hm'; rfl
              · exact (hl m₀ a hm' hal).trans heq
            exact h1.trans h2.symm
          let q₁ : Fin q := ⟨q - 1, by omega⟩
          let q₂ : Fin q := ⟨q - 2, by omega⟩
          let q₀ : Fin q := ⟨0, by omega⟩
          let f₁ : (Fin (m + 2) → Fin q) → ℝ :=
            coordSwap (Fin.last (m + 1)) l q₁ f_sw
          have hf₁_mem : f₁ ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 2) q i j :=
            (coordSwap_mem_uniformHammingEigenspaceSum_iff _ _ _ _ _ _).mpr hf_sw_mem
          have hf₁_ne : f₁ ≠ 0 := by
            intro h0
            rw [coordSwap_eq_zero_iff, SimpleGraph.uniformHammingPerm_eq_zero_iff] at h0
            exact hne h0
          have hf₁_unif : IsUniform f₁ :=
            (isUniform_coordSwap_iff _ _ _ _).mpr hf_sw_unif
          have hf₁_card : (Function.support f₁).ncard = (Function.support f).ncard := by
            rw [ncard_support_coordSwap, SimpleGraph.ncard_support_uniformHammingPerm]
          have hlift_f₁ :
              (∃ σ : Equiv.Perm (Fin (m + 2)),
                SimpleGraph.uniformHammingPerm f₁ σ ∈ funcClassF1 (m + 2) q i j) →
              ∃ σ : Equiv.Perm (Fin (m + 2)),
                SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (m + 2) q i j := by
            intro h
            obtain ⟨σ, hσ⟩ := exists_perm_funcClassF1_of_coordSwap (Fin.last (m + 1)) l q₁ h
            refine ⟨σ * τ₁, ?_⟩
            rwa [← SimpleGraph.uniformHammingPerm_mul]
          let g₁ : Fin q → (Fin (m + 1) → Fin q) → ℝ :=
            SimpleGraph.uniformHammingSlice f₁ (Fin.last (m + 1))
          have hg₁_const : ∀ k : Fin q, k.1 ≤ q - 2 → g₁ k = g₁ q₀ := by
            intro k hk
            have hk_ne : k ≠ q₁ := fun h ↦ by
              have hval := congrArg Fin.val h; simp only [q₁] at hval; omega
            have h0_ne : q₀ ≠ q₁ := fun h ↦ by
              have hval := congrArg Fin.val h; simp only [q₀, q₁] at hval; omega
            have hsw_k : Equiv.swap l q₁ k ≠ l := by
              intro h
              have := congrArg (Equiv.swap l q₁) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
              exact hk_ne this
            have hsw_0 : Equiv.swap l q₁ q₀ ≠ l := by
              intro h
              have := congrArg (Equiv.swap l q₁) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
              exact h0_ne this
            dsimp [g₁]
            rw [coordSwap_slice, coordSwap_slice]
            exact hl _ _ hsw_k hsw_0
          have hg₁_ne_last : g₁ q₀ ≠ g₁ q₁ := by
            have h0_ne : q₀ ≠ q₁ := fun h ↦ by
              have hval := congrArg Fin.val h; simp only [q₀, q₁] at hval; omega
            have hsw_0 : Equiv.swap l q₁ q₀ ≠ l := by
              intro h
              have := congrArg (Equiv.swap l q₁) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
              exact h0_ne this
            dsimp [g₁]
            rw [coordSwap_slice, coordSwap_slice, Equiv.swap_apply_right]
            exact hl_ne _ hsw_0
          have hg₁_le :
              (Function.support (g₁ q₀)).ncard ≤
                2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) := by
            by_contra hgt
            push Not at hgt
            have hstrict := equal_slices_strict_gt_of_ih hij (show i + j ≤ m + 1 + 1 by omega)
              hi1 hq hf₁_mem (Fin.last (m + 1)) hg₁_const hg₁_ne_last hgt hih_sub
            change 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) <
              (Function.support f₁).ncard at hstrict
            omega
          have hg₁_mem :
              g₁ q₀ ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 1) q (i - 1 : ℕ) j := by
            have hred := (lemma_reduction_2 hf₁_mem (Fin.last (m + 1))).2.2 q₀
            have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
            rwa [hi_cast] at hred
          have hih_m1 : ∀ (j' : ℕ), i ≤ j' → i + j' ≤ m + 1 →
              ∀ (g : (Fin (m + 1) → Fin q) → ℝ),
                g ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 1) q i j' → g ≠ 0 →
                2 ^ i * (q - 1) ^ i * q ^ (m + 1 - i - j') ≤ (Function.support g).ncard ∧
                  ((Function.support g).ncard = 2 ^ i * (q - 1) ^ i * q ^ (m + 1 - i - j') ↔
                    ∃ π : Equiv.Perm (Fin (m + 1)),
                      SimpleGraph.uniformHammingPerm g π ∈ funcClassF1 (m + 1) q i j') :=
            fun j' hij' hn' g hg hgne ↦ ih (m + 1) (by omega) q i j' hij' hn' hq g hg hgne
          by_cases hg₁_zero : g₁ q₀ = 0
          · have hvan : ∀ k : Fin q, k ≠ q₁ →
                SimpleGraph.uniformHammingSlice f₁ (Fin.last (m + 1)) k = 0 := by
              intro k hkq₁
              have hkle : k.1 ≤ q - 2 := by
                have hne_val : k.1 ≠ q - 1 := fun h ↦ hkq₁ (Fin.ext h)
                have hlt := k.2
                omega
              exact (hg₁_const k hkle).trans hg₁_zero
            have hcz := case_zero_slices hij (show i + j ≤ m + 1 + 1 by omega) hi1 hq
              hf₁_mem hf₁_ne (by change _ ≤ 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j); omega)
              (Fin.last (m + 1)) q₁ hvan hih_m1
            change (Function.support f₁).ncard = 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) ∧
              _ at hcz
            exact ⟨by omega, hlift_f₁ hcz.2⟩
          · have hg₁_ih := ih (m + 1) (by omega) q (i - 1) j (by omega) (by omega) hq
              (g₁ q₀) hg₁_mem hg₁_zero
            have hexp1 : m + 1 - (i - 1) - j = m + 2 - i - j := by omega
            have hg₁_lb : 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) ≤
                (Function.support (g₁ q₀)).ncard := by
              simpa [hexp1] using hg₁_ih.1
            have hg₁_eq : (Function.support (g₁ q₀)).ncard =
                2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 1 - (i - 1) - j) := by
              rw [hexp1]; omega
            obtain ⟨π, hπ⟩ := hg₁_ih.2.mp hg₁_eq
            let f₂ : (Fin (m + 2) → Fin q) → ℝ :=
              SimpleGraph.uniformHammingPerm f₁ (liftLastPerm π)
            have hf₂_mem : f₂ ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 2) q i j :=
              (SimpleGraph.uniformHammingPerm_mem_uniformHammingEigenspaceSum_iff _ _ _ _).mpr
                hf₁_mem
            have hf₂_ne : f₂ ≠ 0 :=
              fun h0 ↦ hf₁_ne ((SimpleGraph.uniformHammingPerm_eq_zero_iff _ _).mp h0)
            have hf₂_unif : IsUniform f₂ :=
              (isUniform_uniformHammingPerm_iff f₁ (liftLastPerm π)).mpr hf₁_unif
            have hf₂_card : (Function.support f₂).ncard = (Function.support f).ncard := by
              rw [SimpleGraph.ncard_support_uniformHammingPerm, hf₁_card]
            have hlift_f₂ :
                (∃ σ : Equiv.Perm (Fin (m + 2)),
                  SimpleGraph.uniformHammingPerm f₂ σ ∈ funcClassF1 (m + 2) q i j) →
                ∃ σ : Equiv.Perm (Fin (m + 2)),
                  SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (m + 2) q i j := by
              rintro ⟨σ, hσ⟩
              refine hlift_f₁ ⟨σ * liftLastPerm π, ?_⟩
              rwa [← SimpleGraph.uniformHammingPerm_mul]
            let g₂ : Fin q → (Fin (m + 1) → Fin q) → ℝ :=
              SimpleGraph.uniformHammingSlice f₂ (Fin.last (m + 1))
            have hg₂_eq_perm : ∀ k : Fin q, g₂ k = SimpleGraph.uniformHammingPerm (g₁ k) π :=
              fun k ↦ uniformHammingSlice_liftLastPerm f₁ π k
            have hg₂_const : ∀ k : Fin q, k.1 ≤ q - 2 → g₂ k = g₂ q₀ := fun k hk ↦ by
              rw [hg₂_eq_perm k, hg₂_eq_perm q₀, hg₁_const k hk]
            have hg₂_ne_last : g₂ q₀ ≠ g₂ q₁ := fun heq ↦ by
              apply hg₁_ne_last
              rw [hg₂_eq_perm q₀, hg₂_eq_perm q₁] at heq
              have hinv := congrArg (fun u ↦ SimpleGraph.uniformHammingPerm u π⁻¹) heq
              simpa [SimpleGraph.uniformHammingPerm_mul] using hinv
            obtain ⟨f₀', hf₀'_mem, v₀, hv₀_mem, hv₀_eq⟩ :=
              funcClassF1_split_last_of_lt (by omega : i - 1 < j) (by rwa [← hg₂_eq_perm q₀] at hπ)
            obtain ⟨p, hp⟩ := (mem_setA4_iff q _).mp hv₀_mem
            rw [hp] at hv₀_eq
            let r₂ : Fin (m + 2) := (Fin.last m).castSucc
            have hr₂_ne : Fin.last (m + 1) ≠ r₂ := fun h ↦ by
              have hval := congrArg Fin.val h
              simp only [r₂, Fin.val_last, Fin.val_castSucc] at hval
              omega
            let f₃ : (Fin (m + 2) → Fin q) → ℝ := coordSwap r₂ p q₁ f₂
            have hf₃_mem : f₃ ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 2) q i j :=
              (coordSwap_mem_uniformHammingEigenspaceSum_iff _ _ _ _ _ _).mpr hf₂_mem
            have hf₃_ne : f₃ ≠ 0 := by
              intro h0; rw [coordSwap_eq_zero_iff] at h0; exact hf₂_ne h0
            have hf₃_unif : IsUniform f₃ := (isUniform_coordSwap_iff _ _ _ _).mpr hf₂_unif
            have hf₃_card : (Function.support f₃).ncard = (Function.support f).ncard := by
              rw [ncard_support_coordSwap, hf₂_card]
            have hlift_f₃ :
                (∃ σ : Equiv.Perm (Fin (m + 2)),
                  SimpleGraph.uniformHammingPerm f₃ σ ∈ funcClassF1 (m + 2) q i j) →
                ∃ σ : Equiv.Perm (Fin (m + 2)),
                  SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 (m + 2) q i j :=
              fun h ↦ hlift_f₂ (exists_perm_funcClassF1_of_coordSwap r₂ p q₁ h)
            let g₃ : Fin q → (Fin (m + 1) → Fin q) → ℝ :=
              SimpleGraph.uniformHammingSlice f₃ (Fin.last (m + 1))
            have hg₃_swap : ∀ k : Fin q, g₃ k = coordSwap (Fin.last m) p q₁ (g₂ k) := by
              intro k
              obtain ⟨s, hs_eq, hs⟩ := coordSwap_slice_other hr₂_ne p q₁ k f₂
              have hlast_s : (Fin.last (m + 1)).succAbove (Fin.last m) = r₂ := by
                rw [Fin.succAbove_last]
              have hs_last : s = Fin.last m :=
                Fin.succAbove_right_injective (hs_eq.trans hlast_s.symm)
              rw [← hs_last]
              exact hs
            have hg₃_const : ∀ k : Fin q, k.1 ≤ q - 2 → g₃ k = g₃ q₀ := fun k hk ↦ by
              rw [hg₃_swap k, hg₃_swap q₀, hg₂_const k hk]
            have hg₃_ne_last : g₃ q₀ ≠ g₃ q₁ := fun heq ↦ by
              apply hg₂_ne_last
              rw [hg₃_swap q₀, hg₃_swap q₁] at heq
              have hinv := congrArg (coordSwap (Fin.last m) p q₁) heq
              simpa [coordSwap_involutive] using hinv
            have hg₃_zero : g₃ q₀ = SimpleGraph.uniformHammingTensorFun f₀' (elemA4 q q₁) := by
              rw [hg₃_swap q₀, hv₀_eq, coordSwap_last_tensorFun_elemA4]
            have hf₀'_info :=
              constructions_of_eigenfunctions_one (by omega : (i - 1) + (j - 1) ≤ m) hf₀'_mem
            have hexp_m : m - (i - 1) - (j - 1) = m + 2 - i - j := by omega
            have hf₀'_card : (Function.support f₀').ncard =
                2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) := by
              simpa [hexp_m] using hf₀'_info.2
            have hf₀'_ne : f₀' ≠ 0 := by
              have hq1_pos : 0 < q - 1 := by omega
              rw [← ncard_support_pos_iff, hf₀'_card]
              positivity
            have hg₃_diff_card :
                (Function.support (g₃ q₁ - g₃ q₂)).ncard =
                  2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 3 - i - j) := by
              have hniz := lemma_nizhnya_ocenka (by omega : 2 ≤ q) f₃ (Fin.last (m + 1)) hg₃_const
              change (q - 2) * (Function.support (g₃ q₀)).ncard +
                  (Function.support (g₃ q₂ - g₃ q₁)).ncard ≤ (Function.support f₃).ncard at hniz
              have hg₃_q₀_card :
                  (Function.support (g₃ q₀)).ncard =
                    2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) := by
                rw [hg₃_zero, SimpleGraph.ncard_support_uniformHammingTensorFun, hf₀'_card,
                  ncard_support_elemA4, mul_one]
              have hdiff_ne : g₃ q₂ - g₃ q₁ ≠ 0 := by
                rw [hg₃_const q₂ le_rfl]
                exact sub_ne_zero.mpr hg₃_ne_last
              have hdiff_mem : g₃ q₂ - g₃ q₁ ∈
                  SimpleGraph.uniformHammingEigenspaceSum (m + 1) q (i - 1 : ℕ) (j - 1 : ℕ) := by
                have hred := (lemma_reduction_2 hf₃_mem (Fin.last (m + 1))).1 q₂ q₁
                have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
                have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
                rwa [hi_cast, hj_cast] at hred
              have hdiff_lb := hih_sub _ hdiff_mem hdiff_ne
              have hexp_diff : m + 1 - (i - 1) - (j - 1) = m + 3 - i - j := by omega
              have hpow_diff : q ^ (m + 3 - i - j) = q * q ^ (m + 2 - i - j) := by
                rw [show m + 3 - i - j = (m + 2 - i - j) + 1 by omega, pow_succ']
              have hpow_2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
                conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
              have hpow_q : (q - 1) ^ i = (q - 1) * (q - 1) ^ (i - 1) := by
                conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
              have hsub_neg : g₃ q₁ - g₃ q₂ = -(g₃ q₂ - g₃ q₁) := (neg_sub _ _).symm
              rw [hsub_neg, Function.support_neg]
              have hbal :
                  (q - 2) * (2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j)) +
                      2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 3 - i - j) =
                    2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) := by
                rw [hpow_diff, hpow_2, hpow_q]
                zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
              rw [hexp_diff] at hdiff_lb
              rw [hg₃_q₀_card] at hniz
              omega
            have hg₃_slice_van : ∀ a : Fin q, a ≠ q₁ →
                SimpleGraph.uniformHammingSlice (g₃ q₀) (Fin.last m) a = 0 := by
              intro a haq₁
              ext y
              rw [hg₃_zero, SimpleGraph.uniformHammingSlice_apply,
                SimpleGraph.uniformHammingTensorFun_apply, elemA4_apply]
              let z : Fin (m + 1) → Fin q := Fin.insertNth (Fin.last m) a y
              have hlast : z (Fin.natAdd m 0) = a := by
                have hnat : (Fin.natAdd m (0 : Fin 1)) = Fin.last m := Fin.ext rfl
                dsimp [z]; rw [hnat, Fin.insertNth_apply_same]
              change _ * (if z (Fin.natAdd m 0) = q₁ then 1 else 0) = _
              rw [hlast, ite_eq_right_iff.mpr fun h ↦ absurd h haq₁, mul_zero]; rfl
            have hg₃_slice_last :
                SimpleGraph.uniformHammingSlice (g₃ q₀) (Fin.last m) q₁ = f₀' := by
              ext y
              rw [hg₃_zero, SimpleGraph.uniformHammingSlice_apply,
                SimpleGraph.uniformHammingTensorFun_apply, elemA4_apply]
              let z : Fin (m + 1) → Fin q := Fin.insertNth (Fin.last m) q₁ y
              have hlast : z (Fin.natAdd m 0) = q₁ := by
                have hnat : (Fin.natAdd m (0 : Fin 1)) = Fin.last m := Fin.ext rfl
                dsimp [z]; rw [hnat, Fin.insertNth_apply_same]
              change _ * (if z (Fin.natAdd m 0) = q₁ then 1 else 0) = _
              rw [hlast, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
              refine congrArg f₀' (funext fun t ↦ ?_)
              have hcast : (Fin.castAdd 1 t : Fin (m + 1)) = (Fin.last m).succAbove t :=
                (congrFun Fin.succAbove_last t).symm
              rw [hcast, Fin.insertNth_apply_succAbove]
            let h : Fin q → (Fin (m + 1) → Fin q) → ℝ := SimpleGraph.uniformHammingSlice f₃ r₂
            have hh_zero_of_ne : ∀ a b : Fin q, a ≠ q₁ → b ≠ q₁ →
                SimpleGraph.uniformHammingSlice (h a) (Fin.last m) b = 0 := by
              intro a b haq₁ hbq₁
              have hble : b.1 ≤ q - 2 := by
                have hne_val : b.1 ≠ q - 1 := fun h' ↦ hbq₁ (Fin.ext h')
                have := b.2; omega
              dsimp [h]
              rw [← slice_last_castSucc_eq]
              change SimpleGraph.uniformHammingSlice (g₃ b) (Fin.last m) a = 0
              rw [hg₃_const b hble]
              exact hg₃_slice_van a haq₁
            have hh_ne_last : ∀ a : Fin q, a ≠ q₁ → h a ≠ h q₁ := by
              intro a haq₁ heq
              have heq0 := congrArg (fun u ↦ SimpleGraph.uniformHammingSlice u (Fin.last m) q₀) heq
              have h0_ne : q₀ ≠ q₁ := fun h' ↦ by
                have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega
              rw [hh_zero_of_ne a q₀ haq₁ h0_ne] at heq0
              have hq1_eq : SimpleGraph.uniformHammingSlice (h q₁) (Fin.last m) q₀ = f₀' := by
                dsimp [h]
                rw [← slice_last_castSucc_eq]
                change SimpleGraph.uniformHammingSlice (g₃ q₀) (Fin.last m) q₁ = f₀'
                exact hg₃_slice_last
              rw [hq1_eq] at heq0
              exact hf₀'_ne heq0.symm
            have hh_const : ∀ a : Fin q, a ≠ q₁ → h a = h q₀ := by
              obtain ⟨lh, hlh⟩ := hf₃_unif r₂
              have hlh_eq : lh = q₁ := by
                by_contra hne_lh
                have hex_a : ∃ a : Fin q, a ≠ q₁ ∧ a ≠ lh := by
                  have hcard :
                      ((Finset.univ.erase q₁).erase lh : Finset (Fin q)).card = q - 2 := by
                    have hlh_mem : lh ∈ Finset.univ.erase q₁ :=
                      Finset.mem_erase.mpr ⟨hne_lh, Finset.mem_univ _⟩
                    rw [Finset.card_erase_of_mem hlh_mem,
                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                      Fintype.card_fin]
                    omega
                  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 <
                    ((Finset.univ.erase q₁).erase lh : Finset (Fin q)).card)
                  have h1 := Finset.mem_erase.mp ha
                  have h2 := Finset.mem_erase.mp h1.2
                  exact ⟨a, h2.1, h1.1⟩
                obtain ⟨a, ha1, ha2⟩ := hex_a
                exact hh_ne_last a ha1 (hlh a q₁ ha2 (Ne.symm hne_lh))
              subst hlh_eq
              intro a haq₁
              have h0_ne : q₀ ≠ q₁ := fun h' ↦ by
                have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega
              exact hlh a q₀ haq₁ h0_ne
            by_cases hh0 : h q₀ = 0
            · have hvan : ∀ a : Fin q, a ≠ q₁ →
                  SimpleGraph.uniformHammingSlice f₃ r₂ a = 0 := fun a ha ↦
                (hh_const a ha).trans hh0
              have hcz := case_zero_slices hij (show i + j ≤ m + 1 + 1 by omega) hi1 hq
                hf₃_mem hf₃_ne (by change _ ≤ 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j); omega)
                r₂ q₁ hvan hih_m1
              change (Function.support f₃).ncard = 2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) ∧
                _ at hcz
              exact ⟨by omega, hlift_f₃ hcz.2⟩
            · have hh_mem :
                  h q₀ ∈ SimpleGraph.uniformHammingEigenspaceSum (m + 1) q (i - 1 : ℕ) j := by
                have hred := (lemma_reduction_2 hf₃_mem r₂).2.2 q₀
                have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
                rwa [hi_cast] at hred
              have hh_ih := ih (m + 1) (by omega) q (i - 1) j (by omega) (by omega) hq
                (h q₀) hh_mem hh0
              let h' : Fin q → (Fin m → Fin q) → ℝ :=
                fun a ↦ SimpleGraph.uniformHammingSlice (h a) (Fin.last m) q₁
              have hh0_card : (Function.support (h q₀)).ncard =
                  (Function.support (h' q₀)).ncard := by
                rw [SimpleGraph.sum_ncard_support_uniformHammingSlice (h q₀) (Fin.last m)]
                exact Finset.sum_eq_single q₁
                  (fun b _ hbq₁ ↦ by
                    have h0_ne : q₀ ≠ q₁ := fun h' ↦ by
                      have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega
                    rw [hh_zero_of_ne q₀ b h0_ne hbq₁]; simp)
                  (fun hnot ↦ absurd (Finset.mem_univ q₁) hnot)
              have hh'_lb : 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) ≤
                  (Function.support (h' q₀)).ncard := by
                rw [← hh0_card]
                simpa [hexp1] using hh_ih.1
              let φ : (Fin m → Fin q) → ℝ :=
                SimpleGraph.uniformHammingSlice (h q₁) (Fin.last m) q₁
              have hg₃_last_card :
                  (Function.support (g₃ q₁)).ncard =
                    (q - 1) * (Function.support (h' q₀)).ncard + (Function.support φ).ncard := by
                rw [SimpleGraph.sum_ncard_support_uniformHammingSlice (g₃ q₁) (Fin.last m),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₁)]
                have hrest :
                    ∑ a ∈ Finset.univ.erase q₁,
                        (Function.support
                          (SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) a)).ncard =
                      (q - 1) * (Function.support (h' q₀)).ncard := by
                  have hcongr : ∀ a ∈ Finset.univ.erase q₁,
                      (Function.support
                        (SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) a)).ncard =
                        (Function.support (h' q₀)).ncard := by
                    intro a ha
                    have haq₁ : a ≠ q₁ := (Finset.mem_erase.mp ha).1
                    have heq : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) a = h' q₀ := by
                      have hr₂_eq : (Fin.last m).castSucc = r₂ := rfl
                      dsimp [h', g₃, h]
                      rw [slice_last_castSucc_eq, hr₂_eq]
                      change SimpleGraph.uniformHammingSlice (h a) (Fin.last m) q₁ =
                        SimpleGraph.uniformHammingSlice (h q₀) (Fin.last m) q₁
                      rw [hh_const a haq₁]
                    rw [heq]
                  rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
                    Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
                have hphi : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) q₁ = φ := by
                  dsimp [φ, g₃, h]; exact slice_last_castSucc_eq f₃ q₁ q₁
                rw [hrest, hphi]
                omega
              have hf₃_sum_card :
                  (Function.support f₃).ncard =
                    (q - 1) * (Function.support f₀').ncard +
                      (q - 1) * (Function.support (h' q₀)).ncard +
                      (Function.support φ).ncard := by
                rw [SimpleGraph.sum_ncard_support_uniformHammingSlice f₃ (Fin.last (m + 1)),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₁)]
                have hrest :
                    ∑ b ∈ Finset.univ.erase q₁, (Function.support (g₃ b)).ncard =
                      (q - 1) * (Function.support f₀').ncard := by
                  have hcongr : ∀ b ∈ Finset.univ.erase q₁,
                      (Function.support (g₃ b)).ncard = (Function.support f₀').ncard := by
                    intro b hb
                    have hbq₁ : b ≠ q₁ := (Finset.mem_erase.mp hb).1
                    have hble : b.1 ≤ q - 2 := by
                      have hne_val : b.1 ≠ q - 1 := fun h' ↦ hbq₁ (Fin.ext h')
                      have := b.2; omega
                    rw [hg₃_const b hble, hg₃_zero,
                      SimpleGraph.ncard_support_uniformHammingTensorFun,
                      ncard_support_elemA4, mul_one]
                  rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
                    Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
                change (Function.support (g₃ q₁)).ncard +
                    ∑ b ∈ Finset.univ.erase q₁, (Function.support (g₃ b)).ncard = _
                rw [hg₃_last_card, hrest]
                omega
              have hprod_eq :
                  (q - 1) * (2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j)) +
                      (q - 1) * (2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j)) =
                    2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) := by
                have hpow2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
                  conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
                have hpowq : (q - 1) ^ i = (q - 1) * (q - 1) ^ (i - 1) := by
                  conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
                rw [hpow2, hpowq]; ring
              have hmul_le_h :
                  (q - 1) * (2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j)) ≤
                    (q - 1) * (Function.support (h' q₀)).ncard :=
                Nat.mul_le_mul_left _ hh'_lb
              have hphi_zero : φ = 0 := by
                rw [← ncard_support_eq_zero_iff]
                rw [hf₀'_card] at hf₃_sum_card
                omega
              have hh'_eq_card :
                  (Function.support (h' q₀)).ncard =
                    2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j) := by
                have hq1_pos : 0 < q - 1 := by omega
                rw [hf₀'_card] at hf₃_sum_card
                have hle_mul :
                    (q - 1) * (Function.support (h' q₀)).ncard ≤
                      (q - 1) * (2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (m + 2 - i - j)) := by
                  omega
                have hle_h := Nat.le_of_mul_le_mul_left hle_mul hq1_pos
                omega
              have hf_eq_card : (Function.support f).ncard =
                  2 ^ i * (q - 1) ^ i * q ^ (m + 2 - i - j) := by
                rw [← hf₃_card, hf₃_sum_card, hf₀'_card, hh'_eq_card,
                  (ncard_support_eq_zero_iff φ).mpr hphi_zero, add_zero, hprod_eq]
              have hsum_zero : f₀' + h' q₀ = 0 := by
                by_contra hne_sum
                have hf₀'_spec :
                    f₀' ∈ SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (j - 1 : ℕ) :=
                  hf₀'_info.1
                have hh'₀_mem : h' q₀ ∈
                    SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (j - 1 : ℕ) := by
                  have hvan_h0 : ∀ b : Fin q, b ≠ q₁ →
                      SimpleGraph.uniformHammingSlice (h q₀) (Fin.last m) b = 0 := fun b hbq₁ ↦
                    hh_zero_of_ne q₀ b (fun h' ↦ by
                      have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega) hbq₁
                  have hred := lemma_reduction_3 (by omega : 2 ≤ q) hh_mem (Fin.last m) q₁ hvan_h0
                  have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
                  rwa [hj_cast] at hred
                have hsum_mem1 : f₀' + h' q₀ ∈
                    SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) (j - 1 : ℕ) :=
                  Submodule.add_mem _ hf₀'_spec hh'₀_mem
                have hdiff_mem : g₃ q₁ - g₃ q₂ ∈
                    SimpleGraph.uniformHammingEigenspaceSum (m + 1) q (i - 1 : ℕ) (j - 1 : ℕ) := by
                  have hred := (lemma_reduction_2 hf₃_mem (Fin.last (m + 1))).1 q₁ q₂
                  have hi_cast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
                  have hj_cast : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
                  rwa [hi_cast, hj_cast] at hred
                have hdiff_slice_a : ∀ a : Fin q, a ≠ q₁ →
                    SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) a = h' q₀ := by
                  intro a haq₁
                  rw [SimpleGraph.uniformHammingSlice_sub, hg₃_const q₂ le_rfl]
                  have ha1 : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) a = h' q₀ := by
                    have hr₂_eq : (Fin.last m).castSucc = r₂ := rfl
                    dsimp [h', g₃, h]
                    rw [slice_last_castSucc_eq, hr₂_eq]
                    change SimpleGraph.uniformHammingSlice (h a) (Fin.last m) q₁ =
                      SimpleGraph.uniformHammingSlice (h q₀) (Fin.last m) q₁
                    rw [hh_const a haq₁]
                  rw [ha1, hg₃_slice_van a haq₁, sub_zero]
                have hdiff_slice_last :
                    SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) q₁ = -f₀' := by
                  rw [SimpleGraph.uniformHammingSlice_sub, hg₃_const q₂ le_rfl]
                  have ha1 : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) q₁ = φ := by
                    dsimp [φ, g₃, h]; exact slice_last_castSucc_eq f₃ q₁ q₁
                  rw [ha1, hphi_zero, hg₃_slice_last, zero_sub]
                have hsum_eq_diff :
                    f₀' + h' q₀ =
                      SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) q₂ -
                        SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) q₁ := by
                  have hq2_ne : q₂ ≠ q₁ := fun h' ↦ by
                    have hval := congrArg Fin.val h'; simp only [q₂, q₁] at hval; omega
                  rw [hdiff_slice_a q₂ hq2_ne, hdiff_slice_last, sub_neg_eq_add, add_comm]
                have hsum_mem2 : f₀' + h' q₀ ∈
                    SimpleGraph.uniformHammingEigenspaceSum m q ((i - 1 : ℕ) - 1 : ℤ)
                      ((j - 1 : ℕ) - 1 : ℤ) := by
                  rw [hsum_eq_diff]
                  exact (lemma_reduction_2 hdiff_mem (Fin.last m)).1 q₂ q₁
                have hsum_inf : f₀' + h' q₀ ∈
                    SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) ((j : ℤ) - 2) := by
                  have hinf := Submodule.mem_inf.mpr ⟨hsum_mem1, hsum_mem2⟩
                  rw [SimpleGraph.uniformHammingEigenspaceSum_inf] at hinf
                  have hmax : max ((i - 1 : ℕ) : ℤ) ((i - 1 : ℕ) - 1 : ℤ) = ((i - 1 : ℕ) : ℤ) := by
                    omega
                  have hmin : min ((j - 1 : ℕ) : ℤ) ((j - 1 : ℕ) - 1 : ℤ) = (j : ℤ) - 2 := by
                    omega
                  rwa [hmax, hmin] at hinf
                by_cases hij_eq : i = j
                · subst hij_eq
                  have hbot :
                      SimpleGraph.uniformHammingEigenspaceSum m q (i - 1 : ℕ) ((i : ℤ) - 2) = ⊥ :=
                    SimpleGraph.uniformHammingEigenspaceSum_of_lt m q (by omega)
                  rw [hbot, Submodule.mem_bot] at hsum_inf
                  exact hne_sum hsum_inf
                · have hij_lt2 : i < j := by omega
                  have hj2 : 2 ≤ j := by omega
                  have hj2_cast : ((j : ℤ) - 2) = ((j - 2 : ℕ) : ℤ) := by omega
                  rw [hj2_cast] at hsum_inf
                  have hsum_lb := (ih m (by omega) q (i - 1) (j - 2) (by omega) (by omega) hq
                    (f₀' + h' q₀) hsum_inf hne_sum).1
                  have hexp_sum : m - (i - 1) - (j - 2) = m + 3 - i - j := by omega
                  rw [hexp_sum] at hsum_lb
                  have hconst_diff : ∀ a : Fin q, a.1 ≤ q - 2 →
                      SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) a =
                        SimpleGraph.uniformHammingSlice (g₃ q₁ - g₃ q₂) (Fin.last m) q₀ := by
                    intro a ha
                    have ha_ne : a ≠ q₁ := fun h' ↦ by
                      have hval := congrArg Fin.val h'; simp only [q₁] at hval; omega
                    have h0_ne : q₀ ≠ q₁ := fun h' ↦ by
                      have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega
                    rw [hdiff_slice_a a ha_ne, hdiff_slice_a q₀ h0_ne]
                  have hniz_diff := lemma_nizhnya_ocenka (by omega : 2 ≤ q) (g₃ q₁ - g₃ q₂)
                    (Fin.last m) hconst_diff
                  have h0_ne : q₀ ≠ q₁ := fun h' ↦ by
                    have hval := congrArg Fin.val h'; simp only [q₀, q₁] at hval; omega
                  have hq2_ne : q₂ ≠ q₁ := fun h' ↦ by
                    have hval := congrArg Fin.val h'; simp only [q₂, q₁] at hval; omega
                  rw [hdiff_slice_a q₀ h0_ne, hdiff_slice_a q₂ hq2_ne, hdiff_slice_last,
                    sub_neg_eq_add, add_comm (h' q₀) f₀', hg₃_diff_card] at hniz_diff
                  have hq1_pos : 0 < q - 1 := by omega
                  have hpos_h0 : 0 < (Function.support (h' q₀)).ncard := by
                    rw [hh'_eq_card]; positivity
                  have hq2_pos : 1 ≤ q - 2 := by omega
                  have hmul_pos : 0 < (q - 2) * (Function.support (h' q₀)).ncard :=
                    Nat.mul_pos hq2_pos hpos_h0
                  omega
              have hh'₀_eq : h' q₀ = -f₀' := eq_neg_of_add_eq_zero_right hsum_zero
              have hf₃_tensor :
                  f₃ = SimpleGraph.uniformHammingTensorFun f₀' (elemA1 q q₁ q₁) := by
                ext x
                rw [SimpleGraph.uniformHammingTensorFun_apply, elemA1_apply]
                have hx := insertNth_last_castAdd x
                let y : Fin m → Fin q := fun t ↦ x (Fin.castAdd 2 t)
                let a : Fin q := x (Fin.natAdd m 0)
                let b : Fin q := x (Fin.natAdd m 1)
                change f₃ x =
                  f₀' y * (if a = q₁ ∧ b ≠ q₁ then 1 else if b = q₁ ∧ a ≠ q₁ then -1 else 0)
                have hf₃_val : f₃ x =
                    SimpleGraph.uniformHammingSlice (g₃ b) (Fin.last m) a y := by
                  dsimp [g₃, y, a, b]
                  exact congrArg f₃ hx.symm
                rw [hf₃_val]
                by_cases haq₁ : a = q₁ <;> by_cases hbq₁ : b = q₁
                · have hslice : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) q₁ = φ := by
                    dsimp [φ, g₃, h]; exact slice_last_castSucc_eq f₃ q₁ q₁
                  rw [haq₁, hbq₁, hslice, hphi_zero]
                  change (0 : ℝ) = f₀' y *
                    if q₁ = q₁ ∧ q₁ ≠ q₁ then 1 else if q₁ = q₁ ∧ q₁ ≠ q₁ then -1 else 0
                  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h'.2 rfl)),
                    ite_eq_right_iff.mpr (fun h' ↦ False.elim (h'.2 rfl)), mul_zero]
                · have hble : b.1 ≤ q - 2 := by
                    have hne_val : b.1 ≠ q - 1 := fun h' ↦ hbq₁ (Fin.ext h')
                    have := b.2; omega
                  rw [haq₁, hg₃_const b hble, hg₃_slice_last]
                  change f₀' y = f₀' y *
                    if q₁ = q₁ ∧ b ≠ q₁ then 1 else if b = q₁ ∧ q₁ ≠ q₁ then -1 else 0
                  rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' ⟨rfl, hbq₁⟩)), mul_one]
                · have hslice : SimpleGraph.uniformHammingSlice (g₃ q₁) (Fin.last m) a = h' q₀ := by
                    have hr₂_eq : (Fin.last m).castSucc = r₂ := rfl
                    dsimp [h', g₃, h]
                    rw [slice_last_castSucc_eq, hr₂_eq]
                    change SimpleGraph.uniformHammingSlice (h a) (Fin.last m) q₁ =
                      SimpleGraph.uniformHammingSlice (h q₀) (Fin.last m) q₁
                    rw [hh_const a haq₁]
                  rw [hbq₁, hslice, hh'₀_eq]
                  change (-f₀' y : ℝ) = f₀' y *
                    if a = q₁ ∧ q₁ ≠ q₁ then 1 else if q₁ = q₁ ∧ a ≠ q₁ then -1 else 0
                  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h'.2 rfl)),
                    ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' ⟨rfl, haq₁⟩)), mul_neg, mul_one]
                · have hble : b.1 ≤ q - 2 := by
                    have hne_val : b.1 ≠ q - 1 := fun h' ↦ hbq₁ (Fin.ext h')
                    have := b.2; omega
                  rw [hg₃_const b hble, hg₃_slice_van a haq₁]
                  change (0 : ℝ) = f₀' y *
                    if a = q₁ ∧ b ≠ q₁ then 1 else if b = q₁ ∧ a ≠ q₁ then -1 else 0
                  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (haq₁ h'.1)),
                    ite_eq_right_iff.mpr (fun h' ↦ False.elim (hbq₁ h'.1)), mul_zero]
              have hmem_f₃ :
                  ∃ σ : Equiv.Perm (Fin (m + 2)),
                    SimpleGraph.uniformHammingPerm f₃ σ ∈ funcClassF1 (m + 2) q i j := by
                rw [hf₃_tensor]
                obtain ⟨σ, hσ⟩ := funcClassF1_append_elemA1 hf₀'_mem
                  ((mem_setA1_iff q _).mpr ⟨q₁, q₁, rfl⟩)
                refine ⟨σ, ?_⟩
                rwa [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at hσ
              exact ⟨hf_eq_card, hlift_f₃ hmem_f₃⟩
        refine ⟨?_, ⟨fun heq ↦ (hle_impl heq.le).2, hback⟩⟩
        by_contra hlt
        push Not at hlt
        have heq := (hle_impl hlt.le).1
        omega

/-- **Theorem 1** (`MSV2.tex:250-252`): sharp lower bound and structural characterization for
`i + j ≤ n`: for `i ≤ j`, `i + j ≤ n`, `3 ≤ q`, and any nonzero `f ∈ U_{[i, j]}(n, q)`, the support
cardinality satisfies `|f| ≥ 2^i (q - 1)^i q^{n - i - j}`, with equality if and only if
`f_σ ∈ F₁(n, q, i, j)` for some coordinate permutation `σ`. -/
theorem theorem_1_1 {n q i j : ℕ} (hij : i ≤ j) (hn : i + j ≤ n) (hq : 3 ≤ q)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j)
    (hne : f ≠ 0) :
    2 ^ i * (q - 1) ^ i * q ^ (n - i - j) ≤ (Function.support f).ncard ∧
      ((Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n - i - j) ↔
        ∃ σ : Equiv.Perm (Fin n), SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 n q i j) :=
  theorem_1_1_aux n q i j hij hn hq f hf hne

end SmallRangeMain

/-! ### 2. Uniformity Lemma, Inductive Step Lemma, and Single-Eigenspace Corollary -/

section Corollaries

/-- **Lemma 8** (`MSV2.tex:289-291`): uniformity strict-inequality lemma: if `i ≤ j`, `i + j ≤ n`,
`1 ≤ i`, `3 ≤ q`, and `f ∈ U_{[i, j]}(n, q)` is not uniform, then
`|f| > 2^i (q - 1)^i q^{n - i - j}`. -/
theorem lemma_o_ravnomernosti_1 {n q i j : ℕ} (hij : i ≤ j) (hn : i + j ≤ n)
    (hi : 1 ≤ i) (hq : 3 ≤ q) {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j) (hnu : ¬ IsUniform f) :
    2 ^ i * (q - 1) ^ i * q ^ (n - i - j) < (Function.support f).ncard := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact uniform_strict_gt_of_ih hij hn hi hq hf hnu fun g hg hgne ↦
    (theorem_1_1 (by omega) (by omega) hq hg hgne).1

/-- **Lemma 9** (`MSV2.tex:304-306`): inductive-step strict-inequality lemma: if `i ≤ j`,
`i + j ≤ n + 1`, `1 ≤ i`, `3 ≤ q`, `f ∈ U_{[i, j]}(n + 1, q)` satisfies
`f_0^r = ⋯ = f_{q-2}^r ≠ f_{q-1}^r` and `|f_0^r| > 2^{i-1} (q - 1)^{i-1} q^{n + 1 - i - j}`, then
`|f| > 2^i (q - 1)^i q^{n + 1 - i - j}`. -/
theorem lemma_o_tom_cto_mozno_induction_delat_1 {n q i j : ℕ} (hij : i ≤ j)
    (hn : i + j ≤ n + 1) (hi : 1 ≤ i) (hq : 3 ≤ q)
    {f : (Fin (n + 1) → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspaceSum (n + 1) q i j)
    (r : Fin (n + 1))
    (hconst : ∀ k : Fin q, k.1 ≤ q - 2 →
      SimpleGraph.uniformHammingSlice f r k =
        SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)
    (hne_last : SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩ ≠
      SimpleGraph.uniformHammingSlice f r ⟨q - 1, by omega⟩)
    (hgt : 2 ^ (i - 1) * (q - 1) ^ (i - 1) * q ^ (n + 1 - i - j) <
      (Function.support (SimpleGraph.uniformHammingSlice f r ⟨0, by omega⟩)).ncard) :
    2 ^ i * (q - 1) ^ i * q ^ (n + 1 - i - j) < (Function.support f).ncard :=
  equal_slices_strict_gt_of_ih hij hn hi hq hf r hconst hne_last hgt fun g hg hgne ↦
    (theorem_1_1 (by omega) (by omega) hq hg hgne).1

/-- **Corollary 2** (`MSV2.tex:353-355`): single-eigenspace specialization: for `i ≤ ⌊n / 2⌋`,
`3 ≤ q`, and any nonzero `f ∈ U_i(n, q)`, the support cardinality satisfies
`|f| ≥ 2^i (q - 1)^i q^{n - 2i}`, with equality if and only if `f_σ ∈ F₁(n, q, i, i)` for some
coordinate permutation `σ`. -/
theorem corollary_1_1 {n q i : ℕ} (hi : i ≤ n / 2) (hq : 3 ≤ q) {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ SimpleGraph.uniformHammingEigenspace n q i) (hne : f ≠ 0) :
    2 ^ i * (q - 1) ^ i * q ^ (n - 2 * i) ≤ (Function.support f).ncard ∧
      ((Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n - 2 * i) ↔
        ∃ σ : Equiv.Perm (Fin n), SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 n q i i) := by
  have hf_sum : f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i i := by
    rwa [SimpleGraph.uniformHammingEigenspaceSum_self]
  have h := theorem_1_1 le_rfl (by omega : i + i ≤ n) hq hf_sum hne
  rwa [show n - i - i = n - 2 * i by omega] at h

end Corollaries

end Papers.arxiv_1807_09139
