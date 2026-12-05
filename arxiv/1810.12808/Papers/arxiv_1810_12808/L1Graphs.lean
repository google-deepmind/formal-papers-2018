module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_12808.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import CslibFrontier.Probability.JohnsonLindenstrauss
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_1810_12808.HammingProtocol
import Papers.arxiv_1810_12808.SparseCode
import Papers.arxiv_1810_12808.SwapTest

/-!
# `ℓ₁`-Graphs, Chepoi's Characterization, and Protocol 2 (Theorem 2)

Formalization of Section 3 of João F. Doriguello and Ashley Montanaro, *Quantum sketching
protocols for Hamming distance and beyond* (`arXiv:1810.12808`), covering:

- Chepoi / Assouad–Deza scale-embedding characterization (`main.tex:309-311`): a finite graph `G`
  is an `ℓ₁`-graph if and only if it admits a scale-`k` embedding into a hypercube `Q_m`.
- Protocol 2 (`main.tex:377-394`) and Theorem 2 (`\label{thm:l1graph}`, `main.tex:103-106`):
  a quantum SMP protocol for `DIS_ε[G]` communicating
  `O((log diam(G)) (log log diam(G)) (log log |V|) / ε⁵)` qubits for `ε = Ω(1 / log diam(G))`.

## Main definitions

- `cutSemimetric`: elementary cut semimetric `δ_S(u, v) ∈ {0, 1}` associated with `S : Finset V`.
- `realHammingVec`: real unit vector `(1 / √N) ∑_{i=1}^N e_{(i, x_i)}` in
  `EuclideanSpace ℝ (Fin N × Bool)` used as input to the Johnson–Lindenstrauss map in Protocol 2.

## Main results

- `isL1Graph_iff_exists_scaleEmbedding_hypercube` (Theorem, `main.tex:309-311`):
  for every finite graph `G`, `IsL1Graph G ↔ ∃ k m, ScaleEmbedding G (hypercubeGraph m) k`.
- `l1GraphThreshold_smp`: threshold subroutine of Protocol 2 combining sparse `𝔽₂` codes
  (Lemma 2), Johnson–Lindenstrauss dimensionality reduction (Lemmas 3–4), and perturbed swap tests
  (Lemma 1).
- `thm_l1graph` (Theorem 2): quantum SMP protocol for `GraphDistApprox G ε`
  communicating `O((log diam(G)) (log log diam(G)) (log log |V|) / ε⁵)` qubits.
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Quantum Cslib.Probability.PMF Finset Matrix

/-! ### Chepoi / Assouad–Deza theorem (`main.tex:309-311`) -/

/-- Cut semimetric `δ_S(u, v)` equal to `1` if `S` separates `u` and `v`, and `0` otherwise. -/
def cutSemimetric {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) : ℝ :=
  if (u ∈ S) ≠ (v ∈ S) then 1 else 0

/-- Any 1-dimensional `ℓ₁` semimetric `|g u - g v|` on a finite set `V` is a nonnegative linear
combination of cut semimetrics. -/
private theorem exists_cut_weights_of_real_fn {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (s : Finset ℝ), s.card = k → ∀ (g : V → ℝ), (∀ v, g v ∈ s) →
      ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
        ∀ u v : V, |g u - g v| = ∑ S : Finset V, w S * cutSemimetric S u v := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs g hg
    by_cases hk : k ≤ 1
    · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun u v ↦ ?_⟩
      have heq : g u = g v := by
        have hsub : s.card ≤ 1 := hs.le.trans hk
        exact Finset.card_le_one.mp hsub (g u) (hg u) (g v) (hg v)
      simp [heq]
    · have hge2 : 2 ≤ s.card := by omega
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      let m : ℝ := s.min' hne
      have hm_mem : m ∈ s := Finset.min'_mem s hne
      let s' : Finset ℝ := s.erase m
      have hs'_card : s'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hs]
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      let m₂ : ℝ := s'.min' hs'_ne
      have hm₂_mem : m₂ ∈ s' := Finset.min'_mem s' hs'_ne
      have hm₂_in_s : m₂ ∈ s := Finset.mem_of_mem_erase hm₂_mem
      have hm₂_ne_m : m₂ ≠ m := (Finset.mem_erase.mp hm₂_mem).1
      have hm_lt_m₂ : m < m₂ := lt_of_le_of_ne (Finset.min'_le s m₂ hm₂_in_s) hm₂_ne_m.symm
      let g' : V → ℝ := fun v ↦ max (g v) m₂
      have hg' : ∀ v, g' v ∈ s' := by
        intro v
        by_cases hvm : g v = m
        · have : g' v = m₂ := max_eq_right (hvm ▸ hm_lt_m₂.le)
          rw [this]; exact hm₂_mem
        · have hvs' : g v ∈ s' := Finset.mem_erase.mpr ⟨hvm, hg v⟩
          have hge : m₂ ≤ g v := Finset.min'_le s' (g v) hvs'
          have : g' v = g v := max_eq_left hge
          rw [this]; exact hvs'
      obtain ⟨w', hw'_nn, hw'_eq⟩ := ih (k - 1) (by omega) s' hs'_card g' hg'
      let S₀ : Finset V := Finset.univ.filter fun v ↦ g v = m
      let w : Finset V → ℝ := Function.update w' S₀ (w' S₀ + (m₂ - m))
      refine ⟨w, ?_, ?_⟩
      · intro S
        by_cases hS : S = S₀
        · subst hS
          simp only [w, Function.update_self]
          linarith [hw'_nn S₀]
        · simp only [w, Function.update_of_ne hS]
          exact hw'_nn S
      · intro u v
        have hstep : |g u - g v| = (m₂ - m) * cutSemimetric S₀ u v + |g' u - g' v| := by
          have hge_m (x : V) : m ≤ g x := Finset.min'_le s (g x) (hg x)
          have hge_m₂ (x : V) (hx : g x ≠ m) : m₂ ≤ g x :=
            Finset.min'_le s' (g x) (Finset.mem_erase.mpr ⟨hx, hg x⟩)
          by_cases hu : g u = m <;> by_cases hv : g v = m
          · have hgu : g' u = m₂ := max_eq_right (hu ▸ hm_lt_m₂.le)
            have hgv : g' v = m₂ := max_eq_right (hv ▸ hm_lt_m₂.le)
            simp [S₀, cutSemimetric, hu, hv, hgu, hgv]
          · have hgu : g' u = m₂ := max_eq_right (hu ▸ hm_lt_m₂.le)
            have hgv : g' v = g v := max_eq_left (hge_m₂ v hv)
            have hv2 : m₂ ≤ g v := hge_m₂ v hv
            have hcut : cutSemimetric S₀ u v = 1 := by simp [S₀, cutSemimetric, hu, hv]
            rw [hcut, mul_one, hu, hgu, hgv, abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]
            ring
          · have hgu : g' u = g u := max_eq_left (hge_m₂ u hu)
            have hgv : g' v = m₂ := max_eq_right (hv ▸ hm_lt_m₂.le)
            have hu2 : m₂ ≤ g u := hge_m₂ u hu
            have hcut : cutSemimetric S₀ u v = 1 := by simp [S₀, cutSemimetric, hu, hv]
            rw [hcut, mul_one, hv, hgu, hgv, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
            ring
          · have hgu : g' u = g u := max_eq_left (hge_m₂ u hu)
            have hgv : g' v = g v := max_eq_left (hge_m₂ v hv)
            have hcut : cutSemimetric S₀ u v = 0 := by simp [S₀, cutSemimetric, hu, hv]
            rw [hcut, mul_zero, zero_add, hgu, hgv]
        rw [hstep, hw'_eq u v]
        have hsum : (∑ S : Finset V, w S * cutSemimetric S u v) =
            (∑ S : Finset V, w' S * cutSemimetric S u v) +
              (m₂ - m) * cutSemimetric S₀ u v := by
          have hsub : ∀ S : Finset V, w S * cutSemimetric S u v =
              w' S * cutSemimetric S u v +
                (if S = S₀ then (m₂ - m) * cutSemimetric S₀ u v else 0) := by
            intro S
            by_cases hS : S = S₀
            · subst hS
              simp only [w, Function.update_self, ite_true]
              ring
            · simp only [w, Function.update_of_ne hS, hS, ite_false, add_zero]
          simp_rw [hsub]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ S₀]
          simp
        linarith

/-- Any finite `ℓ₁`-graph admits a nonnegative rational cut-cone representation of its distance
metric (Carathéodory minimal support + rational normal equations). -/
private theorem exists_rat_cut_weights {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hL1 : IsL1Graph G) :
    ∃ (T : Finset (Finset V)) (q : T → ℚ), (∀ S, 0 ≤ q S) ∧
      ∀ u v : V, (G.dist u v : ℚ) =
        ∑ S : T, q S * (if (u ∈ S.1) ≠ (v ∈ S.1) then (1 : ℚ) else 0) := by
  let _ := Fintype.ofFinite V
  obtain ⟨m, f, hf⟩ := isL1Graph_iff.mp hL1
  -- Step 1: Decompose each real coordinate into nonnegative cut weights and sum over `Fin m`.
  have hcoord : ∀ i : Fin m, ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      ∀ u v : V, |f u i - f v i| = ∑ S : Finset V, w S * cutSemimetric S u v := by
    intro i
    exact exists_cut_weights_of_real_fn (Finset.univ.image (fun v ↦ f v i)).card
      (Finset.univ.image (fun v ↦ f v i)) rfl (fun v ↦ f v i)
      (fun v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v))
  choose wCoord hwCoord_nn hwCoord_eq using hcoord
  let wInit : Finset V → ℝ := fun S ↦ ∑ i : Fin m, wCoord i S
  have hwInit_nn : ∀ S, 0 ≤ wInit S :=
    fun S ↦ Finset.sum_nonneg fun i _ ↦ hwCoord_nn i S
  have hwInit_eq : ∀ u v : V, (G.dist u v : ℝ) = ∑ S : Finset V, wInit S * cutSemimetric S u v := by
    intro u v
    rw [hf u v]
    simp_rw [hwCoord_eq _ u v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
  -- Step 2: Choose a nonnegative cut-weight vector `w` of minimal support cardinality.
  let HasRep (k : ℕ) : Prop :=
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (Finset.univ.filter fun S ↦ w S ≠ 0).card = k ∧
      ∀ u v : V, (G.dist u v : ℝ) = ∑ S : Finset V, w S * cutSemimetric S u v
  have hex : ∃ k, HasRep k :=
    ⟨(Finset.univ.filter fun S ↦ wInit S ≠ 0).card, wInit, hwInit_nn, rfl, hwInit_eq⟩
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨w, hw_nn, hw_card, hw_eq⟩ := Nat.find_spec hex
  let T : Finset (Finset V) := Finset.univ.filter fun S ↦ w S ≠ 0
  have hT_pos : ∀ S : T, 0 < w S.1 := fun S ↦
    lt_of_le_of_ne (hw_nn S.1) ((Finset.mem_filter.mp S.2).2).symm
  -- Step 3: On the minimal support `T`, the cut-incidence matrix `A_R` has trivial kernel.
  let A_Q : Matrix (V × V) T ℚ :=
    fun p S ↦ if (p.1 ∈ S.1) ≠ (p.2 ∈ S.1) then 1 else 0
  let A_R : Matrix (V × V) T ℝ := A_Q.map (Rat.cast : ℚ → ℝ)
  have hA_R_apply (p : V × V) (S : T) : A_R p S = cutSemimetric S.1 p.1 p.2 := by
    change ((A_Q p S : ℚ) : ℝ) = cutSemimetric S.1 p.1 p.2
    dsimp only [A_Q, cutSemimetric]
    split_ifs <;> simp
  have hker : ∀ c : T → ℝ, A_R *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hc_ne
    have hex_ne : ∃ S : T, c S ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    obtain ⟨S₀, hS₀⟩ := hex_ne
    -- Replace `c` by `-c` if needed so at least one entry is strictly positive.
    have hex_pos : ∃ d : T → ℝ, A_R *ᵥ d = 0 ∧ ∃ S : T, 0 < d S := by
      rcases lt_or_gt_of_ne hS₀ with hlt | hgt
      · refine ⟨-c, by rw [Matrix.mulVec_neg, hc, neg_zero], S₀, by simp [hlt]⟩
      · exact ⟨c, hc, S₀, hgt⟩
    obtain ⟨d, hd0, S₁, hS₁⟩ := hex_pos
    let posT : Finset T := Finset.univ.filter fun S : T ↦ 0 < d S
    have hposT_ne : posT.Nonempty := ⟨S₁, by simp [posT, hS₁]⟩
    obtain ⟨SStar, hSStar_mem, hSStar_min⟩ :=
      Finset.exists_min_image posT (fun S : T ↦ w S.1 / d S) hposT_ne
    have hdStar_pos : 0 < d SStar := (Finset.mem_filter.mp hSStar_mem).2
    let t : ℝ := w SStar.1 / d SStar
    have ht_pos : 0 < t := div_pos (hT_pos SStar) hdStar_pos
    let w' : Finset V → ℝ := fun S ↦ if h : S ∈ T then w S - t * d ⟨S, h⟩ else 0
    have hw'_nn : ∀ S, 0 ≤ w' S := by
      intro S
      dsimp only [w']
      split_ifs with hST
      · by_cases hdS : 0 < d ⟨S, hST⟩
        · have hmem : (⟨S, hST⟩ : T) ∈ posT := by simp [posT, hdS]
          have hle : t ≤ w S / d ⟨S, hST⟩ := hSStar_min ⟨S, hST⟩ hmem
          have hmul : t * d ⟨S, hST⟩ ≤ w S := (le_div_iff₀ hdS).mp hle
          linarith
        · push Not at hdS
          have hneg : t * d ⟨S, hST⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdS
          linarith [hw_nn S]
      · exact le_rfl
    have hw'_zero_star : w' SStar.1 = 0 := by
      dsimp only [w', t]
      simp only [SStar.2, dite_true]
      field_simp [hdStar_pos.ne']
      ring
    have hw'_sub : (Finset.univ.filter fun S ↦ w' S ≠ 0) ⊂ T := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro S hS
        have hne : w' S ≠ 0 := (Finset.mem_filter.mp hS).2
        by_contra hnot
        have : w' S = 0 := by simp [w', hnot]
        exact hne this
      · intro heq
        have hmem : SStar.1 ∈ Finset.univ.filter fun S ↦ w' S ≠ 0 := by rw [heq]; exact SStar.2
        exact (Finset.mem_filter.mp hmem).2 hw'_zero_star
    have hw'_card_lt : (Finset.univ.filter fun S ↦ w' S ≠ 0).card < k₀ := by
      have hlt := Finset.card_lt_card hw'_sub
      simpa only [T, hw_card] using hlt
    have hw'_eq : ∀ u v : V, (G.dist u v : ℝ) = ∑ S : Finset V, w' S * cutSemimetric S u v := by
      intro u v
      have hsum_w : (∑ S : Finset V, w S * cutSemimetric S u v) =
          ∑ S : T, w S.1 * cutSemimetric S.1 u v := by
        rw [Finset.sum_coe_sort T (fun S ↦ w S * cutSemimetric S u v)]
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun S _ hS ↦ ?_
        have hw0 : w S = 0 := by
          by_contra hne
          exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
        simp [hw0]
      have hsum_w' : (∑ S : Finset V, w' S * cutSemimetric S u v) =
          ∑ S : T, (w S.1 - t * d S) * cutSemimetric S.1 u v := by
        have hsub' : (∑ S : Finset V, w' S * cutSemimetric S u v) =
            ∑ S ∈ T, w' S * cutSemimetric S u v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun S _ hS ↦ ?_
          simp [w', hS]
        rw [hsub', ← Finset.sum_coe_sort T (fun S ↦ w' S * cutSemimetric S u v)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [w', S.2]
      have hd_uv : (∑ S : T, d S * cutSemimetric S.1 u v) = 0 := by
        have h := congrFun hd0 (u, v)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hA_R_apply] at h
        simpa only [mul_comm] using h
      rw [hw_eq u v, hsum_w, hsum_w']
      have hexp : (∑ S : T, (w S.1 - t * d S) * cutSemimetric S.1 u v) =
          (∑ S : T, w S.1 * cutSemimetric S.1 u v) -
            t * (∑ S : T, d S * cutSemimetric S.1 u v) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hexp, hd_uv, mul_zero, sub_zero]
    exact Nat.find_min hex hw'_card_lt ⟨w', hw'_nn, rfl, hw'_eq⟩
  -- Step 4: Normal matrix `M_Q = A_Qᵀ * A_Q` is invertible over `ℚ`; solve `M_Q * q = A_Qᵀ * b_Q`.
  let M_Q : Matrix T T ℚ := A_Qᵀ * A_Q
  let b_Q : (V × V) → ℚ := fun p ↦ (G.dist p.1 p.2 : ℚ)
  let M_R : Matrix T T ℝ := M_Q.map (Rat.cast : ℚ → ℝ)
  have hM_R_eq : M_R = A_Rᵀ * A_R := by
    ext i j
    simp only [M_R, M_Q, A_R, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Rat.cast_sum, Rat.cast_mul]
  have hker_M : ∀ c : T → ℝ, M_R *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hdot : dotProduct c (M_R *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
    rw [hM_R_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] at hdot
    have hAc : A_R *ᵥ c = 0 := by
      ext p
      have hsq : ∑ q : V × V, (A_R *ᵥ c) q ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hdot
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sq_nonneg _)).mp hsq
        p (Finset.mem_univ p)
      exact sq_eq_zero_iff.mp hp0
    exact hker c hAc
  have hdet_R : M_R.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc_ne (hker_M c hc0)
  have hdet_Q : M_Q.det ≠ 0 := by
    intro h0
    have hmap : ((Rat.castHom ℝ) M_Q.det) = M_R.det := RingHom.map_det (Rat.castHom ℝ) M_Q
    rw [h0, map_zero] at hmap
    exact hdet_R hmap.symm
  let q : T → ℚ := M_Q⁻¹ *ᵥ (A_Qᵀ *ᵥ b_Q)
  have hMq : M_Q *ᵥ q = A_Qᵀ *ᵥ b_Q := by
    dsimp only [q]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_Q (isUnit_iff_ne_zero.mpr hdet_Q),
      Matrix.one_mulVec]
  -- Step 5: Show `(q S : ℝ) = w S.1` for all `S : T` by uniqueness of the normal solution.
  have hq_eq_w : ∀ S : T, (q S : ℝ) = w S.1 := by
    let qR : T → ℝ := fun S ↦ (q S : ℝ)
    let wT : T → ℝ := fun S ↦ w S.1
    have hAw : A_R *ᵥ wT = fun p ↦ (b_Q p : ℝ) := by
      ext ⟨u, v⟩
      simp only [Matrix.mulVec, dotProduct, hA_R_apply, wT, b_Q, Rat.cast_natCast]
      rw [hw_eq u v]
      have hsub : (∑ S : Finset V, w S * cutSemimetric S u v) =
          ∑ S ∈ T, w S * cutSemimetric S u v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun S _ hS ↦ ?_
        have hw0 : w S = 0 := by
          by_contra hne
          exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
        simp [hw0]
      rw [hsub, ← Finset.sum_coe_sort T (fun S ↦ w S * cutSemimetric S u v)]
      refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
    have hMqR : M_R *ᵥ qR = A_Rᵀ *ᵥ (fun p ↦ (b_Q p : ℝ)) := by
      ext i
      have hi := congrArg (Rat.cast : ℚ → ℝ) (congrFun hMq i)
      simpa only [M_R, A_R, qR, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul] using hi
    have hMwT : M_R *ᵥ wT = A_Rᵀ *ᵥ (fun p ↦ (b_Q p : ℝ)) := by
      rw [hM_R_eq, ← Matrix.mulVec_mulVec, hAw]
    have hdiff : M_R *ᵥ (qR - wT) = 0 := by
      rw [Matrix.mulVec_sub, hMqR, hMwT, sub_self]
    have heq := sub_eq_zero.mp (hker_M (qR - wT) hdiff)
    intro S
    exact congrFun heq S
  refine ⟨T, q, ?_, ?_⟩
  · intro S
    have hnn : (0 : ℝ) ≤ (q S : ℝ) := by rw [hq_eq_w S]; exact hw_nn S.1
    exact_mod_cast hnn
  · intro u v
    have hreal : ((G.dist u v : ℚ) : ℝ) =
        ((∑ S : T, q S * (if (u ∈ S.1) ≠ (v ∈ S.1) then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      rw [Rat.cast_natCast, hw_eq u v, Rat.cast_sum]
      have hsub : (∑ S : Finset V, w S * cutSemimetric S u v) =
          ∑ S : T, w S.1 * cutSemimetric S.1 u v := by
        rw [Finset.sum_coe_sort T (fun S ↦ w S * cutSemimetric S u v)]
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun S _ hS ↦ ?_
        have hw0 : w S = 0 := by
          by_contra hne
          exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
        simp [hw0]
      rw [hsub]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Rat.cast_mul, hq_eq_w S]
      simp only [cutSemimetric]
      split_ifs <;> simp
    exact Rat.cast_injective hreal

/-- **Chepoi / Assouad–Deza Theorem (`main.tex:309-311`)**: A finite graph `G` is an `ℓ₁`-graph
if and only if it admits a scale-`k` embedding (`k ≥ 1`) into some hypercube graph `Q_m`. -/
theorem isL1Graph_iff_exists_scaleEmbedding_hypercube {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    IsL1Graph G ↔ ∃ (k m : ℕ), ScaleEmbedding G (SimpleGraph.hypercubeGraph m) k := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro hL1
    obtain ⟨T, q, hq_nn, hq_eq⟩ := exists_rat_cut_weights hL1
    let k : ℕ := ∏ S : T, (q S).den
    have hk_pos : 0 < k := Finset.prod_pos fun S _ ↦ (q S).pos
    let mS : T → ℕ := fun S ↦ (q S).num.toNat * (k / (q S).den)
    have hmS_eq (S : T) : (mS S : ℚ) = (k : ℚ) * q S := by
      have hdvd : (q S).den ∣ k := Finset.dvd_prod_of_mem _ (Finset.mem_univ S)
      have hnum_nn : 0 ≤ (q S).num := Rat.num_nonneg.mpr (hq_nn S)
      have hden_ne : ((q S).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q S).pos.ne'
      have hq_rat : q S = ((q S).num : ℚ) / ((q S).den : ℚ) := (Rat.num_div_den (q S)).symm
      have hk_split : (k : ℚ) = ((k / (q S).den : ℕ) : ℚ) * ((q S).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      dsimp only [mS]
      rw [Nat.cast_mul]
      have htoNat : (((q S).num.toNat : ℕ) : ℚ) = ((q S).num : ℚ) := by
        have : ((q S).num.toNat : ℤ) = (q S).num := Int.toNat_of_nonneg hnum_nn
        exact_mod_cast this
      rw [htoNat]
      conv_rhs => rw [hq_rat, hk_split]
      field_simp [hden_ne]
    let M : ℕ := ∑ S : T, mS S
    have hcard : Fintype.card (Σ S : T, Fin (mS S)) = M := by
      simp [M]
    let e : (Σ S : T, Fin (mS S)) ≃ Fin M := Fintype.equivFinOfCardEq hcard
    let σ : V → (Fin M → Bool) := fun v i ↦ decide (v ∈ (e.symm i).1.1)
    refine ⟨k, M, scaleEmbedding_iff.mpr ⟨hk_pos, σ, fun u v ↦ ?_⟩⟩
    rw [SimpleGraph.dist_hypercubeGraph]
    have hham : hammingDist (σ u) (σ v) =
        ∑ S : T, if (u ∈ S.1) ≠ (v ∈ S.1) then mS S else 0 := by
      unfold hammingDist
      have hbij : (Finset.univ.filter fun i : Fin M ↦ σ u i ≠ σ v i).card =
          (Finset.univ.filter fun p : (Σ S : T, Fin (mS S)) ↦
            (u ∈ p.1.1) ≠ (v ∈ p.1.1)).card := by
        refine Finset.card_nbij (fun i ↦ e.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hi ⊢
          by_cases hu : u ∈ (e.symm i).1.1 <;> by_cases hv : v ∈ (e.symm i).1.1 <;> simp_all
        · intro _ _ _ _ h; exact e.symm.injective h
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨e p, ?_, e.symm_apply_apply p⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, σ,
            e.symm_apply_apply]
          by_cases hu : u ∈ p.1.1 <;> by_cases hv : v ∈ p.1.1 <;> simp_all
      rw [hbij]
      have hsig : (Finset.univ.filter fun p : (Σ S : T, Fin (mS S)) ↦
          (u ∈ p.1.1) ≠ (v ∈ p.1.1)) =
          Finset.univ.sigma (fun S : T ↦
            Finset.univ.filter fun _ : Fin (mS S) ↦ (u ∈ S.1) ≠ (v ∈ S.1)) := by
        ext ⟨S, j⟩
        by_cases hu : u ∈ S.1 <;> by_cases hv : v ∈ S.1 <;> simp [hu, hv]
      rw [hsig, Finset.card_sigma]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hsep : (u ∈ S.1) ≠ (v ∈ S.1)
      · simp [hsep]
      · simp [hsep]
    have hrat : ((hammingDist (σ u) (σ v) : ℕ) : ℚ) = ((k * G.dist u v : ℕ) : ℚ) := by
      rw [hham, Nat.cast_sum, Nat.cast_mul, hq_eq u v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← mul_assoc, ← hmS_eq S]
      split_ifs <;> simp
    exact_mod_cast hrat
  · rintro ⟨k, m, hEmb⟩
    obtain ⟨hk_pos, σ, hσ⟩ := scaleEmbedding_iff.mp hEmb
    refine isL1Graph_iff.mpr ⟨m, fun v i ↦ (if σ v i then (1 : ℝ) else 0) / (k : ℝ), fun u v ↦ ?_⟩
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hsum : (∑ i : Fin m,
        |(if σ u i then (1 : ℝ) else 0) / (k : ℝ) -
          (if σ v i then (1 : ℝ) else 0) / (k : ℝ)|) =
        (hammingDist (σ u) (σ v) : ℝ) / (k : ℝ) := by
      have hterm : ∀ i : Fin m,
          |(if σ u i then (1 : ℝ) else 0) / (k : ℝ) -
            (if σ v i then (1 : ℝ) else 0) / (k : ℝ)| =
          (if σ u i ≠ σ v i then (1 : ℝ) else 0) / (k : ℝ) := by
        intro i
        cases σ u i <;> cases σ v i <;>
          simp [abs_of_pos hkR, zero_div]
      simp_rw [hterm]
      rw [← Finset.sum_div, hammingDist, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : σ u i ≠ σ v i <;> simp [h]
    rw [hsum]
    have hdist : hammingDist (σ u) (σ v) = k * G.dist u v := by
      rw [← SimpleGraph.dist_hypercubeGraph]; exact hσ u v
    rw [hdist, Nat.cast_mul]
    field_simp [hkR.ne']

/-! ### Graph diameter bound `diam(G) < |V|` for finite connected graphs -/

/-- For any finite connected graph `G` on `V`, `G.diam + 1 ≤ Fintype.card V` (since a shortest
path realizing `G.diam` visits `G.diam + 1` distinct vertices). -/
theorem diam_add_one_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.diam + 1 ≤ Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hpath, hlen⟩ := hconn.exists_path_of_dist u v
  have hnodup : p.support.Nodup := hpath.support_nodup
  have hle : p.support.length ≤ Fintype.card V := hnodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hlen, huv] at hle
  exact hle

/-! ### Real Hamming state and Protocol 2 threshold subroutine -/

/-- Real Euclidean vector `(1 / √N) ∑_{i=1}^N e_{(i, x_i)}` in `EuclideanSpace ℝ (Fin N × Bool)`
whose complexification is `hammingState x`. -/
noncomputable def realHammingVec {N : ℕ} (x : Fin N → Bool) :
    EuclideanSpace ℝ (Fin N × Bool) :=
  (Real.sqrt N)⁻¹ • ∑ i : Fin N, EuclideanSpace.single (i, x i) (1 : ℝ)

/-- Coordinate value of `realHammingVec x`. -/
theorem realHammingVec_apply {N : ℕ} (x : Fin N → Bool) (i : Fin N) (b : Bool) :
    (realHammingVec x).ofLp (i, b) = if b = x i then (Real.sqrt N)⁻¹ else 0 := by
  simp only [realHammingVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp only [true_and, mul_ite, mul_one, mul_zero]

/-- Inner product of two real Hamming vectors: `⟨h_y | h_x⟩ = 1 - d(x, y) / N`. -/
theorem inner_realHammingVec {N : ℕ} (hN : 0 < N) (x y : Fin N → Bool) :
    inner ℝ (realHammingVec y) (realHammingVec x) = 1 - (hammingDist x y : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Fintype.sum_prod_type, realHammingVec_apply]
  have hpair (i : Fin N) :
      (∑ b : Bool, (if b = x i then (Real.sqrt N)⁻¹ else 0) *
        (if b = y i then (Real.sqrt N)⁻¹ else 0)) =
      if x i = y i then (N : ℝ)⁻¹ else 0 := by
    by_cases hxy : x i = y i
    · rw [hxy]; cases y i <;> simp [hsq]
    · cases hx : x i <;> cases hy : y i <;> simp_all
  simp_rw [hpair]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ x i = y i).card + hammingDist x y = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i ↦ x i = y i)
    simpa [hammingDist, Finset.card_univ] using this
  have hsum : (∑ i : Fin N, if x i = y i then (N : ℝ)⁻¹ else 0) =
      ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℝ) * (N : ℝ)⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hsum]
  have hcardR : ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℝ) =
      (N : ℝ) - (hammingDist x y : ℝ) := by
    have : ((Finset.univ.filter fun i : Fin N ↦ x i = y i).card : ℝ) + (hammingDist x y : ℝ) =
        (N : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcardR]
  field_simp [hNpos.ne']

/-- For `N > 0`, `realHammingVec x` is a unit vector. -/
theorem norm_realHammingVec {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    ‖realHammingVec x‖ = 1 := by
  have hsq : ‖realHammingVec x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_realHammingVec hN x x, hammingDist_self,
      Nat.cast_zero, zero_div, sub_zero]
  nlinarith [norm_nonneg (realHammingVec x)]

/-- **Protocol 2 threshold subroutine (`main.tex:377-386`)**: given a finite graph `G` with a
scale-`k_emb` embedding into `Q_m`, threshold `d ≥ 1`, accuracy `0 < ε ≤ 1`, and failure
probability `δ > 0`, applies Lemma 2 on the `|V|²` pairwise XOR differences, applies the
Johnson–Lindenstrauss map (Lemmas 3–4) to the `|V|` real Hamming vectors with target dimension
`r = max 1 ⌈24 / (ε / 640)² * log(|V| + 1)⌉₊`, and runs `k = max 1 ⌈32 * log(2 / δ) / (ε / 640)⁴⌉₊`
swap tests to distinguish `d_G(u, v) ≤ d` from `d_G(u, v) ≥ (1 + ε) * d` using `2 * k * ⌈log₂ r⌉`
qubits. -/
theorem l1GraphThreshold_smp {V : Type*} [Fintype V]
    {G : SimpleGraph V} {kEmb m : ℕ} (hEmb : ScaleEmbedding G (SimpleGraph.hypercubeGraph m) kEmb)
    {d ε δ : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    let r : ℕ := max 1 (Nat.ceil (24 / ((ε / 640) ^ 2) * Real.log ((Fintype.card V : ℝ) + 1)))
    let k : ℕ := max 1 (Nat.ceil (32 * Real.log (2 / δ) / ((ε / 640) ^ 4)))
    let q : ℕ := Nat.clog 2 r
    ∃ P : QuantumSMPProtocol V V Bool,
      P.totalQubits = 2 * k * q ∧
      P.Solves (fun u v b ↦
        ((G.dist u v : ℝ) ≤ d → b = true) ∧
        ((1 + ε) * d ≤ (G.dist u v : ℝ) → b = false)) δ := by
  classical
  intro r k q
  obtain ⟨hkEmb_pos, σ, hσ⟩ := scaleEmbedding_iff.mp hEmb
  have hkd_ge1 : 1 ≤ (kEmb : ℝ) * d := by
    have hk1 : (1 : ℝ) ≤ (kEmb : ℝ) := by exact_mod_cast hkEmb_pos
    nlinarith
  -- Step 1: Pick a fixed sparse matrix `A : Fin N → Fin m → Bool` via Lemma 2 on pairwise XORs.
  let Z : Finset (Fin m → Bool) :=
    Finset.univ.image fun p : V × V ↦ bitXor (σ p.1) (σ p.2)
  let N : ℕ := max 1 (Nat.ceil ((Real.log (2 * (Z.card : ℝ) + 1) + 1) / (2 * (ε / 64) ^ 2)))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN_cond : 2 * (Z.card : ℝ) * Real.exp (-2 * (N : ℝ) * (ε / 64) ^ 2) < 1 := by
    have hge : (Real.log (2 * (Z.card : ℝ) + 1) + 1) / (2 * (ε / 64) ^ 2) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hmul : Real.log (2 * (Z.card : ℝ) + 1) + 1 ≤ 2 * (N : ℝ) * (ε / 64) ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ε / 64) ^ 2)).mp hge
      linarith
    have hZ_lt : 2 * (Z.card : ℝ) < 2 * (Z.card : ℝ) + 1 := by linarith
    have hexp_le : Real.exp (-2 * (N : ℝ) * (ε / 64) ^ 2) ≤
        (2 * (Z.card : ℝ) + 1)⁻¹ * Real.exp (-1) := by
      have h1 : Real.exp (-2 * (N : ℝ) * (ε / 64) ^ 2) ≤
          Real.exp (-(Real.log (2 * (Z.card : ℝ) + 1) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(Real.log (2 * (Z.card : ℝ) + 1) + 1)) =
          (2 * (Z.card : ℝ) + 1)⁻¹ * Real.exp (-1) := by
        rw [show -(Real.log (2 * (Z.card : ℝ) + 1) + 1) =
            -Real.log (2 * (Z.card : ℝ) + 1) + (-1) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      linarith
    have hprod1 : 2 * (Z.card : ℝ) * ((2 * (Z.card : ℝ) + 1)⁻¹ * Real.exp (-1)) ≤
        Real.exp (-1) := by
      have hratio : 2 * (Z.card : ℝ) * (2 * (Z.card : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_right hratio (Real.exp_pos (-1)).le
      linarith
    have hexp1_lt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hmulZ := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 * (Z.card : ℝ))
    linarith
  obtain ⟨A, hA⟩ :=
    exists_sparseF2Matrix_finset (d := (kEmb : ℝ) * d) (ε := ε) (η := ε / 64)
      hkd_ge1 (by linarith) Z hN_cond
  -- Step 2: Apply Johnson–Lindenstrauss to `{realHammingVec (A (σ v)) : v ∈ V} ∪ {0}`.
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let vec (v : V) : EuclideanSpace ℝ (Fin N × Bool) := realHammingVec (f2MulVec A (σ v))
  have hvec_unit (v : V) : ‖vec v‖ = 1 := norm_realHammingVec hN_pos _
  let pts : Fin (Fintype.card V + 1) → EuclideanSpace ℝ (Fin N × Bool) :=
    fun i ↦ if h : i.val < Fintype.card V then vec (eV.symm ⟨i.val, h⟩) else 0
  have hpts_v (v : V) : pts ⟨(eV v).val, by omega⟩ = vec v := by
    simp [pts, (eV v).isLt]
  have hpts_0 : pts ⟨Fintype.card V, by omega⟩ = 0 := by simp [pts]
  have hr_ge : 24 / ((ε / 640) ^ 2) * Real.log ((Fintype.card V + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
    pts (by linarith : (0 : ℝ) < ε / 640) (by linarith : ε / 640 ≤ 1) hr_ge
  have hf_norm (v : V) :
      1 - ε / 640 ≤ ‖f (vec v)‖ ^ 2 ∧ ‖f (vec v)‖ ^ 2 ≤ 1 + ε / 640 := by
    have h := hf ⟨(eV v).val, by omega⟩ ⟨Fintype.card V, by omega⟩
    rw [hpts_v, hpts_0, map_zero, sub_zero, sub_zero, hvec_unit v, one_pow, mul_one, mul_one] at h
    exact h
  let uNorm (v : V) : EuclideanSpace ℝ (Fin r) := ‖f (vec v)‖⁻¹ • f (vec v)
  have huNorm_unit (v : V) : ‖uNorm v‖ = 1 := by
    have hpos : 0 < ‖f (vec v)‖ := by nlinarith [(hf_norm v).1, norm_nonneg (f (vec v))]
    simp [uNorm, norm_smul, inv_mul_cancel₀ hpos.ne']
  -- Step 3: Embed `uNorm v` into `QubitReg q` and run `k` swap tests.
  have hcard_q : Fintype.card (Fin r) ≤ 2 ^ q := by
    rw [Fintype.card_fin]; exact Nat.le_pow_clog (by norm_num) r
  obtain ⟨emb⟩ := nonempty_embedding_qubitReg hcard_q
  let ψ (v : V) : EuclideanSpace ℂ (QubitReg q) := embedState emb (realToComplexState (uNorm v))
  have hψ (v : V) : ‖ψ v‖ = 1 := by
    rw [norm_embedState, norm_realToComplexState, huNorm_unit v]
  let midEta : ℝ := 1 - (sparseDelta1 ((kEmb : ℝ) * d) + sparseDelta2 ((kEmb : ℝ) * d) ε) / 2
  let P : QuantumSMPProtocol V V Bool :=
    (iteratedSwapTestSMP k q ψ hψ ψ hψ).map (fun outcomes ↦ decide (midEta ≤ etaHat outcomes))
  refine ⟨P, ?_, ?_⟩
  · simp only [P, QuantumSMPProtocol.totalQubits_map, totalQubits_iteratedSwapTestSMP]
  · rw [QuantumSMPProtocol.solves_iff]
    intro u v
    rw [QuantumSMPProtocol.failProb_eq]
    simp only [P, QuantumSMPProtocol.outputDist_map, outputDist_iteratedSwapTestSMP]
    -- Exact inner product before JL: `η = 1 - d(A σ u, A σ v) / N`.
    let η : ℝ := 1 - (hammingDist (f2MulVec A (σ u)) (f2MulVec A (σ v)) : ℝ) / (N : ℝ)
    have hη_eq : |inner ℝ (vec u) (vec v)| = η := by
      have h1 := inner_realHammingVec hN_pos (f2MulVec A (σ v)) (f2MulVec A (σ u))
      have hle : (hammingDist (f2MulVec A (σ v)) (f2MulVec A (σ u)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (hammingDist_le_card_fintype (x := f2MulVec A (σ v))
          (y := f2MulVec A (σ u))).trans_eq (Fintype.card_fin N)
      have hnn : 0 ≤ 1 - (hammingDist (f2MulVec A (σ v)) (f2MulVec A (σ u)) : ℝ) / (N : ℝ) := by
        rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hN_pos)]; exact hle
      rw [show vec u = realHammingVec (f2MulVec A (σ u)) from rfl,
        show vec v = realHammingVec (f2MulVec A (σ v)) from rfl,
        h1, abs_of_nonneg hnn, hammingDist_comm]
    -- Perturbed inner product after JL: `η' = |⟨ψ v | ψ u⟩|` satisfies `|η' - η| ≤ 4 * (ε / 640)`.
    have hinnerC : ‖inner ℂ (ψ v) (ψ u)‖ = |inner ℝ (uNorm u) (uNorm v)| := by
      rw [inner_embedState, inner_realToComplexState, Complex.norm_real, Real.norm_eq_abs,
        real_inner_comm]
    have hpert : |‖inner ℂ (ψ v) (ψ u)‖ - η| ≤ 4 * (ε / 640) := by
      rw [hinnerC, ← hη_eq]
      have hdiff := hf ⟨(eV u).val, by omega⟩ ⟨(eV v).val, by omega⟩
      rw [hpts_v, hpts_v] at hdiff
      exact (lemma4_jl_inner_product (by linarith) (by linarith) f (hvec_unit u) (hvec_unit v)
        (hf_norm u).1 (hf_norm u).2 (hf_norm v).1 (hf_norm v).2 hdiff.1 hdiff.2).2.2
    let pCoin : Set.Icc (0 : ℝ) 1 := ⟨(1 - ‖inner ℂ (ψ v) (ψ u)‖ ^ 2) / 2,
      swapTestProb_mem_unitInterval (ψ u) (ψ v) (hψ u) (hψ v)⟩
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin k ↦ coin pCoin)
    have hmap : ((μ.map (fun outcomes ↦ decide (midEta ≤ etaHat outcomes))).toOuterMeasure
        {b | ¬ (((G.dist u v : ℝ) ≤ d → b = true) ∧
          ((1 + ε) * d ≤ (G.dist u v : ℝ) → b = false))}).toReal =
        (μ.toOuterMeasure
          {outcomes | ¬ (((G.dist u v : ℝ) ≤ d → decide (midEta ≤ etaHat outcomes) = true) ∧
            ((1 + ε) * d ≤ (G.dist u v : ℝ) →
              decide (midEta ≤ etaHat outcomes) = false))}).toReal := by
      congr 1; exact PMF.toOuterMeasure_map_apply _ _ _
    rw [hmap]
    have hgap : ε / 16 ≤ sparseDelta2 ((kEmb : ℝ) * d) ε - sparseDelta1 ((kEmb : ℝ) * d) :=
      sparseDelta_gap_lower hkd_ge1 hε0 hε1
    have hsub : {outcomes : Fin k → Bool |
          ¬ (((G.dist u v : ℝ) ≤ d → decide (midEta ≤ etaHat outcomes) = true) ∧
            ((1 + ε) * d ≤ (G.dist u v : ℝ) → decide (midEta ≤ etaHat outcomes) = false))} ⊆
        {outcomes : Fin k → Bool | 5 * (ε / 640) ≤ |etaHat outcomes - η|} := by
      intro outcomes ho
      simp only [Set.mem_ofPred_eq] at ho ⊢
      by_contra hgood
      push Not at hgood
      apply ho
      have habs := abs_lt.mp hgood
      have hz_mem : bitXor (σ u) (σ v) ∈ Z :=
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
      have hAz := hA (bitXor (σ u) (σ v)) hz_mem
      have hwt_xor : hammingWeight (bitXor (σ u) (σ v)) = kEmb * G.dist u v := by
        rw [hammingWeight_bitXor, ← SimpleGraph.dist_hypercubeGraph, hσ u v]
      have hwt_A : hammingWeight (f2MulVec A (bitXor (σ u) (σ v))) =
          hammingDist (f2MulVec A (σ u)) (f2MulVec A (σ v)) :=
        (hammingDist_f2MulVec A (σ u) (σ v)).symm
      rw [hwt_xor, hwt_A, Nat.cast_mul] at hAz
      have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      refine ⟨fun hlow ↦ ?_, fun hhigh ↦ ?_⟩
      · have hlow' : (kEmb : ℝ) * (G.dist u v : ℝ) ≤ (kEmb : ℝ) * d :=
          mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg kEmb)
        have hlt := hAz.1 hlow'
        have hdiv : (hammingDist (f2MulVec A (σ u)) (f2MulVec A (σ v)) : ℝ) / (N : ℝ) <
            sparseDelta1 ((kEmb : ℝ) * d) + ε / 64 := by
          rw [div_lt_iff₀ hNposR]
          linarith
        have hge : midEta ≤ etaHat outcomes := by
          dsimp only [midEta, η] at hdiv habs ⊢
          linarith
        simp [hge]
      · have hhigh' : (1 + ε) * ((kEmb : ℝ) * d) ≤ (kEmb : ℝ) * (G.dist u v : ℝ) := by
          have := mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg kEmb)
          linarith
        have hgt := hAz.2 hhigh'
        have hdiv : sparseDelta2 ((kEmb : ℝ) * d) ε - ε / 64 <
            (hammingDist (f2MulVec A (σ u)) (f2MulVec A (σ v)) : ℝ) / (N : ℝ) := by
          rw [lt_div_iff₀ hNposR]
          linarith
        have hlt_mid : etaHat outcomes < midEta := by
          dsimp only [midEta, η] at hdiv habs ⊢
          linarith
        simp [not_le.mpr hlt_mid]
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hη'0 : 0 ≤ ‖inner ℂ (ψ v) (ψ u)‖ := norm_nonneg _
    have hη'1 : ‖inner ℂ (ψ v) (ψ u)‖ ≤ 1 := by
      have := @norm_inner_le_norm ℂ _ _ _ _ (ψ v) (ψ u)
      rwa [hψ u, hψ v, mul_one] at this
    have htail := (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)).trans
      (perturbed_swapTest_tail hk_pos hη'0 hη'1 (by linarith : (0 : ℝ) ≤ ε / 640) hpert)
    refine htail.trans ?_
    have hk_ge : 32 * Real.log (2 / δ) / (ε / 640) ^ 4 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hexp : -(k : ℝ) * (ε / 640) ^ 4 / 32 ≤ -Real.log (2 / δ) := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (ε / 640) ^ 4)).mp hk_ge
      linarith
    calc 2 * Real.exp (-(k : ℝ) * (ε / 640) ^ 4 / 32)
        ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
      _ = 2 * (Real.exp (Real.log (2 / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ := by field_simp

/-! ### Theorem 2 (`\label{thm:l1graph}`, `main.tex:103-106`, Protocol 2 `main.tex:377-394`) -/

/-- **Theorem 2 (`\label{thm:l1graph}`, `main.tex:103-106`, Protocol 2 `main.tex:377-394`)**:
For any lower-bound constant `c₀ > 0` (capturing `ε = Ω(1 / log diam(G))`) and any target failure
probability `γ > 0`, there exists a constant `C > 0` such that for every finite connected
`ℓ₁`-graph `G` on `V` with `diam(G) ≥ 3` and every `ε ∈ (0, 1]` with `c₀ / log diam(G) ≤ ε`,
there exists a quantum SMP protocol with private randomness solving `DIS_ε[G]`
(`GraphDistApprox G ε`) with failure probability at most `γ` while communicating at most
`C * (log diam(G)) * (log log diam(G)) * (log log |V|) / ε⁵` qubits. -/
theorem thm_l1graph {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        G.Connected → IsL1Graph G → 3 ≤ G.diam →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → c₀ / Real.log (G.diam : ℝ) ≤ ε →
          ∃ P : QuantumSMPProtocol V V ℝ,
            P.Solves (GraphDistApprox G ε) γ ∧
            (P.totalQubits : ℝ) ≤
              C * Real.log (G.diam : ℝ) * Real.log (Real.log (G.diam : ℝ)) *
                Real.log (Real.log (Fintype.card V : ℝ)) / ε ^ 5 := by
  set α : ℝ := Real.log (Real.log 3)
  have hα : 0 < α := Real.log_pos one_lt_log_three
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B₁ : ℝ := max 1 (Real.log (10 / (γ * c₀))) / α + 2
  set K₁ : ℝ := 1 / α + 32 * 640 ^ 4 * B₁ + 1 / α
  set A_jl : ℝ := 24 * 640 ^ 2 * 2 / c₀ ^ 2 + 1
  set Q₁ : ℝ := (Real.log A_jl / Real.log 2 + 2) / α + 3 / Real.log 2
  set A₀ : ℝ := 24 * 256 * 2 + 1
  set Q₀ : ℝ := (Real.log A₀ / Real.log 2 + 2) / α + 1 / Real.log 2
  set Qmax : ℝ := max Q₁ Q₀
  set C : ℝ := 10 * K₁ * Qmax
  have hB₁_pos : 0 < B₁ := by positivity
  have hK₁_pos : 0 < K₁ := by positivity
  have hAjl_ge1 : 1 ≤ A_jl := by
    dsimp only [A_jl]
    have : 0 ≤ 24 * 640 ^ 2 * 2 / c₀ ^ 2 := by positivity
    linarith
  have hA₀_ge1 : 1 ≤ A₀ := by dsimp only [A₀]; norm_num
  have hQ₁_pos : 0 < Q₁ := by
    dsimp only [Q₁]
    have : 0 ≤ Real.log A_jl := Real.log_nonneg hAjl_ge1
    positivity
  have hQmax_pos : 0 < Qmax := lt_of_lt_of_le hQ₁_pos (le_max_left _ _)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {V} _ G hconn hL1 hdiam ε hε0 hε1 hε_lb ↦ ?_⟩
  classical
  -- Obtain a scale-`kEmb` embedding into a hypercube via Chepoi's theorem.
  obtain ⟨kEmb, m, hEmb⟩ := (isL1Graph_iff_exists_scaleEmbedding_hypercube G).mp hL1
  set D : ℕ := G.diam
  set nV : ℕ := Fintype.card V
  have hD1 : 1 ≤ D := by omega
  have hD_lt_V : D + 1 ≤ nV := diam_add_one_le_card hconn
  have hnV_ge3 : 3 ≤ nV := by omega
  have hnV_ge1 : (1 : ℝ) ≤ (nV : ℝ) := by exact_mod_cast (by omega : 1 ≤ nV)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_gt1 : 1 < Real.log (D : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hdiam))
  have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
  have hloglogD_ge : α ≤ Real.log (Real.log (D : ℝ)) :=
    Real.log_le_log (by linarith [one_lt_log_three])
      (Real.log_le_log (by norm_num) (by exact_mod_cast hdiam))
  have hloglogD_pos : 0 < Real.log (Real.log (D : ℝ)) := hα.trans_le hloglogD_ge
  have hlogV_ge_logD : Real.log (D : ℝ) ≤ Real.log (nV : ℝ) :=
    Real.log_le_log hD_pos (by exact_mod_cast (by omega : D ≤ nV))
  have hlogV_gt1 : 1 < Real.log (nV : ℝ) := lt_of_lt_of_le hlogD_gt1 hlogV_ge_logD
  have hlogV_pos : 0 < Real.log (nV : ℝ) := by linarith
  have hloglogV_ge : α ≤ Real.log (Real.log (nV : ℝ)) :=
    hloglogD_ge.trans (Real.log_le_log hlogD_pos hlogV_ge_logD)
  have hloglogV_pos : 0 < Real.log (Real.log (nV : ℝ)) := hα.trans_le hloglogV_ge
  have hlog_V1 : Real.log ((nV : ℝ) + 1) ≤ 2 * Real.log (nV : ℝ) := by
    have hle : (nV : ℝ) + 1 ≤ (nV : ℝ) ^ 2 := by
      have h3 : (3 : ℝ) ≤ (nV : ℝ) := by exact_mod_cast hnV_ge3
      nlinarith
    calc Real.log ((nV : ℝ) + 1)
        ≤ Real.log ((nV : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (nV : ℝ) := by rw [Real.log_pow]; ring
  let L : ℕ := gridSteps D ε
  have hL2_le : ((L + 2 : ℕ) : ℝ) ≤ 5 * Real.log (D : ℝ) / ε := by
    have h1 := gridSteps_add_two_le hD1 hε0 hε1
    have h3 : (3 : ℝ) ≤ 3 * Real.log (D : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    have h5 : 2 * Real.log (D : ℝ) / ε + 3 * Real.log (D : ℝ) / ε =
        5 * Real.log (D : ℝ) / ε := by ring
    dsimp only [L]
    linarith
  have hL2_pos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := by positivity
  let δ_each : ℝ := γ / ((L + 2 : ℕ) : ℝ)
  have hδ_pos : 0 < δ_each := div_pos hγ0 hL2_pos
  have hcomp : ∀ j : Fin (L + 2),
      ∃ Pj : QuantumSMPProtocol V V Bool,
        Pj.Solves (ThresholdPred (fun u v ↦ (G.dist u v : ℝ)) ε j) δ_each ∧
        (Pj.totalQubits : ℝ) ≤
          2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ))) := by
    intro j
    have hlog_inv_δ : Real.log (2 / δ_each) ≤ B₁ * Real.log (Real.log (D : ℝ)) := by
      have h2d : 2 / δ_each ≤ (10 / (γ * c₀)) * (Real.log (D : ℝ)) ^ 2 := by
        have h1 : 2 / δ_each = 2 * ((L + 2 : ℕ) : ℝ) / γ := by dsimp only [δ_each]; field_simp
        rw [h1]
        have h2 : 2 * ((L + 2 : ℕ) : ℝ) / γ ≤ 2 * (5 * Real.log (D : ℝ) / ε) / γ := by gcongr
        have hε_inv : 1 / ε ≤ Real.log (D : ℝ) / c₀ := by
          rw [div_le_div_iff₀ hε0 hc₀, one_mul]
          have := (div_le_iff₀ hlogD_pos).mp hε_lb
          linarith
        have h3 : 2 * (5 * Real.log (D : ℝ) / ε) / γ =
            (10 / γ) * Real.log (D : ℝ) * (1 / ε) := by ring
        rw [h3] at h2
        have h4 : (10 / γ) * Real.log (D : ℝ) * (1 / ε) ≤
            (10 / γ) * Real.log (D : ℝ) * (Real.log (D : ℝ) / c₀) := by gcongr
        have h5 : (10 / γ) * Real.log (D : ℝ) * (Real.log (D : ℝ) / c₀) =
            (10 / (γ * c₀)) * (Real.log (D : ℝ)) ^ 2 := by ring
        linarith
      calc Real.log (2 / δ_each)
          ≤ Real.log ((10 / (γ * c₀)) * (Real.log (D : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) h2d
        _ = Real.log (10 / (γ * c₀)) + 2 * Real.log (Real.log (D : ℝ)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
        _ ≤ max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (D : ℝ)) +
              2 * Real.log (Real.log (D : ℝ)) := by
            have hle1 : Real.log (10 / (γ * c₀)) ≤ max 1 (Real.log (10 / (γ * c₀))) :=
              le_max_right _ _
            have hle2 : max 1 (Real.log (10 / (γ * c₀))) ≤
                max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (D : ℝ)) := by
              have hdiv : 1 ≤ Real.log (Real.log (D : ℝ)) / α :=
                (one_le_div hα).mpr hloglogD_ge
              have hmax_nn : 0 ≤ max 1 (Real.log (10 / (γ * c₀))) := by positivity
              have := mul_le_mul_of_nonneg_left hdiv hmax_nn
              have hr : max 1 (Real.log (10 / (γ * c₀))) * (Real.log (Real.log (D : ℝ)) / α) =
                  max 1 (Real.log (10 / (γ * c₀))) / α * Real.log (Real.log (D : ℝ)) := by ring
              linarith
            linarith
        _ = B₁ * Real.log (Real.log (D : ℝ)) := by dsimp only [B₁]; ring
    by_cases hj0 : j.val = 0
    · -- `d = 0`: quantum equality fingerprinting on `V`.
      obtain ⟨P₀, hqA₀, hqB₀, hP₀⟩ := exists_equality_fingerprint_smp (V := V) hδ_pos
      refine ⟨P₀, ?_, ?_⟩
      · have hpred : ThresholdPred (fun u v : V ↦ (G.dist u v : ℝ)) ε j =
            (fun u v b ↦ b = decide (u = v)) := by
          funext u v b
          exact propext (by
            simp only [thresholdPred_zero hj0, Nat.cast_eq_zero, hconn.dist_eq_zero_iff])
        rw [hpred]
        exact hP₀
      · set m₀ : ℕ := max 1 (Nat.ceil (24 * 256 * Real.log ((nV : ℝ) + 1)))
        set q₀ : ℕ := Nat.clog 2 m₀
        set k₀ : ℕ := max 1 (Nat.ceil (32 * 256 * Real.log (2 / δ_each)))
        have htot : (P₀.totalQubits : ℝ) = 2 * (k₀ : ℝ) * (q₀ : ℝ) := by
          simp only [QuantumSMPProtocol.totalQubits_eq, hqA₀, hqB₀]; push_cast; ring
        rw [htot]
        have hk₀_le : (k₀ : ℝ) ≤ K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
          have h1 : (k₀ : ℝ) ≤ max 1 (32 * 256 * Real.log (2 / δ_each) + 1) := by
            have hm : (k₀ : ℝ) = max (1 : ℝ) (Nat.ceil (32 * 256 * Real.log (2 / δ_each)) : ℝ) := by
              dsimp only [k₀]; push_cast; rfl
            rw [hm]
            apply max_le (le_max_left _ _)
            by_cases hneg : 32 * 256 * Real.log (2 / δ_each) ≤ 0
            · rw [Nat.ceil_eq_zero.mpr hneg]; simp
            · push Not at hneg
              exact le_trans (Nat.ceil_lt_add_one hneg.le).le (le_max_right _ _)
          have h2 : max 1 (32 * 256 * Real.log (2 / δ_each) + 1) ≤
              K₁ * Real.log (Real.log (D : ℝ)) := by
            have h1_le : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (D : ℝ)) := by
              rw [div_mul_eq_mul_div, one_mul, one_le_div hα]; exact hloglogD_ge
            have hB : 32 * 256 * Real.log (2 / δ_each) ≤
                32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) := by
              have hle1 : 32 * 256 * Real.log (2 / δ_each) ≤
                  32 * 256 * (B₁ * Real.log (Real.log (D : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_inv_δ (by norm_num)
              have hle2 : (32 * 256 : ℝ) * (B₁ * Real.log (Real.log (D : ℝ))) ≤
                  (32 * 640 ^ 4 : ℝ) * (B₁ * Real.log (Real.log (D : ℝ))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              linarith
            have hKsplit : K₁ * Real.log (Real.log (D : ℝ)) =
                (1 / α) * Real.log (Real.log (D : ℝ)) +
                32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) +
                (1 / α) * Real.log (Real.log (D : ℝ)) := by
              dsimp only [K₁]; ring
            have hposB : 0 ≤ 32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) := by positivity
            have hposA : 0 ≤ (1 / α) * Real.log (Real.log (D : ℝ)) := by positivity
            apply max_le <;> linarith
          have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
          have hdiv : K₁ * Real.log (Real.log (D : ℝ)) ≤
              K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
            rw [le_div_iff₀ (by positivity)]
            exact mul_le_of_le_one_right (by positivity) hε4
          linarith
        have hq₀_le : (q₀ : ℝ) ≤ Qmax * Real.log (Real.log (nV : ℝ)) := by
          have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
          have hclog := nat_clog_two_le hm₀_pos
          have hm₀_le : (m₀ : ℝ) ≤ A₀ * Real.log (nV : ℝ) := by
            have hnn : 0 ≤ 24 * 256 * Real.log ((nV : ℝ) + 1) := by
              exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
            have hceil : (Nat.ceil (24 * 256 * Real.log ((nV : ℝ) + 1)) : ℝ) ≤
                24 * 256 * Real.log ((nV : ℝ) + 1) + 1 := (Nat.ceil_lt_add_one hnn).le
            have hm : (m₀ : ℝ) = max (1 : ℝ)
                (Nat.ceil (24 * 256 * Real.log ((nV : ℝ) + 1)) : ℝ) := by
              dsimp only [m₀]; push_cast; rfl
            rw [hm]
            apply max_le
            · exact le_trans hA₀_ge1 (le_mul_of_one_le_right (by linarith) hlogV_gt1.le)
            · have hscaled : 24 * 256 * Real.log ((nV : ℝ) + 1) ≤
                  24 * 256 * (2 * Real.log (nV : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_V1 (by norm_num)
              dsimp only [A₀]; linarith
          have hlogm₀ : Real.log (m₀ : ℝ) ≤ Real.log A₀ + Real.log (Real.log (nV : ℝ)) := by
            calc Real.log (m₀ : ℝ)
                ≤ Real.log (A₀ * Real.log (nV : ℝ)) :=
                  Real.log_le_log (by exact_mod_cast hm₀_pos) hm₀_le
              _ = Real.log A₀ + Real.log (Real.log (nV : ℝ)) :=
                  Real.log_mul (by linarith) hlogV_pos.ne'
          have hq₀_Q₀ : (q₀ : ℝ) ≤ Q₀ * Real.log (Real.log (nV : ℝ)) := by
            have hdiv : Real.log (m₀ : ℝ) / Real.log 2 ≤
                Real.log A₀ / Real.log 2 + Real.log (Real.log (nV : ℝ)) / Real.log 2 := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hlogm₀ hlog2_pos.le
            have hconst_nn : 0 ≤ Real.log A₀ / Real.log 2 + 2 := by
              have : 0 ≤ Real.log A₀ := Real.log_nonneg hA₀_ge1
              positivity
            have hstep1 : Real.log A₀ / Real.log 2 + 2 ≤
                (Real.log A₀ / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) := by
              have h1 : 1 ≤ Real.log (Real.log (nV : ℝ)) / α := (one_le_div hα).mpr hloglogV_ge
              have := mul_le_mul_of_nonneg_left h1 hconst_nn
              have hr : (Real.log A₀ / Real.log 2 + 2) * (Real.log (Real.log (nV : ℝ)) / α) =
                  (Real.log A₀ / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) := by ring
              linarith
            have hsplit : Q₀ * Real.log (Real.log (nV : ℝ)) =
                (Real.log A₀ / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) +
                Real.log (Real.log (nV : ℝ)) / Real.log 2 := by
              dsimp only [Q₀]; ring
            linarith
          exact hq₀_Q₀.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hloglogV_pos.le)
        have hmul := mul_le_mul hk₀_le hq₀_le (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hr1 : 2 * ((k₀ : ℝ) * (q₀ : ℝ)) = 2 * (k₀ : ℝ) * (q₀ : ℝ) := by ring
        have hr2 : 2 * (K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ)))) =
            2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
              (Qmax * Real.log (Real.log (nV : ℝ))) := by ring
        linarith
    · -- `d = gridVal ε j ≥ 1`: Protocol 2 threshold subroutine (sparse code + JL + swap tests).
      have hd_ge1 : 1 ≤ gridVal ε j := by
        rw [gridVal_of_ne_zero ε hj0]
        exact one_le_pow₀ (by linarith)
      obtain ⟨Pj, htot_j, hPj⟩ := l1GraphThreshold_smp hEmb hd_ge1 hε0 hε1 hδ_pos
      refine ⟨Pj, ?_, ?_⟩
      · have hpred : ThresholdPred (fun u v : V ↦ (G.dist u v : ℝ)) ε j =
            (fun u v b ↦ ((G.dist u v : ℝ) ≤ gridVal ε j → b = true) ∧
              ((1 + ε) * gridVal ε j ≤ (G.dist u v : ℝ) → b = false)) := by
          funext u v b
          exact propext (thresholdPred_of_ne_zero hj0)
        rw [hpred]
        exact hPj
      · set rj : ℕ := max 1 (Nat.ceil (24 / ((ε / 640) ^ 2) * Real.log ((nV : ℝ) + 1)))
        set kj : ℕ := max 1 (Nat.ceil (32 * Real.log (2 / δ_each) / ((ε / 640) ^ 4)))
        set qj : ℕ := Nat.clog 2 rj
        have htotR : (Pj.totalQubits : ℝ) = 2 * (kj : ℝ) * (qj : ℝ) := by
          rw [htot_j]; push_cast; ring
        rw [htotR]
        have hkj_le : (kj : ℝ) ≤ K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
          have h1 : (kj : ℝ) ≤ max 1 (32 * Real.log (2 / δ_each) / (ε / 640) ^ 4 + 1) := by
            have hm : (kj : ℝ) = max (1 : ℝ)
                (Nat.ceil (32 * Real.log (2 / δ_each) / (ε / 640) ^ 4) : ℝ) := by
              dsimp only [kj]; push_cast; rfl
            rw [hm]
            apply max_le (le_max_left _ _)
            by_cases hneg : 32 * Real.log (2 / δ_each) / (ε / 640) ^ 4 ≤ 0
            · rw [Nat.ceil_eq_zero.mpr hneg]; simp
            · push Not at hneg
              exact le_trans (Nat.ceil_lt_add_one hneg.le).le (le_max_right _ _)
          have h2 : 32 * Real.log (2 / δ_each) / (ε / 640) ^ 4 ≤
              32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
            have heq : 32 * Real.log (2 / δ_each) / (ε / 640) ^ 4 =
                32 * 640 ^ 4 * Real.log (2 / δ_each) / ε ^ 4 := by ring
            rw [heq]
            have hmul := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_inv_δ (by positivity : (0 : ℝ) ≤ 32 * 640 ^ 4))
              (by positivity : (0 : ℝ) ≤ ε ^ 4)
            have hr : 32 * 640 ^ 4 * (B₁ * Real.log (Real.log (D : ℝ))) / ε ^ 4 =
                32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by ring
            linarith
          have h1_le : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
            have h1a : (1 : ℝ) ≤ (1 / α) * Real.log (Real.log (D : ℝ)) := by
              rw [div_mul_eq_mul_div, one_mul, one_le_div hα]; exact hloglogD_ge
            have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
            rw [le_div_iff₀ (by positivity)]
            linarith
          have hsum_le : max 1 (32 * Real.log (2 / δ_each) / (ε / 640) ^ 4 + 1) ≤
              K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
            apply max_le
            · dsimp only [K₁]
              have : 0 ≤ (32 * 640 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by
                positivity
              have hsplit : (1 / α + 32 * 640 ^ 4 * B₁ + 1 / α) *
                  Real.log (Real.log (D : ℝ)) / ε ^ 4 =
                  (1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 +
                  (32 * 640 ^ 4 * B₁ + 1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by ring
              linarith
            · dsimp only [K₁]
              have hsplit : (1 / α + 32 * 640 ^ 4 * B₁ + 1 / α) *
                  Real.log (Real.log (D : ℝ)) / ε ^ 4 =
                  32 * 640 ^ 4 * B₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 +
                  (1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 +
                  (1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by ring
              have hnn : 0 ≤ (1 / α) * Real.log (Real.log (D : ℝ)) / ε ^ 4 := by positivity
              linarith
          exact h1.trans hsum_le
        have hqj_le : (qj : ℝ) ≤ Qmax * Real.log (Real.log (nV : ℝ)) := by
          have hrj_pos : 1 ≤ rj := le_max_left _ _
          have hclog := nat_clog_two_le hrj_pos
          have hrj_le : (rj : ℝ) ≤ A_jl * (Real.log (nV : ℝ)) ^ 3 := by
            have hnn : 0 ≤ 24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1) := by
              exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
            have hceil : (Nat.ceil (24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1)) : ℝ) ≤
                24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1) + 1 := (Nat.ceil_lt_add_one hnn).le
            have hεV : c₀ / Real.log (nV : ℝ) ≤ ε :=
              (div_le_div_of_nonneg_left hc₀.le hlogD_pos hlogV_ge_logD).trans hε_lb
            have hε2 : (c₀ / Real.log (nV : ℝ)) ^ 2 ≤ ε ^ 2 :=
              pow_le_pow_left₀ (by positivity) hεV 2
            have hinv : 24 / (ε / 640) ^ 2 ≤ 24 * 640 ^ 2 * (Real.log (nV : ℝ)) ^ 2 / c₀ ^ 2 := by
              have heq1 : 24 / (ε / 640) ^ 2 = 24 * 640 ^ 2 / ε ^ 2 := by ring
              rw [heq1, div_le_div_iff₀ (by positivity) (by positivity)]
              have hc : c₀ ^ 2 ≤ ε ^ 2 * (Real.log (nV : ℝ)) ^ 2 := by
                have := (div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (nV : ℝ)) ^ 2)).mp
                  (by simpa [div_pow] using hε2)
                linarith
              have hc2 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 24 * 640 ^ 2)
              linarith
            have hterm : 24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1) ≤
                (24 * 640 ^ 2 * 2 / c₀ ^ 2) * (Real.log (nV : ℝ)) ^ 3 := by
              calc 24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1)
                  ≤ (24 * 640 ^ 2 * (Real.log (nV : ℝ)) ^ 2 / c₀ ^ 2) * (2 * Real.log (nV : ℝ)) :=
                    mul_le_mul hinv hlog_V1 (Real.log_nonneg (by linarith)) (by positivity)
                _ = (24 * 640 ^ 2 * 2 / c₀ ^ 2) * (Real.log (nV : ℝ)) ^ 3 := by ring
            have hlog3_ge1 : (1 : ℝ) ≤ (Real.log (nV : ℝ)) ^ 3 := one_le_pow₀ hlogV_gt1.le
            have hm : (rj : ℝ) = max (1 : ℝ)
                (Nat.ceil (24 / (ε / 640) ^ 2 * Real.log ((nV : ℝ) + 1)) : ℝ) := by
              dsimp only [rj]; push_cast; rfl
            rw [hm]
            apply max_le
            · exact le_trans hAjl_ge1 (le_mul_of_one_le_right (by linarith) hlog3_ge1)
            · have hAexp : A_jl * (Real.log (nV : ℝ)) ^ 3 =
                  (24 * 640 ^ 2 * 2 / c₀ ^ 2) * (Real.log (nV : ℝ)) ^ 3 +
                  (Real.log (nV : ℝ)) ^ 3 := by
                dsimp only [A_jl]; ring
              linarith
          have hlogrj : Real.log (rj : ℝ) ≤
              Real.log A_jl + 3 * Real.log (Real.log (nV : ℝ)) := by
            calc Real.log (rj : ℝ)
                ≤ Real.log (A_jl * (Real.log (nV : ℝ)) ^ 3) :=
                  Real.log_le_log (by exact_mod_cast hrj_pos) hrj_le
              _ = Real.log A_jl + 3 * Real.log (Real.log (nV : ℝ)) := by
                  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; ring
          have hqj_Q₁ : (qj : ℝ) ≤ Q₁ * Real.log (Real.log (nV : ℝ)) := by
            have hdiv : Real.log (rj : ℝ) / Real.log 2 ≤
                Real.log A_jl / Real.log 2 + 3 * Real.log (Real.log (nV : ℝ)) / Real.log 2 := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hlogrj hlog2_pos.le
            have hconst_nn : 0 ≤ Real.log A_jl / Real.log 2 + 2 := by
              have : 0 ≤ Real.log A_jl := Real.log_nonneg hAjl_ge1
              positivity
            have hstep1 : Real.log A_jl / Real.log 2 + 2 ≤
                (Real.log A_jl / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) := by
              have h1 : 1 ≤ Real.log (Real.log (nV : ℝ)) / α := (one_le_div hα).mpr hloglogV_ge
              have := mul_le_mul_of_nonneg_left h1 hconst_nn
              have hr : (Real.log A_jl / Real.log 2 + 2) * (Real.log (Real.log (nV : ℝ)) / α) =
                  (Real.log A_jl / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) := by ring
              linarith
            have hsplit : Q₁ * Real.log (Real.log (nV : ℝ)) =
                (Real.log A_jl / Real.log 2 + 2) / α * Real.log (Real.log (nV : ℝ)) +
                3 * Real.log (Real.log (nV : ℝ)) / Real.log 2 := by
              dsimp only [Q₁]; ring
            linarith
          exact hqj_Q₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hloglogV_pos.le)
        have hmul := mul_le_mul hkj_le hqj_le (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
        have hr1 : 2 * ((kj : ℝ) * (qj : ℝ)) = 2 * (kj : ℝ) * (qj : ℝ) := by ring
        have hr2 : 2 * (K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ)))) =
            2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
              (Qmax * Real.log (Real.log (nV : ℝ))) := by ring
        linarith
  choose Ps hPs_solves hPs_cost using hcomp
  let P : QuantumSMPProtocol V V ℝ :=
    (QuantumSMPProtocol.finPi Ps).map (decodeGrid D ε)
  refine ⟨P, ?_, ?_⟩
  · have hediam : G.ediam ≠ ⊤ :=
      G.ediam_ne_top_of_diam_ne_zero (by omega : G.diam ≠ 0)
    have hsol := gridProtocol_solves (d := fun u v : V ↦ (G.dist u v : ℝ))
      hD1 hε0 (fun u v ↦ by
        rcases Nat.eq_zero_or_pos (G.dist u v) with h | h
        · left; exact_mod_cast h
        · right
          refine ⟨by exact_mod_cast h, ?_⟩
          exact_mod_cast G.dist_le_diam hediam)
      Ps hPs_solves
    have hmul : ((L + 2 : ℕ) : ℝ) * δ_each = γ := by
      dsimp only [δ_each]; field_simp
    have heqR : RelApprox (fun u v : V ↦ (G.dist u v : ℝ)) ε = GraphDistApprox G ε := by
      funext u v z
      exact propext (relApprox_iff.trans graphDistApprox_iff.symm)
    rwa [hmul, heqR] at hsol
  · have htot : (P.totalQubits : ℝ) = ∑ j : Fin (L + 2), ((Ps j).totalQubits : ℝ) := by
      simp only [P, QuantumSMPProtocol.totalQubits_map, QuantumSMPProtocol.totalQubits_finPi,
        Nat.cast_sum]
    rw [htot]
    calc ∑ j : Fin (L + 2), ((Ps j).totalQubits : ℝ)
        ≤ ∑ _j : Fin (L + 2), (2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ)))) :=
          Finset.sum_le_sum fun j _ ↦ hPs_cost j
      _ = ((L + 2 : ℕ) : ℝ) * (2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (5 * Real.log (D : ℝ) / ε) * (2 * K₁ * Real.log (Real.log (D : ℝ)) / ε ^ 4 *
            (Qmax * Real.log (Real.log (nV : ℝ)))) :=
          mul_le_mul_of_nonneg_right hL2_le (by positivity)
      _ = C * Real.log (D : ℝ) * Real.log (Real.log (D : ℝ)) *
            Real.log (Real.log (nV : ℝ)) / ε ^ 5 := by
          dsimp only [C]; ring

end Papers.arxiv_1810_12808
