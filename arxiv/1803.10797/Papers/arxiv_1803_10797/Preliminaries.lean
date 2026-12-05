/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janoš Vidali, "Using symbolic computation
   to prove nonexistence of distance-regular graphs", arXiv:1803.10797 (v2),
   https://arxiv.org/abs/1803.10797. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KreinTriple

/-!
# Shared Triple-Intersection and Eigenmatrix Helpers for `arXiv:1803.10797`

This module provides shared rational triple-intersection wrappers, line-sum and vanishing
lemmas, and explicit eigenmatrix identification lemmas on top of `SimpleGraph.IsDistanceRegular`,
`SimpleGraph.IsBoseMesnerBasis`, and `SimpleGraph.kreinParam` for the four nonexistence proofs
in Vidali (`arXiv:1803.10797v2`).
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

section TripleCount

variable {V : Type*}

/-- Rational-valued triple intersection number
$\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix} \in \mathbb{Q}$. -/
noncomputable def tripleCount (G : SimpleGraph V) (u v w : V) (i j h : ℕ) : ℚ :=
  (G.tripleIntersectionCount u v w i j h : ℚ)

theorem tripleCount_nonneg (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    0 ≤ tripleCount G u v w i j h :=
  Nat.cast_nonneg _

theorem tripleCount_swap_left (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    tripleCount G u v w i j h = tripleCount G v u w j i h := by
  simp only [tripleCount, tripleIntersectionCount_swap_left]

theorem tripleCount_swap_right (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    tripleCount G u v w i j h = tripleCount G u w v i h j := by
  simp only [tripleCount, tripleIntersectionCount_swap_right]

theorem tripleCount_zero_left {G : SimpleGraph V} (hG : G.Connected) (u v w : V) (j h : ℕ) :
    tripleCount G u v w 0 j h = if G.dist u v = j ∧ G.dist u w = h then 1 else 0 := by
  simp only [tripleCount, hG.tripleIntersectionCount_zero_left]
  split_ifs <;> norm_num

theorem tripleCount_zero_mid {G : SimpleGraph V} (hG : G.Connected) (u v w : V) (i h : ℕ) :
    tripleCount G u v w i 0 h = if G.dist v u = i ∧ G.dist v w = h then 1 else 0 := by
  simp only [tripleCount, hG.tripleIntersectionCount_zero_mid]
  split_ifs <;> norm_num

theorem tripleCount_zero_right {G : SimpleGraph V} (hG : G.Connected) (u v w : V) (i j : ℕ) :
    tripleCount G u v w i j 0 = if G.dist w u = i ∧ G.dist w v = j then 1 else 0 := by
  simp only [tripleCount, hG.tripleIntersectionCount_zero_right]
  split_ifs <;> norm_num

theorem tripleCount_eq_zero_of_not_triangle_left_mid {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) {i j : ℕ} (h : ℕ)
    (htri : i + j < G.dist u v ∨ G.dist u v + j < i ∨ G.dist u v + i < j) :
    tripleCount G u v w i j h = 0 := by
  rw [tripleCount, hG.tripleIntersectionCount_eq_zero_of_not_triangle u v w h htri, Nat.cast_zero]

theorem tripleCount_eq_zero_of_not_triangle_left_right {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) {i h : ℕ} (j : ℕ)
    (htri : i + h < G.dist u w ∨ G.dist u w + h < i ∨ G.dist u w + i < h) :
    tripleCount G u v w i j h = 0 := by
  rw [tripleCount_swap_right]
  exact tripleCount_eq_zero_of_not_triangle_left_mid hG u w v j htri

theorem tripleCount_eq_zero_of_not_triangle_mid_right {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) {j h : ℕ} (i : ℕ)
    (htri : j + h < G.dist v w ∨ G.dist v w + h < j ∨ G.dist v w + j < h) :
    tripleCount G u v w i j h = 0 := by
  rw [tripleCount_swap_left]
  exact tripleCount_eq_zero_of_not_triangle_left_right hG v u w i htri

theorem dist_parity_of_bipartite [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (hbip : ∀ l ≤ ρ, arr.aVal k l = 0) (u v w : V) :
    (G.dist u v + G.dist v w) % 2 = G.dist u w % 2 := by
  have hadj_par : ∀ (u : V) {x y : V}, G.Adj x y →
      (G.dist u x + 1) % 2 = G.dist u y % 2 := by
    intro u x y hxy
    set l := G.dist u x
    have hl : l ≤ ρ := by
      simpa [hG.diam_eq] using hG.connected.dist_le_diam_of_finite u x
    have hxy1 : G.dist x y = 1 := G.dist_eq_one_iff_adj.mpr hxy
    have h1ρ : 1 ≤ ρ := by
      have h := hG.connected.dist_le_diam_of_finite x y
      rw [hG.diam_eq, hxy1] at h
      exact h
    have htri1 : G.dist u y ≤ l + 1 := by
      calc G.dist u y ≤ G.dist u x + G.dist x y := hG.connected.dist_triangle
        _ = l + 1 := by rw [hxy1]
    have htri2 : l ≤ G.dist u y + 1 := by
      calc l = G.dist u x := rfl
        _ ≤ G.dist u y + G.dist y x := hG.connected.dist_triangle
        _ = G.dist u y + 1 := by rw [SimpleGraph.dist_comm (u := y) (v := x), hxy1]
    have hne : G.dist u y ≠ l := by
      intro heq
      rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · have hux0 : u = x := (hG.connected.dist_eq_zero_iff).mp hl0
        have huy0 : u = y := (hG.connected.dist_eq_zero_iff).mp (heq.trans hl0)
        exact hxy.ne (hux0.symm.trans huy0)
      · have hmem : y ∈ G.distSphere x 1 ∩ G.distSphere u l :=
          ⟨hG.connected.mem_distSphere_iff.mpr hxy1, hG.connected.mem_distSphere_iff.mpr heq⟩
        have hpos : 0 < G.commonSphereCount x u 1 l := by
          rw [commonSphereCount_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hmem⟩
        have hcast := hG.commonSphereCount_cast_eq (u := x) (v := u) rfl h1ρ hl
        have hdxu : G.dist x u = l := SimpleGraph.dist_comm.trans rfl
        rw [hdxu] at hcast
        have hp : arr.intersectionNumberQ k l 1 l = 0 := by
          dsimp only [IntersectionArray.intersectionNumberQ_one]
          split_ifs <;> simp_all [hbip l hl]
        rw [hp, Nat.cast_eq_zero] at hcast
        omega
    omega
  have hwalk : ∀ (u : V) {v w : V} (p : G.Walk v w),
      (G.dist u v + p.length) % 2 = G.dist u w % 2 := by
    intro u v w p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      have hadj := hadj_par u hxy
      simp only [SimpleGraph.Walk.length_cons]
      have h1 : (G.dist u x + 1 + p.length) % 2 = (G.dist u y + p.length) % 2 := by
        rw [Nat.add_mod, hadj, ← Nat.add_mod]
      have hlen : G.dist u x + (p.length + 1) = G.dist u x + 1 + p.length := by omega
      rw [hlen, h1, ih]
  obtain ⟨p⟩ := hG.connected.preconnected v w
  have hp1 := hwalk v p
  rw [SimpleGraph.dist_self, zero_add] at hp1
  have hp2 := hwalk u p
  omega

theorem tripleCount_eq_zero_of_bipartite [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (hbip : ∀ l ≤ ρ, arr.aVal k l = 0) (u v w : V) (i j h : ℕ)
    (hpar : (i + j) % 2 ≠ G.dist u v % 2 ∨
            (i + h) % 2 ≠ G.dist u w % 2 ∨
            (j + h) % 2 ≠ G.dist v w % 2) :
    tripleCount G u v w i j h = 0 := by
  rw [tripleCount, tripleIntersectionCount_def]
  have hempty : (G.distSphere u i ∩ G.distSphere v j) ∩ G.distSphere w h = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
      hG.connected.mem_distSphere_iff]
    rintro ⟨hzu, hzv⟩ hzw
    have huv := dist_parity_of_bipartite hG hbip u z v
    have huw := dist_parity_of_bipartite hG hbip u z w
    have hvw := dist_parity_of_bipartite hG hbip v z w
    rw [SimpleGraph.dist_comm (u := z) (v := v)] at huv
    rw [SimpleGraph.dist_comm (u := z) (v := w)] at huw hvw
    rcases hpar with hp | hp | hp <;> omega
  simp only [hempty, Set.ncard_empty, Nat.cast_zero]

theorem sum_tripleCount_left [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {j h : ℕ} (hj : j ≤ ρ) (hh : h ≤ ρ) :
    ∑ i ∈ Finset.range (ρ + 1), tripleCount G u v w i j h =
      arr.intersectionNumberQ k (G.dist v w) j h :=
  hG.sum_tripleIntersectionCount_left_rat u v w hj hh

theorem sum_tripleCount_mid [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {i h : ℕ} (hi : i ≤ ρ) (hh : h ≤ ρ) :
    ∑ j ∈ Finset.range (ρ + 1), tripleCount G u v w i j h =
      arr.intersectionNumberQ k (G.dist u w) i h :=
  hG.sum_tripleIntersectionCount_mid u v w hi hh

theorem sum_tripleCount_right [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {i j : ℕ} (hi : i ≤ ρ) (hj : j ≤ ρ) :
    ∑ h ∈ Finset.range (ρ + 1), tripleCount G u v w i j h =
      arr.intersectionNumberQ k (G.dist u v) i j :=
  hG.sum_tripleIntersectionCount_right u v w hi hj

/-- Rational-to-real Krein vanishing constraint from `IsBoseMesnerBasis.kreinParam_eq_zero_iff`
(Theorem 1 / Coolsaet–Jurišić): when $q^h_{ij} = 0$ and $Q_{r, a} = (\tilde{Q}_{r, a} : \mathbb{R})$
for rational entries $\tilde{Q}$, the rational linear relation
$\sum_{r,s,t=0}^{\rho} \tilde{Q}_{ri} \tilde{Q}_{sj} \tilde{Q}_{th}
\begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix} = 0$ holds in $\mathbb{Q}$. -/
theorem kreinTripleConstraint_rat [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (Qrat : Fin (ρ + 1) → Fin (ρ + 1) → ℚ)
    (hQrat : ∀ r c : Fin (ρ + 1), Q r c = (Qrat r c : ℝ))
    {i j h : Fin (ρ + 1)} (hq : G.kreinParam ρ E Q i j h = 0) (u v w : V) :
    ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
      Qrat r i * Qrat s j * Qrat t h * tripleCount G u v w r.val s.val t.val = 0 := by
  have hreal := (hBM.kreinParam_eq_zero_iff i j h).mp hq u v w
  rw [kreinTripleSum_def] at hreal
  have hcast : ((∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
      Qrat r i * Qrat s j * Qrat t h * tripleCount G u v w r.val s.val t.val : ℚ) : ℝ) = 0 := by
    push_cast
    simpa only [hQrat, tripleCount, Rat.cast_natCast] using hreal
  exact Rat.cast_eq_zero.mp hcast

end TripleCount

section EigenmatrixIdentification

variable {V : Type*}

/-- If `θ : Fin (ρ + 1) → ℝ` is a strictly decreasing list of `ρ + 1` real numbers such that
$\prod_{r=0}^{\rho} (A_1 - \theta_r I) = 0$, then in any Bose–Mesner basis $(E, P, Q)$ with
strictly decreasing eigenvalues $P_{0, 1} > P_{1, 1} > \dots > P_{\rho, 1}$ (when $0 < \rho$),
the eigenvalues match $\theta$ identically: $P_{i, 1} = \theta_i$. -/
theorem eigenvalues_eq_of_prod_eq_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ : ℕ}
    (hρ : 0 < ρ) {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q)
    (hdesc : ∀ i j : Fin (ρ + 1), i < j →
      P j ⟨1, Nat.succ_lt_succ hρ⟩ < P i ⟨1, Nat.succ_lt_succ hρ⟩)
    (θ : Fin (ρ + 1) → ℝ)
    (hθ_desc : ∀ i j : Fin (ρ + 1), i < j → θ j < θ i)
    (hprod : ((List.ofFn fun r : Fin (ρ + 1) ↦
      G.distMatrix 1 - θ r • G.distMatrix 0).prod) = 0) :
    ∀ i : Fin (ρ + 1), P i ⟨1, Nat.succ_lt_succ hρ⟩ = θ i := by
  let idx1 : Fin (ρ + 1) := ⟨1, Nat.succ_lt_succ hρ⟩
  have hAE : ∀ i : Fin (ρ + 1), G.distMatrix 1 * E i = P i idx1 • E i := by
    intro i
    rw [hBM.distMatrix_eq_sum idx1, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, hBM.idemp_mul i i, ite_eq_left rfl]
    · intro r _ hri
      rw [Matrix.smul_mul, hBM.idemp_mul r i, ite_eq_right hri, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hsubE : ∀ (i r : Fin (ρ + 1)),
      (G.distMatrix 1 - θ r • G.distMatrix 0) * E i = (P i idx1 - θ r) • E i := by
    intro i r
    rw [Matrix.sub_mul, hAE i, Matrix.smul_mul, ← hBM.sum_idemp, Finset.sum_mul,
      Finset.sum_eq_single i]
    · rw [hBM.idemp_mul i i, ite_eq_left rfl, sub_smul]
    · intro s _ hsi
      rw [hBM.idemp_mul s i, ite_eq_right hsi]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hprodE : ∀ (l : List (Fin (ρ + 1))) (i : Fin (ρ + 1)),
      ((l.map fun r ↦ G.distMatrix 1 - θ r • G.distMatrix 0).prod) * E i =
        ((l.map fun r ↦ P i idx1 - θ r).prod) • E i := by
    intro l i
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, one_smul]
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ih, Matrix.mul_smul, hsubE i a, smul_smul, mul_comm (P i idx1 - θ a)]
  have hroot : ∀ i : Fin (ρ + 1), ∃ r : Fin (ρ + 1), P i idx1 = θ r := by
    intro i
    have h0 := hprodE (List.finRange (ρ + 1)) i
    have hmap : ((List.finRange (ρ + 1)).map fun r ↦ G.distMatrix 1 - θ r • G.distMatrix 0) =
        List.ofFn fun r : Fin (ρ + 1) ↦ G.distMatrix 1 - θ r • G.distMatrix 0 :=
      List.ofFn_eq_map.symm
    rw [hmap, hprod, Matrix.zero_mul] at h0
    have hcoeff0 : ((List.finRange (ρ + 1)).map fun r ↦ P i idx1 - θ r).prod = 0 :=
      (smul_eq_zero.mp h0.symm).resolve_right (hBM.idemp_ne_zero i)
    rw [List.prod_eq_zero_iff, List.mem_map] at hcoeff0
    obtain ⟨r, _, hr⟩ := hcoeff0
    exact ⟨r, sub_eq_zero.mp hr⟩
  choose f hf using hroot
  have hf_strict : StrictMono f := by
    intro i j hij
    have hlt_val : θ (f j) < θ (f i) := by rw [← hf j, ← hf i]; exact hdesc i j hij
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hlt_val; exact lt_irrefl _ hlt_val
    · exact lt_asymm hlt_val (hθ_desc _ _ hgt)
  have hf_id : ∀ i : Fin (ρ + 1), f i = i := by
    have hlower : ∀ m : ℕ, (hm : m < ρ + 1) → m ≤ (f ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ :=
          hf_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have hprev := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
    have hupper : ∀ d : ℕ, (hd : d ≤ ρ) → (f ⟨ρ - d, by omega⟩).val ≤ ρ - d := by
      intro d
      induction d with
      | zero =>
        intro _
        exact Nat.lt_succ_iff.mp (f ⟨ρ - 0, by omega⟩).isLt
      | succ d ih =>
        intro hd
        have hlt : f ⟨ρ - (d + 1), by omega⟩ < f ⟨ρ - d, by omega⟩ :=
          hf_strict (Fin.mk_lt_mk.mpr (by omega))
        have hnext := ih (by omega)
        have hv : (f ⟨ρ - (d + 1), by omega⟩).val < ρ - d := lt_of_lt_of_le hlt hnext
        omega
    intro i
    have h1 := hlower i.val i.isLt
    have hd : ρ - i.val ≤ ρ := Nat.sub_le ρ i.val
    have h2 := hupper (ρ - i.val) hd
    have hsub : ρ - (ρ - i.val) = i.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt)
    simp only [hsub] at h2
    exact Fin.ext (le_antisymm h2 h1)
  intro i
  rw [hf i, hf_id i]

end EigenmatrixIdentification

end Papers.arxiv_1803_10797
