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

public import Papers.arxiv_1809_00828.MultiLevelHpOverlay

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 2D and 3D Hanging-Node Multiplicity Impossibility for Multi-Level `hp` Overlay Meshes

Proves that on locally refined 2D (`hangingEdgeMesh2D`) and 3D (`hangingFaceMesh3D`) multi-level
`hp` overlay meshes with arbitrary hanging nodes, boundary deactivation forces every block family
spanning `Q_p` (or even constants) on each leaf to place the coarse interface corner hat in at
least `2^K + 1 > 4` (2D) or `4^K + 1 > 8` (3D; `≥ 65` at depth 3) leaf blocks (see README
Formalization Notes §2).

## Source correspondence

- `preconditioning/preconditioning.tex` (Section 3.2, line 82; Table 3) of `arXiv:1809.00828v1`.
-/

public section

namespace Papers.arxiv_1809_00828

/-! ### 3. 2D and 3D Hanging-Node Multiplicity Impossibility -/

/-- Uniform `K`-level $2^d$-refinement tree on a single base cell. -/
def uniformTreeD (d : ℕ) : ℕ → CellTreeD d
  | 0 => .leaf
  | K + 1 => .node fun _ ↦ uniformTreeD d K

private theorem uniformTreeD_isLeafPath_iff {d K : ℕ} {p : List (Fin d → Bool)} :
    (uniformTreeD d K).isLeafPath p = true ↔ p.length = K := by
  induction K generalizing p with
  | zero => cases p <;> simp [uniformTreeD]
  | succ K ih =>
    cases p with
    | nil => simp [uniformTreeD]
    | cons b rest => simpa [uniformTreeD] using ih

/-- 2D and 3D hanging-interface overlay meshes (`[0,1]^d` unrefined,
`[1,2] × [0,1]^{d-1}` uniformly refined `K` times). -/
def hangingEdgeMesh2D (K : ℕ) : OverlayMesh 2 ![2, 1] :=
  ⟨by decide, fun b ↦ if (b 0).val = 0 then .leaf else uniformTreeD 2 K⟩

/-- 3D hanging-face overlay mesh (`[0,1]^3` unrefined, `[1,2] × [0,1]^2` refined `K` times). -/
def hangingFaceMesh3D (K : ℕ) : OverlayMesh 3 ![2, 1, 1] :=
  ⟨by decide, fun b ↦ if (b 0).val = 0 then .leaf else uniformTreeD 3 K⟩

/-- General `(d + 1)`-dimensional coarse unrefined leaf `[0, 1]^{d + 1}`. -/
def coarseLeafD {d : ℕ} (N₀ : Fin (d + 1) → ℕ) (hN₀ : ∀ k, 0 < N₀ k) :
    OverlayCell (d + 1) N₀ := ⟨fun k ↦ ⟨0, hN₀ k⟩, []⟩

/-- General `(d + 1)`-dimensional fine level-`K` leaf adjacent to `{1} × [0, 1]^d`. -/
def fineAdjD {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2) (hNk : ∀ k : Fin d, N₀ k.succ = 1)
    (K : ℕ) (m : Fin d → Fin (2 ^ K)) : OverlayCell (d + 1) N₀ :=
  ⟨Fin.cons ⟨1, by omega⟩ fun k ↦ ⟨0, by rw [hNk k]; omega⟩,
    dyadicPathD K (Fin.cons (2 ^ K) fun k ↦ (m k).val)⟩

private theorem overlayCell_idx_dyadicPathD {d : ℕ} {N₀ : Fin d → ℕ} (b : ∀ k, Fin (N₀ k))
    (K : ℕ) (j : Fin d → ℕ) (k : Fin d) (hb : j k / 2 ^ K = (b k).val) :
    (OverlayCell.mk b (dyadicPathD K j)).idx k = j k := by
  simp only [OverlayCell.idx_def, OverlayCell.coordCell_def, LeafCell1D.idx_def, dyadicPathD_map,
    ← hb]
  exact foldl_dyadicPath_cancel K (j k)

private theorem fineAdjD_inj {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2)
    (hNk : ∀ k : Fin d, N₀ k.succ = 1) (K : ℕ) :
    Function.Injective (fineAdjD hN0 hNk K) := fun m₁ m₂ h ↦ funext fun k ↦ Fin.ext <| by
  have hi := congrArg (fun T : OverlayCell (d + 1) N₀ ↦ T.idx k.succ) h
  have h1 : (fineAdjD hN0 hNk K m₁).idx k.succ = (m₁ k).val :=
    overlayCell_idx_dyadicPathD _ K _ k.succ (Nat.div_eq_of_lt (m₁ k).isLt)
  have h2 : (fineAdjD hN0 hNk K m₂).idx k.succ = (m₂ k).val :=
    overlayCell_idx_dyadicPathD _ K _ k.succ (Nat.div_eq_of_lt (m₂ k).isLt)
  omega

private theorem hatBasis1D_at_one_ne_zero {ℓ c : ℕ} (h : hatBasis1D ℓ c 1 ≠ 0) : c = 2 ^ ℓ := by
  rw [hatBasis1D_def, mul_one] at h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (hat1D_ne_zero_iff.mp h)
  have h1 : 2 ^ ℓ < c + 1 := by exact_mod_cast (by push_cast; linarith :
    ((2 ^ ℓ : ℕ) : ℝ) < ((c + 1 : ℕ) : ℝ))
  have h2 : c < 2 ^ ℓ + 1 := by exact_mod_cast (by push_cast; linarith :
    (c : ℝ) < ((2 ^ ℓ + 1 : ℕ) : ℝ))
  omega

private theorem bubble1D_at_one_eq_zero (ℓ c deg : ℕ) : bubble1D ℓ c deg 1 = 0 := by
  apply bubble1D_eq_zero_of_not_mem_Ioo; rintro ⟨h1, h2⟩
  simp only [leftCoord_def, rightCoord_def] at h1 h2
  have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  rw [div_lt_iff₀ h2l, one_mul] at h1
  rw [lt_div_iff₀ h2l, one_mul] at h2
  have h1' : c < 2 ^ ℓ := by exact_mod_cast h1
  have h2' : 2 ^ ℓ < c + 1 := by exact_mod_cast h2
  omega

private theorem hatBasis1D_nz_on_Ioo_unit {r c : ℕ} {y : ℝ} (hy : y ∈ Set.Ioo 0 1)
    (hnz : hatBasis1D r c y ≠ 0) : ∃ jk : ℕ, jk < 2 ^ r ∧ (jk = c ∨ (0 < c ∧ jk + 1 = c)) := by
  rw [hatBasis1D_def] at hnz
  obtain ⟨hlo, _⟩ := abs_lt.mp (hat1D_ne_zero_iff.mp hnz)
  have hpos : 0 < 2 ^ r := by positivity
  rcases lt_trichotomy c (2 ^ r) with hlt | rfl | hgt
  · exact ⟨c, hlt, Or.inl rfl⟩
  · exact ⟨2 ^ r - 1, Nat.sub_lt hpos zero_lt_one, Or.inr ⟨hpos, by omega⟩⟩
  · have h1 : (2 : ℝ) ^ r + 1 ≤ c := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    have h2 : (2 : ℝ) ^ r * y < (2 : ℝ) ^ r := mul_lt_of_lt_one_right (by positivity) hy.2
    linarith

private theorem hanging_interface_level_zero {d : ℕ} {N₀ : Fin (d + 1) → ℕ}
    (mesh : OverlayMesh (d + 1) N₀) (hleaf : ∀ b, (b 0).val = 0 → mesh.trees b = .leaf)
    {ℓ : ℕ} {j : Fin (d + 1) → ℕ} (hj0 : j 0 = 2 ^ ℓ - 1) (hj_ok : ∀ k, j k < N₀ k * 2 ^ ℓ)
    (hhas : hasOverlayCell mesh ℓ j = true) : ℓ = 0 := by
  have hdiv0 : j 0 / 2 ^ ℓ = 0 :=
    Nat.div_eq_of_lt (by rw [hj0]; exact Nat.sub_lt (by positivity) zero_lt_one)
  have hlt : ∀ k, j k / 2 ^ ℓ < N₀ k :=
    fun k ↦ Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj_ok k)
  rw [hasOverlayCell_def, dite_eq_left hlt, hleaf _ (by simpa using hdiv0)] at hhas
  cases hℓ : ℓ with
  | zero => rfl
  | succ n =>
    rw [hℓ] at hhas
    have hne : dyadicPathD (n + 1) j ≠ [] := fun h ↦ by
      have := congrArg List.length h; rw [dyadicPathD_length] at this; simp at this
    cases hpath : dyadicPathD (n + 1) j with
    | nil => exact absurd hpath hne
    | cons _ _ => rw [hpath] at hhas; simp at hhas

/-- Canonical `(p + 1)^d` coarse level-0 active basis functions on `{1} × (0, 1)^d`. -/
def coarseHyperplaneActive {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (p : ℕ)
    (idx : Fin d → Fin (p + 1)) : OverlayBasisId (d + 1) N₀ p :=
  let S : Finset (Fin (d + 1)) :=
    (Finset.univ.filter fun k : Fin d ↦ 2 ≤ (idx k).val).image Fin.succ
  if S = ∅ then .hat 0 (Fin.cons 1 fun k ↦ (idx k).val)
  else .mode 0 S (Fin.cons 1 fun k ↦ if 2 ≤ (idx k).val then 0 else (idx k).val)
    (Fin.cons 0 fun k ↦ if 2 ≤ (idx k).val then (idx k).val - 2 else 0)

/-- Coarse level-0 corner hat function centered at `(1, 0, ..., 0)` on `{1} × [0, 1]^d`. -/
def coarseCornerHatD {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (p : ℕ) : OverlayBasisId (d + 1) N₀ p :=
  .hat 0 (Fin.cons 1 fun _ ↦ 0)

private theorem coarseHyperplaneActive_eval {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (p : ℕ)
    (idx : Fin d → Fin (p + 1)) (y : Fin d → ℝ) :
    overlayBasis (coarseHyperplaneActive (N₀ := N₀) p idx) (Fin.cons 1 y) =
      ∏ k : Fin d, f1dUnit (idx k).val (y k) := by
  have hhat1 : hatBasis1D 0 1 1 = 1 := by simp [hatBasis1D_def, hat1D_zero]
  rw [coarseHyperplaneActive]; split_ifs with hS
  · rw [overlayBasis_hat, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hhat1, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (idx k).val < 2 := by
      by_contra h
      have hmem : k.succ ∈ (Finset.univ.filter fun j : Fin d ↦ 2 ≤ (idx j).val).image Fin.succ :=
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
      rw [hS] at hmem; simp at hmem
    rcases (by omega : (idx k).val = 0 ∨ (idx k).val = 1) with h0 | h1
    · rw [h0, f1dUnit_zero]
    · rw [h1, f1dUnit_one]
  · rw [overlayBasis_mode, Fin.prod_univ_succ]
    have h0ns : (0 : Fin (d + 1)) ∉ (Finset.univ.filter fun j : Fin d ↦ 2 ≤ (idx j).val).image
        Fin.succ := by simp
    simp only [h0ns, ↓reduceIte, Fin.cons_zero, Fin.cons_succ, hhat1, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hmem : k.succ ∈ (Finset.univ.filter fun j : Fin d ↦ 2 ≤ (idx j).val).image Fin.succ ↔
        2 ≤ (idx k).val := by simp [Fin.succ_inj]
    by_cases hk : 2 ≤ (idx k).val
    · rw [ite_eq_left (hmem.mpr hk), ite_eq_left hk, ite_eq_left hk, f1dUnit_of_two_le hk]
    · rw [ite_eq_right (mt hmem.mp hk), ite_eq_right hk]
      rcases (by omega : (idx k).val = 0 ∨ (idx k).val = 1) with h0 | h1
      · rw [h0, f1dUnit_zero]
      · rw [h1, f1dUnit_one]

private theorem coarseHyperplaneActive_inj {d : ℕ} {N₀ : Fin (d + 1) → ℕ} {p : ℕ} (hp : 1 ≤ p) :
    Function.Injective (coarseHyperplaneActive (d := d) (N₀ := N₀) p) := fun i j hij ↦ by
  have hli := (prod_f1dUnit_linearIndependent (d := d) p hp (fun _ ↦ le_rfl)
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)).injective
  exact hli (funext fun y ↦ by
    change (∏ k : Fin d, f1dUnit (i k).val (y k).1) = ∏ k : Fin d, f1dUnit (j k).val (y k).1
    rw [← coarseHyperplaneActive_eval (N₀ := N₀) p i, ← coarseHyperplaneActive_eval (N₀ := N₀) p j,
      hij])

/-- The coarse corner hat `coarseCornerHatD p` is always active on any hanging-hyperplane mesh. -/
theorem coarseCornerHatD_active {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2)
    (hNk : ∀ k : Fin d, N₀ k.succ = 1) (mesh : OverlayMesh (d + 1) N₀) (p : ℕ) :
    isActiveOverlayBasis mesh p (coarseCornerHatD p) := by
  rw [coarseCornerHatD, isActiveOverlayBasis_hat, isActiveOverlayVertex_def]
  refine ⟨fun k ↦ by cases k using Fin.cases with | zero => simp [hN0] | succ k => simp [hNk],
    Or.inl rfl, fun j hj ↦ ?_⟩
  have hlt : ∀ k, j k / 2 ^ 0 < N₀ k :=
    fun k ↦ by simpa using (mem_incidentVertexCells_iff.mp hj k).1
  rw [hasOverlayCell_def, dite_eq_left hlt]; simp

private theorem hangingHyperplane_boundary_deactivation {d : ℕ} {N₀ : Fin (d + 1) → ℕ}
    (hN0 : N₀ 0 = 2) (hNk : ∀ k : Fin d, N₀ k.succ = 1) (mesh : OverlayMesh (d + 1) N₀)
    (hleaf : ∀ b, (b 0).val = 0 → mesh.trees b = .leaf) (p : ℕ) (hp : 1 ≤ p)
    (Φ : ActiveOverlayBasis mesh p) (y : Fin d → ℝ) (hy : ∀ k, y k ∈ Set.Ioo (0 : ℝ) 1)
    (hnz : overlayBasis Φ.1 (Fin.cons 1 y) ≠ 0) :
    ∃ idx : Fin d → Fin (p + 1), Φ.1 = coarseHyperplaneActive p idx := by
  classical
  rcases hΦ : Φ.1 with ⟨ℓ, v⟩ | ⟨ℓ, S, coord, deg⟩
  · have hact : isActiveOverlayVertex mesh ℓ v := by simpa [hΦ] using Φ.2
    rw [isActiveOverlayVertex_def] at hact
    have hv0 : v 0 = 2 ^ ℓ := hatBasis1D_at_one_ne_zero fun h0 ↦ hnz <| by
      rw [hΦ, overlayBasis_hat, Fin.prod_univ_succ]; simp [h0]
    have h1d : ∀ k : Fin d, ∃ jk, jk < 2 ^ ℓ ∧
        (jk = v k.succ ∨ (0 < v k.succ ∧ jk + 1 = v k.succ)) :=
      fun k ↦ hatBasis1D_nz_on_Ioo_unit (hy k) fun h0 ↦ hnz <| by
        rw [hΦ, overlayBasis_hat, Fin.prod_univ_succ]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by simpa using h0))
    choose jk hjk using h1d
    let j : Fin (d + 1) → ℕ := Fin.cons (2 ^ ℓ - 1) jk
    have hj_mem : j ∈ incidentVertexCells N₀ ℓ v := mem_incidentVertexCells_iff.mpr fun k ↦ by
      cases k using Fin.cases with
      | zero =>
        have h2pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
        refine ⟨?_, Or.inr ⟨by rw [hv0]; exact h2pos, by simp [j, hv0]; omega⟩⟩
        simp only [j, Fin.cons_zero, hN0]; omega
      | succ k => simp only [j, Fin.cons_succ, hNk k, one_mul]; exact hjk k
    obtain rfl := hanging_interface_level_zero mesh hleaf rfl
      (fun k ↦ (mem_incidentVertexCells_iff.mp hj_mem k).1) (hact.2.2 j hj_mem)
    have hvk_le : ∀ k : Fin d, v k.succ ≤ 1 := fun k ↦ by
      have := hact.1 k.succ; rw [hNk k] at this; simpa using this
    let idx : Fin d → Fin (p + 1) := fun k ↦ ⟨v k.succ, by have := hvk_le k; omega⟩
    refine ⟨idx, ?_⟩; rw [coarseHyperplaneActive]
    have hS0 : (Finset.univ.filter fun k : Fin d ↦ 2 ≤ (idx k).val).image Fin.succ = ∅ := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro a ha _; have := hvk_le a; simp [idx] at ha; omega
    simp only [hS0, ↓reduceIte]; congr 1
    ext k; cases k using Fin.cases with | zero => simpa using hv0 | succ k => rfl
  · have hact : isActiveOverlayMode mesh p ℓ S coord deg := by simpa [hΦ] using Φ.2
    rw [isActiveOverlayMode_def] at hact
    have h0ns : (0 : Fin (d + 1)) ∉ S := fun h0S ↦ hnz <| by
      rw [hΦ, overlayBasis_mode, Fin.prod_univ_succ]
      simp [h0S, bubble1D_at_one_eq_zero]
    have hc0 : coord 0 = 2 ^ ℓ := hatBasis1D_at_one_ne_zero fun h0 ↦ hnz <| by
      rw [hΦ, overlayBasis_mode, Fin.prod_univ_succ]; simp [h0ns, h0]
    have h1d : ∀ k : Fin d, ∃ jk, jk < 2 ^ ℓ ∧ (k.succ ∈ S → jk = coord k.succ) ∧
        (k.succ ∉ S → jk = coord k.succ ∨ (0 < coord k.succ ∧ jk + 1 = coord k.succ)) := fun k ↦ by
      by_cases hk : k.succ ∈ S
      · exact ⟨coord k.succ, by have := hact.2.1 k.succ hk; rw [hNk k, one_mul] at this; exact this,
          fun _ ↦ rfl, fun h ↦ absurd hk h⟩
      · obtain ⟨jk, hlt, hinc⟩ := hatBasis1D_nz_on_Ioo_unit (hy k) fun h0 ↦ hnz <| by
          rw [hΦ, overlayBasis_mode, Fin.prod_univ_succ]
          exact mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ k) (by simpa [hk] using h0))
        exact ⟨jk, hlt, fun h ↦ absurd h hk, fun _ ↦ hinc⟩
    choose jk hjk using h1d
    let j : Fin (d + 1) → ℕ := Fin.cons (2 ^ ℓ - 1) jk
    have hj_mem : j ∈ incidentModeCells N₀ ℓ S coord := mem_incidentModeCells_iff.mpr
      ⟨fun k hk ↦ by
        cases k using Fin.cases with
        | zero => exact absurd hk h0ns
        | succ k => exact (hjk k).2.1 hk,
       fun k hk ↦ by cases k using Fin.cases with
         | zero =>
           have h2pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
           refine ⟨?_, Or.inr ⟨by rw [hc0]; exact h2pos, by simp [j, hc0]; omega⟩⟩
           simp only [j, Fin.cons_zero, hN0]; omega
         | succ k =>
           simp only [j, Fin.cons_succ, hNk k, one_mul]; exact ⟨(hjk k).1, (hjk k).2.2 hk⟩⟩
    obtain rfl := hanging_interface_level_zero mesh hleaf rfl (fun k ↦ by
      cases k using Fin.cases with
      | zero => exact (mem_incidentModeCells_iff.mp hj_mem).2 0 h0ns |>.1
      | succ k => simp only [j, Fin.cons_succ, hNk k, one_mul]; exact (hjk k).1)
      (hact.2.2.2.2.2.1 j hj_mem)
    let idx : Fin d → Fin (p + 1) := fun k ↦ if hk : k.succ ∈ S then
      ⟨deg k.succ + 2, by have := hact.2.2.2.1 k.succ hk; omega⟩
      else ⟨coord k.succ, by have := hact.2.2.1 k.succ hk; rw [hNk k] at this; simp at this; omega⟩
    have hS_eq : (Finset.univ.filter fun k : Fin d ↦ 2 ≤ (idx k).val).image Fin.succ = S := by
      ext k; cases k using Fin.cases with
      | zero => simp [h0ns]
      | succ k =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_inj,
          exists_eq_right]
        by_cases hk : k.succ ∈ S
        · simp [idx, hk]
        · have := hact.2.2.1 k.succ hk; rw [hNk k] at this; simp [idx, hk]; simp at this; omega
    have hSne : (Finset.univ.filter fun k : Fin d ↦ 2 ≤ (idx k).val).image Fin.succ ≠ ∅ := by
      rw [hS_eq]; exact Finset.Nonempty.ne_empty hact.1
    refine ⟨idx, ?_⟩; rw [coarseHyperplaneActive]; rw [ite_eq_right hSne, hS_eq]; congr 1
    · funext k; cases k using Fin.cases with
      | zero => simpa using hc0
      | succ k =>
        by_cases hk : k.succ ∈ S
        · have hck := hact.2.1 k.succ hk; rw [hNk k] at hck; simp at hck
          simp [idx, hk, hck]
        · have := hact.2.2.1 k.succ hk; rw [hNk k] at this; simp at this
          simp [idx, hk, show ¬ 2 ≤ coord k.succ by omega]
    · funext k; cases k using Fin.cases with
      | zero => exact hact.2.2.2.2.1 0 h0ns
      | succ k =>
        by_cases hk : k.succ ∈ S
        · simp [idx, hk]
        · have := hact.2.2.1 k.succ hk; rw [hNk k] at this; simp at this
          rw [hact.2.2.2.2.1 k.succ hk]; simp [idx, hk, show ¬ 2 ≤ coord k.succ by omega]

private theorem degreeOf_prod_one_sub_X {d : ℕ} (s : Finset (Fin d)) (j : Fin (d + 1)) :
    (∏ k ∈ s, ((1 : MvPolynomial (Fin (d + 1)) ℝ) - MvPolynomial.X k.succ)).degreeOf j ≤
      if ∃ k ∈ s, k.succ = j then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks]; refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    have h1 : ((1 : MvPolynomial (Fin (d + 1)) ℝ) - MvPolynomial.X k.succ).degreeOf j ≤
        if k.succ = j then 1 else 0 := by
      rw [sub_eq_add_neg]; refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le (by simp) ?_)
      rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
      by_cases hkj : k.succ = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    have h2 := ih; by_cases hk : k.succ = j <;> by_cases hex : ∃ a ∈ s, a.succ = j
    · rcases hex with ⟨a, ha, hae⟩
      exact absurd (Fin.succ_injective _ (hk.trans hae.symm)) (fun h ↦ hks (h ▸ ha))
    · simp [hk, hex] at h1 h2 ⊢; omega
    · simp [hk, hex] at h1 h2 ⊢; omega
    · simp [hk, hex] at h1 h2 ⊢; omega

private theorem pigeonhole_finset {ι α : Type*} [DecidableEq α] (S : Finset ι) (T : Finset α)
    (f : ι → α) (hf : ∀ i ∈ S, f i ∈ T) (B : ℕ) (hcard : B * T.card < S.card) :
    ∃ a ∈ T, B < (S.filter fun i ↦ f i = a).card := by
  by_contra h; push Not at h
  have hle : S.card ≤ T.card * B := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
    exact (Finset.sum_le_sum fun a ha ↦ h a ha).trans (by simp)
  rw [mul_comm] at hle; omega

private theorem fineAdjD_box {d : ℕ} {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2)
    (hNk : ∀ k : Fin d, N₀ k.succ = 1) (K : ℕ) (m : Fin d → Fin (2 ^ K)) (y : Fin d → ℝ)
    (hy : ∀ k, y k ∈ Set.Icc (leftCoord K (m k).val) (rightCoord K (m k).val)) :
    Fin.cons 1 y ∈ overlayBox (fineAdjD hN0 hNk K m) := mem_overlayBox_iff.mpr fun k ↦ by
  have hlev : (fineAdjD hN0 hNk K m).level = K := by simp [fineAdjD]
  cases k using Fin.cases with
  | zero =>
    have hi0 : (fineAdjD hN0 hNk K m).idx 0 = 2 ^ K :=
      overlayCell_idx_dyadicPathD _ _ _ _ (Nat.div_self (Nat.two_pow_pos K))
    simp only [Fin.cons_zero, hlev, hi0, leftCoord_def, rightCoord_def]
    have h2k : (2 : ℝ) ^ K ≠ 0 := by positivity
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ K := by positivity
    push_cast
    exact ⟨by rw [div_self h2k], by rw [add_div, div_self h2k]; linarith⟩
  | succ k =>
    have hik : (fineAdjD hN0 hNk K m).idx k.succ = (m k).val :=
      overlayCell_idx_dyadicPathD _ _ _ _ (Nat.div_eq_of_lt (m k).isLt)
    rw [Fin.cons_succ, hlev, hik]; exact hy k

private theorem impossibility_hyperplane_trace {d K p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (hK : 2 ≤ K)
    {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2) (hNk : ∀ k : Fin d, N₀ k.succ = 1)
    (mesh : OverlayMesh (d + 1) N₀)
    (hleaf : ∀ b, (b 0).val = 0 → mesh.trees b = .leaf)
    (hunif : ∀ b, (b 0).val ≠ 0 → mesh.trees b = uniformTreeD (d + 1) K)
    (blocks : OverlayCell (d + 1) N₀ → Finset (ActiveOverlayBasis mesh p))
    (hspan : ∀ T ∈ overlayLeaves mesh, ∀ P : MvPolynomial (Fin (d + 1)) ℝ,
      (∀ k, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T, x 0 = 1 →
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis mesh p :=
      ⟨coarseCornerHatD p, coarseCornerHatD_active hN0 hNk mesh p⟩
    (2 ^ d) ^ K + 1 ≤ ((overlayLeaves mesh).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      2 ^ (d + 1) < ((overlayLeaves mesh).filter fun T ↦ Φ₀ ∈ blocks T).card := by
  classical
  let Φ₀ : ActiveOverlayBasis mesh p := ⟨coarseCornerHatD p, coarseCornerHatD_active hN0 hNk mesh p⟩
  let P_d : MvPolynomial (Fin (d + 1)) ℝ :=
    MvPolynomial.X 0 * ∏ k : Fin d, (1 - MvPolynomial.X k.succ)
  have hdeg : ∀ j, P_d.degreeOf j ≤ p := fun j ↦ by
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin (d + 1)) ℝ).degreeOf j =
        if j = 0 then 1 else 0 := MvPolynomial.degreeOf_X j 0
    have hprod := degreeOf_prod_one_sub_X (Finset.univ : Finset (Fin d)) j
    have h1 := (MvPolynomial.degreeOf_mul_le j _ _).trans (add_le_add hx.le hprod)
    cases j using Fin.cases with
    | zero =>
      have h1' : P_d.degreeOf 0 ≤ 1 := by simpa [P_d] using h1
      omega
    | succ k =>
      have h1' : P_d.degreeOf k.succ ≤ 1 := by simpa [P_d] using h1
      omega
  have hhit : ∀ T ∈ overlayLeaves mesh, ∀ a b : Fin d → ℝ,
      (∀ k, 0 ≤ a k ∧ a k < b k ∧ b k ≤ 1) →
      (∀ y : Fin d → ℝ, (∀ k, y k ∈ Set.Ioo (a k) (b k)) → Fin.cons 1 y ∈ overlayBox T) →
      Φ₀ ∈ blocks T := by
    intro T hT a b hab hbox
    obtain ⟨c, hc⟩ := hspan T hT P_d hdeg
    let w : (Fin d → Fin (p + 1)) → ℝ := fun idx ↦
      ∑ Φ : blocks T, if Φ.1.1 = coarseHyperplaneActive p idx then c Φ else 0
    have hlin : ∑ idx : (Fin d → Fin (p + 1)), (w idx - if idx = 0 then 1 else 0) •
        (fun y : (∀ k : Fin d, Set.Ioo (a k) (b k)) ↦
          ∏ k : Fin d, f1dUnit (idx k).val (y k).1) = 0 := by
      ext y; let yr : Fin d → ℝ := fun k ↦ (y k).1
      have hyab : ∀ k, yr k ∈ Set.Ioo (a k) (b k) := fun k ↦ (y k).2
      have hy01 : ∀ k, yr k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
        ⟨(hab k).1.trans_lt (hyab k).1, (hyab k).2.trans_le (hab k).2.2⟩
      have hcy := hc (Fin.cons 1 yr) (hbox yr hyab) rfl
      have hpeval : MvPolynomial.eval (Fin.cons 1 yr) P_d = ∏ k : Fin d, f1dUnit 0 (yr k) := by
        simp only [P_d, map_mul, map_prod, map_sub, map_one, MvPolynomial.eval_X, Fin.cons_zero,
          Fin.cons_succ, one_mul]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [f1dUnit_zero]
          exact (hatBasis1D_zero_unit ⟨(hy01 k).1.le, (hy01 k).2.le⟩).1.symm
      have hre : ∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 (Fin.cons 1 yr) =
          ∑ idx : (Fin d → Fin (p + 1)), w idx * ∏ k : Fin d, f1dUnit (idx k).val (yr k) := by
        have hpart : ∀ Φ : blocks T, c Φ * overlayBasis Φ.1.1 (Fin.cons 1 yr) =
            ∑ idx : (Fin d → Fin (p + 1)),
              (if Φ.1.1 = coarseHyperplaneActive p idx then c Φ else 0) *
                ∏ k : Fin d, f1dUnit (idx k).val (yr k) := fun Φ ↦ by
          by_cases hnz : overlayBasis Φ.1.1 (Fin.cons 1 yr) = 0
          · rw [hnz, mul_zero]; symm; refine Finset.sum_eq_zero fun idx _ ↦ ?_
            split_ifs with heq
            · rw [← coarseHyperplaneActive_eval (N₀ := N₀) p idx yr, ← heq, hnz, mul_zero]
            · simp
          · obtain ⟨idx₀, hidx₀⟩ := hangingHyperplane_boundary_deactivation hN0 hNk mesh hleaf p hp
              Φ.1 yr hy01 hnz
            rw [Finset.sum_eq_single idx₀]
            · simp [hidx₀, coarseHyperplaneActive_eval]
            · intro idx _ hne; simp [hidx₀, show coarseHyperplaneActive p idx₀ ≠
                coarseHyperplaneActive (N₀ := N₀) p idx from
                fun h ↦ hne (coarseHyperplaneActive_inj hp h).symm]
            · intro h; exact absurd (Finset.mem_univ idx₀) h
        simp_rw [hpart]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun idx _ ↦ by simp [w, Finset.sum_mul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change ∑ idx, (w idx - if idx = 0 then 1 else 0) *
        ∏ k : Fin d, f1dUnit (idx k).val (yr k) = 0
      simp only [sub_mul, Finset.sum_sub_distrib, ← hre, hcy, hpeval]
      rw [Finset.sum_eq_single 0 (fun idx _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
      simp
    have hw0 := (Fintype.linearIndependent_iff).mp (prod_f1dUnit_linearIndependent p hp
      (fun k ↦ (hab k).1) (fun k ↦ (hab k).2.1) (fun k ↦ (hab k).2.2)) _ hlin 0
    simp only [↓reduceIte, sub_eq_zero] at hw0
    have h0eq : coarseHyperplaneActive (N₀ := N₀) p (0 : Fin d → Fin (p + 1)) =
        coarseCornerHatD p := by
      rw [coarseHyperplaneActive]; simp [coarseCornerHatD]
    by_contra hnot
    have h0 : w 0 = 0 := Finset.sum_eq_zero fun Φ _ ↦
      ite_eq_right_iff.mpr fun heq ↦ (hnot <| by
        have : Φ.1 = Φ₀ := Subtype.ext (heq.trans h0eq); exact this ▸ Φ.2).elim
    linarith
  let coarseT := coarseLeafD N₀ mesh.hN₀
  have hcoarse_mem : coarseT ∈ overlayLeaves mesh := by
    rw [mem_overlayLeaves_iff]; simp [coarseT, coarseLeafD, hleaf]
  have hfine_mem : ∀ m, fineAdjD hN0 hNk K m ∈ overlayLeaves mesh := fun m ↦ by
    rw [mem_overlayLeaves_iff]
    simp [fineAdjD, hunif, uniformTreeD_isLeafPath_iff]
  let fineSet : Finset (OverlayCell (d + 1) N₀) := Finset.univ.image (fineAdjD hN0 hNk K)
  let leavesSet : Finset (OverlayCell (d + 1) N₀) := insert coarseT fineSet
  have hsub : leavesSet ⊆ (overlayLeaves mesh).filter fun T ↦ Φ₀ ∈ blocks T := by
    intro T hT; simp only [leavesSet, fineSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hT
    rw [Finset.mem_filter]; rcases hT with rfl | ⟨m, rfl⟩
    · refine ⟨hcoarse_mem, hhit _ hcoarse_mem (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ ⟨le_rfl, zero_lt_one, le_rfl⟩) fun y hy ↦ mem_overlayBox_iff.mpr fun k ↦ ?_⟩
      cases k using Fin.cases with
      | zero =>
        simp [coarseT, coarseLeafD, OverlayCell.idx_def, OverlayCell.coordCell_def,
          LeafCell1D.idx_def, leftCoord_def, rightCoord_def]
      | succ k =>
        simp [coarseT, coarseLeafD, OverlayCell.idx_def, OverlayCell.coordCell_def,
          LeafCell1D.idx_def, leftCoord_def, rightCoord_def, (hy k).1.le, (hy k).2.le]
    · refine ⟨hfine_mem m, hhit _ (hfine_mem m) (fun k ↦ leftCoord K (m k).val)
        (fun k ↦ rightCoord K (m k).val) (fun k ↦ ⟨by rw [leftCoord_def]; positivity,
          leftCoord_lt_rightCoord K (m k).val,
          by rw [rightCoord_def, div_le_one (by positivity)]; exact_mod_cast (m k).isLt⟩)
        fun y hy ↦ fineAdjD_box hN0 hNk K m y fun k ↦ ⟨(hy k).1.le, (hy k).2.le⟩⟩
  have hnc : coarseT ∉ fineSet := by
    simp only [fineSet, Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨m, hm⟩
    have := congrArg (fun T : OverlayCell (d + 1) N₀ ↦ (T.base 0).val) hm
    simp [coarseT, coarseLeafD, fineAdjD] at this
  have hcard : leavesSet.card = (2 ^ d) ^ K + 1 := by
    dsimp only [leavesSet, fineSet]
    rw [Finset.card_insert_of_notMem hnc,
      Finset.card_image_of_injective _ (fineAdjD_inj hN0 hNk K), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm K d, pow_mul]
  have hle := hcard ▸ Finset.card_le_card hsub
  have hpow_gt : 2 ^ (d + 1) < (2 ^ d) ^ K + 1 := by
    have hpow2 : 2 ^ (d + 1) ≤ (2 ^ d) ^ K := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by nlinarith)
    omega
  exact ⟨hle, lt_of_lt_of_le hpow_gt hle⟩

private theorem impossibility_hyperplane_const {d K p : ℕ} (hp : 1 ≤ p)
    {N₀ : Fin (d + 1) → ℕ} (hN0 : N₀ 0 = 2) (hNk : ∀ k : Fin d, N₀ k.succ = 1)
    (mesh : OverlayMesh (d + 1) N₀)
    (hleaf : ∀ b, (b 0).val = 0 → mesh.trees b = .leaf)
    (hunif : ∀ b, (b 0).val ≠ 0 → mesh.trees b = uniformTreeD (d + 1) K)
    (hK : 2 ^ (d + 1) * (p + 1) ^ d < (2 ^ d) ^ K)
    (blocks : OverlayCell (d + 1) N₀ → Finset (ActiveOverlayBasis mesh p))
    (hspan : ∀ T ∈ overlayLeaves mesh, ∃ c : blocks T → ℝ,
      ∀ x ∈ overlayBox T, (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = 1) :
    ∃ Φ : ActiveOverlayBasis mesh p,
      2 ^ (d + 1) < ((overlayLeaves mesh).filter fun T ↦ Φ ∈ blocks T).card := by
  classical
  have hfine_mem : ∀ m, fineAdjD hN0 hNk K m ∈ overlayLeaves mesh := fun m ↦ by
    rw [mem_overlayLeaves_iff]
    simp [fineAdjD, hunif, uniformTreeD_isLeafPath_iff, dyadicPathD_length]
  have hex : ∀ m : Fin d → Fin (2 ^ K), ∃ Φ : ActiveOverlayBasis mesh p,
      Φ ∈ blocks (fineAdjD hN0 hNk K m) ∧
      ∃ idx : Fin d → Fin (p + 1), Φ.1 = coarseHyperplaneActive p idx := by
    intro m
    let ym : Fin d → ℝ := fun k ↦ (leftCoord K (m k).val + rightCoord K (m k).val) / 2
    have hym_mem : ∀ k, ym k ∈ Set.Ioo (leftCoord K (m k).val) (rightCoord K (m k).val) := by
      intro k; dsimp only [ym]
      have hlt := leftCoord_lt_rightCoord K (m k).val; exact ⟨by linarith, by linarith⟩
    have hym_u : ∀ k, ym k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
      ⟨lt_of_le_of_lt (by rw [leftCoord_def]; positivity) (hym_mem k).1,
       lt_of_lt_of_le (hym_mem k).2
         (by rw [rightCoord_def, div_le_one (by positivity)]; exact_mod_cast (m k).isLt)⟩
    have hbox : Fin.cons 1 ym ∈ overlayBox (fineAdjD hN0 hNk K m) :=
      fineAdjD_box hN0 hNk K m ym fun k ↦ ⟨(hym_mem k).1.le, (hym_mem k).2.le⟩
    obtain ⟨c, hc⟩ := hspan _ (hfine_mem m)
    have h1 := hc (Fin.cons 1 ym) hbox
    have hne : ∃ Φ : blocks (fineAdjD hN0 hNk K m), overlayBasis Φ.1.1 (Fin.cons 1 ym) ≠ 0 := by
      by_contra h; push Not at h
      have : ∑ Φ : blocks (fineAdjD hN0 hNk K m), c Φ * overlayBasis Φ.1.1 (Fin.cons 1 ym) = 0 :=
        Finset.sum_eq_zero fun Φ _ ↦ by simp [h Φ]
      linarith
    obtain ⟨Φ, hΦ⟩ := hne
    exact ⟨Φ.1, Φ.2,
      hangingHyperplane_boundary_deactivation hN0 hNk mesh hleaf p hp Φ.1 ym hym_u hΦ⟩
  choose Φ_m hΦ_mem hΦ_in using hex
  let Tset : Finset (OverlayBasisId (d + 1) N₀ p) := Finset.univ.image (coarseHyperplaneActive p)
  have hTcard : Tset.card ≤ (p + 1) ^ d := (Finset.card_image_le).trans (by simp)
  have hScard : (Finset.univ : Finset (Fin d → Fin (2 ^ K))).card = (2 ^ d) ^ K := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, mul_comm K d, pow_mul]
  obtain ⟨Ψ, _, hΨcard⟩ := pigeonhole_finset Finset.univ Tset (fun m ↦ (Φ_m m).1)
    (fun m _ ↦ let ⟨idx, hi⟩ := hΦ_in m; Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hi.symm⟩)
    (2 ^ (d + 1)) (by rw [hScard]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hTcard) hK)
  have hne : (Finset.univ.filter fun m : Fin d → Fin (2 ^ K) ↦ (Φ_m m).1 = Ψ).Nonempty :=
    Finset.card_pos.mp (Nat.zero_lt_of_lt hΨcard)
  obtain ⟨m₀, hm₀⟩ := hne
  refine ⟨Φ_m m₀, lt_of_lt_of_le hΨcard ?_⟩
  refine Finset.card_le_card_of_injOn (fineAdjD hN0 hNk K)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨hfine_mem m, ?_⟩)
    (fun _ _ _ _ h ↦ fineAdjD_inj hN0 hNk K h)
  have h1 := (Finset.mem_filter.mp hm).2; have h2 := (Finset.mem_filter.mp hm₀).2
  exact (Subtype.ext (h2.trans h1.symm)) ▸ hΦ_mem m

/-- Canonical active coarse basis function on the 2D hanging edge `{1} × (0, 1)`. -/
def coarseEdgeActive2D (p : ℕ) (i : Fin (p + 1)) : OverlayBasisId 2 ![2, 1] p :=
  coarseHyperplaneActive p (fun _ ↦ i)

/-- Canonical active coarse basis function on the 3D hanging face `{1} × (0, 1)^2`. -/
def coarseFaceActive3D (p : ℕ) (i : Fin (p + 1) × Fin (p + 1)) : OverlayBasisId 3 ![2, 1, 1] p :=
  coarseHyperplaneActive p ![i.1, i.2]

theorem hangingEdge2D_boundary_deactivation (K p : ℕ) (hp : 1 ≤ p)
    (Φ : ActiveOverlayBasis (hangingEdgeMesh2D K) p)
    (h : ∃ y ∈ Set.Ioo (0 : ℝ) 1, overlayBasis Φ.1 ![1, y] ≠ 0) :
    ∃ i : Fin (p + 1), Φ.1 = coarseEdgeActive2D p i := by
  obtain ⟨y, hy, hnz⟩ := h
  have hny : ∀ k : Fin 1, (fun _ ↦ y) k ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ hy
  have hcons : Fin.cons (1 : ℝ) (fun _ : Fin 1 ↦ y) = ![1, y] := by ext k; fin_cases k <;> rfl
  obtain ⟨idx, hidx⟩ := hangingHyperplane_boundary_deactivation rfl (fun k ↦ by fin_cases k; rfl)
    (hangingEdgeMesh2D K) (fun b hb ↦ by simp [hangingEdgeMesh2D, hb]) p hp Φ (fun _ ↦ y) hny
    (hcons ▸ hnz)
  exact ⟨idx 0, hidx.trans <|
    congrArg (coarseHyperplaneActive p) (funext fun k ↦ by fin_cases k; rfl)⟩

theorem hangingFace3D_boundary_deactivation (K p : ℕ) (hp : 1 ≤ p)
    (Φ : ActiveOverlayBasis (hangingFaceMesh3D K) p)
    (h : ∃ y₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ y₂ ∈ Set.Ioo (0 : ℝ) 1, overlayBasis Φ.1 ![1, y₁, y₂] ≠ 0) :
    ∃ i : Fin (p + 1) × Fin (p + 1), Φ.1 = coarseFaceActive3D p i := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hnz⟩ := h
  have hcons : Fin.cons (1 : ℝ) ![y₁, y₂] = ![1, y₁, y₂] := by ext k; fin_cases k <;> rfl
  obtain ⟨idx, hidx⟩ := hangingHyperplane_boundary_deactivation rfl (fun k ↦ by fin_cases k <;> rfl)
    (hangingFaceMesh3D K) (fun b hb ↦ by simp [hangingFaceMesh3D, hb]) p hp Φ ![y₁, y₂]
    (fun k ↦ by fin_cases k <;> assumption) (hcons ▸ hnz)
  exact ⟨(idx 0, idx 1), hidx.trans (congrArg (coarseHyperplaneActive p)
    (funext fun k ↦ by fin_cases k <;> rfl))⟩

theorem impossibility_2d_hangingNode_multiplicity_trace (K p : ℕ) (hp : 1 ≤ p) (hK : 2 ≤ K)
    (blocks : OverlayCell 2 ![2, 1] → Finset (ActiveOverlayBasis (hangingEdgeMesh2D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingEdgeMesh2D K), ∀ P : MvPolynomial (Fin 2) ℝ,
      (∀ k : Fin 2, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T, x 0 = 1 →
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis (hangingEdgeMesh2D K) p :=
      ⟨coarseCornerHatD p,
        coarseCornerHatD_active rfl (fun k ↦ by fin_cases k; rfl) (hangingEdgeMesh2D K) p⟩
    2 ^ K + 1 ≤ ((overlayLeaves (hangingEdgeMesh2D K)).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      4 < ((overlayLeaves (hangingEdgeMesh2D K)).filter fun T ↦ Φ₀ ∈ blocks T).card := by
  simpa using impossibility_hyperplane_trace (d := 1) le_rfl hp hK rfl
    (fun k ↦ by fin_cases k; rfl) (hangingEdgeMesh2D K)
    (fun b hb ↦ by simp [hangingEdgeMesh2D, hb])
    (fun b hb ↦ by simp [hangingEdgeMesh2D, hb]) blocks hspan

theorem impossibility_2d_hangingNode_multiplicity (K p : ℕ) (hp : 1 ≤ p) (hK : 2 ≤ K)
    (blocks : OverlayCell 2 ![2, 1] → Finset (ActiveOverlayBasis (hangingEdgeMesh2D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingEdgeMesh2D K), ∀ P : MvPolynomial (Fin 2) ℝ,
      (∀ k : Fin 2, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T,
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis (hangingEdgeMesh2D K) p :=
      ⟨coarseCornerHatD p,
        coarseCornerHatD_active rfl (fun k ↦ by fin_cases k; rfl) (hangingEdgeMesh2D K) p⟩
    2 ^ K + 1 ≤ ((overlayLeaves (hangingEdgeMesh2D K)).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      4 < ((overlayLeaves (hangingEdgeMesh2D K)).filter fun T ↦ Φ₀ ∈ blocks T).card :=
  impossibility_2d_hangingNode_multiplicity_trace K p hp hK blocks
    fun T hT P hdeg ↦ let ⟨c, hc⟩ := hspan T hT P hdeg; ⟨c, fun x hx _ ↦ hc x hx⟩

theorem impossibility_2d_hangingNode_multiplicity_const (K p : ℕ) (hp : 1 ≤ p)
    (hK : 4 * (p + 1) < 2 ^ K)
    (blocks : OverlayCell 2 ![2, 1] → Finset (ActiveOverlayBasis (hangingEdgeMesh2D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingEdgeMesh2D K), ∃ c : blocks T → ℝ,
      ∀ x ∈ overlayBox T, (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = 1) :
    ∃ Φ : ActiveOverlayBasis (hangingEdgeMesh2D K) p,
      4 < ((overlayLeaves (hangingEdgeMesh2D K)).filter fun T ↦ Φ ∈ blocks T).card := by
  simpa using impossibility_hyperplane_const (d := 1) (K := K) hp rfl
    (fun k ↦ by fin_cases k; rfl) (hangingEdgeMesh2D K)
    (fun b hb ↦ by simp [hangingEdgeMesh2D, hb]) (fun b hb ↦ by simp [hangingEdgeMesh2D, hb])
    (by simpa using hK) blocks hspan

theorem impossibility_3d_hangingNode_multiplicity_trace (K p : ℕ) (hp : 1 ≤ p) (hK : 2 ≤ K)
    (blocks : OverlayCell 3 ![2, 1, 1] → Finset (ActiveOverlayBasis (hangingFaceMesh3D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingFaceMesh3D K), ∀ P : MvPolynomial (Fin 3) ℝ,
      (∀ k : Fin 3, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T, x 0 = 1 →
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis (hangingFaceMesh3D K) p :=
      ⟨coarseCornerHatD p,
        coarseCornerHatD_active rfl (fun k ↦ by fin_cases k <;> rfl) (hangingFaceMesh3D K) p⟩
    4 ^ K + 1 ≤ ((overlayLeaves (hangingFaceMesh3D K)).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      8 < ((overlayLeaves (hangingFaceMesh3D K)).filter fun T ↦ Φ₀ ∈ blocks T).card := by
  simpa [show (2 ^ 2 : ℕ) = 4 by decide] using impossibility_hyperplane_trace (d := 2)
    (by decide) hp hK rfl (fun k ↦ by fin_cases k <;> rfl) (hangingFaceMesh3D K)
    (fun b hb ↦ by simp [hangingFaceMesh3D, hb]) (fun b hb ↦ by simp [hangingFaceMesh3D, hb])
    blocks hspan

theorem impossibility_3d_hangingNode_multiplicity (K p : ℕ) (hp : 1 ≤ p) (hK : 2 ≤ K)
    (blocks : OverlayCell 3 ![2, 1, 1] → Finset (ActiveOverlayBasis (hangingFaceMesh3D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingFaceMesh3D K), ∀ P : MvPolynomial (Fin 3) ℝ,
      (∀ k : Fin 3, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T,
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis (hangingFaceMesh3D K) p :=
      ⟨coarseCornerHatD p,
        coarseCornerHatD_active rfl (fun k ↦ by fin_cases k <;> rfl) (hangingFaceMesh3D K) p⟩
    4 ^ K + 1 ≤ ((overlayLeaves (hangingFaceMesh3D K)).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      8 < ((overlayLeaves (hangingFaceMesh3D K)).filter fun T ↦ Φ₀ ∈ blocks T).card :=
  impossibility_3d_hangingNode_multiplicity_trace K p hp hK blocks
    fun T hT P hdeg ↦ let ⟨c, hc⟩ := hspan T hT P hdeg; ⟨c, fun x hx _ ↦ hc x hx⟩

theorem impossibility_3d_hangingNode_multiplicity_depth3 (p : ℕ) (hp : 1 ≤ p)
    (blocks : OverlayCell 3 ![2, 1, 1] → Finset (ActiveOverlayBasis (hangingFaceMesh3D 3) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingFaceMesh3D 3), ∀ P : MvPolynomial (Fin 3) ℝ,
      (∀ k : Fin 3, P.degreeOf k ≤ p) → ∃ c : blocks T → ℝ, ∀ x ∈ overlayBox T,
        (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = MvPolynomial.eval x P) :
    let Φ₀ : ActiveOverlayBasis (hangingFaceMesh3D 3) p :=
      ⟨coarseCornerHatD p,
        coarseCornerHatD_active rfl (fun k ↦ by fin_cases k <;> rfl) (hangingFaceMesh3D 3) p⟩
    65 ≤ ((overlayLeaves (hangingFaceMesh3D 3)).filter fun T ↦ Φ₀ ∈ blocks T).card ∧
      8 < ((overlayLeaves (hangingFaceMesh3D 3)).filter fun T ↦ Φ₀ ∈ blocks T).card := by
  simpa using impossibility_3d_hangingNode_multiplicity 3 p hp (by decide) blocks hspan

theorem impossibility_3d_hangingNode_multiplicity_const (K p : ℕ) (hp : 1 ≤ p)
    (hK : 8 * (p + 1) ^ 2 < 4 ^ K)
    (blocks : OverlayCell 3 ![2, 1, 1] → Finset (ActiveOverlayBasis (hangingFaceMesh3D K) p))
    (hspan : ∀ T ∈ overlayLeaves (hangingFaceMesh3D K), ∃ c : blocks T → ℝ,
      ∀ x ∈ overlayBox T, (∑ Φ : blocks T, c Φ * overlayBasis Φ.1.1 x) = 1) :
    ∃ Φ : ActiveOverlayBasis (hangingFaceMesh3D K) p,
      8 < ((overlayLeaves (hangingFaceMesh3D K)).filter fun T ↦ Φ ∈ blocks T).card := by
  simpa using impossibility_hyperplane_const (d := 2) (K := K) hp rfl
    (fun k ↦ by fin_cases k <;> rfl)
    (hangingFaceMesh3D K) (fun b hb ↦ by simp [hangingFaceMesh3D, hb])
    (fun b hb ↦ by simp [hangingFaceMesh3D, hb])
    (by simpa [show (2 ^ 2 : ℕ) = 4 by decide] using hK) blocks hspan

end Papers.arxiv_1809_00828
end
