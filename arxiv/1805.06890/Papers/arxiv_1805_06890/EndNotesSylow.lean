module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hales, "Walter Talbot's thesis",
   arXiv:1805.06890 (v1), https://arxiv.org/abs/1805.06890. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_06890.TalbotChambers
public import Papers.arxiv_1805_06890.SymmetricDecomposition
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.RepresentationTheory.Character.Twist

import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.FixedConstituents
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# End Notes: Projective Invariance and the Sylow-$5$ Action of $S_5$ and $A_5$

This module formalizes Section 2 (`talbot.tex:111-124`) of Thomas Hales's synopsis of Walter
Talbot's 1934 thesis (`arXiv:1805.06890v1`):

* **Projective invariance in $\mathbb{P}(V)$ (`talbot.tex:113-114`)**: Every Hermitian form
  $h \in \mathrm{Herm}(V)$ satisfies $h(\mu u, \mu u) = |\mu|^2 h(u, u)$, so its zero locus
  $Z(h)$, positive/negative regions $h \ge 0$, $h \le 0$, $h_1 \ge h_2$, and Talbot chambers
  $T(g)$ and $T^\circ(g)$ are invariant under scaling by $\mu \in \mathbb{C}^\times$ and descend
  to well-defined projectivized loci $\mathbb{P}Z(h)$ and $\mathbb{P}T(g)$ in $\mathbb{P}(V)$
  preserving the covering and $S_n$-action.
* **Sylow $5$-subgroups of $S_5$ (`talbot.tex:116-121`)**: The symmetric group $S_5$ has
  $\mathrm{card}(\mathrm{Syl}_5(S_5)) = 6$, and its conjugation permutation representation
  $\mathbb{R}[\mathrm{Syl}_5(S_5)]$ decomposes into irreducible real Specht modules as
  $1 \oplus V_{2, 2, 1}$.
* **Sign twist and restriction to $A_5$ (`talbot.tex:116-121`)**: For $n = 5$, the $6$-dimensional
  subrepresentation $1 \oplus V_{3, 2} \subset \mathrm{Herm}(V)$ twists by the sign character to
  $V_{1^5} \oplus V_{2, 2, 1}$ ($V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$), and upon
  restriction to the alternating group $A_5$ satisfies
  $(1 \oplus V_{3, 2})|_{A_5} \cong \mathbb{R}[\mathrm{Syl}_5(S_5)]|_{A_5}$.

## Main declarations

* `Papers.arxiv_1805_06890.hermitianForms_smul_diag_re`, `smul_mem_hermitianZeroSet`,
  `smul_mem_hermitianNonnegRegion`, `smul_mem_talbotChamber`: nonzero complex scaling invariance
  of diagonal Hermitian signs, zero loci, and Talbot chambers.
* `Papers.arxiv_1805_06890.projHermitianZeroSet`, `projTalbotChamber`, `projTalbotOpenChamber`,
  `iUnion_projTalbotChamber_eq_univ`, `projStdComplexRep_image_projTalbotChamber`: projectivized
  zero sets and Talbot chambers in `Projectivization ℂ V` and
  `Projectivization ℂ (stdComplexSubmodule n)`.
* `Papers.arxiv_1805_06890.card_sylow_five_perm_five`:
  `Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) = 6`.
* `Papers.arxiv_1805_06890.sylowFivePermRep`, `sylowFivePermFDRep`, and
  `nonempty_iso_sylowFivePermFDRep`: the $6$-dimensional real permutation representation of $S_5$
  on `Sylow 5 (Equiv.Perm (Fin 5))` and its decomposition $1 \oplus V_{2, 2, 1}$.
* `Papers.arxiv_1805_06890.nonempty_iso_charTwist_schreyer_five_two` and
  `nonempty_iso_resAlternating_onePlusV32_sylowFive`: sign-twist equivalence
  $V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$ and $A_5$-restriction isomorphism
  $(1 \oplus V_{3, 2})|_{A_5} \cong \mathbb{R}[\mathrm{Syl}_5(S_5)]|_{A_5}$.

## Source correspondence

* `talbot.tex:113-114`: `hermitianForms_smul_diag`, `hermitianForms_smul_diag_re`,
  `smul_mem_hermitianZeroSet`, `smul_mem_hermitianNonnegRegion`,
  `smul_mem_hermitianNonposRegion`, `smul_mem_hermitianGeRegion`, `smul_mem_talbotChamber`,
  `smul_mem_talbotOpenChamber`, `projHermitianZeroSet`, `projTalbotChamber`,
  `iUnion_projTalbotChamber_eq_univ`, `projStdComplexRep_image_projTalbotChamber`,
  `projTalbotOpenChamber`, `disjoint_projTalbotOpenChamber`, `nonempty_projTalbotOpenChamber`.
* `talbot.tex:116-121`: `card_sylow_five_perm_five`, `sylowFivePermRep`, `sylowFivePermFDRep`,
  `nonempty_iso_sylowFivePermFDRep`, `conjugate_schreyer_five_two`,
  `nonempty_iso_charTwist_schreyer_five_two`, `nonempty_iso_resAlternating_onePlusV32_sylowFive`,
  `hermitianFDRep_stdComplex_five_iso`.
-/

public section

noncomputable section

namespace Papers.arxiv_1805_06890

open CategoryTheory CategoryTheory.Limits Module

/-! ### Projective Scaling Invariance and Chambers in $\mathbb{P}(V)$ -/

section ProjectiveInvariance

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Diagonal scaling formula $h(\mu u, \mu u) = |\mu|^2 h(u, u)$ for a Hermitian form `h`. -/
theorem hermitianForms_smul_diag (h : hermitianForms V) (μ : ℂ) (u : V) :
    h.1 (μ • u) (μ • u) = (Complex.normSq μ : ℂ) * h.1 u u := by
  have hconj : starRingEnd ℂ μ * μ = (Complex.normSq μ : ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply, mul_comm]
  rw [hermitianForms_map_smul_left, hermitianForms_map_smul_right, ← mul_assoc, hconj]

/-- Real-part diagonal scaling formula
$\mathrm{Re}\,h(\mu u, \mu u) = |\mu|^2 \mathrm{Re}\,h(u, u)$. -/
theorem hermitianForms_smul_diag_re (h : hermitianForms V) (μ : ℂ) (u : V) :
    (h.1 (μ • u) (μ • u)).re = Complex.normSq μ * (h.1 u u).re := by
  rw [hermitianForms_smul_diag, Complex.re_ofReal_mul]

/-- The zero set $Z(h)$ is invariant under multiplication by nonzero complex scalars. -/
theorem smul_mem_hermitianZeroSet (h : hermitianForms V) {μ : ℂ} (hμ : μ ≠ 0) {u : V} :
    μ • u ∈ hermitianZeroSet h ↔ u ∈ hermitianZeroSet h := by
  have hnorm : (Complex.normSq μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hμ))
  rw [mem_hermitianZeroSet_iff, mem_hermitianZeroSet_iff, hermitianForms_smul_diag, mul_eq_zero,
    or_iff_right hnorm]

/-- The nonnegative region $h \ge 0$ is invariant under multiplication by nonzero complex
scalars. -/
theorem smul_mem_hermitianNonnegRegion (h : hermitianForms V) {μ : ℂ} (hμ : μ ≠ 0) {u : V} :
    μ • u ∈ hermitianNonnegRegion h ↔ u ∈ hermitianNonnegRegion h := by
  simp only [mem_hermitianNonnegRegion_iff, hermitianForms_smul_diag_re]
  exact mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr hμ)

/-- The nonpositive region $h \le 0$ is invariant under multiplication by nonzero complex
scalars. -/
theorem smul_mem_hermitianNonposRegion (h : hermitianForms V) {μ : ℂ} (hμ : μ ≠ 0) {u : V} :
    μ • u ∈ hermitianNonposRegion h ↔ u ∈ hermitianNonposRegion h := by
  simp only [mem_hermitianNonposRegion_iff, hermitianForms_smul_diag_re]
  have hpos : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ
  exact ⟨fun hle ↦ nonpos_of_mul_nonpos_right hle hpos,
    fun hle ↦ mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hle⟩

/-- The relative positivity region $h_1 \ge h_2$ is invariant under multiplication by nonzero
complex scalars. -/
theorem smul_mem_hermitianGeRegion (h₁ h₂ : hermitianForms V) {μ : ℂ} (hμ : μ ≠ 0) {u : V} :
    μ • u ∈ hermitianGeRegion h₁ h₂ ↔ u ∈ hermitianGeRegion h₁ h₂ := by
  simp only [mem_hermitianGeRegion_iff, hermitianForms_smul_diag_re]
  exact mul_le_mul_iff_of_pos_left (Complex.normSq_pos.mpr hμ)

/-- Every closed Talbot chamber $T(g)$ is invariant under multiplication by nonzero complex
scalars. -/
theorem smul_mem_talbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) {μ : ℂ} (hμ : μ ≠ 0)
    {z : stdComplexSubmodule n} :
    μ • z ∈ talbotChamber n g ↔ z ∈ talbotChamber n g := by
  simp only [mem_talbotChamber_iff, hermitianForms_smul_diag_re]
  have hpos : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ
  exact ⟨fun h k₁ k₂ hk ↦ (mul_le_mul_iff_of_pos_left hpos).mp (h hk),
    fun h k₁ k₂ hk ↦ mul_le_mul_of_nonneg_left (h hk) (le_of_lt hpos)⟩

/-- Every open Talbot chamber $T^\circ(g)$ is invariant under multiplication by nonzero complex
scalars. -/
theorem smul_mem_talbotOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) {μ : ℂ} (hμ : μ ≠ 0)
    {z : stdComplexSubmodule n} :
    μ • z ∈ talbotOpenChamber n g ↔ z ∈ talbotOpenChamber n g := by
  simp only [mem_talbotOpenChamber_iff, hermitianForms_smul_diag_re]
  have hpos : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ
  exact ⟨fun h k₁ k₂ hk ↦ (mul_lt_mul_iff_of_pos_left hpos).mp (h hk),
    fun h k₁ k₂ hk ↦ mul_lt_mul_of_pos_left (h hk) hpos⟩

/-- Helper descending a scale-invariant subset `S ⊆ V` to `Projectivization ℂ V`. -/
private def projectivizeSet (S : Set V) : Set (Projectivization ℂ V) :=
  {p | ∀ (u : V) (hu : u ≠ 0), Projectivization.mk ℂ u hu = p → u ∈ S}

/-- Membership of `Projectivization.mk ℂ u hu` in `projectivizeSet S` for scale-invariant `S`. -/
private theorem mem_projectivizeSet_mk {S : Set V}
    (hS : ∀ {μ : ℂ}, μ ≠ 0 → ∀ {u : V}, μ • u ∈ S ↔ u ∈ S) (u : V) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ projectivizeSet S ↔ u ∈ S := by
  refine ⟨fun hp ↦ hp u hu rfl, fun huS w hw heq ↦ ?_⟩
  rcases (Projectivization.mk_eq_mk_iff ℂ w u hw hu).mp heq with ⟨a, rfl⟩
  exact (hS a.ne_zero).mpr huS

/-- Projectivized zero locus $\mathbb{P}Z(h) \subset \mathbb{P}(V)$ of a Hermitian form `h`. -/
def projHermitianZeroSet (h : hermitianForms V) : Set (Projectivization ℂ V) :=
  projectivizeSet (hermitianZeroSet h)

/-- A projective point `[u]` lies in `projHermitianZeroSet h` iff `u ∈ hermitianZeroSet h`. -/
@[simp]
theorem mem_projHermitianZeroSet_mk (h : hermitianForms V) (u : V) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ projHermitianZeroSet h ↔ u ∈ hermitianZeroSet h :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_hermitianZeroSet h hμ) u hu

/-- Projectivized nonnegative region $\mathbb{P}\{h \ge 0\} \subset \mathbb{P}(V)$. -/
def projHermitianNonnegRegion (h : hermitianForms V) : Set (Projectivization ℂ V) :=
  projectivizeSet (hermitianNonnegRegion h)

/-- A projective point `[u]` lies in `projHermitianNonnegRegion h` iff
`u ∈ hermitianNonnegRegion h`. -/
@[simp]
theorem mem_projHermitianNonnegRegion_mk (h : hermitianForms V) (u : V) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ projHermitianNonnegRegion h ↔ u ∈ hermitianNonnegRegion h :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_hermitianNonnegRegion h hμ) u hu

/-- Projectivized nonpositive region $\mathbb{P}\{h \le 0\} \subset \mathbb{P}(V)$. -/
def projHermitianNonposRegion (h : hermitianForms V) : Set (Projectivization ℂ V) :=
  projectivizeSet (hermitianNonposRegion h)

/-- A projective point `[u]` lies in `projHermitianNonposRegion h` iff
`u ∈ hermitianNonposRegion h`. -/
@[simp]
theorem mem_projHermitianNonposRegion_mk (h : hermitianForms V) (u : V) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ projHermitianNonposRegion h ↔ u ∈ hermitianNonposRegion h :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_hermitianNonposRegion h hμ) u hu

/-- Projectivized relative positivity region $\mathbb{P}\{h_1 \ge h_2\} \subset \mathbb{P}(V)$. -/
def projHermitianGeRegion (h₁ h₂ : hermitianForms V) : Set (Projectivization ℂ V) :=
  projectivizeSet (hermitianGeRegion h₁ h₂)

/-- A projective point `[u]` lies in `projHermitianGeRegion h₁ h₂` iff
`u ∈ hermitianGeRegion h₁ h₂`. -/
@[simp]
theorem mem_projHermitianGeRegion_mk (h₁ h₂ : hermitianForms V) (u : V) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ projHermitianGeRegion h₁ h₂ ↔ u ∈ hermitianGeRegion h₁ h₂ :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_hermitianGeRegion h₁ h₂ hμ) u hu

/-- The projectivized positive and negative regions of `h` cover $\mathbb{P}(V)$. -/
theorem projHermitianNonnegRegion_union_nonposRegion (h : hermitianForms V) :
    projHermitianNonnegRegion h ∪ projHermitianNonposRegion h = Set.univ := by
  ext p
  induction p with
  | h u hu =>
    simp only [Set.mem_union, mem_projHermitianNonnegRegion_mk, mem_projHermitianNonposRegion_mk,
      mem_hermitianNonnegRegion_iff, mem_hermitianNonposRegion_iff, Set.mem_univ, iff_true]
    exact le_total 0 (h.1 u u).re

/-- The intersection of `projHermitianNonnegRegion h` and `projHermitianNonposRegion h` is
`projHermitianZeroSet h`. -/
theorem projHermitianNonnegRegion_inter_nonposRegion (h : hermitianForms V) :
    projHermitianNonnegRegion h ∩ projHermitianNonposRegion h = projHermitianZeroSet h := by
  ext p
  induction p with
  | h u hu =>
    simp only [Set.mem_inter_iff, mem_projHermitianNonnegRegion_mk,
      mem_projHermitianNonposRegion_mk, mem_projHermitianZeroSet_mk]
    have hset := hermitianNonnegRegion_inter_nonposRegion h
    exact Set.ext_iff.mp hset u

/-- Projectivized closed Talbot chamber $\mathbb{P}T(g) \subset \mathbb{P}(V)$. -/
def projTalbotChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    Set (Projectivization ℂ (stdComplexSubmodule n)) :=
  projectivizeSet (talbotChamber n g)

/-- A projective point `[z]` lies in `projTalbotChamber n g` iff `z ∈ talbotChamber n g`. -/
@[simp]
theorem mem_projTalbotChamber_mk (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ projTalbotChamber n g ↔ z ∈ talbotChamber n g :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_talbotChamber n g hμ) z hz

/-- The projectivized Talbot chambers $\mathbb{P}T(g)$ ($g \in S_n$) cover $\mathbb{P}(V)$. -/
theorem iUnion_projTalbotChamber_eq_univ (n : ℕ) :
    (⋃ g : Equiv.Perm (Fin n), projTalbotChamber n g) = Set.univ := by
  ext p
  induction p with
  | h z hz =>
    simp only [Set.mem_iUnion, mem_projTalbotChamber_mk, Set.mem_univ, iff_true]
    have hcov := iUnion_talbotChamber_eq_univ n
    simpa [Set.mem_iUnion] using Set.ext_iff.mp hcov z

/-- Injectivity of the linear action `stdComplexRep n w` on `stdComplexSubmodule n`. -/
theorem stdComplexRep_injective (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Function.Injective (stdComplexRep n w) := by
  intro z₁ z₂ heq
  ext i
  have h1 := congrArg (fun z : stdComplexSubmodule n ↦ z.1 (w i)) heq
  simpa using h1

/-- Induced $S_n$-action on $\mathbb{P}(V)$ from `stdComplexRep n`. -/
def projStdComplexRep (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Projectivization ℂ (stdComplexSubmodule n) → Projectivization ℂ (stdComplexSubmodule n) :=
  Projectivization.map (stdComplexRep n w) (stdComplexRep_injective n w)

/-- Evaluation of `projStdComplexRep n w` on `Projectivization.mk ℂ z hz`. -/
@[simp]
theorem projStdComplexRep_mk (n : ℕ) (w : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) (hz : z ≠ 0) :
    projStdComplexRep n w (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (stdComplexRep n w z)
        (map_zero (stdComplexRep n w) ▸ (stdComplexRep_injective n w).ne hz) := by
  rw [projStdComplexRep, Projectivization.map_mk]

/-- $S_n$ acts transitively on projectivized Talbot chambers via
$w \cdot \mathbb{P}T(g) = \mathbb{P}T(wg)$. -/
theorem projStdComplexRep_image_projTalbotChamber (n : ℕ) (w g : Equiv.Perm (Fin n)) :
    projStdComplexRep n w '' projTalbotChamber n g = projTalbotChamber n (w * g) := by
  ext p
  induction p with
  | h z hz =>
    simp only [Set.mem_image, mem_projTalbotChamber_mk]
    constructor
    · rintro ⟨q, hq, hqp⟩
      induction q with
      | h z₀ hz₀ =>
        rw [mem_projTalbotChamber_mk] at hq
        rw [projStdComplexRep_mk, Projectivization.mk_eq_mk_iff] at hqp
        rcases hqp with ⟨a, ha⟩
        rw [← smul_mem_talbotChamber n (w * g) a.ne_zero, ← Units.smul_def, ha]
        exact (stdComplexRep_mem_talbotChamber_iff n w g z₀).mpr hq
    · intro hzmem
      have hwz : stdComplexRep n w⁻¹ z ≠ 0 :=
        map_zero (stdComplexRep n w⁻¹) ▸ (stdComplexRep_injective n w⁻¹).ne hz
      refine ⟨Projectivization.mk ℂ (stdComplexRep n w⁻¹ z) hwz, ?_, ?_⟩
      · rw [mem_projTalbotChamber_mk]
        have h1 := (stdComplexRep_mem_talbotChamber_iff n w g (stdComplexRep n w⁻¹ z)).mp
        have hid : stdComplexRep n w (stdComplexRep n w⁻¹ z) = z := by
          ext i
          simp
        rw [hid] at h1
        exact h1 hzmem
      · rw [projStdComplexRep_mk]
        congr 1
        ext i
        simp

/-- Projectivized open Talbot chamber $\mathbb{P}T^\circ(g) \subset \mathbb{P}(V)$. -/
def projTalbotOpenChamber (n : ℕ) (g : Equiv.Perm (Fin n)) :
    Set (Projectivization ℂ (stdComplexSubmodule n)) :=
  projectivizeSet (talbotOpenChamber n g)

/-- A projective point `[z]` lies in `projTalbotOpenChamber n g` iff `z ∈ talbotOpenChamber n g`. -/
@[simp]
theorem mem_projTalbotOpenChamber_mk (n : ℕ) (g : Equiv.Perm (Fin n))
    (z : stdComplexSubmodule n) (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ projTalbotOpenChamber n g ↔ z ∈ talbotOpenChamber n g :=
  mem_projectivizeSet_mk (fun hμ ↦ smul_mem_talbotOpenChamber n g hμ) z hz

/-- Distinct projectivized open chambers $\mathbb{P}T^\circ(g_1)$ and $\mathbb{P}T^\circ(g_2)$
($g_1 \ne g_2$) are disjoint. -/
theorem disjoint_projTalbotOpenChamber {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)} (hne : g₁ ≠ g₂) :
    Disjoint (projTalbotOpenChamber n g₁) (projTalbotOpenChamber n g₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  induction p with
  | h z hz =>
    rw [mem_projTalbotOpenChamber_mk] at hp₁ hp₂
    exact Set.disjoint_left.mp (disjoint_talbotOpenChamber hne) hp₁ hp₂

/-- For `n ≥ 3`, every projectivized open Talbot chamber `projTalbotOpenChamber n g` is nonempty. -/
theorem nonempty_projTalbotOpenChamber {n : ℕ} (hn : 3 ≤ n) (g : Equiv.Perm (Fin n)) :
    (projTalbotOpenChamber n g).Nonempty := by
  obtain ⟨z, hz⟩ := nonempty_talbotOpenChamber hn g
  have hzne : z ≠ 0 := by
    rintro rfl
    rw [mem_talbotOpenChamber_iff] at hz
    let k₀ : Fin n := ⟨0, by omega⟩
    let k₁ : Fin n := ⟨1, by omega⟩
    have hlt := hz (a := k₀) (b := k₁) (Fin.mk_lt_mk.mpr (by decide))
    simp at hlt
  exact ⟨Projectivization.mk ℂ z hzne, (mem_projTalbotOpenChamber_mk n g z hzne).mpr hz⟩

/-- Distinct projectivized chambers $\mathbb{P}T(g_1)$ and $\mathbb{P}T(g_2)$ ($g_1 \ne g_2$)
intersect inside the union of the projectivized walls $\mathbb{P}Z(h_i - h_j)$. -/
theorem inter_projTalbotChamber_subset_wall {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n)} (hne : g₁ ≠ g₂) :
    projTalbotChamber n g₁ ∩ projTalbotChamber n g₂ ⊆
      ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        projHermitianZeroSet (talbotForm n i - talbotForm n j) := by
  intro p hp
  induction p with
  | h z hz =>
    rw [Set.mem_inter_iff, mem_projTalbotChamber_mk, mem_projTalbotChamber_mk] at hp
    obtain ⟨i, j, hij, hwall⟩ := inter_talbotChamber_subset_wall hne hp
    simp only [Set.mem_iUnion, exists_prop, mem_projHermitianZeroSet_mk]
    exact ⟨i, j, hij, hwall⟩

end ProjectiveInvariance

/-! ### Sylow $5$-Subgroups of $S_5$ and Their $6$-Letter Permutation Representation -/

section SylowFive

/-- Helper constructing a `5`-cycle in `Equiv.Perm (Fin 5)` from a map of order `5`. -/
private def fiveCycle (f : Fin 5 → Fin 5) (hf : ∀ i, (f^[5]) i = i := by decide) :
    Equiv.Perm (Fin 5) where
  toFun := f
  invFun := f^[4]
  left_inv i := by
    change (f^[5]) i = i
    exact hf i
  right_inv i := by
    have h1 : f ((f^[4]) i) = (f^[5]) i := by
      rw [← Function.iterate_succ_apply' f 4 i]
    rw [h1]
    exact hf i

/-- Generators of the six cyclic Sylow $5$-subgroups of $S_5$. -/
private def sylowFiveGen : Fin 6 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => fiveCycle ![1, 2, 3, 4, 0]
  | ⟨1, _⟩ => fiveCycle ![1, 2, 4, 0, 3]
  | ⟨2, _⟩ => fiveCycle ![1, 3, 4, 2, 0]
  | ⟨3, _⟩ => fiveCycle ![1, 3, 0, 4, 2]
  | ⟨4, _⟩ => fiveCycle ![1, 4, 3, 0, 2]
  | ⟨5, _⟩ => fiveCycle ![1, 4, 0, 2, 3]

/-- The finite set `{1, c, c^2, c^3, c^4}` of elements in `⟨c⟩`. -/
private def fiveCyclePowers (c : Equiv.Perm (Fin 5)) : Finset (Equiv.Perm (Fin 5)) :=
  {1, c, c ^ 2, c ^ 3, c ^ 4}

/-- Every `sylowFiveGen i` satisfies `c ^ 5 = 1` and `c ≠ 1`. -/
private theorem sylowFiveGen_pow_five_and_ne_one :
    ∀ i : Fin 6, sylowFiveGen i ^ 5 = 1 ∧ sylowFiveGen i ≠ 1 := by
  decide

/-- The order of `sylowFiveGen i` is `5`. -/
private theorem orderOf_sylowFiveGen (i : Fin 6) : orderOf (sylowFiveGen i) = 5 := by
  obtain ⟨h5, hne⟩ := sylowFiveGen_pow_five_and_ne_one i
  have hdvd : orderOf (sylowFiveGen i) ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  have hp : Nat.Prime 5 := by decide
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h5'
  · exact absurd (orderOf_eq_one_iff.mp h1) hne
  · exact h5'

/-- Membership in `Subgroup.zpowers (sylowFiveGen i)` coincides with membership in
`fiveCyclePowers (sylowFiveGen i)`. -/
private theorem mem_zpowers_sylowFiveGen_iff (i : Fin 6) (x : Equiv.Perm (Fin 5)) :
    x ∈ Subgroup.zpowers (sylowFiveGen i) ↔ x ∈ fiveCyclePowers (sylowFiveGen i) := by
  set c := sylowFiveGen i
  have hc5 : c ^ 5 = 1 := (sylowFiveGen_pow_five_and_ne_one i).1
  constructor
  · rintro ⟨k, rfl⟩
    change c ^ k ∈ fiveCyclePowers c
    have hdiv : (5 : ℤ) * (k / 5) + k % 5 = k := Int.mul_ediv_add_emod k 5
    have hc5z : c ^ (5 : ℤ) = 1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact hc5
    have hpow : c ^ k = c ^ (k % 5) := by
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hc5z, one_zpow, one_mul]
    have hmod_nonneg : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
    have hmod_lt : (k % 5).toNat < 5 := by
      have hlt : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
      omega
    have hnat : c ^ (k % 5) = c ^ (k % 5).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
    rw [hpow, hnat]
    generalize (k % 5).toNat = m at hmod_lt
    interval_cases m <;> simp [fiveCyclePowers]
  · intro hx
    simp only [fiveCyclePowers, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers c
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) 2
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) 3
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) 4

/-- `Subgroup.zpowers (sylowFiveGen i)` is a Sylow $5$-subgroup of $S_5$. -/
private def sylowOfFiveGen (i : Fin 6) : Sylow 5 (Equiv.Perm (Fin 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Nat.card (Subgroup.zpowers (sylowFiveGen i)) = 5 := by
    rw [Nat.card_zpowers, orderOf_sylowFiveGen i]
  have hP : IsPGroup 5 (Subgroup.zpowers (sylowFiveGen i)) :=
    IsPGroup.of_card (hcard.trans (pow_one 5).symm)
  have hndvd : ¬ 5 ∣ (Subgroup.zpowers (sylowFiveGen i)).index := by
    have hmul := Subgroup.index_mul_card (Subgroup.zpowers (sylowFiveGen i))
    rw [hcard, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at hmul
    norm_num at hmul
    omega
  exact hP.toSylow hndvd

/-- The six Sylow $5$-subgroups `sylowOfFiveGen i` (`i : Fin 6`) are pairwise distinct. -/
private theorem injective_sylowOfFiveGen : Function.Injective sylowOfFiveGen := by
  intro i j heq
  have hmem : sylowFiveGen i ∈ Subgroup.zpowers (sylowFiveGen j) := by
    have hsub : (sylowOfFiveGen i : Subgroup (Equiv.Perm (Fin 5))) =
        (sylowOfFiveGen j : Subgroup (Equiv.Perm (Fin 5))) := congrArg Sylow.toSubgroup heq
    change sylowFiveGen i ∈ (sylowOfFiveGen j : Subgroup (Equiv.Perm (Fin 5)))
    rw [← hsub]
    exact Subgroup.mem_zpowers _
  rw [mem_zpowers_sylowFiveGen_iff] at hmem
  have hall : ∀ a b : Fin 6, sylowFiveGen a ∈ fiveCyclePowers (sylowFiveGen b) → a = b := by
    decide
  exact hall i j hmem

/-- **Count of Sylow $5$-subgroups of $S_5$ (`talbot.tex:120`)**:
$\mathrm{card}(\mathrm{Syl}_5(S_5)) = 6$. -/
theorem card_sylow_five_perm_five :
    Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P₀ : Sylow 5 (Equiv.Perm (Fin 5)) := default
  have hmod : Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) ≡ 1 [MOD 5] :=
    card_sylow_modEq_one 5 (Equiv.Perm (Fin 5))
  have hdvd : Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) ∣ P₀.index :=
    Sylow.card_dvd_index P₀
  have hcardG : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hP₀card : Nat.card P₀ = 5 := by
    rw [Nat.card_congr (Sylow.equiv P₀ (sylowOfFiveGen 0)).toEquiv]
    change Nat.card (Subgroup.zpowers (sylowFiveGen 0)) = 5
    rw [Nat.card_zpowers, orderOf_sylowFiveGen 0]
  have hP₀idx : P₀.index = 24 := by
    have hmul := Subgroup.index_mul_card P₀.1
    rw [hP₀card, hcardG] at hmul
    omega
  rw [hP₀idx] at hdvd
  have hle24 : Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) ≤ 24 :=
    Nat.le_of_dvd (by decide) hdvd
  have hge6 : 6 ≤ Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) := by
    have h := Fintype.card_le_of_injective sylowOfFiveGen injective_sylowOfFiveGen
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card] at h
  rw [Nat.ModEq] at hmod
  generalize Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) = m at hdvd hle24 hge6 hmod
  interval_cases m <;> simp_all

/-- Explicit bijection `Fin 6 ≃ Sylow 5 (Equiv.Perm (Fin 5))`. -/
private def finSixEquivSylowFive : Fin 6 ≃ Sylow 5 (Equiv.Perm (Fin 5)) :=
  Equiv.ofBijective sylowOfFiveGen
    ((Fintype.bijective_iff_injective_and_card sylowOfFiveGen).mpr
      ⟨injective_sylowOfFiveGen, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_sylow_five_perm_five]⟩)

/-- The real permutation representation $\mathbb{R}[\mathrm{Syl}_5(S_5)]$ of $S_5$ acting by
conjugation on its six Sylow $5$-subgroups. -/
def sylowFivePermRep :
    Representation ℝ (Equiv.Perm (Fin 5))
      (MonoidAlgebra ℝ (Sylow 5 (Equiv.Perm (Fin 5)))) :=
  _root_.Representation.ofMulAction ℝ (Equiv.Perm (Fin 5)) (Sylow 5 (Equiv.Perm (Fin 5)))

/-- Unfolding equation for `sylowFivePermRep`. -/
theorem sylowFivePermRep_def :
    sylowFivePermRep =
      _root_.Representation.ofMulAction ℝ (Equiv.Perm (Fin 5))
        (Sylow 5 (Equiv.Perm (Fin 5))) :=
  (rfl)

/-- Bundled `FDRep ℝ (Equiv.Perm (Fin 5))` object for `sylowFivePermRep`. -/
def sylowFivePermFDRep : FDRep ℝ (Equiv.Perm (Fin 5)) :=
  FDRep.of sylowFivePermRep

/-- Unfolding equation for `sylowFivePermFDRep`. -/
theorem sylowFivePermFDRep_def : sylowFivePermFDRep = FDRep.of sylowFivePermRep :=
  (rfl)

/-- The permutation representation $\mathbb{R}[\mathrm{Syl}_5(S_5)]$ has real dimension `6`. -/
theorem finrank_sylowFivePermFDRep : Module.finrank ℝ sylowFivePermFDRep = 6 := by
  apply Nat.cast_injective (R := ℝ)
  have h1 := _root_.Representation.char_one sylowFivePermFDRep.ρ
  rw [sylowFivePermFDRep_def, FDRep.of_ρ', sylowFivePermRep_def, TauCeti.char_ofMulAction] at h1
  have hall : Nat.card {P : Sylow 5 (Equiv.Perm (Fin 5)) // (1 : Equiv.Perm (Fin 5)) • P = P} =
      Nat.card (Sylow 5 (Equiv.Perm (Fin 5))) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun P ↦ one_smul _ P)
  rw [hall, card_sylow_five_perm_five] at h1
  push_cast at h1 ⊢
  exact h1.symm

/-- Character formula for `sylowFivePermRep`: $\chi(g)$ counts the Sylow $5$-subgroups normalized
by `g`. -/
theorem char_sylowFivePermRep (g : Equiv.Perm (Fin 5)) :
    sylowFivePermRep.character g =
      (Nat.card {P : Sylow 5 (Equiv.Perm (Fin 5)) // g • P = P} : ℝ) := by
  rw [sylowFivePermRep_def, TauCeti.char_ofMulAction]

/-- Helper: `g` normalizes `sylowOfFiveGen i` iff `g * sylowFiveGen i * g⁻¹` lies in
`fiveCyclePowers (sylowFiveGen i)`. -/
private theorem smul_sylowOfFiveGen_eq_iff (g : Equiv.Perm (Fin 5)) (i : Fin 6) :
    g • sylowOfFiveGen i = sylowOfFiveGen i ↔
      g * sylowFiveGen i * g⁻¹ ∈ fiveCyclePowers (sylowFiveGen i) := by
  rw [Sylow.smul_eq_iff_mem_normalizer, ← Sylow.coe_coe, Subgroup.mem_normalizer_iff,
    ← mem_zpowers_sylowFiveGen_iff]
  change (∀ h, h ∈ Subgroup.zpowers (sylowFiveGen i) ↔
    g * h * g⁻¹ ∈ Subgroup.zpowers (sylowFiveGen i)) ↔
    g * sylowFiveGen i * g⁻¹ ∈ Subgroup.zpowers (sylowFiveGen i)
  refine ⟨fun h ↦ (h (sylowFiveGen i)).mp (Subgroup.mem_zpowers _), fun hc h ↦ ?_⟩
  have hle : Subgroup.zpowers (g * sylowFiveGen i * g⁻¹) ≤
      Subgroup.zpowers (sylowFiveGen i) :=
    Subgroup.zpowers_le.mpr hc
  have hcard_eq : Nat.card (Subgroup.zpowers (g * sylowFiveGen i * g⁻¹)) =
      Nat.card (Subgroup.zpowers (sylowFiveGen i)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers,
      show g * sylowFiveGen i * g⁻¹ = MulAut.conj g (sylowFiveGen i) from rfl,
      MulEquiv.orderOf_eq]
  have heq_sub : Subgroup.zpowers (g * sylowFiveGen i * g⁻¹) =
      Subgroup.zpowers (sylowFiveGen i) :=
    Subgroup.eq_of_le_of_card_ge hle (by omega)
  have hmap : Subgroup.map (MulAut.conj g).toMonoidHom (Subgroup.zpowers (sylowFiveGen i)) =
      Subgroup.zpowers (sylowFiveGen i) := by
    rw [MonoidHom.map_zpowers]
    exact heq_sub
  conv_rhs => rw [← hmap]
  exact (Subgroup.mem_map_iff_mem (MulAut.conj g).injective).symm

/-- Helper: integer fixed-subgroup count of `g : Equiv.Perm (Fin 5)` on
`Sylow 5 (Equiv.Perm (Fin 5))`. -/
private def sylowFiveFixCount (g : Equiv.Perm (Fin 5)) : ℤ :=
  ((Finset.univ.filter fun i : Fin 6 ↦
      g * sylowFiveGen i * g⁻¹ ∈ fiveCyclePowers (sylowFiveGen i)).card : ℤ)

/-- `sylowFivePermRep.character g` equals `(sylowFiveFixCount g : ℝ)`. -/
private theorem char_sylowFivePermRep_eq_fixCount (g : Equiv.Perm (Fin 5)) :
    sylowFivePermRep.character g = (sylowFiveFixCount g : ℝ) := by
  classical
  rw [char_sylowFivePermRep]
  have hcard : Nat.card {P : Sylow 5 (Equiv.Perm (Fin 5)) // g • P = P} =
      (Finset.univ.filter fun i : Fin 6 ↦
        g * sylowFiveGen i * g⁻¹ ∈ fiveCyclePowers (sylowFiveGen i)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun P _ ↦ finSixEquivSylowFive.symm P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← smul_sylowOfFiveGen_eq_iff]
      have happly : sylowOfFiveGen (finSixEquivSylowFive.symm P) = P :=
        finSixEquivSylowFive.apply_symm_apply P
      rw [happly]
      simpa using hP
    · intro P₁ _ P₂ _ heq
      exact finSixEquivSylowFive.symm.injective heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← smul_sylowOfFiveGen_eq_iff] at hi
      exact ⟨sylowOfFiveGen i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        finSixEquivSylowFive.symm_apply_apply i⟩
  rw [hcard, sylowFiveFixCount, Int.cast_natCast]

/-- Helper: `2 * (1 + spechtChar (schreyerPartition 5 3) g)` in terms of fixed points and sign. -/
private theorem two_mul_one_add_spechtChar_schreyer_five_three (g : Equiv.Perm (Fin 5)) :
    2 * (1 + TauCeti.spechtChar (schreyerPartition 5 3) g) =
      2 + (Equiv.Perm.sign g : ℤ) *
        ((((Finset.univ.filter fun a : Fin 5 ↦ g a = a).card : ℤ) - 1) ^ 2 +
          (((Finset.univ.filter fun a : Fin 5 ↦ (g ^ 2) a = a).card : ℤ) - 1) -
          2 * ((Finset.univ.filter fun a : Fin 5 ↦ g a = a).card : ℤ)) := by
  have hconj : (schreyerPartition 5 2).conjugate = schreyerPartition 5 3 :=
    conjugate_schreyerPartition (by decide : 2 ≤ 2) (by decide : 2 + 2 ≤ 5)
  have hsp_conj : TauCeti.spechtChar (schreyerPartition 5 3) g =
      (Equiv.Perm.sign g : ℤ) *
        TauCeti.spechtChar (schreyerPartition 5 2) g := by
    rw [← hconj, TauCeti.spechtChar_conjugate]
  have hsym := char_symBilinRep_stdReal_eq_specht (by decide : 4 ≤ 5) g
  rw [char_symBilinRep,
    char_stdRealRep_eq_spechtChar_hookPartition_one (by decide : 2 ≤ 5) g,
    char_stdRealRep_eq_spechtChar_hookPartition_one (by decide : 2 ≤ 5) (g ^ 2),
    character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast,
    character_spechtModuleℝ_intCast, TauCeti.spechtChar_indiscrete] at hsym
  have hh1 : ∀ w : Equiv.Perm (Fin 5),
      TauCeti.spechtChar (hookPartition 5 1) w =
        ((Finset.univ.filter fun a : Fin 5 ↦ w a = a).card : ℤ) - 1 := by
    intro w
    have h52 : 5 = 3 + 2 := rfl
    have hcast : TauCeti.spechtChar (hookPartition 5 1) w =
        TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow 3)
          (Equiv.cast (congrArg (fun m ↦ Equiv.Perm (Fin m)) h52) w) := by
      rw [hookPartition_one (by decide : 2 ≤ 5)]
      rfl
    rw [hcast, spechtChar_singletonSecondRow]
    rfl
  rw [hh1 g, hh1 (g ^ 2)] at hsym
  have hsq_card : (Finset.univ.filter fun a : Fin 5 ↦ (g ^ 2) a = a).card =
      (Finset.univ.filter fun x : Fin 5 ↦ (⇑g)^[2] x = x).card := rfl
  rw [hsq_card] at hsym ⊢
  push_cast at hsym
  have hsym_int : 2 * TauCeti.spechtChar (schreyerPartition 5 2) g =
      (((Finset.univ.filter fun a : Fin 5 ↦ g a = a).card : ℤ) - 1) ^ 2 +
        (((Finset.univ.filter fun x : Fin 5 ↦ (⇑g)^[2] x = x).card : ℤ) - 1) -
        2 * ((Finset.univ.filter fun a : Fin 5 ↦ g a = a).card : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  rw [hsp_conj]
  linear_combination (Equiv.Perm.sign g : ℤ) * hsym_int

/-- Helper: integer character formula for `1 + χ_{(2, 2, 1)}` on `Equiv.Perm (Fin 5)`. -/
private def targetSylowCharTwoMul (w : Equiv.Perm (Fin 5)) : ℤ :=
  2 + (Equiv.Perm.sign w : ℤ) *
    ((((Finset.univ.filter fun a : Fin 5 ↦ w a = a).card : ℤ) - 1) ^ 2 +
      (((Finset.univ.filter fun a : Fin 5 ↦ (w ^ 2) a = a).card : ℤ) - 1) -
      2 * ((Finset.univ.filter fun a : Fin 5 ↦ w a = a).card : ℤ))

/-- Fiber-wise decidable verification for `g 0 = k` (`24` permutations per fiber). -/
private theorem sylowFiveFixCount_fiber (k : Fin 5) :
    ∀ w : {w : Equiv.Perm (Fin 5) // w 0 = k},
      2 * sylowFiveFixCount w.1 = targetSylowCharTwoMul w.1 := by
  fin_cases k <;> decide

/-- Character identity across all `120` elements of $S_5$: the permutation character on
$\mathrm{Syl}_5(S_5)$ equals $1 + \chi_{(2, 2, 1)}$. -/
private theorem sylowFiveFixCount_eq_one_add_spechtChar (g : Equiv.Perm (Fin 5)) :
    sylowFiveFixCount g =
      1 + TauCeti.spechtChar (schreyerPartition 5 3) g := by
  have h2 := two_mul_one_add_spechtChar_schreyer_five_three g
  have hfib := sylowFiveFixCount_fiber (g 0) ⟨g, rfl⟩
  dsimp only [targetSylowCharTwoMul] at hfib
  omega

/-- **Main Sylow-$5$ Decomposition (`talbot.tex:119-121`)**: as real $S_5$-representations,
$$\mathbb{R}[\mathrm{Syl}_5(S_5)] \cong 1 \oplus V_{2, 2, 1}.$$ -/
theorem nonempty_iso_sylowFivePermFDRep :
    Nonempty (sylowFivePermFDRep ≅
      spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
        spechtModuleℝ (schreyerPartition 5 3)) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  have hb : (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (schreyerPartition 5 3)).character g =
    (spechtModuleℝ (Nat.Partition.indiscrete 5)).character g +
      (spechtModuleℝ (schreyerPartition 5 3)).character g :=
    congrFun (FDRep.char_biprod _ _) g
  rw [sylowFivePermFDRep_def, FDRep.character_of, char_sylowFivePermRep_eq_fixCount g,
    sylowFiveFixCount_eq_one_add_spechtChar g, hb,
    character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast,
    TauCeti.spechtChar_indiscrete]
  push_cast
  rfl

end SylowFive

/-! ### Sign Twist $1 \oplus V_{3, 2} \subset \mathrm{Herm}(V)$ and Restriction to $A_5$ -/

section SignTwistAndAlternating

/-- For $n = 5$, the conjugate of $(3, 2)$ (`schreyerPartition 5 2`) is $(2, 2, 1)$
(`schreyerPartition 5 3`). -/
theorem conjugate_schreyer_five_two :
    (schreyerPartition 5 2).conjugate = schreyerPartition 5 3 :=
  conjugate_schreyerPartition (by decide : 2 ≤ 2) (by decide : 2 + 2 ≤ 5)

/-- For every `n : ℕ` and `lam : n.Partition`, twisting the real Specht module
`spechtModuleℝ lam` by the sign character gives `spechtModuleℝ lam.conjugate`. -/
theorem nonempty_iso_charTwist_spechtModuleℝ {n : ℕ} (lam : n.Partition) :
    Nonempty (FDRep.of (_root_.Representation.charTwist (TauCeti.signLinearCharacter ℝ (Fin n))
      (spechtModuleℝ lam).ρ) ≅ spechtModuleℝ lam.conjugate) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  rw [FDRep.character_of, _root_.Representation.char_charTwist,
    TauCeti.coe_signLinearCharacter_apply, FDRep.character_ρ,
    character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast,
    TauCeti.spechtChar_conjugate]
  push_cast
  rfl

/-- **Sign twist of $V_{3, 2}$ (`talbot.tex:117-120`)**:
$V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$ in `FDRep ℝ (Equiv.Perm (Fin 5))`. -/
theorem nonempty_iso_charTwist_schreyer_five_two :
    Nonempty (FDRep.of (_root_.Representation.charTwist (TauCeti.signLinearCharacter ℝ (Fin 5))
      (spechtModuleℝ (schreyerPartition 5 2)).ρ) ≅
      spechtModuleℝ (schreyerPartition 5 3)) := by
  rw [← conjugate_schreyer_five_two]
  exact nonempty_iso_charTwist_spechtModuleℝ (schreyerPartition 5 2)

/-- Sign twist of the trivial $S_5$-representation $1$ is the alternating sign representation
$V_{1^5}$. -/
theorem nonempty_iso_charTwist_indiscrete_five :
    Nonempty (FDRep.of (_root_.Representation.charTwist (TauCeti.signLinearCharacter ℝ (Fin 5))
      (spechtModuleℝ (Nat.Partition.indiscrete 5)).ρ) ≅
      spechtModuleℝ (TauCeti.Nat.Partition.ones 5)) := by
  rw [← conjugate_indiscrete (d := 5)]
  exact nonempty_iso_charTwist_spechtModuleℝ (Nat.Partition.indiscrete 5)

/-- Upon restriction to the alternating group $A_5$, $V_{3, 2}|_{A_5} \cong V_{2, 2, 1}|_{A_5}$. -/
theorem nonempty_iso_resAlternating_schreyer_five_two :
    Nonempty ((alternatingGroup (Fin 5)).resFDRep
        (spechtModuleℝ (schreyerPartition 5 2)) ≅
      (alternatingGroup (Fin 5)).resFDRep
        (spechtModuleℝ (schreyerPartition 5 3))) := by
  obtain ⟨eTwist⟩ := nonempty_iso_charTwist_schreyer_five_two
  exact ⟨(FDRep.resSignTwistAlternatingGroupIso
      (spechtModuleℝ (schreyerPartition 5 2))).symm ≪≫
    (Action.res (FGModuleCat ℝ) (alternatingGroup (Fin 5)).subtype).mapIso eTwist⟩

/-- **Equivalence on $A_5$ (`talbot.tex:116-121`)**: upon restriction to the alternating group
$A_5$, the $6$-dimensional subrepresentation $1 \oplus V_{3, 2} \subset \mathrm{Herm}(V)$ is
isomorphic to the permutation representation $\mathbb{R}[\mathrm{Syl}_5(S_5)]$:
$$(1 \oplus V_{3, 2})|_{A_5} \cong \mathbb{R}[\mathrm{Syl}_5(S_5)]|_{A_5}.$$ -/
theorem nonempty_iso_resAlternating_onePlusV32_sylowFive :
    Nonempty ((alternatingGroup (Fin 5)).resFDRep
        (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
          spechtModuleℝ (schreyerPartition 5 2)) ≅
      (alternatingGroup (Fin 5)).resFDRep sylowFivePermFDRep) := by
  apply FDRep.nonempty_iso_of_character_eq
  funext g
  obtain ⟨eSylow⟩ := nonempty_iso_sylowFivePermFDRep
  have hsylow := congrFun (FDRep.char_iso eSylow) g.1
  have hb1 : (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (schreyerPartition 5 2)).character g.1 =
    (spechtModuleℝ (Nat.Partition.indiscrete 5)).character g.1 +
      (spechtModuleℝ (schreyerPartition 5 2)).character g.1 :=
    congrFun (FDRep.char_biprod _ _) g.1
  have hb2 : (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (schreyerPartition 5 3)).character g.1 =
    (spechtModuleℝ (Nat.Partition.indiscrete 5)).character g.1 +
      (spechtModuleℝ (schreyerPartition 5 3)).character g.1 :=
    congrFun (FDRep.char_biprod _ _) g.1
  change (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (schreyerPartition 5 2)).character g.1 =
    sylowFivePermFDRep.character g.1
  rw [hsylow, hb1, hb2,
    character_spechtModuleℝ_intCast, character_spechtModuleℝ_intCast,
    character_spechtModuleℝ_intCast,
    ← conjugate_schreyer_five_two, TauCeti.spechtChar_conjugate,
    Equiv.Perm.mem_alternatingGroup.mp g.2, Units.val_one, one_mul]

/-- Specialization of `hermitianFDRep_stdComplex_iso` at `n = 5`, exhibiting the summand
$1 \oplus V_{3, 2}$ inside $\mathrm{Herm}(V) \cong 1 \oplus V_{4, 1} \oplus V_{3, 2} \oplus
V_{3, 1, 1}$. -/
theorem hermitianFDRep_stdComplex_five_iso :
    Nonempty (hermitianStdComplexFDRep 5 ≅
      spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (hookPartition 5 1) ⊞
      spechtModuleℝ (schreyerPartition 5 2) ⊞
      spechtModuleℝ (hookPartition 5 2)) :=
  hermitianFDRep_stdComplex_iso (by decide : 4 ≤ 5)

/-- Non-vacuity witness: $\dim_{\mathbb{R}} (1 \oplus V_{3, 2}) = 6$. -/
theorem finrank_onePlusV32_five :
    Module.finrank ℝ
      (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
        spechtModuleℝ (schreyerPartition 5 2) :
        FDRep ℝ (Equiv.Perm (Fin 5))) = 6 := by
  have h1 : Module.finrank ℝ (spechtModuleℝ (Nat.Partition.indiscrete 5)) = 1 := by
    rw [finrank_spechtModuleℝ, TauCeti.finrank_spechtModule_indiscrete]
  have h32 : Module.finrank ℝ
      (spechtModuleℝ (schreyerPartition 5 2)) = 5 := by
    rw [finrank_spechtModuleℝ,
      finrank_spechtModule_schreyerPartition_succ (d := 5) (i := 1) le_rfl (by decide)]
    decide
  apply Nat.cast_injective (R := ℝ)
  have hb : (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
      spechtModuleℝ (schreyerPartition 5 2)).character 1 =
    (spechtModuleℝ (Nat.Partition.indiscrete 5)).character 1 +
      (spechtModuleℝ (schreyerPartition 5 2)).character 1 :=
    congrFun (FDRep.char_biprod _ _) 1
  simp only [← FDRep.character_ρ, _root_.Representation.char_one, h1, h32] at hb
  push_cast at hb ⊢
  linarith

/-- Non-vacuity witness: $\dim_{\mathbb{R}} (1 \oplus V_{2, 2, 1}) = 6$. -/
theorem finrank_onePlusV221_five :
    Module.finrank ℝ
      (spechtModuleℝ (Nat.Partition.indiscrete 5) ⊞
        spechtModuleℝ (schreyerPartition 5 3) :
        FDRep ℝ (Equiv.Perm (Fin 5))) = 6 := by
  obtain ⟨e⟩ := nonempty_iso_sylowFivePermFDRep
  have h := congrFun (FDRep.char_iso e) 1
  simp only [← FDRep.character_ρ, _root_.Representation.char_one, finrank_sylowFivePermFDRep] at h
  exact Nat.cast_injective (R := ℝ) h.symm

end SignTwistAndAlternating

end Papers.arxiv_1805_06890
